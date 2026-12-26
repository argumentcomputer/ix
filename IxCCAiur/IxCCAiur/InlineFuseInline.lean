import IxCCAiur.InlineFuseCore
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false

/-! # `inlineCallsM` & `prefixExpr` Backward Soundness (`IxCCAiur.InlineFuseInline`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyTy qualifyPat
   qualifyExpr qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn no_evalExit_of_plain evalFn_plain_inv
   evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv evalExpr_index_inv
   evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv evalExpr_tuple2_inv
   evalExpr_let_wildcard_inv evalExpr_let_bind_inv evalExpr_let_tuple2_inv
   evalExpr_let_tuple2_wild_inv)
open IxCC.AiurBackend.TypedRep (u8Ty u32Ty u64Ty)
open IxCC.AiurBackend.TypedLower (u32OfFieldFn)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 evalExpr_call3_inv evalExpr_array4_inv)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.Peephole (isU32Val isU32Val_lt isU32Val_unique isU32Val_val_unique)
open IxCC.AiurBackend.InlineFuse


open private qualifyExprF_letValue evalExpr_let_bind_qual_inv
  lookup_append_of_not_mem_poly lookup_append_of_mem_poly
  find?_append_of_not_mem_poly find?_append_of_mem_poly
  map_qualifyPatF_eq armsNoPrefixGe_mem from IxCCAiur.InlineFuseCore

section InlineCallsProof

variable {F : Type} [Field F] [DecidableEq F]

theorem nodup_of_allDistinct : ∀ {l : List String}, Lower.allDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [Lower.allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_of_allDistinct h.2⟩
    have := List.contains_iff_mem.mpr hmem
    rw [this] at h; cases h.1

theorem lookup_reverse_of_nodup {α : Type} :
    ∀ {l : List (String × α)}, (l.map Prod.fst).Nodup →
      ∀ x, l.reverse.lookup x = l.lookup x
  | [], _, _ => rfl
  | (k, v) :: tl, hnd, x => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.reverse_cons, List.lookup]
    by_cases hx : x = k
    · subst hx
      rw [lookup_append_of_not_mem_poly (by rw [List.map_reverse]; exact fun hm => hnd.1 (List.mem_reverse.mp hm))]
      simp
    · rw [beq_false_of_ne hx]
      by_cases hmem : x ∈ tl.map Prod.fst
      · have hmemRev : x ∈ tl.reverse.map Prod.fst := by rw [List.map_reverse]; exact List.mem_reverse.mpr hmem
        rw [lookup_append_of_mem_poly hmemRev, lookup_reverse_of_nodup hnd.2]
      · have hnotRev : x ∉ tl.reverse.map Prod.fst := by
          rw [List.map_reverse]; exact fun hm => hmem (List.mem_reverse.mp hm)
        rw [lookup_append_of_not_mem_poly hnotRev, lookup_none_of_not_mem hmem]
        simp only [List.lookup, beq_false_of_ne hx]
where
  lookup_none_of_not_mem {α : Type} :
      ∀ {l : List (String × α)} {x : String}, x ∉ l.map Prod.fst → l.lookup x = none
    | [], _, _ => rfl
    | (k, _) :: tl, x, hnot => by
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      simp only [List.lookup, beq_false_of_ne hnot.1]
      exact lookup_none_of_not_mem hnot.2

theorem find?_reverse_of_nodup {α : Type} :
    ∀ {l : List (String × α)}, (l.map Prod.fst).Nodup →
      ∀ x, l.reverse.find? (·.1 == x) = l.find? (·.1 == x)
  | [], _, _ => rfl
  | (k, v) :: tl, hnd, x => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.reverse_cons, List.find?_cons]
    by_cases hx : k = x
    · subst hx
      rw [find?_append_of_not_mem_poly (by rw [List.map_reverse]; exact fun hm => hnd.1 (List.mem_reverse.mp hm))]
      simp
    · rw [beq_false_of_ne hx]
      by_cases hmem : x ∈ tl.map Prod.fst
      · have hmemRev : x ∈ tl.reverse.map Prod.fst := by rw [List.map_reverse]; exact List.mem_reverse.mpr hmem
        rw [find?_append_of_mem_poly hmemRev, find?_reverse_of_nodup hnd.2]
      · have hnotRev : x ∉ tl.reverse.map Prod.fst := by
          rw [List.map_reverse]; exact fun hm => hmem (List.mem_reverse.mp hm)
        rw [find?_append_of_not_mem_poly hnotRev]
        have hnone : tl.find? (·.1 == x) = none := by
          rw [List.find?_eq_none]
          intro p hp
          cases hpx : (p.1 == x)
          · exact Bool.false_ne_true
          · simp only [beq_iff_eq] at hpx
            exact absurd (hpx ▸ List.mem_map.mpr ⟨p, hp, rfl⟩) hmem
        simp only [List.find?_cons, beq_false_of_ne hx, List.find?_nil, hnone]

mutual

/-- Every free variable of a well-typed expression is bound in `Γ`. -/
theorem hasFreeVar_of_hasTy {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {e : Expr} {t : Lower.Ty},
      HasTy sigs enums Γ e t → ∀ x, hasFreeVar x e = true → x ∈ Γ.map Prod.fst
  | _, _, _, .literal, _, hx => by simp [hasFreeVar] at hx
  | Γ, .var y, _, .var hl, x, hx => by
    simp only [hasFreeVar, beq_iff_eq] at hx; subst hx
    induction Γ with
    | nil => cases hl
    | cons hd tl ih =>
      rcases hd with ⟨k, _⟩
      simp only [List.lookup] at hl
      simp only [List.map_cons, List.mem_cons]
      by_cases hxk : y = k
      · exact Or.inl hxk
      · simp only [beq_false_of_ne hxk] at hl
        exact Or.inr (ih hl)
  | _, _, _, .tuple items, x, hx | _, _, _, .array _ items, x, hx
  | _, _, _, .construct _ _ _ _ _ items, x, hx | _, _, _, .builtin items, x, hx
  | _, _, _, .call _ items, x, hx => hasFreeVar_of_hasTyList items x hx
  | _, _, _, .repeat h, x, hx | _, _, _, .index h, x, hx | _, _, _, .project h _, x, hx
  | _, _, _, .slice _ h, x, hx | _, _, _, .store h, x, hx | _, _, _, .load h, x, hx
  | _, _, _, .hint _ h, x, hx | _, _, _, .neg h, x, hx => hasFreeVar_of_hasTy h x hx
  | _, _, _, .binary hl hr, x, hx => by
    simp only [hasFreeVar, Bool.or_eq_true] at hx
    rcases hx with h1 | h2
    · exact hasFreeVar_of_hasTy hl x h1
    · exact hasFreeVar_of_hasTy hr x h2
  | _, _, _, .letValue hv hp hb, x, hx => by
    simp only [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hx
    rcases hx with h1 | ⟨hnot, h2⟩
    · exact hasFreeVar_of_hasTy hv x h1
    · have hmem := hasFreeVar_of_hasTy hb x h2
      rw [List.map_append] at hmem
      rcases List.mem_append.mp hmem with hΔ | hΓ
      · rw [hp.dom_eq] at hΔ
        have := List.contains_iff_mem.mpr hΔ
        rw [this] at hnot; cases hnot
      · exact hΓ
  | _, _, _, .matchValue hs harms, x, hx => by
    simp only [hasFreeVar, Bool.or_eq_true] at hx
    rcases hx with h1 | h2
    · exact hasFreeVar_of_hasTy hs x h1
    · exact hasFreeVar_of_hasTyArms harms x h2

theorem hasFreeVar_of_hasTyList {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      HasTyList sigs enums Γ xs ts → ∀ x, hasFreeVarList x xs = true → x ∈ Γ.map Prod.fst
  | _, _, _, .nil, _, hx => by simp [hasFreeVarList] at hx
  | _, _, _, .cons hd tl, x, hx => by
    simp only [hasFreeVarList, Bool.or_eq_true] at hx
    rcases hx with h1 | h2
    · exact hasFreeVar_of_hasTy hd x h1
    · exact hasFreeVar_of_hasTyList tl x h2

theorem hasFreeVar_of_hasTyArms {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)},
      HasTyArms sigs enums Γ ts arms tb → ∀ x, hasFreeVarArms x arms = true → x ∈ Γ.map Prod.fst
  | _, _, _, _, .nil, _, hx => by simp [hasFreeVarArms] at hx
  | _, _, _, _, .cons hp hb tl, x, hx => by
    simp only [hasFreeVarArms, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hx
    rcases hx with ⟨hnot, h1⟩ | h2
    · have hmem := hasFreeVar_of_hasTy hb x h1
      rw [List.map_append] at hmem
      rcases List.mem_append.mp hmem with hΔ | hΓ
      · rw [hp.dom_eq] at hΔ
        have := List.contains_iff_mem.mpr hΔ
        rw [this] at hnot; cases hnot
      · exact hΓ
    · exact hasFreeVar_of_hasTyArms tl x h2

end

/-! ### Part 7C: `prefixPat` & `prefixExpr` Structural, Typing, & Evaluation Soundness -/

mutual

theorem patBoundVars_prefixPat (pfx : String) :
    ∀ p : Pat, patBoundVars (prefixPat pfx p) = (patBoundVars p).map (pfx ++ ·)
  | .bind _ => rfl
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
    patListBoundVars_prefixPatList pfx ps
  | .wildcard | .literal _ | .global _ _ | .load _ | .orElse _ _ _ | .repeat _ _ => rfl

theorem patListBoundVars_prefixPatList (pfx : String) :
    ∀ ps : List Pat, patListBoundVars (prefixPatList pfx ps) = (patListBoundVars ps).map (pfx ++ ·)
  | [] => rfl
  | p :: ps => by
    simp only [prefixPatList, patListBoundVars, List.map_append,
      patBoundVars_prefixPat pfx p, patListBoundVars_prefixPatList pfx ps]

end

mutual

theorem isSimplePat_prefixPat (pfx : String) :
    ∀ p : Pat, isSimplePat (prefixPat pfx p) = isSimplePat p
  | .bind _ | .wildcard | .literal _ | .global _ _ | .load _ | .orElse _ _ _
  | .repeat _ _ | .record _ _ | .constructAs _ _ _ _ => rfl
  | .tuple ps | .array ps | .construct _ _ ps => isSimplePatList_prefixPatList pfx ps

theorem isSimplePatList_prefixPatList (pfx : String) :
    ∀ ps : List Pat, isSimplePatList (prefixPatList pfx ps) = isSimplePatList ps
  | [] => rfl
  | p :: ps => by
    simp only [prefixPatList, isSimplePatList, isSimplePat_prefixPat pfx p, isSimplePatList_prefixPatList pfx ps]

end

mutual

theorem hasBoundVar_prefixExpr (pfx : String) :
    ∀ (scope : List String) (e : Expr) (v : String),
      hasBoundVar v (prefixExpr pfx scope e) = true →
      ∃ u, v = pfx ++ u ∧ hasBoundVar u e = true
  | _, .literal _, _, h | _, .global _ _, _, h | _, .control _ _, _, h => by
    simp [prefixExpr, hasBoundVar] at h
  | scope, .var x, v, h => by
    simp only [prefixExpr] at h; split at h <;> simp [hasBoundVar] at h
  | scope, .tuple xs, v, h | scope, .array xs, v, h | scope, .construct _ _ _ xs, v, h
  | scope, .constructAs _ _ _ xs, v, h | scope, .record _ xs, v, h | scope, .update _ xs, v, h
  | scope, .builtin _ xs, v, h | scope, .call _ _ xs, v, h =>
    hasBoundVarList_prefixExprList pfx scope xs v h
  | scope, .repeat x _, v, h | scope, .index x _, v, h | scope, .slice x _ _, v, h
  | scope, .member x _, v, h | scope, .project x _, v, h | scope, .store x, v, h
  | scope, .load x, v, h | scope, .hint _ x _, v, h | scope, .neg x, v, h =>
    hasBoundVar_prefixExpr pfx scope x v h
  | scope, .binary _ l r, v, h => by
    simp only [prefixExpr, hasBoundVar, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨u, rfl, hu⟩ := hasBoundVar_prefixExpr pfx scope l v h1
      exact ⟨u, rfl, by simp [hasBoundVar, hu]⟩
    · obtain ⟨u, rfl, hu⟩ := hasBoundVar_prefixExpr pfx scope r v h2
      exact ⟨u, rfl, by simp [hasBoundVar, hu]⟩
  | scope, .letValue p x b, v, h => by
    simp only [prefixExpr, hasBoundVar, patBoundVars_prefixPat, Bool.or_eq_true] at h
    rcases h with (h1 | h2) | h3
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp h1)
      exact ⟨u, rfl, by simp [hasBoundVar, hu]⟩
    · obtain ⟨u, rfl, hu⟩ := hasBoundVar_prefixExpr pfx scope x v h2
      exact ⟨u, rfl, by simp [hasBoundVar, hu]⟩
    · obtain ⟨u, rfl, hu⟩ := hasBoundVar_prefixExpr pfx (patBoundVars p ++ scope) b v h3
      exact ⟨u, rfl, by simp [hasBoundVar, hu]⟩
  | scope, .matchValue s arms, v, h => by
    simp only [prefixExpr, hasBoundVar, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨u, rfl, hu⟩ := hasBoundVar_prefixExpr pfx scope s v h1
      exact ⟨u, rfl, by simp [hasBoundVar, hu]⟩
    · obtain ⟨u, rfl, hu⟩ := hasBoundVarArms_prefixArms pfx scope arms v h2
      exact ⟨u, rfl, by simp [hasBoundVar, hu]⟩
termination_by structural _ e _ _ => e

theorem hasBoundVarList_prefixExprList (pfx : String) :
    ∀ (scope : List String) (xs : List Expr) (v : String),
      hasBoundVarList v (prefixExprList pfx scope xs) = true →
      ∃ u, v = pfx ++ u ∧ hasBoundVarList u xs = true
  | _, [], _, h => by simp [prefixExprList, hasBoundVarList] at h
  | scope, x :: xs, v, h => by
    simp only [prefixExprList, hasBoundVarList, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨u, rfl, hu⟩ := hasBoundVar_prefixExpr pfx scope x v h1
      exact ⟨u, rfl, by simp [hasBoundVarList, hu]⟩
    · obtain ⟨u, rfl, hu⟩ := hasBoundVarList_prefixExprList pfx scope xs v h2
      exact ⟨u, rfl, by simp [hasBoundVarList, hu]⟩
termination_by structural _ xs _ _ => xs

theorem hasBoundVarArms_prefixArms (pfx : String) :
    ∀ (scope : List String) (arms : List (Pat × Expr)) (v : String),
      hasBoundVarArms v (prefixArms pfx scope arms) = true →
      ∃ u, v = pfx ++ u ∧ hasBoundVarArms u arms = true
  | _, [], _, h => by simp [prefixArms, hasBoundVarArms] at h
  | scope, (p, b) :: rest, v, h => by
    simp only [prefixArms, hasBoundVarArms, patBoundVars_prefixPat, Bool.or_eq_true] at h
    rcases h with (h1 | h2) | h3
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp h1)
      exact ⟨u, rfl, by simp [hasBoundVarArms, hu]⟩
    · obtain ⟨u, rfl, hu⟩ := hasBoundVar_prefixExpr pfx (patBoundVars p ++ scope) b v h2
      exact ⟨u, rfl, by simp [hasBoundVarArms, hu]⟩
    · obtain ⟨u, rfl, hu⟩ := hasBoundVarArms_prefixArms pfx scope rest v h3
      exact ⟨u, rfl, by simp [hasBoundVarArms, hu]⟩
termination_by structural _ arms _ _ => arms

end

mutual

theorem hasFreeVar_prefixExpr_closed (pfx : String) :
    ∀ (scope : List String) (e : Expr),
      (∀ u, hasFreeVar u e = true → u ∈ scope) →
      ∀ v, hasFreeVar v (prefixExpr pfx scope e) = true →
        ∃ u, u ∈ scope ∧ v = pfx ++ u ∧ hasFreeVar u e = true
  | _, .literal _, _, _, h | _, .global _ _, _, _, h | _, .control _ _, _, _, h => by
    simp [prefixExpr, hasFreeVar] at h
  | scope, .var x, hcl, v, h => by
    have hxMem : x ∈ scope := hcl x (by simp [hasFreeVar])
    have hxC : scope.contains x = true := List.contains_iff_mem.mpr hxMem
    simp only [prefixExpr, hxC, ↓reduceIte, hasFreeVar, beq_iff_eq] at h
    exact ⟨x, hxMem, h.symm, by simp [hasFreeVar]⟩
  | scope, .tuple xs, hcl, v, h | scope, .array xs, hcl, v, h
  | scope, .construct _ _ _ xs, hcl, v, h | scope, .constructAs _ _ _ xs, hcl, v, h
  | scope, .record _ xs, hcl, v, h | scope, .update _ xs, hcl, v, h
  | scope, .builtin _ xs, hcl, v, h | scope, .call _ _ xs, hcl, v, h =>
    hasFreeVarList_prefixExprList_closed pfx scope xs hcl v h
  | scope, .repeat x _, hcl, v, h | scope, .index x _, hcl, v, h | scope, .slice x _ _, hcl, v, h
  | scope, .member x _, hcl, v, h | scope, .project x _, hcl, v, h | scope, .store x, hcl, v, h
  | scope, .load x, hcl, v, h | scope, .hint _ x _, hcl, v, h | scope, .neg x, hcl, v, h =>
    hasFreeVar_prefixExpr_closed pfx scope x hcl v h
  | scope, .binary _ l r, hcl, v, h => by
    simp only [prefixExpr, hasFreeVar, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨u, hu, rfl, hf⟩ := hasFreeVar_prefixExpr_closed pfx scope l
        (fun w hw => hcl w (by simp [hasFreeVar, hw])) v h1
      exact ⟨u, hu, rfl, by simp [hasFreeVar, hf]⟩
    · obtain ⟨u, hu, rfl, hf⟩ := hasFreeVar_prefixExpr_closed pfx scope r
        (fun w hw => hcl w (by simp [hasFreeVar, hw])) v h2
      exact ⟨u, hu, rfl, by simp [hasFreeVar, hf]⟩
  | scope, .letValue p x b, hcl, v, h => by
    simp only [prefixExpr, hasFreeVar, patBoundVars_prefixPat, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    rcases h with h1 | ⟨hnot, h2⟩
    · obtain ⟨u, hu, rfl, hf⟩ := hasFreeVar_prefixExpr_closed pfx scope x
        (fun w hw => hcl w (by simp [hasFreeVar, hw])) v h1
      exact ⟨u, hu, rfl, by simp [hasFreeVar, hf]⟩
    · have hclB : ∀ w, hasFreeVar w b = true → w ∈ patBoundVars p ++ scope := by
        intro w hw
        by_cases hp : w ∈ patBoundVars p
        · exact List.mem_append_left _ hp
        · exact List.mem_append_right _ (hcl w (by simp [hasFreeVar, hp, hw]))
      obtain ⟨u, hu, rfl, hf⟩ := hasFreeVar_prefixExpr_closed pfx (patBoundVars p ++ scope) b hclB v h2
      have hnotP : u ∉ patBoundVars p := by
        intro hmem
        have : ((patBoundVars p).map (pfx ++ ·)).contains (pfx ++ u) = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨u, hmem, rfl⟩)
        rw [this] at hnot; cases hnot
      have huScope : u ∈ scope := (List.mem_append.mp hu).resolve_left hnotP
      exact ⟨u, huScope, rfl, by simp [hasFreeVar, hnotP, hf]⟩
  | scope, .matchValue s arms, hcl, v, h => by
    simp only [prefixExpr, hasFreeVar, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨u, hu, rfl, hf⟩ := hasFreeVar_prefixExpr_closed pfx scope s
        (fun w hw => hcl w (by simp [hasFreeVar, hw])) v h1
      exact ⟨u, hu, rfl, by simp [hasFreeVar, hf]⟩
    · obtain ⟨u, hu, rfl, hf⟩ := hasFreeVarArms_prefixArms_closed pfx scope arms
        (fun w hw => hcl w (by simp [hasFreeVar, hw])) v h2
      exact ⟨u, hu, rfl, by simp [hasFreeVar, hf]⟩
termination_by structural _ e _ _ _ => e

theorem hasFreeVarList_prefixExprList_closed (pfx : String) :
    ∀ (scope : List String) (xs : List Expr),
      (∀ u, hasFreeVarList u xs = true → u ∈ scope) →
      ∀ v, hasFreeVarList v (prefixExprList pfx scope xs) = true →
        ∃ u, u ∈ scope ∧ v = pfx ++ u ∧ hasFreeVarList u xs = true
  | _, [], _, _, h => by simp [prefixExprList, hasFreeVarList] at h
  | scope, x :: xs, hcl, v, h => by
    simp only [prefixExprList, hasFreeVarList, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨u, hu, rfl, hf⟩ := hasFreeVar_prefixExpr_closed pfx scope x
        (fun w hw => hcl w (by simp [hasFreeVarList, hw])) v h1
      exact ⟨u, hu, rfl, by simp [hasFreeVarList, hf]⟩
    · obtain ⟨u, hu, rfl, hf⟩ := hasFreeVarList_prefixExprList_closed pfx scope xs
        (fun w hw => hcl w (by simp [hasFreeVarList, hw])) v h2
      exact ⟨u, hu, rfl, by simp [hasFreeVarList, hf]⟩
termination_by structural _ xs _ _ _ => xs

theorem hasFreeVarArms_prefixArms_closed (pfx : String) :
    ∀ (scope : List String) (arms : List (Pat × Expr)),
      (∀ u, hasFreeVarArms u arms = true → u ∈ scope) →
      ∀ v, hasFreeVarArms v (prefixArms pfx scope arms) = true →
        ∃ u, u ∈ scope ∧ v = pfx ++ u ∧ hasFreeVarArms u arms = true
  | _, [], _, _, h => by simp [prefixArms, hasFreeVarArms] at h
  | scope, (p, b) :: rest, hcl, v, h => by
    simp only [prefixArms, hasFreeVarArms, patBoundVars_prefixPat, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    rcases h with ⟨hnot, h1⟩ | h2
    · have hclB : ∀ w, hasFreeVar w b = true → w ∈ patBoundVars p ++ scope := by
        intro w hw
        by_cases hp : w ∈ patBoundVars p
        · exact List.mem_append_left _ hp
        · exact List.mem_append_right _ (hcl w (by simp [hasFreeVarArms, hp, hw]))
      obtain ⟨u, hu, rfl, hf⟩ := hasFreeVar_prefixExpr_closed pfx (patBoundVars p ++ scope) b hclB v h1
      have hnotP : u ∉ patBoundVars p := by
        intro hmem
        have : ((patBoundVars p).map (pfx ++ ·)).contains (pfx ++ u) = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨u, hmem, rfl⟩)
        rw [this] at hnot; cases hnot
      have huScope : u ∈ scope := (List.mem_append.mp hu).resolve_left hnotP
      exact ⟨u, huScope, rfl, by simp [hasFreeVarArms, hnotP, hf]⟩
    · obtain ⟨u, hu, rfl, hf⟩ := hasFreeVarArms_prefixArms_closed pfx scope rest
        (fun w hw => hcl w (by simp [hasFreeVarArms, hw])) v h2
      exact ⟨u, hu, rfl, by simp [hasFreeVarArms, hf]⟩
termination_by structural _ arms _ _ _ => arms

end

mutual

theorem noLetShadow_prefixExpr (pfx : String) (outer : List String) :
    ∀ (scope : List String) {e : Expr},
      NoLetShadow scope e →
      (∀ u, hasBoundVar u e = true → pfx ++ u ∉ outer) →
      NoLetShadow (scope.map (pfx ++ ·) ++ outer) (prefixExpr pfx scope e)
  | _, .literal _, _, _ | _, .global _ _, _, _ | _, .control _ _, _, _ => trivial
  | scope, .var x, _, _ => by simp only [prefixExpr]; split <;> trivial
  | scope, .tuple xs, h, ho | scope, .array xs, h, ho | scope, .construct _ _ _ xs, h, ho
  | scope, .constructAs _ _ _ xs, h, ho | scope, .record _ xs, h, ho | scope, .update _ xs, h, ho
  | scope, .builtin _ xs, h, ho | scope, .call _ _ xs, h, ho =>
    noLetShadowList_prefixExprList pfx outer scope h ho
  | scope, .repeat x _, h, ho | scope, .index x _, h, ho | scope, .slice x _ _, h, ho
  | scope, .member x _, h, ho | scope, .project x _, h, ho | scope, .store x, h, ho
  | scope, .load x, h, ho | scope, .hint _ x _, h, ho | scope, .neg x, h, ho =>
    noLetShadow_prefixExpr pfx outer scope (e := x) h ho
  | scope, .binary _ l r, ⟨hdisj, hl, hr⟩, ho => by
    simp only [prefixExpr, NoLetShadow]
    refine ⟨fun v hv => ?_,
      noLetShadow_prefixExpr pfx outer scope hl (fun u hu => ho u (by simp [hasBoundVar, hu])),
      noLetShadow_prefixExpr pfx outer scope hr (fun u hu => ho u (by simp [hasBoundVar, hu]))⟩
    obtain ⟨u, rfl, hu⟩ := hasBoundVar_prefixExpr pfx scope l v hv
    cases hrb : hasBoundVar (pfx ++ u) (prefixExpr pfx scope r) with
    | false => rfl
    | true =>
      obtain ⟨u', heq, hu'⟩ := hasBoundVar_prefixExpr pfx scope r _ hrb
      have := string_append_left_inj heq; subst this
      rw [hdisj u hu] at hu'; cases hu'
  | scope, .letValue p x b, ⟨hp, hdisj, hx, hb⟩, ho => by
    simp only [prefixExpr, NoLetShadow, patBoundVars_prefixPat]
    refine ⟨fun v hvp hmem => ?_, fun v hv => ?_,
      noLetShadow_prefixExpr pfx outer scope hx (fun u hu => ho u (by simp [hasBoundVar, hu])), ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvp
      rcases List.mem_append.mp hmem with h1 | h2
      · obtain ⟨u', hu', heq⟩ := List.mem_map.mp h1
        have := string_append_left_inj heq; subst this
        exact hp u' hu hu'
      · exact ho u (by simp [hasBoundVar, hu]) h2
    · obtain ⟨u, rfl, hu⟩ := hasBoundVar_prefixExpr pfx scope x v hv
      obtain ⟨hnp, hnb⟩ := hdisj u hu
      refine ⟨fun hmem => ?_, ?_⟩
      · obtain ⟨u', hu', heq⟩ := List.mem_map.mp hmem
        have := string_append_left_inj heq; subst this
        exact hnp hu'
      · cases hbb : hasBoundVar (pfx ++ u) (prefixExpr pfx (patBoundVars p ++ scope) b) with
        | false => rfl
        | true =>
          obtain ⟨u', heq, hu'⟩ := hasBoundVar_prefixExpr pfx (patBoundVars p ++ scope) b _ hbb
          have := string_append_left_inj heq; subst this
          rw [hnb] at hu'; cases hu'
    · rw [← List.append_assoc, ← List.map_append]
      exact noLetShadow_prefixExpr pfx outer (patBoundVars p ++ scope) hb
        (fun u hu => ho u (by simp [hasBoundVar, hu]))
  | scope, .matchValue s arms, ⟨hs, harms⟩, ho => by
    simp only [prefixExpr, NoLetShadow]
    exact ⟨noLetShadow_prefixExpr pfx outer scope hs (fun u hu => ho u (by simp [hasBoundVar, hu])),
      noLetShadowArms_prefixArms pfx outer scope harms (fun u hu => ho u (by simp [hasBoundVar, hu]))⟩
termination_by structural _ e _ _ => e

theorem noLetShadowList_prefixExprList (pfx : String) (outer : List String) :
    ∀ (scope : List String) {xs : List Expr},
      NoLetShadowList scope xs →
      (∀ u, hasBoundVarList u xs = true → pfx ++ u ∉ outer) →
      NoLetShadowList (scope.map (pfx ++ ·) ++ outer) (prefixExprList pfx scope xs)
  | _, [], _, _ => trivial
  | scope, x :: xs, ⟨hdisj, hx, hxs⟩, ho => by
    simp only [prefixExprList, NoLetShadowList]
    refine ⟨fun v hv => ?_,
      noLetShadow_prefixExpr pfx outer scope hx (fun u hu => ho u (by simp [hasBoundVarList, hu])),
      noLetShadowList_prefixExprList pfx outer scope hxs (fun u hu => ho u (by simp [hasBoundVarList, hu]))⟩
    obtain ⟨u, rfl, hu⟩ := hasBoundVar_prefixExpr pfx scope x v hv
    cases hrb : hasBoundVarList (pfx ++ u) (prefixExprList pfx scope xs) with
    | false => rfl
    | true =>
      obtain ⟨u', heq, hu'⟩ := hasBoundVarList_prefixExprList pfx scope xs _ hrb
      have := string_append_left_inj heq; subst this
      rw [hdisj u hu] at hu'; cases hu'
termination_by structural _ xs _ _ => xs

theorem noLetShadowArms_prefixArms (pfx : String) (outer : List String) :
    ∀ (scope : List String) {arms : List (Pat × Expr)},
      NoLetShadowArms scope arms →
      (∀ u, hasBoundVarArms u arms = true → pfx ++ u ∉ outer) →
      NoLetShadowArms (scope.map (pfx ++ ·) ++ outer) (prefixArms pfx scope arms)
  | _, [], _, _ => trivial
  | scope, (p, b) :: rest, ⟨hp, hb, hrest⟩, ho => by
    simp only [prefixArms, NoLetShadowArms, patBoundVars_prefixPat]
    refine ⟨fun v hvp hmem => ?_, ?_,
      noLetShadowArms_prefixArms pfx outer scope hrest (fun u hu => ho u (by simp [hasBoundVarArms, hu]))⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvp
      rcases List.mem_append.mp hmem with h1 | h2
      · obtain ⟨u', hu', heq⟩ := List.mem_map.mp h1
        have := string_append_left_inj heq; subst this
        exact hp u' hu hu'
      · exact ho u (by simp [hasBoundVarArms, hu]) h2
    · rw [← List.append_assoc, ← List.map_append]
      exact noLetShadow_prefixExpr pfx outer (patBoundVars p ++ scope) hb
        (fun u hu => ho u (by simp [hasBoundVarArms, hu]))
termination_by structural _ arms _ _ => arms

end

mutual

theorem allLitsLt_prefixExpr (bound : Nat) (pfx : String) :
    ∀ (scope : List String) (e : Expr),
      allLitsLt bound (prefixExpr pfx scope e) = allLitsLt bound e
  | _, .literal _ | _, .global _ _ | _, .control _ _ => rfl
  | scope, .var x => by simp only [prefixExpr]; split <;> rfl
  | scope, .tuple xs | scope, .array xs | scope, .construct _ _ _ xs | scope, .constructAs _ _ _ xs
  | scope, .record _ xs | scope, .update _ xs | scope, .builtin _ xs | scope, .call _ _ xs =>
    allLitsLtList_prefixExprList bound pfx scope xs
  | scope, .repeat x _ | scope, .index x _ | scope, .slice x _ _ | scope, .member x _
  | scope, .project x _ | scope, .store x | scope, .load x | scope, .hint _ x _ | scope, .neg x =>
    allLitsLt_prefixExpr bound pfx scope x
  | scope, .binary _ l r => by
    simp only [prefixExpr, allLitsLt, allLitsLt_prefixExpr bound pfx scope l,
      allLitsLt_prefixExpr bound pfx scope r]
  | scope, .letValue p v b => by
    simp only [prefixExpr, allLitsLt, allLitsLt_prefixExpr bound pfx scope v,
      allLitsLt_prefixExpr bound pfx (patBoundVars p ++ scope) b]
  | scope, .matchValue s arms => by
    simp only [prefixExpr, allLitsLt, allLitsLt_prefixExpr bound pfx scope s,
      allLitsLtArms_prefixArms bound pfx scope arms]
termination_by structural _ e => e

theorem allLitsLtList_prefixExprList (bound : Nat) (pfx : String) :
    ∀ (scope : List String) (xs : List Expr),
      allLitsLtList bound (prefixExprList pfx scope xs) = allLitsLtList bound xs
  | _, [] => rfl
  | scope, x :: xs => by
    simp only [prefixExprList, allLitsLtList, allLitsLt_prefixExpr bound pfx scope x,
      allLitsLtList_prefixExprList bound pfx scope xs]
termination_by structural _ xs => xs

theorem allLitsLtArms_prefixArms (bound : Nat) (pfx : String) :
    ∀ (scope : List String) (arms : List (Pat × Expr)),
      allLitsLtArms bound (prefixArms pfx scope arms) = allLitsLtArms bound arms
  | _, [] => rfl
  | scope, (p, b) :: rest => by
    simp only [prefixArms, allLitsLtArms,
      allLitsLt_prefixExpr bound pfx (patBoundVars p ++ scope) b,
      allLitsLtArms_prefixArms bound pfx scope rest]
termination_by structural _ arms => arms

end

mutual

theorem literalsBounded_prefixExpr (pfx : String) :
    ∀ (scope : List String) (e : Expr),
      literalsBounded (prefixExpr pfx scope e) = literalsBounded e
  | _, .literal _ | _, .global _ _ | _, .control _ _ => rfl
  | scope, .var x => by simp only [prefixExpr]; split <;> rfl
  | scope, .tuple xs | scope, .array xs | scope, .construct _ _ _ xs | scope, .constructAs _ _ _ xs
  | scope, .record _ xs | scope, .update _ xs | scope, .builtin _ xs =>
    literalsBoundedList_prefixExprList pfx scope xs
  | scope, .repeat x _ | scope, .index x _ | scope, .slice x _ _ | scope, .member x _
  | scope, .project x _ | scope, .store x | scope, .load x | scope, .hint _ x _ | scope, .neg x =>
    literalsBounded_prefixExpr pfx scope x
  | scope, .binary _ l r => by
    simp only [prefixExpr, literalsBounded, literalsBounded_prefixExpr pfx scope l,
      literalsBounded_prefixExpr pfx scope r]
  | scope, .letValue p v b => by
    simp only [prefixExpr, literalsBounded, literalsBounded_prefixExpr pfx scope v,
      literalsBounded_prefixExpr pfx (patBoundVars p ++ scope) b]
  | scope, .matchValue s arms => by
    simp only [prefixExpr, literalsBounded, literalsBounded_prefixExpr pfx scope s,
      literalsBoundedArms_prefixArms pfx scope arms]
  | scope, .call nm targs xs => by
    cases targs with
    | none => exact literalsBoundedList_prefixExprList pfx scope xs
    | some ts =>
      cases ts with
      | cons _ _ => exact literalsBoundedList_prefixExprList pfx scope xs
      | nil =>
        cases xs with
        | nil => rfl
        | cons x rest =>
          cases rest with
          | cons y rest2 =>
            simp only [prefixExpr, prefixExprList, literalsBounded, literalsBoundedList,
              literalsBounded_prefixExpr pfx scope x, literalsBounded_prefixExpr pfx scope y,
              literalsBoundedList_prefixExprList pfx scope rest2]
          | nil =>
            simp only [prefixExpr, prefixExprList, literalsBounded,
              allLitsLt_prefixExpr _ pfx scope x, literalsBounded_prefixExpr pfx scope x]
termination_by structural _ e => e

theorem literalsBoundedList_prefixExprList (pfx : String) :
    ∀ (scope : List String) (xs : List Expr),
      literalsBoundedList (prefixExprList pfx scope xs) = literalsBoundedList xs
  | _, [] => rfl
  | scope, x :: xs => by
    simp only [prefixExprList, literalsBoundedList, literalsBounded_prefixExpr pfx scope x,
      literalsBoundedList_prefixExprList pfx scope xs]
termination_by structural _ xs => xs

theorem literalsBoundedArms_prefixArms (pfx : String) :
    ∀ (scope : List String) (arms : List (Pat × Expr)),
      literalsBoundedArms (prefixArms pfx scope arms) = literalsBoundedArms arms
  | _, [] => rfl
  | scope, (p, b) :: rest => by
    simp only [prefixArms, literalsBoundedArms,
      literalsBounded_prefixExpr pfx (patBoundVars p ++ scope) b,
      literalsBoundedArms_prefixArms pfx scope rest]
termination_by structural _ arms => arms

end

mutual

theorem noInlinableCalls_prefixExpr (pfx : String) :
    ∀ (scope : List String) (e : Expr),
      noInlinableCalls (prefixExpr pfx scope e) = noInlinableCalls e
  | _, .literal _ | _, .global _ _ | _, .control _ _ => rfl
  | scope, .var x => by simp only [prefixExpr]; split <;> rfl
  | scope, .tuple xs | scope, .array xs | scope, .construct _ _ _ xs | scope, .constructAs _ _ _ xs
  | scope, .record _ xs | scope, .update _ xs | scope, .builtin _ xs =>
    noInlinableCallsList_prefixExprList pfx scope xs
  | scope, .call _ _ xs => by
    simp only [prefixExpr, noInlinableCalls, noInlinableCallsList_prefixExprList pfx scope xs]
  | scope, .repeat x _ | scope, .index x _ | scope, .slice x _ _ | scope, .member x _
  | scope, .project x _ | scope, .store x | scope, .load x | scope, .hint _ x _ | scope, .neg x =>
    noInlinableCalls_prefixExpr pfx scope x
  | scope, .binary _ l r => by
    simp only [prefixExpr, noInlinableCalls, noInlinableCalls_prefixExpr pfx scope l,
      noInlinableCalls_prefixExpr pfx scope r]
  | scope, .letValue p v b => by
    simp only [prefixExpr, noInlinableCalls, noInlinableCalls_prefixExpr pfx scope v,
      noInlinableCalls_prefixExpr pfx (patBoundVars p ++ scope) b]
  | scope, .matchValue s arms => by
    simp only [prefixExpr, noInlinableCalls, noInlinableCalls_prefixExpr pfx scope s,
      noInlinableCallsArms_prefixArms pfx scope arms]
termination_by structural _ e => e

theorem noInlinableCallsList_prefixExprList (pfx : String) :
    ∀ (scope : List String) (xs : List Expr),
      noInlinableCallsList (prefixExprList pfx scope xs) = noInlinableCallsList xs
  | _, [] => rfl
  | scope, x :: xs => by
    simp only [prefixExprList, noInlinableCallsList, noInlinableCalls_prefixExpr pfx scope x,
      noInlinableCallsList_prefixExprList pfx scope xs]
termination_by structural _ xs => xs

theorem noInlinableCallsArms_prefixArms (pfx : String) :
    ∀ (scope : List String) (arms : List (Pat × Expr)),
      noInlinableCallsArms (prefixArms pfx scope arms) = noInlinableCallsArms arms
  | _, [] => rfl
  | scope, (p, b) :: rest => by
    simp only [prefixArms, noInlinableCallsArms,
      noInlinableCalls_prefixExpr pfx (patBoundVars p ++ scope) b,
      noInlinableCallsArms_prefixArms pfx scope rest]
termination_by structural _ arms => arms

end

mutual

theorem noInlinableInBoundedCalls_prefixExpr (pfx : String) :
    ∀ (scope : List String) (e : Expr),
      noInlinableInBoundedCalls (prefixExpr pfx scope e) = noInlinableInBoundedCalls e
  | _, .literal _ | _, .global _ _ | _, .control _ _ => rfl
  | scope, .var x => by simp only [prefixExpr]; split <;> rfl
  | scope, .tuple xs | scope, .array xs | scope, .construct _ _ _ xs | scope, .constructAs _ _ _ xs
  | scope, .record _ xs | scope, .update _ xs | scope, .builtin _ xs =>
    noInlinableInBoundedCallsList_prefixExprList pfx scope xs
  | scope, .repeat x _ | scope, .index x _ | scope, .slice x _ _ | scope, .member x _
  | scope, .project x _ | scope, .store x | scope, .load x | scope, .hint _ x _ | scope, .neg x =>
    noInlinableInBoundedCalls_prefixExpr pfx scope x
  | scope, .binary _ l r => by
    simp only [prefixExpr, noInlinableInBoundedCalls, noInlinableInBoundedCalls_prefixExpr pfx scope l,
      noInlinableInBoundedCalls_prefixExpr pfx scope r]
  | scope, .letValue p v b => by
    simp only [prefixExpr, noInlinableInBoundedCalls, noInlinableInBoundedCalls_prefixExpr pfx scope v,
      noInlinableInBoundedCalls_prefixExpr pfx (patBoundVars p ++ scope) b]
  | scope, .matchValue s arms => by
    simp only [prefixExpr, noInlinableInBoundedCalls, noInlinableInBoundedCalls_prefixExpr pfx scope s,
      noInlinableInBoundedCallsArms_prefixArms pfx scope arms]
  | scope, .call nm targs xs => by
    cases targs with
    | none => exact noInlinableInBoundedCallsList_prefixExprList pfx scope xs
    | some ts =>
      cases ts with
      | cons _ _ => exact noInlinableInBoundedCallsList_prefixExprList pfx scope xs
      | nil =>
        cases xs with
        | nil => rfl
        | cons x rest =>
          cases rest with
          | cons y rest2 =>
            simp only [prefixExpr, prefixExprList, noInlinableInBoundedCalls, noInlinableInBoundedCallsList,
              noInlinableInBoundedCalls_prefixExpr pfx scope x, noInlinableInBoundedCalls_prefixExpr pfx scope y,
              noInlinableInBoundedCallsList_prefixExprList pfx scope rest2]
          | nil =>
            simp only [prefixExpr, prefixExprList, noInlinableInBoundedCalls,
              noInlinableCalls_prefixExpr pfx scope x, noInlinableInBoundedCalls_prefixExpr pfx scope x]
termination_by structural _ e => e

theorem noInlinableInBoundedCallsList_prefixExprList (pfx : String) :
    ∀ (scope : List String) (xs : List Expr),
      noInlinableInBoundedCallsList (prefixExprList pfx scope xs) = noInlinableInBoundedCallsList xs
  | _, [] => rfl
  | scope, x :: xs => by
    simp only [prefixExprList, noInlinableInBoundedCallsList,
      noInlinableInBoundedCalls_prefixExpr pfx scope x,
      noInlinableInBoundedCallsList_prefixExprList pfx scope xs]
termination_by structural _ xs => xs

theorem noInlinableInBoundedCallsArms_prefixArms (pfx : String) :
    ∀ (scope : List String) (arms : List (Pat × Expr)),
      noInlinableInBoundedCallsArms (prefixArms pfx scope arms) = noInlinableInBoundedCallsArms arms
  | _, [] => rfl
  | scope, (p, b) :: rest => by
    simp only [prefixArms, noInlinableInBoundedCallsArms,
      noInlinableInBoundedCalls_prefixExpr pfx (patBoundVars p ++ scope) b,
      noInlinableInBoundedCallsArms_prefixArms pfx scope rest]
termination_by structural _ arms => arms

end

theorem prefixPatList_length (pfx : String) :
    ∀ ps : List Pat, (prefixPatList pfx ps).length = ps.length
  | [] => rfl
  | _ :: ps => congrArg Nat.succ (prefixPatList_length pfx ps)

theorem prefixExprList_length (pfx : String) (scope : List String) :
    ∀ xs : List Expr, (prefixExprList pfx scope xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (prefixExprList_length pfx scope xs)

mutual

theorem patHasTy_prefixPat {enums : List Aiur.Generic.EnumDecl} (pfx : String) :
    ∀ {p : Pat} {t : Lower.Ty} {Δ : TyEnv},
      PatHasTy enums p t Δ →
      PatHasTy enums (prefixPat pfx p) t (Δ.map fun q => (pfx ++ q.1, q.2))
  | _, _, _, .wildcard => .wildcard
  | _, _, _, .literal => .literal
  | _, _, _, .bind => .bind
  | _, _, _, .tuple items => .tuple (patListHasTy_prefixPatList pfx items)
  | _, _, _, .array items =>
    .array (by rw [prefixPatList_length]; exact patListHasTy_prefixPatList pfx items)
  | _, _, _, .construct hne hctor items =>
    .construct hne hctor (patListHasTy_prefixPatList pfx items)

theorem patListHasTy_prefixPatList {enums : List Aiur.Generic.EnumDecl} (pfx : String) :
    ∀ {ps : List Pat} {ts : List Lower.Ty} {Δ : TyEnv},
      PatListHasTy enums ps ts Δ →
      PatListHasTy enums (prefixPatList pfx ps) ts (Δ.map fun q => (pfx ++ q.1, q.2))
  | _, _, _, .nil => .nil
  | _, _, _, .cons hd tl => by
    rw [List.map_append]
    exact .cons (patHasTy_prefixPat pfx hd) (patListHasTy_prefixPatList pfx tl)

end

private theorem lookup_map_prefix {α : Type} (pfx : String) :
    ∀ (Δ : List (String × α)) (x : String),
      (Δ.map fun q => (pfx ++ q.1, q.2)).lookup (pfx ++ x) = Δ.lookup x
  | [], _ => rfl
  | (k, v) :: tl, x => by
    simp only [List.map_cons, List.lookup]
    by_cases hx : x = k
    · subst hx; simp
    · have hne : pfx ++ x ≠ pfx ++ k := fun heq => hx (string_append_left_inj heq)
      simp only [beq_false_of_ne hx, beq_false_of_ne hne]
      exact lookup_map_prefix pfx tl x

private theorem lookup_append_map_prefix {α : Type} (pfx : String)
    {Δ Γ1 Γ2 : List (String × α)} {x : String}
    (hnot : x ∉ Δ.map Prod.fst → Γ1.lookup x = Γ2.lookup (pfx ++ x)) :
    (Δ ++ Γ1).lookup x = ((Δ.map fun q => (pfx ++ q.1, q.2)) ++ Γ2).lookup (pfx ++ x) := by
  induction Δ with
  | nil => exact hnot (by simp)
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.cons_append, List.lookup]
    by_cases hx : x = k
    · subst hx; simp
    · have hne : pfx ++ x ≠ pfx ++ k := fun heq => hx (string_append_left_inj heq)
      simp only [beq_false_of_ne hx, beq_false_of_ne hne]
      exact ih fun hn => hnot (by simp [hx, hn])

mutual

/-- Typing preservation for `prefixExpr` on closed subexpressions (`∀ x, hasFreeVar x e = true → x ∈ scope`). -/
theorem hasTy_prefixExpr {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} (pfx : String) :
    ∀ (scope : List String) {ΓOrig ΓPref : TyEnv} {e : Expr} {t : Lower.Ty},
      HasTy sigs enums ΓOrig e t →
      (∀ x, hasFreeVar x e = true → x ∈ scope ∧ ΓOrig.lookup x = ΓPref.lookup (pfx ++ x)) →
      HasTy sigs enums ΓPref (prefixExpr pfx scope e) t
  | _, _, _, _, _, .literal, _ => .literal
  | scope, _, _, _, _, .var (x := x) hl, hag => by
    obtain ⟨hmem, heq⟩ := hag x (by simp [hasFreeVar])
    have hc : scope.contains x = true := List.contains_iff_mem.mpr hmem
    simp only [prefixExpr, hc, ↓reduceIte]
    exact .var (heq ▸ hl)
  | scope, _, _, _, _, .tuple items, hag => .tuple (hasTyList_prefixExprList pfx scope items hag)
  | scope, _, _, _, _, .array hlen items, hag =>
    .array (by rw [prefixExprList_length]; exact hlen) (hasTyList_prefixExprList pfx scope items hag)
  | scope, _, _, _, _, .repeat hx, hag => .repeat (hasTy_prefixExpr pfx scope hx hag)
  | scope, _, _, _, _, .index hx, hag => .index (hasTy_prefixExpr pfx scope hx hag)
  | scope, _, _, _, _, .project hx hget, hag => .project (hasTy_prefixExpr pfx scope hx hag) hget
  | scope, _, _, _, _, .slice hnot hx, hag => .slice hnot (hasTy_prefixExpr pfx scope hx hag)
  | scope, _, _, _, _, .construct h1 h2 h3 h4 hctor items, hag =>
    .construct h1 h2 h3 h4 hctor (hasTyList_prefixExprList pfx scope items hag)
  | scope, _, _, _, _, .builtin items, hag => .builtin (hasTyList_prefixExprList pfx scope items hag)
  | scope, _, _, _, _, .store hx, hag => .store (hasTy_prefixExpr pfx scope hx hag)
  | scope, _, _, _, _, .load hx, hag => .load (hasTy_prefixExpr pfx scope hx hag)
  | scope, _, _, _, _, .hint hfo hx, hag => .hint hfo (hasTy_prefixExpr pfx scope hx hag)
  | scope, _, _, _, _, .neg hx, hag => .neg (hasTy_prefixExpr pfx scope hx hag)
  | scope, _, _, _, _, .binary hl hr, hag =>
    .binary
      (hasTy_prefixExpr pfx scope hl fun x hx => hag x (by simp [hasFreeVar, hx]))
      (hasTy_prefixExpr pfx scope hr fun x hx => hag x (by simp [hasFreeVar, hx]))
  | scope, _, _, _, _, .call hsig items, hag => .call hsig (hasTyList_prefixExprList pfx scope items hag)
  | scope, _, _, .letValue p _ _, _, .letValue hx hp hb, hag => by
    refine .letValue
      (hasTy_prefixExpr pfx scope hx fun x hfx => hag x (by simp [hasFreeVar, hfx]))
      (patHasTy_prefixPat pfx hp)
      (hasTy_prefixExpr pfx (patBoundVars p ++ scope) hb fun x hfb => ?_)
    refine ⟨?_, lookup_append_map_prefix pfx fun hnot => ?_⟩
    · by_cases hmem : x ∈ patBoundVars p
      · exact List.mem_append_left _ hmem
      · exact List.mem_append_right _ (hag x (by simp [hasFreeVar, hmem, hfb])).1
    · rw [hp.dom_eq] at hnot
      exact (hag x (by simp [hasFreeVar, hnot, hfb])).2
  | scope, _, _, _, _, .matchValue hs harms, hag =>
    .matchValue
      (hasTy_prefixExpr pfx scope hs fun x hfs => hag x (by simp [hasFreeVar, hfs]))
      (hasTyArms_prefixArms pfx scope harms fun x hfa => hag x (by simp [hasFreeVar, hfa]))

theorem hasTyList_prefixExprList {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} (pfx : String) :
    ∀ (scope : List String) {ΓOrig ΓPref : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      HasTyList sigs enums ΓOrig xs ts →
      (∀ x, hasFreeVarList x xs = true → x ∈ scope ∧ ΓOrig.lookup x = ΓPref.lookup (pfx ++ x)) →
      HasTyList sigs enums ΓPref (prefixExprList pfx scope xs) ts
  | _, _, _, _, _, .nil, _ => .nil
  | scope, _, _, _, _, .cons hd tl, hag =>
    .cons
      (hasTy_prefixExpr pfx scope hd fun x hx => hag x (by simp [hasFreeVarList, hx]))
      (hasTyList_prefixExprList pfx scope tl fun x hx => hag x (by simp [hasFreeVarList, hx]))

theorem hasTyArms_prefixArms {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} (pfx : String) :
    ∀ (scope : List String) {ΓOrig ΓPref : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)},
      HasTyArms sigs enums ΓOrig ts arms tb →
      (∀ x, hasFreeVarArms x arms = true → x ∈ scope ∧ ΓOrig.lookup x = ΓPref.lookup (pfx ++ x)) →
      HasTyArms sigs enums ΓPref ts (prefixArms pfx scope arms) tb
  | _, _, _, _, _, _, .nil, _ => .nil
  | scope, _, _, _, _, (p, _) :: _, .cons hp hb tl, hag => by
    refine .cons (patHasTy_prefixPat pfx hp)
      (hasTy_prefixExpr pfx (patBoundVars p ++ scope) hb fun x hfb => ?_)
      (hasTyArms_prefixArms pfx scope tl fun x hfa => hag x (by simp [hasFreeVarArms, hfa]))
    refine ⟨?_, lookup_append_map_prefix pfx fun hnot => ?_⟩
    · by_cases hmem : x ∈ patBoundVars p
      · exact List.mem_append_left _ hmem
      · exact List.mem_append_right _ (hag x (by simp [hasFreeVarArms, hmem, hfb])).1
    · rw [hp.dom_eq] at hnot
      exact (hag x (by simp [hasFreeVarArms, hnot, hfb])).2

end

section PrefixEval

variable {F : Type} [Field F] [DecidableEq F]

private theorem find?_append_map_prefix {α : Type} (pfx : String)
    {bs loc1 loc2 : List (String × α)} {x : String}
    (hnot : x ∉ bs.map Prod.fst →
      (loc1.find? (·.1 == x)).map Prod.snd = (loc2.find? (·.1 == pfx ++ x)).map Prod.snd) :
    ((bs ++ loc1).find? (·.1 == x)).map Prod.snd =
      (((bs.map fun q => (pfx ++ q.1, q.2)) ++ loc2).find? (·.1 == pfx ++ x)).map Prod.snd := by
  induction bs with
  | nil => exact hnot (by simp)
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.cons_append, List.find?_cons]
    by_cases hx : k = x
    · subst hx; simp
    · have hne : pfx ++ k ≠ pfx ++ x := fun heq => hx (string_append_left_inj heq)
      simp only [beq_false_of_ne hx, beq_false_of_ne hne]
      exact ih fun hn => hnot (by simp [Ne.symm hx, hn])

mutual

/-- Exact commutation of `World.matchPattern` with `prefixPat` on simple patterns. -/
theorem matchPattern_prefixPat {world : World F} {h : Heap F} (pfx : String) :
    ∀ {p : Pat} (v : SourceValue F), isSimplePat p = true →
      world.matchPattern [] h (qualifyPatF F (prefixPat pfx p)) v =
        (world.matchPattern [] h (qualifyPatF F p) v).map
          (Option.map (List.map fun q => (pfx ++ q.1, q.2)))
  | .wildcard, _, _ => by
    simp [prefixPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.map]
  | .literal n, v, _ => by
    cases v with
    | field x =>
      by_cases hx : (n : F) = x
      · subst hx
        simp [prefixPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, Except.map]
      · simp [prefixPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, Aiur.Pattern.bindings, hx, pure, Except.pure, Except.map]
    | _ =>
      simp [prefixPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, Aiur.Pattern.bindings, pure, Except.pure, Except.map]
  | .bind x, _, _ => by
    simp [prefixPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.map]
  | .tuple ps, v, hs => by
    cases v with
    | tuple vals =>
      simp only [prefixPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern]
      rw [matchPatternWith, matchPatternWith]
      simp only [List.length_map, prefixPatList_length]
      split
      · simp [pure, Except.pure, Except.map]
      · rw [matchListWith_attach, matchListWith_attach, map_qualifyPatF_eq, map_qualifyPatF_eq]
        exact matchListWith_prefixPatList pfx vals hs
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [prefixPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.map]
  | .array ps, v, hs => by
    cases v with
    | tuple vals =>
      simp only [prefixPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern]
      rw [matchPatternWith, matchPatternWith]
      simp only [List.length_map, prefixPatList_length]
      split
      · simp [pure, Except.pure, Except.map]
      · rw [matchListWith_attach, matchListWith_attach, map_qualifyPatF_eq, map_qualifyPatF_eq]
        exact matchListWith_prefixPatList pfx vals hs
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [prefixPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.map]
  | .construct ty nm ps, v, hs => by
    cases v with
    | construct ty' nm' vals =>
      simp only [prefixPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern]
      rw [matchPatternWith, matchPatternWith]
      simp only [List.length_map, prefixPatList_length]
      split
      · simp [pure, Except.pure, Except.map]
      · rw [matchListWith_attach, matchListWith_attach, map_qualifyPatF_eq, map_qualifyPatF_eq]
        exact matchListWith_prefixPatList pfx vals hs
    | field _ | ptr _ _ | tuple _ =>
      simp [prefixPat, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.map]
  | .global _ _, _, hs | .load _, _, hs | .orElse _ _ _, _, hs | .repeat _ _, _, hs
  | .record _ _, _, hs | .constructAs _ _ _ _, _, hs => by simp [isSimplePat] at hs
termination_by structural p _ _ => p

theorem matchListWith_prefixPatList {world : World F} {h : Heap F} (pfx : String) :
    ∀ {ps : List Pat} (vals : List (SourceValue F)), isSimplePatList ps = true →
      matchListWith (fun p v => world.matchPattern [] h p v)
          ((prefixPatList pfx ps).map (qualifyPatF F)) vals =
        (matchListWith (fun p v => world.matchPattern [] h p v)
          (ps.map (qualifyPatF F)) vals).map
          (Option.map (List.map fun q => (pfx ++ q.1, q.2)))
  | [], [], _ => by simp [prefixPatList, matchListWith, pure, Except.pure, Except.map]
  | [], _ :: _, _ => by simp [prefixPatList, matchListWith, pure, Except.pure, Except.map]
  | _ :: _, [], _ => by simp [prefixPatList, matchListWith, pure, Except.pure, Except.map]
  | p :: ps, v :: vs, hs => by
    simp only [isSimplePatList, Bool.and_eq_true] at hs
    simp only [prefixPatList, List.map_cons, matchListWith]
    rw [matchPattern_prefixPat pfx v hs.1]
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error err => simp [bind, Except.bind, Except.map]
    | ok opt =>
      cases opt with
      | none => simp [bind, Except.bind, pure, Except.pure, Except.map]
      | some bs1 =>
        simp only [bind, Except.bind, Except.map, Option.map_some]
        rw [matchListWith_prefixPatList pfx vs hs.2]
        cases htl : matchListWith (fun p v => world.matchPattern [] h p v) (ps.map (qualifyPatF F)) vs with
        | error err => simp [Except.map]
        | ok opt2 =>
          cases opt2 with
          | none => simp [pure, Except.pure, Except.map]
          | some bs2 => simp [pure, Except.pure, Except.map, List.map_append]
termination_by structural ps _ _ => ps

end

theorem selectArm_prefixArms {world : World F} {h : Heap F} (pfx : String) (scope : List String) :
    ∀ {arms : List (Pat × Expr)} {v : SourceValue F} {bs' : Environment F Nat}
      {branch' : Aiur.Generic.Expr F},
      isCleanArms arms = true →
      SourceSemantics.selectArm world [] h v
          ((prefixArms pfx scope arms).map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
        .ok (some (bs', branch')) →
      ∃ p b bs, (p, b) ∈ arms ∧
        bs' = bs.map (fun q => (pfx ++ q.1, q.2)) ∧
        branch' = qualifyExprF F (prefixExpr pfx (patBoundVars p ++ scope) b) ∧
        world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) ∧
        SourceSemantics.selectArm world [] h v
          (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some (bs, qualifyExprF F b))
  | [], _, _, _, _, hsel => by simp [prefixArms, SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, v, bs', branch', hclean, hsel => by
    simp only [isCleanArms, Bool.and_eq_true] at hclean
    simp only [prefixArms, List.map_cons, SourceSemantics.selectArm] at hsel ⊢
    rw [matchPattern_prefixPat pfx v hclean.1.1] at hsel
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error err => simp [hm, bind, Except.bind, Except.map] at hsel
    | ok opt =>
      cases opt with
      | none =>
        simp only [hm, Except.map, Option.map_none, bind, Except.bind] at hsel ⊢
        obtain ⟨p0, b0, bs0, hmem, hbs, hbr, hm0, hsel0⟩ :=
          selectArm_prefixArms pfx scope hclean.2 hsel
        exact ⟨p0, b0, bs0, List.mem_cons_of_mem _ hmem, hbs, hbr, hm0, hsel0⟩
      | some bs =>
        simp only [hm, Except.map, Option.map_some, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel ⊢
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, bs, List.mem_cons_self, rfl, rfl, hm, ⟨rfl, rfl⟩⟩

mutual

/-- **Alpha-Renaming Backward Soundness for `prefixExpr`:**
Any `EvalExpr` derivation on `prefixExpr pfx scope e` transfers back to `e`! -/
theorem evalExpr_prefixExpr_backward {world : World F} (pfx : String) :
    ∀ (scope : List String) {locOrig locPref : Environment F Nat} {e : Expr}
      {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      (∀ x, hasFreeVar x e = true →
        x ∈ scope ∧ (locOrig.find? (·.1 == x)).map Prod.snd = (locPref.find? (·.1 == pfx ++ x)).map Prod.snd) →
      EvalExpr world [] locPref (qualifyExprF F (prefixExpr pfx scope e)) h r h' →
      EvalExpr world [] locOrig (qualifyExprF F e) h r h'
  | _, _, _, .control .., _, _, _, hc, _, _ | _, _, _, .global .., _, _, _, hc, _, _ => by
    simp [isCleanExpr] at hc
  | _, _, _, .literal _, _, _, _, _, _, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact .literal
  | scope, locOrig, locPref, .var x, _, _, r, _, hag, ev => by
    obtain ⟨hmem, heq⟩ := hag x (by simp [hasFreeVar])
    have hcont : scope.contains x = true := List.contains_iff_mem.mpr hmem
    simp only [prefixExpr, hcont, ↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | var hl =>
      rw [hl] at heq
      cases ho : locOrig.find? (·.1 == x) with
      | none => rw [ho] at heq; cases heq
      | some kv =>
        rw [ho] at heq
        simp only [Option.map_some, Option.some.injEq] at heq
        rcases kv with ⟨k, v⟩; dsimp only at heq; subst heq
        have hk : k = x := by simpa [beq_iff_eq] using List.find?_some ho
        subst hk
        exact .var ho
  | scope, _, _, .tuple xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgs_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .array xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgs_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .construct _ _ _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgs_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .constructAs _ _ _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs evs =>
      exact .constructAs (evalArgs_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .record _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record evs =>
      exact .record (evalArgs_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .update _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update evs ha =>
      exact .update (evalArgs_prefixExprList_backward pfx scope hc hag evs) ha
  | scope, _, _, .builtin _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgs_prefixExprList_backward pfx scope hc hag evs) ha
  | scope, _, _, .call _ _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call evs hfn =>
      exact .call (evalArgs_prefixExprList_backward pfx scope hc hag evs) hfn
  | scope, _, _, .repeat x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExpr_prefixExpr_backward pfx scope hc hag item)
  | scope, _, _, .index x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExpr_prefixExpr_backward pfx scope hc hag item) hp
  | scope, _, _, .slice x _ _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExpr_prefixExpr_backward pfx scope hc hag item) hs
  | scope, _, _, .member x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp =>
      exact .member (evalExpr_prefixExpr_backward pfx scope hc hag item) hp
  | scope, _, _, .project x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExpr_prefixExpr_backward pfx scope hc hag item) hp
  | scope, _, _, .store x, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExpr_prefixExpr_backward pfx scope hc hag item)
  | scope, _, _, .load x, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExpr_prefixExpr_backward pfx scope hc hag item) hl
  | scope, _, _, .hint _ x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExpr_prefixExpr_backward pfx scope (e := x) hc hag item) ht
  | scope, _, _, .neg x, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExpr_prefixExpr_backward pfx scope hc hag item) hop
  | scope, _, _, .binary _ l r, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      exact .binary
        (evalExpr_prefixExpr_backward pfx scope hc.1 (fun x hx => hag x (by simp [hasFreeVar, hx])) evL)
        (evalExpr_prefixExpr_backward pfx scope hc.2 (fun x hx => hag x (by simp [hasFreeVar, hx])) evR) hop
  | scope, locOrig, locPref, .letValue p x b, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr] at ev
    rw [qualifyExprF_letValue] at ev ⊢
    cases ev with | letValue evX hm' evB =>
      rename_i val middle bs'
      have evXOrig := evalExpr_prefixExpr_backward pfx scope hc.1.2
        (fun z hz => hag z (by simp [hasFreeVar, hz])) evX
      rw [matchPattern_prefixPat pfx val hc.1.1] at hm'
      cases hm : world.matchPattern [] middle (qualifyPatF F p) val with
      | error err => simp [hm, Except.map] at hm'
      | ok opt =>
        cases opt with
        | none => simp [hm, Except.map] at hm'
        | some bs =>
          simp only [hm, Except.map, Option.map_some, Except.ok.injEq,
            Option.some.injEq] at hm'
          subst hm'
          have hdom := matchPattern_names_of_simple hc.1.1 hm
          refine .letValue evXOrig hm (evalExpr_prefixExpr_backward pfx (patBoundVars p ++ scope) hc.2 ?_ evB)
          intro z hfz
          refine ⟨?_, find?_append_map_prefix pfx fun hnot => ?_⟩
          · by_cases hp : z ∈ patBoundVars p
            · exact List.mem_append_left _ hp
            · exact List.mem_append_right _ (hag z (by simp [hasFreeVar, hp, hfz])).1
          · rw [hdom] at hnot
            exact (hag z (by simp [hasFreeVar, hnot, hfz])).2
  | scope, locOrig, locPref, .matchValue s arms, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS hsel evB =>
      have evSOrig := evalExpr_prefixExpr_backward pfx scope hc.1
        (fun z hz => hag z (by simp [hasFreeVar, hz])) evS
      rw [map_qualifyArmsF] at hsel
      obtain ⟨p, b, bs, hmem, rfl, rfl, hm, hselOrig⟩ :=
        selectArm_prefixArms pfx scope hc.2 hsel
      obtain ⟨hpSimple, hbClean⟩ := isCleanArms_iff.mp hc.2 (p, b) hmem
      have hdom := matchPattern_names_of_simple hpSimple hm
      rw [← map_qualifyArmsF] at hselOrig
      refine .matchValue evSOrig hselOrig
        (evalExpr_prefixExpr_backward pfx (patBoundVars p ++ scope) hbClean ?_ evB)
      have harmFree : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
          hasFreeVarArms z arms = true := by
        clear hselOrig hsel evB evS evSOrig hm hdom hag hc
        intro z hnot hfz
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          rcases hd with ⟨p0, b0⟩
          simp only [hasFreeVarArms, Bool.or_eq_true]
          rcases List.mem_cons.mp hmem with heq | htl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact Or.inl (by simp [hnot, hfz])
          · exact Or.inr (ih htl)
      intro z hfz
      refine ⟨?_, find?_append_map_prefix pfx fun hnot => ?_⟩
      · by_cases hp : z ∈ patBoundVars p
        · exact List.mem_append_left _ hp
        · exact List.mem_append_right _ (hag z (by simp [hasFreeVar, harmFree z hp hfz])).1
      · rw [hdom] at hnot
        exact (hag z (by simp [hasFreeVar, harmFree z hnot hfz])).2
termination_by _ _ _ e _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals try simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgs_prefixExprList_backward {world : World F} (pfx : String) :
    ∀ (scope : List String) {locOrig locPref : Environment F Nat} {xs : List Expr}
      {h h' : Heap F} {vs : List (SourceValue F)},
      isCleanList xs = true →
      (∀ x, hasFreeVarList x xs = true →
        x ∈ scope ∧ (locOrig.find? (·.1 == x)).map Prod.snd = (locPref.find? (·.1 == pfx ++ x)).map Prod.snd) →
      EvalArgs world [] locPref ((prefixExprList pfx scope xs).map (qualifyExprF F)) h vs h' →
      EvalArgs world [] locOrig (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, [], _, _, _, _, _, ev => by cases ev; exact .nil
  | scope, _, _, x :: xs, _, _, _, hc, hag, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    cases ev with | cons evH evT =>
      exact .cons
        (evalExpr_prefixExpr_backward pfx scope hc.1 (fun z hz => hag z (by simp [hasFreeVarList, hz])) evH)
        (evalArgs_prefixExprList_backward pfx scope hc.2 (fun z hz => hag z (by simp [hasFreeVarList, hz])) evT)
termination_by _ _ _ xs _ _ _ _ _ _ => sizeOf xs

end

end PrefixEval

/-! ### Part 7D: `bindParams` Properties & Evaluation Inversion -/

theorem hasFreeVar_bindParams (pfx : String) :
    ∀ (pNames : List String) (xs : List Expr) (body : Expr) (v : String),
      pNames.length = xs.length →
      hasFreeVar v (bindParams pfx (pNames.zip xs) body) = true →
      hasFreeVarList v xs = true ∨ (v ∉ pNames.map (pfx ++ ·) ∧ hasFreeVar v body = true)
  | [], [], body, v, _, h => Or.inr ⟨by simp, h⟩
  | p :: ps, x :: xs, body, v, hlen, h => by
    simp only [List.zip_cons_cons, bindParams, hasFreeVar, patBoundVars, List.contains_cons,
      List.contains_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with hx | ⟨hne, hrest⟩
    · exact Or.inl (by simp [hasFreeVarList, hx])
    · have hvne : v ≠ pfx ++ p := by intro heq; subst heq; simp at hne
      rcases hasFreeVar_bindParams pfx ps xs body v (Nat.succ.inj hlen) hrest with hxs | ⟨hnot, hb⟩
      · exact Or.inl (by simp [hasFreeVarList, hxs])
      · exact Or.inr ⟨by simp [hvne, hnot], hb⟩

theorem hasBoundVar_bindParams (pfx : String) :
    ∀ (pNames : List String) (xs : List Expr) (body : Expr) (v : String),
      pNames.length = xs.length →
      hasBoundVar v (bindParams pfx (pNames.zip xs) body) = true →
      v ∈ pNames.map (pfx ++ ·) ∨ hasBoundVarList v xs = true ∨ hasBoundVar v body = true
  | [], [], _, _, _, h => Or.inr (Or.inr h)
  | p :: ps, x :: xs, body, v, hlen, h => by
    simp only [List.zip_cons_cons, bindParams, hasBoundVar, patBoundVars, List.contains_cons,
      List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | hx) | hrest
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by simp [hasBoundVarList, hx]))
    · rcases hasBoundVar_bindParams pfx ps xs body v (Nat.succ.inj hlen) hrest with hp | hxs | hb
      · exact Or.inl (by simp [hp])
      · exact Or.inr (Or.inl (by simp [hasBoundVarList, hxs]))
      · exact Or.inr (Or.inr hb)

theorem literalsBounded_bindParams (pfx : String) :
    ∀ (pNames : List String) (xs : List Expr) (body : Expr),
      pNames.length = xs.length →
      literalsBoundedList xs = true → literalsBounded body = true →
      literalsBounded (bindParams pfx (pNames.zip xs) body) = true
  | [], [], _, _, _, hb => hb
  | _ :: ps, _ :: xs, body, hlen, hxs, hb => by
    simp only [literalsBoundedList, Bool.and_eq_true] at hxs
    simp only [List.zip_cons_cons, bindParams, literalsBounded, Bool.and_eq_true]
    exact ⟨hxs.1, literalsBounded_bindParams pfx ps xs body (Nat.succ.inj hlen) hxs.2 hb⟩

theorem noInlinableInBoundedCalls_bindParams (pfx : String) :
    ∀ (pNames : List String) (xs : List Expr) (body : Expr),
      pNames.length = xs.length →
      noInlinableInBoundedCallsList xs = true → noInlinableInBoundedCalls body = true →
      noInlinableInBoundedCalls (bindParams pfx (pNames.zip xs) body) = true
  | [], [], _, _, _, hb => hb
  | _ :: ps, _ :: xs, body, hlen, hxs, hb => by
    simp only [noInlinableInBoundedCallsList, Bool.and_eq_true] at hxs
    simp only [List.zip_cons_cons, bindParams, noInlinableInBoundedCalls, Bool.and_eq_true]
    exact ⟨hxs.1, noInlinableInBoundedCalls_bindParams pfx ps xs body (Nat.succ.inj hlen) hxs.2 hb⟩

theorem noLetShadow_bindParams (pfx : String) :
    ∀ (pNames : List String) (xs : List Expr) (body : Expr) (scope : List String),
      pNames.length = xs.length →
      pNames.Nodup →
      NoLetShadowList scope xs →
      (∀ s ∈ scope, ∀ p ∈ pNames, s ≠ pfx ++ p) →
      (∀ v, hasBoundVarList v xs = true → (∀ p ∈ pNames, v ≠ pfx ++ p) ∧ hasBoundVar v body = false) →
      NoLetShadow (pNames.map (pfx ++ ·) ++ scope) body →
      NoLetShadow scope (bindParams pfx (pNames.zip xs) body)
  | [], [], body, scope, _, _, _, _, _, hb => hb
  | p :: ps, x :: xs, body, scope, hlen, hnd, ⟨hdisjX, hnsX, hnsXs⟩, hsc, hbv, hb => by
    simp only [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, bindParams, NoLetShadow, patBoundVars]
    refine ⟨fun v hv hmem => ?_, fun v hv => ?_, hnsX, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv
      exact hsc _ hmem p List.mem_cons_self rfl
    · obtain ⟨hnp, hnb⟩ := hbv v (by simp [hasBoundVarList, hv])
      refine ⟨fun hm => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; exact hnp p List.mem_cons_self hm
      · cases hrb : hasBoundVar v (bindParams pfx (ps.zip xs) body) with
        | false => rfl
        | true =>
          rcases hasBoundVar_bindParams pfx ps xs body v (Nat.succ.inj hlen) hrb with h1 | h2 | h3
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
            exact absurd rfl (hnp q (List.mem_cons_of_mem _ hq))
          · rw [hdisjX v hv] at h2; cases h2
          · rw [hnb] at h3; cases h3
    · refine noLetShadow_bindParams pfx ps xs body ((pfx ++ p) :: scope) (Nat.succ.inj hlen) hnd.2
        (noLetShadowList_scope_imp (fun v hv => ?_) hnsXs) ?_ ?_ ?_
      · rcases List.mem_cons.mp hv with rfl | htl
        · refine Or.inr ?_
          cases hxb : hasBoundVarList (pfx ++ p) xs with
          | false => rfl
          | true => exact absurd rfl ((hbv _ (by simp [hasBoundVarList, hxb])).1 p List.mem_cons_self)
        · exact Or.inl htl
      · intro s hs q hq
        rcases List.mem_cons.mp hs with rfl | htl
        · intro heq; exact hnd.1 (string_append_left_inj heq ▸ hq)
        · exact hsc s htl q (List.mem_cons_of_mem _ hq)
      · intro v hv
        obtain ⟨h1, h2⟩ := hbv v (by simp [hasBoundVarList, hv])
        exact ⟨fun q hq => h1 q (List.mem_cons_of_mem _ hq), h2⟩
      · refine noLetShadow_scope_imp (fun v hv => Or.inl ?_) hb
        rcases List.mem_append.mp hv with h1 | h2
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h1)
        · rcases List.mem_cons.mp h2 with rfl | htl
          · exact List.mem_append_left _ List.mem_cons_self
          · exact List.mem_append_right _ htl

theorem hasTy_bindParams {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} (pfx : String) :
    ∀ (params : List (String × Lower.Ty)) (xs : List Expr) (Γ : TyEnv) (body : Expr) (rty : Lower.Ty),
      HasTyList sigs enums Γ xs (params.map Prod.snd) →
      (∀ p ∈ params.map Prod.fst, hasFreeVarList (pfx ++ p) xs = false) →
      HasTy sigs enums ((params.map fun q => (pfx ++ q.1, q.2)).reverse ++ Γ) body rty →
      HasTy sigs enums Γ (bindParams pfx ((params.map Prod.fst).zip xs) body) rty
  | [], [], _, _, _, .nil, _, hb => hb
  | (p, tp) :: rest, x :: xs, Γ, body, rty, .cons hx hxs, hnf, hb => by
    simp only [List.map_cons, List.zip_cons_cons, bindParams]
    refine .letValue hx .bind ?_
    have hnfP : hasFreeVarList (pfx ++ p) xs = false := by
      have h0 := hnf p (by simp)
      simp only [hasFreeVarList, Bool.or_eq_false_iff] at h0; exact h0.2
    have hxs' : HasTyList sigs enums ((pfx ++ p, tp) :: Γ) xs (rest.map Prod.snd) := by
      refine hasTyList_envAgree hxs fun z hz => ?_
      have hne : z ≠ pfx ++ p := by intro heq; subst heq; rw [hnfP] at hz; cases hz
      simp [List.lookup, beq_false_of_ne hne]
    refine hasTy_bindParams pfx rest xs ((pfx ++ p, tp) :: Γ) body rty hxs' ?_ ?_
    · intro q hq
      have h0 := hnf q (by simp [hq])
      simp only [hasFreeVarList, Bool.or_eq_false_iff] at h0; exact h0.2
    · simpa [List.reverse_cons, List.append_assoc] using hb

section BindParamsEval

variable {F : Type} [Field F] [DecidableEq F]

/-- Invert `EvalExpr` on `bindParams pfx (pNames.zip xs) body` into `EvalArgs` on `xs` and
`EvalExpr` on `body` under the reversed parameter bindings! -/
theorem evalExpr_bindParams_inv {world : World F} (pfx : String) :
    ∀ (pNames : List String) (xs : List Expr) (body : Expr)
      {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      pNames.length = xs.length →
      isCleanList xs = true →
      (∀ p ∈ pNames, hasFreeVarList (pfx ++ p) xs = false) →
      EvalExpr world [] locals (qualifyExprF F (bindParams pfx (pNames.zip xs) body)) h r h' →
      ∃ vs hm, vs.length = xs.length ∧
        EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs hm ∧
        EvalExpr world [] (((pNames.map (pfx ++ ·)).zip vs).reverse ++ locals)
          (qualifyExprF F body) hm r h'
  | [], [], body, locals, h, _, r, _, _, _, ev =>
    ⟨[], h, rfl, .nil, ev⟩
  | p :: ps, x :: xs, body, locals, h, h', r, hlen, hclean, hnf, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hclean
    simp only [List.zip_cons_cons, bindParams] at ev
    obtain ⟨vx, h1, evX, evRest⟩ := evalExpr_let_bind_qual_inv ev
    have hnfP : hasFreeVarList (pfx ++ p) xs = false := by
      have h0 := hnf p List.mem_cons_self
      simp only [hasFreeVarList, Bool.or_eq_false_iff] at h0; exact h0.2
    obtain ⟨vs, hm, hlenVs, evXs', evBody⟩ := evalExpr_bindParams_inv pfx ps xs body
      (Nat.succ.inj hlen) hclean.2 (fun q hq => by
        have h0 := hnf q (List.mem_cons_of_mem _ hq)
        simp only [hasFreeVarList, Bool.or_eq_false_iff] at h0; exact h0.2) evRest
    have evXs : EvalArgs world [] locals (xs.map (qualifyExprF F)) h1 vs hm := by
      refine evalArgs_localsAgree hclean.2 (fun z hz => ?_) evXs'
      have hne : z ≠ pfx ++ p := by intro heq; subst heq; rw [hnfP] at hz; cases hz
      simp [beq_false_of_ne (Ne.symm hne)]
    refine ⟨vx :: vs, hm, congrArg Nat.succ hlenVs, .cons evX evXs, ?_⟩
    simpa [List.map_cons, List.zip_cons_cons, List.reverse_cons, List.append_assoc] using evBody

end BindParamsEval

/-! ### Part 7E: `InlineMapValid` & `inlineCallsM` Preservation + Backward Soundness -/

/-- Counter-independent validity invariant on the inlining table `imap`: every mapped callee
is well-typed, has distinct parameter names, satisfies `NoLetShadow`, `literalsBounded`,
`noInlinableInBoundedCalls`, and is provided by `world`. -/
structure InlineMapValid {F : Type} [Field F] [DecidableEq F]
    (world : World F) (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl)
    (imap : List (String × Fn)) : Prop where
  mem : ∀ nm callee, imap.lookup nm = some callee →
    callee.name = nm ∧
    callee.typeParams = [] ∧
    (nm.startsWith "f" || nm.startsWith "j") = true ∧
    Lower.hasDoubleColon nm.toList = false ∧
    Lower.allDistinct (callee.params.map Prod.fst) = true ∧
    sigs (qualified nm) = some (callee.params.map Prod.snd, callee.result) ∧
    WorldProvidesFn world (qualified nm) (callee.params.map Prod.fst) (qualifyExprF F callee.body) ∧
    HasTy sigs enums callee.params callee.body callee.result ∧
    NoLetShadow (callee.params.map Prod.fst) callee.body ∧
    literalsBounded callee.body = true ∧
    noInlinableInBoundedCalls callee.body = true

/-- Helper to unpack `(m >>= f).run s` cleanly without leaving `match` expressions. -/
private theorem stateM_bind_eq {σ α β : Type} (m : StateM σ α) (f : α → StateM σ β) (s : σ) :
    (m >>= f).run s = (f (m.run s).1).run (m.run s).2 := by
  change (match m.run s with | (a, s') => (f a).run s') = _
  cases m.run s; rfl

private theorem inlineCallsM_run_tuple (imap : List (String × Fn)) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.tuple xs)).run c =
      (.tuple ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_array (imap : List (String × Fn)) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.array xs)).run c =
      (.array ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_construct (imap : List (String × Fn)) (ty : String)
    (targs : Option (List Lower.Ty)) (nm : String) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.construct ty targs nm xs)).run c =
      (.construct ty targs nm ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_constructAs (imap : List (String × Fn)) (ps : List String)
    (ty : Lower.Ty) (nm : String) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.constructAs ps ty nm xs)).run c =
      (.constructAs ps ty nm ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_record (imap : List (String × Fn)) (hd : RecordHead) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.record hd xs)).run c =
      (.record hd ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_update (imap : List (String × Fn)) (ps : List UpdatePath)
    (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.update ps xs)).run c =
      (.update ps ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_builtin (imap : List (String × Fn)) (op : Builtin)
    (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.builtin op xs)).run c =
      (.builtin op ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_repeat (imap : List (String × Fn)) (x : Expr) (n c : Nat) :
    (inlineCallsM imap (.repeat x n)).run c =
      (.repeat ((inlineCallsM imap x).run c).1 n, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_index (imap : List (String × Fn)) (x : Expr) (i c : Nat) :
    (inlineCallsM imap (.index x i)).run c =
      (.index ((inlineCallsM imap x).run c).1 i, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_slice (imap : List (String × Fn)) (x : Expr) (a : Nat) (b : Option Nat) (c : Nat) :
    (inlineCallsM imap (.slice x a b)).run c =
      (.slice ((inlineCallsM imap x).run c).1 a b, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_member (imap : List (String × Fn)) (x : Expr) (f : FieldRef) (c : Nat) :
    (inlineCallsM imap (.member x f)).run c =
      (.member ((inlineCallsM imap x).run c).1 f, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_project (imap : List (String × Fn)) (x : Expr) (i c : Nat) :
    (inlineCallsM imap (.project x i)).run c =
      (.project ((inlineCallsM imap x).run c).1 i, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_store (imap : List (String × Fn)) (x : Expr) (c : Nat) :
    (inlineCallsM imap (.store x)).run c =
      (.store ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_load (imap : List (String × Fn)) (x : Expr) (c : Nat) :
    (inlineCallsM imap (.load x)).run c =
      (.load ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_hint (imap : List (String × Fn)) (ty : Lower.Ty) (x : Expr)
    (ch : String) (c : Nat) :
    (inlineCallsM imap (.hint ty x ch)).run c =
      (.hint ty ((inlineCallsM imap x).run c).1 ch, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_neg (imap : List (String × Fn)) (x : Expr) (c : Nat) :
    (inlineCallsM imap (.neg x)).run c =
      (.neg ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_binary (imap : List (String × Fn)) (op : BinOp)
    (l r : Expr) (c : Nat) :
    (inlineCallsM imap (.binary op l r)).run c =
      (.binary op ((inlineCallsM imap l).run c).1 ((inlineCallsM imap r).run ((inlineCallsM imap l).run c).2).1,
       ((inlineCallsM imap r).run ((inlineCallsM imap l).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_letValue (imap : List (String × Fn)) (p : Pat)
    (v b : Expr) (c : Nat) :
    (inlineCallsM imap (.letValue p v b)).run c =
      (.letValue p ((inlineCallsM imap v).run c).1 ((inlineCallsM imap b).run ((inlineCallsM imap v).run c).2).1,
       ((inlineCallsM imap b).run ((inlineCallsM imap v).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_matchValue (imap : List (String × Fn)) (s : Expr)
    (arms : List (Pat × Expr)) (c : Nat) :
    (inlineCallsM imap (.matchValue s arms)).run c =
      (.matchValue ((inlineCallsM imap s).run c).1 ((inlineCallsArmsM imap arms).run ((inlineCallsM imap s).run c).2).1,
       ((inlineCallsArmsM imap arms).run ((inlineCallsM imap s).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq, stateM_bind_eq]; rfl

private theorem inlineCallsListM_run_nil (imap : List (String × Fn)) (c : Nat) :
    (inlineCallsListM imap []).run c = ([], c) := rfl

private theorem inlineCallsListM_run_cons (imap : List (String × Fn)) (x : Expr)
    (xs : List Expr) (c : Nat) :
    (inlineCallsListM imap (x :: xs)).run c =
      (((inlineCallsM imap x).run c).1 :: ((inlineCallsListM imap xs).run ((inlineCallsM imap x).run c).2).1,
       ((inlineCallsListM imap xs).run ((inlineCallsM imap x).run c).2).2) := by
  rw [inlineCallsListM, stateM_bind_eq, stateM_bind_eq]; rfl

private theorem inlineCallsArmsM_run_cons (imap : List (String × Fn)) (p : Pat) (b : Expr)
    (rest : List (Pat × Expr)) (c : Nat) :
    (inlineCallsArmsM imap ((p, b) :: rest)).run c =
      ((p, ((inlineCallsM imap b).run c).1) :: ((inlineCallsArmsM imap rest).run ((inlineCallsM imap b).run c).2).1,
       ((inlineCallsArmsM imap rest).run ((inlineCallsM imap b).run c).2).2) := by
  rw [inlineCallsArmsM, stateM_bind_eq, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_call_none (imap : List (String × Fn)) (nm : String)
    (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.call nm none xs)).run c =
      (.call nm none ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_call_cons (imap : List (String × Fn)) (nm : String)
    (t0 : Lower.Ty) (ts : List Lower.Ty) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.call nm (some (t0 :: ts)) xs)).run c =
      (.call nm (some (t0 :: ts)) ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq]; rfl

private theorem inlineCallsM_run_call_lookup_none (imap : List (String × Fn)) (nm : String)
    (xs : List Expr) (c : Nat) (hl : imap.lookup nm = none) :
    (inlineCallsM imap (.call nm (some []) xs)).run c =
      (.call nm (some []) ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq, hl]; rfl

private theorem inlineCallsM_run_call_inline (imap : List (String × Fn)) (nm : String)
    (xs : List Expr) (c : Nat) (callee : Fn) (hl : imap.lookup nm = some callee)
    (hlen : callee.params.length = ((inlineCallsListM imap xs).run c).1.length) :
    (inlineCallsM imap (.call nm (some []) xs)).run c =
      (bindParams (inlinePfx ((inlineCallsListM imap xs).run c).2)
        ((callee.params.map Prod.fst).zip ((inlineCallsListM imap xs).run c).1)
        (prefixExpr (inlinePfx ((inlineCallsListM imap xs).run c).2)
          (callee.params.map Prod.fst) callee.body),
       ((inlineCallsListM imap xs).run c).2 + 1) := by
  rw [inlineCallsM, stateM_bind_eq, hl]
  dsimp only
  simp only [beq_iff_eq.mpr hlen, ↓reduceIte]
  rfl

private theorem inlineCallsM_run_call_len_ne (imap : List (String × Fn)) (nm : String)
    (xs : List Expr) (c : Nat) (callee : Fn) (hl : imap.lookup nm = some callee)
    (hlen : callee.params.length ≠ ((inlineCallsListM imap xs).run c).1.length) :
    (inlineCallsM imap (.call nm (some []) xs)).run c =
      (.call nm (some []) ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq, hl]
  dsimp only
  rw [beq_false_of_ne hlen]
  rfl

private theorem inlineCallsM_run_call_cases (imap : List (String × Fn)) (nm : String)
    (targs : Option (List Lower.Ty)) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.call nm targs xs)).run c =
      (.call nm targs ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) ∨
    (∃ callee, targs = some [] ∧ imap.lookup nm = some callee ∧
      callee.params.length = ((inlineCallsListM imap xs).run c).1.length ∧
      (inlineCallsM imap (.call nm targs xs)).run c =
        (bindParams (inlinePfx ((inlineCallsListM imap xs).run c).2)
          ((callee.params.map Prod.fst).zip ((inlineCallsListM imap xs).run c).1)
          (prefixExpr (inlinePfx ((inlineCallsListM imap xs).run c).2)
            (callee.params.map Prod.fst) callee.body),
         ((inlineCallsListM imap xs).run c).2 + 1)) := by
  cases targs with
  | none => exact Or.inl (inlineCallsM_run_call_none imap nm xs c)
  | some ts =>
    cases ts with
    | cons t0 ts' => exact Or.inl (inlineCallsM_run_call_cons imap nm t0 ts' xs c)
    | nil =>
      cases hl : imap.lookup nm with
      | none => exact Or.inl (inlineCallsM_run_call_lookup_none imap nm xs c hl)
      | some callee =>
        by_cases hlen : callee.params.length = ((inlineCallsListM imap xs).run c).1.length
        · exact Or.inr ⟨callee, rfl, rfl, hlen, inlineCallsM_run_call_inline imap nm xs c callee hl hlen⟩
        · exact Or.inl (inlineCallsM_run_call_len_ne imap nm xs c callee hl hlen)

mutual

theorem inlineCallsM_of_noInlinableCalls {imap : List (String × Fn)}
    (hnames : ∀ nm callee, imap.lookup nm = some callee → (nm.startsWith "f" || nm.startsWith "j") = true) :
    ∀ {e : Expr} (c : Nat), noInlinableCalls e = true → (inlineCallsM imap e).run c = (e, c)
  | .literal _, _, _ | .var _, _, _ | .global _ _, _, _ | .control _ _, _, _ => rfl
  | .tuple xs, c, h => by rw [inlineCallsM_run_tuple, inlineCallsListM_of_noInlinableCalls hnames c h]
  | .array xs, c, h => by rw [inlineCallsM_run_array, inlineCallsListM_of_noInlinableCalls hnames c h]
  | .construct _ _ _ xs, c, h => by rw [inlineCallsM_run_construct, inlineCallsListM_of_noInlinableCalls hnames c h]
  | .constructAs _ _ _ xs, c, h => by rw [inlineCallsM_run_constructAs, inlineCallsListM_of_noInlinableCalls hnames c h]
  | .record _ xs, c, h => by rw [inlineCallsM_run_record, inlineCallsListM_of_noInlinableCalls hnames c h]
  | .update _ xs, c, h => by rw [inlineCallsM_run_update, inlineCallsListM_of_noInlinableCalls hnames c h]
  | .builtin _ xs, c, h => by rw [inlineCallsM_run_builtin, inlineCallsListM_of_noInlinableCalls hnames c h]
  | .repeat x _, c, h => by rw [inlineCallsM_run_repeat, inlineCallsM_of_noInlinableCalls hnames c (e := x) h]
  | .index x _, c, h => by rw [inlineCallsM_run_index, inlineCallsM_of_noInlinableCalls hnames c (e := x) h]
  | .slice x _ _, c, h => by rw [inlineCallsM_run_slice, inlineCallsM_of_noInlinableCalls hnames c (e := x) h]
  | .member x _, c, h => by rw [inlineCallsM_run_member, inlineCallsM_of_noInlinableCalls hnames c (e := x) h]
  | .project x _, c, h => by rw [inlineCallsM_run_project, inlineCallsM_of_noInlinableCalls hnames c (e := x) h]
  | .store x, c, h => by rw [inlineCallsM_run_store, inlineCallsM_of_noInlinableCalls hnames c (e := x) h]
  | .load x, c, h => by rw [inlineCallsM_run_load, inlineCallsM_of_noInlinableCalls hnames c (e := x) h]
  | .hint _ x _, c, h => by rw [inlineCallsM_run_hint, inlineCallsM_of_noInlinableCalls hnames c (e := x) h]
  | .neg x, c, h => by rw [inlineCallsM_run_neg, inlineCallsM_of_noInlinableCalls hnames c (e := x) h]
  | .binary _ l r, c, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    rw [inlineCallsM_run_binary, inlineCallsM_of_noInlinableCalls hnames c h.1,
        inlineCallsM_of_noInlinableCalls hnames c h.2]
  | .letValue _ v b, c, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    rw [inlineCallsM_run_letValue, inlineCallsM_of_noInlinableCalls hnames c h.1,
        inlineCallsM_of_noInlinableCalls hnames c h.2]
  | .matchValue s arms, c, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    rw [inlineCallsM_run_matchValue, inlineCallsM_of_noInlinableCalls hnames c h.1,
        inlineCallsArmsM_of_noInlinableCalls hnames c h.2]
  | .call nm targs xs, c, h => by
    simp only [noInlinableCalls, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnone : imap.lookup nm = none := by
      cases hl : imap.lookup nm with
      | none => rfl
      | some callee =>
        have htr := hnames nm callee hl
        rw [htr] at h; cases h.1
    have hxs := inlineCallsListM_of_noInlinableCalls hnames c h.2
    cases targs with
    | none => rw [inlineCallsM_run_call_none, hxs]
    | some ts =>
      cases ts with
      | cons _ _ => rw [inlineCallsM_run_call_cons, hxs]
      | nil => rw [inlineCallsM_run_call_lookup_none imap nm xs c hnone, hxs]
termination_by structural e _ _ => e

theorem inlineCallsListM_of_noInlinableCalls {imap : List (String × Fn)}
    (hnames : ∀ nm callee, imap.lookup nm = some callee → (nm.startsWith "f" || nm.startsWith "j") = true) :
    ∀ {xs : List Expr} (c : Nat), noInlinableCallsList xs = true →
      (inlineCallsListM imap xs).run c = (xs, c)
  | [], _, _ => rfl
  | x :: xs, c, h => by
    simp only [noInlinableCallsList, Bool.and_eq_true] at h
    rw [inlineCallsListM_run_cons, inlineCallsM_of_noInlinableCalls hnames c h.1,
        inlineCallsListM_of_noInlinableCalls hnames c h.2]
termination_by structural xs _ _ => xs

theorem inlineCallsArmsM_of_noInlinableCalls {imap : List (String × Fn)}
    (hnames : ∀ nm callee, imap.lookup nm = some callee → (nm.startsWith "f" || nm.startsWith "j") = true) :
    ∀ {arms : List (Pat × Expr)} (c : Nat), noInlinableCallsArms arms = true →
      (inlineCallsArmsM imap arms).run c = (arms, c)
  | [], _, _ => rfl
  | (p, b) :: rest, c, h => by
    simp only [noInlinableCallsArms, Bool.and_eq_true] at h
    rw [inlineCallsArmsM_run_cons, inlineCallsM_of_noInlinableCalls hnames c h.1,
        inlineCallsArmsM_of_noInlinableCalls hnames c h.2]
termination_by structural arms _ _ => arms

end

theorem inlineCallsListM_length (imap : List (String × Fn)) :
    ∀ (xs : List Expr) (c : Nat), ((inlineCallsListM imap xs).run c).1.length = xs.length
  | [], _ => rfl
  | x :: xs, c => by
    rw [inlineCallsListM_run_cons]
    exact congrArg Nat.succ (inlineCallsListM_length imap xs _)

mutual

/-- Counter monotonicity, free-variable preservation, and bound-variable freshness for `inlineCallsM`! -/
theorem inlineCallsM_vars {imap : List (String × Fn)}
    (hclosed : ∀ nm callee, imap.lookup nm = some callee →
      ∀ u, hasFreeVar u callee.body = true → u ∈ callee.params.map Prod.fst) :
    ∀ (e : Expr) (c : Nat),
      c ≤ ((inlineCallsM imap e).run c).2 ∧
      (∀ v, hasFreeVar v ((inlineCallsM imap e).run c).1 = true → hasFreeVar v e = true) ∧
      (∀ v, hasBoundVar v ((inlineCallsM imap e).run c).1 = true →
        hasBoundVar v e = true ∨
        ∃ k u, c ≤ k ∧ k < ((inlineCallsM imap e).run c).2 ∧ v = inlinePfx k ++ u)
  | .literal _, c | .var _, c | .global _ _, c | .control _ _, c =>
    ⟨Nat.le_refl c, fun _ h => h, fun _ h => Or.inl h⟩
  | .tuple xs, c => by rw [inlineCallsM_run_tuple]; exact inlineCallsListM_vars hclosed xs c
  | .array xs, c => by rw [inlineCallsM_run_array]; exact inlineCallsListM_vars hclosed xs c
  | .construct _ _ _ xs, c => by rw [inlineCallsM_run_construct]; exact inlineCallsListM_vars hclosed xs c
  | .constructAs _ _ _ xs, c => by rw [inlineCallsM_run_constructAs]; exact inlineCallsListM_vars hclosed xs c
  | .record _ xs, c => by rw [inlineCallsM_run_record]; exact inlineCallsListM_vars hclosed xs c
  | .update _ xs, c => by rw [inlineCallsM_run_update]; exact inlineCallsListM_vars hclosed xs c
  | .builtin _ xs, c => by rw [inlineCallsM_run_builtin]; exact inlineCallsListM_vars hclosed xs c
  | .repeat x _, c => by rw [inlineCallsM_run_repeat]; exact inlineCallsM_vars hclosed x c
  | .index x _, c => by rw [inlineCallsM_run_index]; exact inlineCallsM_vars hclosed x c
  | .slice x _ _, c => by rw [inlineCallsM_run_slice]; exact inlineCallsM_vars hclosed x c
  | .member x _, c => by rw [inlineCallsM_run_member]; exact inlineCallsM_vars hclosed x c
  | .project x _, c => by rw [inlineCallsM_run_project]; exact inlineCallsM_vars hclosed x c
  | .store x, c => by rw [inlineCallsM_run_store]; exact inlineCallsM_vars hclosed x c
  | .load x, c => by rw [inlineCallsM_run_load]; exact inlineCallsM_vars hclosed x c
  | .hint _ x _, c => by rw [inlineCallsM_run_hint]; exact inlineCallsM_vars hclosed x c
  | .neg x, c => by rw [inlineCallsM_run_neg]; exact inlineCallsM_vars hclosed x c
  | .binary _ l r, c => by
    have hl := inlineCallsM_vars hclosed l c
    have hr := inlineCallsM_vars hclosed r ((inlineCallsM imap l).run c).2
    rw [inlineCallsM_run_binary]
    refine ⟨Nat.le_trans hl.1 hr.1, fun v hv => ?_, fun v hv => ?_⟩
    · simp only [hasFreeVar, Bool.or_eq_true] at hv ⊢
      rcases hv with h1 | h2
      · exact Or.inl (hl.2.1 v h1)
      · exact Or.inr (hr.2.1 v h2)
    · simp only [hasBoundVar, Bool.or_eq_true] at hv ⊢
      rcases hv with h1 | h2
      · rcases hl.2.2 v h1 with h1' | ⟨k, u, hk1, hk2, rfl⟩
        · exact Or.inl (Or.inl h1')
        · exact Or.inr ⟨k, u, hk1, lt_of_lt_of_le hk2 hr.1, rfl⟩
      · rcases hr.2.2 v h2 with h2' | ⟨k, u, hk1, hk2, rfl⟩
        · exact Or.inl (Or.inr h2')
        · exact Or.inr ⟨k, u, Nat.le_trans hl.1 hk1, hk2, rfl⟩
  | .letValue p x b, c => by
    have hx := inlineCallsM_vars hclosed x c
    have hb := inlineCallsM_vars hclosed b ((inlineCallsM imap x).run c).2
    rw [inlineCallsM_run_letValue]
    refine ⟨Nat.le_trans hx.1 hb.1, fun v hv => ?_, fun v hv => ?_⟩
    · simp only [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] at hv ⊢
      rcases hv with h1 | ⟨hnot, h2⟩
      · exact Or.inl (hx.2.1 v h1)
      · exact Or.inr ⟨hnot, hb.2.1 v h2⟩
    · simp only [hasBoundVar, Bool.or_eq_true] at hv ⊢
      rcases hv with (h0 | h1) | h2
      · exact Or.inl (Or.inl (Or.inl h0))
      · rcases hx.2.2 v h1 with h1' | ⟨k, u, hk1, hk2, rfl⟩
        · exact Or.inl (Or.inl (Or.inr h1'))
        · exact Or.inr ⟨k, u, hk1, lt_of_lt_of_le hk2 hb.1, rfl⟩
      · rcases hb.2.2 v h2 with h2' | ⟨k, u, hk1, hk2, rfl⟩
        · exact Or.inl (Or.inr h2')
        · exact Or.inr ⟨k, u, Nat.le_trans hx.1 hk1, hk2, rfl⟩
  | .matchValue s arms, c => by
    have hs := inlineCallsM_vars hclosed s c
    have ha := inlineCallsArmsM_vars hclosed arms ((inlineCallsM imap s).run c).2
    rw [inlineCallsM_run_matchValue]
    refine ⟨Nat.le_trans hs.1 ha.1, fun v hv => ?_, fun v hv => ?_⟩
    · simp only [hasFreeVar, Bool.or_eq_true] at hv ⊢
      rcases hv with h1 | h2
      · exact Or.inl (hs.2.1 v h1)
      · exact Or.inr (ha.2.1 v h2)
    · simp only [hasBoundVar, Bool.or_eq_true] at hv ⊢
      rcases hv with h1 | h2
      · rcases hs.2.2 v h1 with h1' | ⟨k, u, hk1, hk2, rfl⟩
        · exact Or.inl (Or.inl h1')
        · exact Or.inr ⟨k, u, hk1, lt_of_lt_of_le hk2 ha.1, rfl⟩
      · rcases ha.2.2 v h2 with h2' | ⟨k, u, hk1, hk2, rfl⟩
        · exact Or.inl (Or.inr h2')
        · exact Or.inr ⟨k, u, Nat.le_trans hs.1 hk1, hk2, rfl⟩
  | .call nm targs xs, c => by
    have hxs := inlineCallsListM_vars hclosed xs c
    rcases inlineCallsM_run_call_cases imap nm targs xs c with hno | ⟨callee, _, hl, hlen, hres⟩
    · rw [hno]; exact hxs
    · rw [hres]
      let c1 := ((inlineCallsListM imap xs).run c).2
      let xs' := ((inlineCallsListM imap xs).run c).1
      have hlen' : (callee.params.map Prod.fst).length = xs'.length := by simp [xs', hlen]
      refine ⟨Nat.le_trans hxs.1 (Nat.le_succ _), fun v hv => ?_, fun v hv => ?_⟩
      · rcases hasFreeVar_bindParams (inlinePfx c1) (callee.params.map Prod.fst) xs'
          (prefixExpr (inlinePfx c1) (callee.params.map Prod.fst) callee.body) v hlen' hv with h1 | ⟨hnot, h2⟩
        · exact hxs.2.1 v h1
        · obtain ⟨u, hu, rfl, _⟩ := hasFreeVar_prefixExpr_closed (inlinePfx c1)
            (callee.params.map Prod.fst) callee.body (hclosed nm callee hl) v h2
          exact absurd (List.mem_map.mpr ⟨u, hu, rfl⟩) hnot
      · rcases hasBoundVar_bindParams (inlinePfx c1) (callee.params.map Prod.fst) xs'
          (prefixExpr (inlinePfx c1) (callee.params.map Prod.fst) callee.body) v hlen' hv with h1 | h2 | h3
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
          exact Or.inr ⟨c1, u, hxs.1, Nat.lt_succ_self c1, rfl⟩
        · rcases hxs.2.2 v h2 with h2' | ⟨k, u, hk1, hk2, rfl⟩
          · exact Or.inl h2'
          · exact Or.inr ⟨k, u, hk1, Nat.lt_succ_of_lt hk2, rfl⟩
        · obtain ⟨u, rfl, _⟩ := hasBoundVar_prefixExpr (inlinePfx c1)
            (callee.params.map Prod.fst) callee.body v h3
          exact Or.inr ⟨c1, u, hxs.1, Nat.lt_succ_self c1, rfl⟩
termination_by structural e _ => e

theorem inlineCallsListM_vars {imap : List (String × Fn)}
    (hclosed : ∀ nm callee, imap.lookup nm = some callee →
      ∀ u, hasFreeVar u callee.body = true → u ∈ callee.params.map Prod.fst) :
    ∀ (xs : List Expr) (c : Nat),
      c ≤ ((inlineCallsListM imap xs).run c).2 ∧
      (∀ v, hasFreeVarList v ((inlineCallsListM imap xs).run c).1 = true → hasFreeVarList v xs = true) ∧
      (∀ v, hasBoundVarList v ((inlineCallsListM imap xs).run c).1 = true →
        hasBoundVarList v xs = true ∨
        ∃ k u, c ≤ k ∧ k < ((inlineCallsListM imap xs).run c).2 ∧ v = inlinePfx k ++ u)
  | [], c => ⟨Nat.le_refl c, fun _ h => h, fun _ h => Or.inl h⟩
  | x :: xs, c => by
    have hx := inlineCallsM_vars hclosed x c
    have hxs := inlineCallsListM_vars hclosed xs ((inlineCallsM imap x).run c).2
    rw [inlineCallsListM_run_cons]
    refine ⟨Nat.le_trans hx.1 hxs.1, fun v hv => ?_, fun v hv => ?_⟩
    · simp only [hasFreeVarList, Bool.or_eq_true] at hv ⊢
      rcases hv with h1 | h2
      · exact Or.inl (hx.2.1 v h1)
      · exact Or.inr (hxs.2.1 v h2)
    · simp only [hasBoundVarList, Bool.or_eq_true] at hv ⊢
      rcases hv with h1 | h2
      · rcases hx.2.2 v h1 with h1' | ⟨k, u, hk1, hk2, rfl⟩
        · exact Or.inl (Or.inl h1')
        · exact Or.inr ⟨k, u, hk1, lt_of_lt_of_le hk2 hxs.1, rfl⟩
      · rcases hxs.2.2 v h2 with h2' | ⟨k, u, hk1, hk2, rfl⟩
        · exact Or.inl (Or.inr h2')
        · exact Or.inr ⟨k, u, Nat.le_trans hx.1 hk1, hk2, rfl⟩
termination_by structural xs _ => xs

theorem inlineCallsArmsM_vars {imap : List (String × Fn)}
    (hclosed : ∀ nm callee, imap.lookup nm = some callee →
      ∀ u, hasFreeVar u callee.body = true → u ∈ callee.params.map Prod.fst) :
    ∀ (arms : List (Pat × Expr)) (c : Nat),
      c ≤ ((inlineCallsArmsM imap arms).run c).2 ∧
      (∀ v, hasFreeVarArms v ((inlineCallsArmsM imap arms).run c).1 = true → hasFreeVarArms v arms = true) ∧
      (∀ v, hasBoundVarArms v ((inlineCallsArmsM imap arms).run c).1 = true →
        hasBoundVarArms v arms = true ∨
        ∃ k u, c ≤ k ∧ k < ((inlineCallsArmsM imap arms).run c).2 ∧ v = inlinePfx k ++ u)
  | [], c => ⟨Nat.le_refl c, fun _ h => h, fun _ h => Or.inl h⟩
  | (p, b) :: rest, c => by
    have hb := inlineCallsM_vars hclosed b c
    have hrest := inlineCallsArmsM_vars hclosed rest ((inlineCallsM imap b).run c).2
    rw [inlineCallsArmsM_run_cons]
    refine ⟨Nat.le_trans hb.1 hrest.1, fun v hv => ?_, fun v hv => ?_⟩
    · simp only [hasFreeVarArms, Bool.or_eq_true, Bool.and_eq_true] at hv ⊢
      rcases hv with ⟨hnot, h1⟩ | h2
      · exact Or.inl ⟨hnot, hb.2.1 v h1⟩
      · exact Or.inr (hrest.2.1 v h2)
    · simp only [hasBoundVarArms, Bool.or_eq_true] at hv ⊢
      rcases hv with (h0 | h1) | h2
      · exact Or.inl (Or.inl (Or.inl h0))
      · rcases hb.2.2 v h1 with h1' | ⟨k, u, hk1, hk2, rfl⟩
        · exact Or.inl (Or.inl (Or.inr h1'))
        · exact Or.inr ⟨k, u, hk1, lt_of_lt_of_le hk2 hrest.1, rfl⟩
      · rcases hrest.2.2 v h2 with h2' | ⟨k, u, hk1, hk2, rfl⟩
        · exact Or.inl (Or.inr h2')
        · exact Or.inr ⟨k, u, Nat.le_trans hb.1 hk1, hk2, rfl⟩
termination_by structural arms _ => arms

end

theorem exprNoPrefixGe_inlineCallsM {imap : List (String × Fn)}
    (hclosed : ∀ nm callee, imap.lookup nm = some callee →
      ∀ u, hasFreeVar u callee.body = true → u ∈ callee.params.map Prod.fst)
    {e : Expr} {c : Nat} (hnp : ExprNoPrefixGe c e) :
    ExprNoPrefixGe ((inlineCallsM imap e).run c).2 ((inlineCallsM imap e).run c).1 := by
  obtain ⟨hle, hfv, hbv⟩ := inlineCallsM_vars hclosed e c
  refine ⟨fun v hv => (hnp.1 v (hfv v hv)).mono hle, fun v hv => ?_⟩
  rcases hbv v hv with h1 | ⟨k, u, _, hk, rfl⟩
  · exact (hnp.2 v h1).mono hle
  · exact noPrefixGe_inlinePfx_lt hk u

theorem listNoPrefixGe_inlineCallsListM {imap : List (String × Fn)}
    (hclosed : ∀ nm callee, imap.lookup nm = some callee →
      ∀ u, hasFreeVar u callee.body = true → u ∈ callee.params.map Prod.fst)
    {xs : List Expr} {c : Nat} (hnp : ListNoPrefixGe c xs) :
    ListNoPrefixGe ((inlineCallsListM imap xs).run c).2 ((inlineCallsListM imap xs).run c).1 := by
  obtain ⟨hle, hfv, hbv⟩ := inlineCallsListM_vars hclosed xs c
  refine ⟨fun v hv => (hnp.1 v (hfv v hv)).mono hle, fun v hv => ?_⟩
  rcases hbv v hv with h1 | ⟨k, u, _, hk, rfl⟩
  · exact (hnp.2 v h1).mono hle
  · exact noPrefixGe_inlinePfx_lt hk u

private theorem inlineMapValid_closed {F : Type} [Field F] [DecidableEq F]
    {world : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ nm callee, imap.lookup nm = some callee →
      ∀ u, hasFreeVar u callee.body = true → u ∈ callee.params.map Prod.fst :=
  fun nm callee hl u hu => hasFreeVar_of_hasTy (hvalid.mem nm callee hl).2.2.2.2.2.2.2.1 u hu

mutual

/-- Typing preservation for `inlineCallsM`! -/
theorem hasTy_inlineCallsM {F : Type} [Field F] [DecidableEq F]
    {world : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {Γ : TyEnv} {e : Expr} {t : Lower.Ty} (c : Nat),
      ExprNoPrefixGe c e →
      HasTy sigs enums Γ e t →
      HasTy sigs enums Γ ((inlineCallsM imap e).run c).1 t
  | _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, .var hl => .var hl
  | _, _, _, c, hnp, .tuple items => by
    rw [inlineCallsM_run_tuple]; exact .tuple (hasTyList_inlineCallsListM hvalid c hnp items)
  | _, _, _, c, hnp, .array hlen items => by
    rw [inlineCallsM_run_array]
    exact .array (by rw [inlineCallsListM_length]; exact hlen) (hasTyList_inlineCallsListM hvalid c hnp items)
  | _, _, _, c, hnp, .repeat hx => by
    rw [inlineCallsM_run_repeat]; exact .repeat (hasTy_inlineCallsM hvalid c hnp hx)
  | _, _, _, c, hnp, .index hx => by
    rw [inlineCallsM_run_index]; exact .index (hasTy_inlineCallsM hvalid c hnp hx)
  | _, _, _, c, hnp, .project hx hget => by
    rw [inlineCallsM_run_project]; exact .project (hasTy_inlineCallsM hvalid c hnp hx) hget
  | _, _, _, c, hnp, .slice hnot hx => by
    rw [inlineCallsM_run_slice]; exact .slice hnot (hasTy_inlineCallsM hvalid c hnp hx)
  | _, _, _, c, hnp, .construct h1 h2 h3 h4 hctor items => by
    rw [inlineCallsM_run_construct]; exact .construct h1 h2 h3 h4 hctor (hasTyList_inlineCallsListM hvalid c hnp items)
  | _, _, _, c, hnp, .builtin items => by
    rw [inlineCallsM_run_builtin]; exact .builtin (hasTyList_inlineCallsListM hvalid c hnp items)
  | _, _, _, c, hnp, .store hx => by
    rw [inlineCallsM_run_store]; exact .store (hasTy_inlineCallsM hvalid c hnp hx)
  | _, _, _, c, hnp, .load hx => by
    rw [inlineCallsM_run_load]; exact .load (hasTy_inlineCallsM hvalid c hnp hx)
  | _, _, _, c, hnp, .hint hfo hx => by
    rw [inlineCallsM_run_hint]; exact .hint hfo (hasTy_inlineCallsM hvalid c hnp hx)
  | _, _, _, c, hnp, .neg hx => by
    rw [inlineCallsM_run_neg]; exact .neg (hasTy_inlineCallsM hvalid c hnp hx)
  | _, .binary _ l r, _, c, hnp, .binary hl hr => by
    have hcl := inlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl l c).1
    have hnpL : ExprNoPrefixGe c l :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    have hnpR : ExprNoPrefixGe ((inlineCallsM imap l).run c).2 r :=
      (ExprNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩)
    rw [inlineCallsM_run_binary]
    exact .binary (hasTy_inlineCallsM hvalid c hnpL hl) (hasTy_inlineCallsM hvalid _ hnpR hr)
  | _, .letValue _ v b, _, c, hnp, .letValue hx hp hb => by
    have hcl := inlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl v c).1
    rw [inlineCallsM_run_letValue]
    exact .letValue (hasTy_inlineCallsM hvalid c (exprNoPrefixGe_letValue_rhs hnp) hx) hp
      (hasTy_inlineCallsM hvalid _ ((exprNoPrefixGe_letValue_body hnp).mono hle) hb)
  | _, .matchValue s _, _, c, hnp, .matchValue hs harms => by
    have hcl := inlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl s c).1
    rw [inlineCallsM_run_matchValue]
    exact .matchValue (hasTy_inlineCallsM hvalid c (exprNoPrefixGe_matchValue_scrut hnp) hs)
      (hasTyArms_inlineCallsArmsM hvalid _ ((armsNoPrefixGe_matchValue hnp).mono hle) harms)
  | Γ, .call nm (some []) xs, t, c, hnp, .call (ptys := ptys) hsig items => by
    have hcl := inlineMapValid_closed hvalid
    have hxsVars := inlineCallsListM_vars hcl xs c
    have hxsTy := hasTyList_inlineCallsListM hvalid c hnp items
    rcases inlineCallsM_run_call_cases imap nm (some []) xs c with hno | ⟨callee, _, hl, _, hres⟩
    · rw [hno]; exact .call hsig hxsTy
    · rw [hres]
      obtain ⟨_, _, _, hnoCol, hdist, hsigCal, _, htyCal, _, _, _⟩ := hvalid.mem nm callee hl
      have hq : qualifyName nm = qualified nm := by simp [qualifyName, hnoCol]
      rw [hq, hsigCal, Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      let c1 := ((inlineCallsListM imap xs).run c).2
      let xs' := ((inlineCallsListM imap xs).run c).1
      have hnd : (callee.params.map Prod.fst).Nodup := nodup_of_allDistinct hdist
      have hndPref : ((callee.params.map fun q => (inlinePfx c1 ++ q.1, q.2)).map Prod.fst).Nodup := by
        rw [List.map_map]
        have : (Prod.fst ∘ fun q : String × Lower.Ty => (inlinePfx c1 ++ q.1, q.2)) =
            (inlinePfx c1 ++ ·) ∘ Prod.fst := rfl
        rw [this, ← List.map_map]
        exact hnd.map fun _ _ heq => string_append_left_inj heq
      refine hasTy_bindParams (inlinePfx c1) callee.params xs' Γ _ callee.result hxsTy ?_ ?_
      · intro p _
        cases hf : hasFreeVarList (inlinePfx c1 ++ p) xs' with
        | false => rfl
        | true =>
          have hfOrig := hxsVars.2.1 _ hf
          exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.1 _ hfOrig) hxsVars.1 p)
      · refine hasTy_prefixExpr (inlinePfx c1) (callee.params.map Prod.fst) htyCal fun x hfx => ?_
        have hxMem : x ∈ callee.params.map Prod.fst := hasFreeVar_of_hasTy htyCal x hfx
        refine ⟨hxMem, ?_⟩
        have hmemRev : inlinePfx c1 ++ x ∈
            ((callee.params.map fun q => (inlinePfx c1 ++ q.1, q.2)).reverse).map Prod.fst := by
          rw [List.map_reverse]; exact List.mem_reverse.mpr (by
            rw [List.map_map]; exact List.mem_map.mpr (by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hxMem; exact ⟨q, hq, rfl⟩))
        have hlookApp : (((callee.params.map fun q => (inlinePfx c1 ++ q.1, q.2)).reverse) ++ Γ).lookup
            (inlinePfx c1 ++ x) =
            ((callee.params.map fun q => (inlinePfx c1 ++ q.1, q.2)).reverse).lookup (inlinePfx c1 ++ x) :=
          lookup_append_of_mem_poly hmemRev
        rw [hlookApp, lookup_reverse_of_nodup hndPref, lookup_map_prefix]
termination_by structural _ e _ _ _ _ => e

theorem hasTyList_inlineCallsListM {F : Type} [Field F] [DecidableEq F]
    {world : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty} (c : Nat),
      ListNoPrefixGe c xs →
      HasTyList sigs enums Γ xs ts →
      HasTyList sigs enums Γ ((inlineCallsListM imap xs).run c).1 ts
  | _, _, _, _, _, .nil => .nil
  | _, x :: xs, _, c, hnp, .cons hd tl => by
    have hcl := inlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl x c).1
    have hnpH : ExprNoPrefixGe c x :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    have hnpT : ListNoPrefixGe ((inlineCallsM imap x).run c).2 xs :=
      (ListNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩)
    rw [inlineCallsListM_run_cons]
    exact .cons (hasTy_inlineCallsM hvalid c hnpH hd) (hasTyList_inlineCallsListM hvalid _ hnpT tl)
termination_by structural _ xs _ _ _ _ => xs

theorem hasTyArms_inlineCallsArmsM {F : Type} [Field F] [DecidableEq F]
    {world : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {Γ : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)} (c : Nat),
      ArmsNoPrefixGe c arms →
      HasTyArms sigs enums Γ ts arms tb →
      HasTyArms sigs enums Γ ts ((inlineCallsArmsM imap arms).run c).1 tb
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, (_, b) :: _, c, hnp, .cons hp hb tl => by
    have hcl := inlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl b c).1
    rw [inlineCallsArmsM_run_cons]
    exact .cons hp (hasTy_inlineCallsM hvalid c (exprNoPrefixGe_arm_body hnp) hb)
      (hasTyArms_inlineCallsArmsM hvalid _ ((armsNoPrefixGe_tail hnp).mono hle) tl)
termination_by structural _ _ _ arms _ _ _ => arms

end

mutual

/-- `NoLetShadow` preservation for `inlineCallsM`! -/
theorem noLetShadow_inlineCallsM {F : Type} [Field F] [DecidableEq F]
    {world : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {scope : List String} {e : Expr} (c : Nat),
      (∀ s ∈ scope, NoPrefixGe c s) →
      ExprNoPrefixGe c e →
      NoLetShadow scope e →
      NoLetShadow scope ((inlineCallsM imap e).run c).1
  | _, .literal _, _, _, _, _ | _, .var _, _, _, _, _ | _, .global _ _, _, _, _, _
  | _, .control _ _, _, _, _, _ => trivial
  | _, .tuple xs, c, hsc, hnp, hns => by rw [inlineCallsM_run_tuple]; exact noLetShadowList_inlineCallsListM hvalid c hsc hnp hns
  | _, .array xs, c, hsc, hnp, hns => by rw [inlineCallsM_run_array]; exact noLetShadowList_inlineCallsListM hvalid c hsc hnp hns
  | _, .construct _ _ _ xs, c, hsc, hnp, hns => by rw [inlineCallsM_run_construct]; exact noLetShadowList_inlineCallsListM hvalid c hsc hnp hns
  | _, .constructAs _ _ _ xs, c, hsc, hnp, hns => by rw [inlineCallsM_run_constructAs]; exact noLetShadowList_inlineCallsListM hvalid c hsc hnp hns
  | _, .record _ xs, c, hsc, hnp, hns => by rw [inlineCallsM_run_record]; exact noLetShadowList_inlineCallsListM hvalid c hsc hnp hns
  | _, .update _ xs, c, hsc, hnp, hns => by rw [inlineCallsM_run_update]; exact noLetShadowList_inlineCallsListM hvalid c hsc hnp hns
  | _, .builtin _ xs, c, hsc, hnp, hns => by rw [inlineCallsM_run_builtin]; exact noLetShadowList_inlineCallsListM hvalid c hsc hnp hns
  | _, .repeat x _, c, hsc, hnp, hns => by rw [inlineCallsM_run_repeat]; exact noLetShadow_inlineCallsM hvalid c hsc hnp hns
  | _, .index x _, c, hsc, hnp, hns => by rw [inlineCallsM_run_index]; exact noLetShadow_inlineCallsM hvalid c hsc hnp hns
  | _, .slice x _ _, c, hsc, hnp, hns => by rw [inlineCallsM_run_slice]; exact noLetShadow_inlineCallsM hvalid c hsc hnp hns
  | _, .member x _, c, hsc, hnp, hns => by rw [inlineCallsM_run_member]; exact noLetShadow_inlineCallsM hvalid c hsc hnp hns
  | _, .project x _, c, hsc, hnp, hns => by rw [inlineCallsM_run_project]; exact noLetShadow_inlineCallsM hvalid c hsc hnp hns
  | _, .store x, c, hsc, hnp, hns => by rw [inlineCallsM_run_store]; exact noLetShadow_inlineCallsM hvalid c hsc hnp hns
  | _, .load x, c, hsc, hnp, hns => by rw [inlineCallsM_run_load]; exact noLetShadow_inlineCallsM hvalid c hsc hnp hns
  | _, .hint _ x _, c, hsc, hnp, hns => by rw [inlineCallsM_run_hint]; exact noLetShadow_inlineCallsM hvalid c hsc hnp hns
  | _, .neg x, c, hsc, hnp, hns => by rw [inlineCallsM_run_neg]; exact noLetShadow_inlineCallsM hvalid c hsc hnp hns
  | scope, .binary _ l r, c, hsc, hnp, ⟨hdisj, hl, hr⟩ => by
    have hcl := inlineMapValid_closed hvalid
    have hlV := inlineCallsM_vars hcl l c
    have hrV := inlineCallsM_vars hcl r ((inlineCallsM imap l).run c).2
    have hnpL : ExprNoPrefixGe c l :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    have hnpR : ExprNoPrefixGe ((inlineCallsM imap l).run c).2 r :=
      (ExprNoPrefixGe.mono hlV.1
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩)
    rw [inlineCallsM_run_binary]
    refine ⟨fun v hv => ?_,
      noLetShadow_inlineCallsM hvalid c hsc hnpL hl,
      noLetShadow_inlineCallsM hvalid _ (fun s hs => (hsc s hs).mono hlV.1) hnpR hr⟩
    cases hrb : hasBoundVar v ((inlineCallsM imap r).run ((inlineCallsM imap l).run c).2).1 with
    | false => rfl
    | true =>
      rcases hlV.2.2 v hv with h1 | ⟨k1, u1, hk1, hk1', rfl⟩
      · rcases hrV.2.2 v hrb with h2 | ⟨k2, u2, hk2, _, rfl⟩
        · rw [hdisj v h1] at h2; cases h2
        · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnpL.2 _ h1) (Nat.le_trans hlV.1 hk2) u2)
      · rcases hrV.2.2 _ hrb with h2 | ⟨k2, u2, hk2, _, heq⟩
        · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.2 _ (by simp [hasBoundVar, h2])) hk1 u1)
        · obtain ⟨rfl, _⟩ := inlinePfx_inj heq; omega
  | scope, .letValue p x b, c, hsc, hnp, ⟨hp, hdisj, hx, hb⟩ => by
    have hcl := inlineMapValid_closed hvalid
    have hxV := inlineCallsM_vars hcl x c
    have hbV := inlineCallsM_vars hcl b ((inlineCallsM imap x).run c).2
    have hnpX := exprNoPrefixGe_letValue_rhs hnp
    have hnpB := (exprNoPrefixGe_letValue_body hnp).mono hxV.1
    rw [inlineCallsM_run_letValue]
    refine ⟨hp, fun v hv => ?_, noLetShadow_inlineCallsM hvalid c hsc hnpX hx,
      noLetShadow_inlineCallsM hvalid _ (fun s hs => ?_) hnpB hb⟩
    · refine ⟨fun hmem => ?_, ?_⟩
      · rcases hxV.2.2 v hv with h1 | ⟨k, u, hk, _, rfl⟩
        · exact (hdisj v h1).1 hmem
        · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.2 _ (by simp [hasBoundVar, hmem])) hk u)
      · cases hbb : hasBoundVar v ((inlineCallsM imap b).run ((inlineCallsM imap x).run c).2).1 with
        | false => rfl
        | true =>
          rcases hxV.2.2 v hv with h1 | ⟨k1, u1, hk1, hk1', rfl⟩
          · rcases hbV.2.2 v hbb with h2 | ⟨k2, u2, hk2, _, rfl⟩
            · rw [(hdisj v h1).2] at h2; cases h2
            · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnpX.2 _ h1) (Nat.le_trans hxV.1 hk2) u2)
          · rcases hbV.2.2 _ hbb with h2 | ⟨k2, u2, hk2, _, heq⟩
            · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.2 _ (by simp [hasBoundVar, h2])) hk1 u1)
            · obtain ⟨rfl, _⟩ := inlinePfx_inj heq; omega
    · rcases List.mem_append.mp hs with h1 | h2
      · exact (hnp.2 s (by simp [hasBoundVar, h1])).mono hxV.1
      · exact (hsc s h2).mono hxV.1
  | scope, .matchValue s arms, c, hsc, hnp, ⟨hs, harms⟩ => by
    have hcl := inlineMapValid_closed hvalid
    have hsV := inlineCallsM_vars hcl s c
    rw [inlineCallsM_run_matchValue]
    exact ⟨noLetShadow_inlineCallsM hvalid c hsc (exprNoPrefixGe_matchValue_scrut hnp) hs,
      noLetShadowArms_inlineCallsArmsM hvalid _ (fun x hx => (hsc x hx).mono hsV.1)
        ((armsNoPrefixGe_matchValue hnp).mono hsV.1) harms⟩
  | scope, .call nm targs xs, c, hsc, hnp, hns => by
    have hcl := inlineMapValid_closed hvalid
    have hxsV := inlineCallsListM_vars hcl xs c
    have hnsXs := noLetShadowList_inlineCallsListM hvalid c hsc hnp hns
    have hnpXs' := listNoPrefixGe_inlineCallsListM hcl hnp
    rcases inlineCallsM_run_call_cases imap nm targs xs c with hno | ⟨callee, _, hl, hlen, hres⟩
    · rw [hno]; exact hnsXs
    · rw [hres]
      obtain ⟨_, _, _, _, hdist, _, _, _, hnsCal, _, _⟩ := hvalid.mem nm callee hl
      let c1 := ((inlineCallsListM imap xs).run c).2
      let xs' := ((inlineCallsListM imap xs).run c).1
      refine noLetShadow_bindParams (inlinePfx c1) (callee.params.map Prod.fst) xs'
        (prefixExpr (inlinePfx c1) (callee.params.map Prod.fst) callee.body) scope
        (by simp [xs', hlen]) (nodup_of_allDistinct hdist) hnsXs ?_ ?_ ?_
      · intro s hs p _
        exact ne_inlinePfx_of_noPrefixGe ((hsc s hs).mono hxsV.1) (Nat.le_refl c1) p
      · intro v hv
        refine ⟨fun p _ => ne_inlinePfx_of_noPrefixGe (hnpXs'.2 v hv) (Nat.le_refl c1) p, ?_⟩
        cases hrb : hasBoundVar v (prefixExpr (inlinePfx c1) (callee.params.map Prod.fst) callee.body) with
        | false => rfl
        | true =>
          obtain ⟨u, rfl, _⟩ := hasBoundVar_prefixExpr (inlinePfx c1) _ callee.body v hrb
          exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnpXs'.2 _ hv) (Nat.le_refl c1) u)
      · exact noLetShadow_prefixExpr (inlinePfx c1) scope (callee.params.map Prod.fst) hnsCal
          (fun u _ hmem => absurd rfl (ne_inlinePfx_of_noPrefixGe ((hsc _ hmem).mono hxsV.1) (Nat.le_refl c1) u))
termination_by structural _ e _ _ _ _ => e

theorem noLetShadowList_inlineCallsListM {F : Type} [Field F] [DecidableEq F]
    {world : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {scope : List String} {xs : List Expr} (c : Nat),
      (∀ s ∈ scope, NoPrefixGe c s) →
      ListNoPrefixGe c xs →
      NoLetShadowList scope xs →
      NoLetShadowList scope ((inlineCallsListM imap xs).run c).1
  | _, [], _, _, _, _ => trivial
  | scope, x :: xs, c, hsc, hnp, ⟨hdisj, hx, hxs⟩ => by
    have hcl := inlineMapValid_closed hvalid
    have hxV := inlineCallsM_vars hcl x c
    have hxsV := inlineCallsListM_vars hcl xs ((inlineCallsM imap x).run c).2
    have hnpX : ExprNoPrefixGe c x :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    have hnpXs : ListNoPrefixGe ((inlineCallsM imap x).run c).2 xs :=
      (ListNoPrefixGe.mono hxV.1
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩)
    rw [inlineCallsListM_run_cons]
    refine ⟨fun v hv => ?_,
      noLetShadow_inlineCallsM hvalid c hsc hnpX hx,
      noLetShadowList_inlineCallsListM hvalid _ (fun s hs => (hsc s hs).mono hxV.1) hnpXs hxs⟩
    cases hrb : hasBoundVarList v ((inlineCallsListM imap xs).run ((inlineCallsM imap x).run c).2).1 with
    | false => rfl
    | true =>
      rcases hxV.2.2 v hv with h1 | ⟨k1, u1, hk1, hk1', rfl⟩
      · rcases hxsV.2.2 v hrb with h2 | ⟨k2, u2, hk2, _, rfl⟩
        · rw [hdisj v h1] at h2; cases h2
        · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnpX.2 _ h1) (Nat.le_trans hxV.1 hk2) u2)
      · rcases hxsV.2.2 _ hrb with h2 | ⟨k2, u2, hk2, _, heq⟩
        · exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.2 _ (by simp [hasBoundVarList, h2])) hk1 u1)
        · obtain ⟨rfl, _⟩ := inlinePfx_inj heq; omega
termination_by structural _ xs _ _ _ _ => xs

theorem noLetShadowArms_inlineCallsArmsM {F : Type} [Field F] [DecidableEq F]
    {world : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {scope : List String} {arms : List (Pat × Expr)} (c : Nat),
      (∀ s ∈ scope, NoPrefixGe c s) →
      ArmsNoPrefixGe c arms →
      NoLetShadowArms scope arms →
      NoLetShadowArms scope ((inlineCallsArmsM imap arms).run c).1
  | _, [], _, _, _, _ => trivial
  | scope, (p, b) :: rest, c, hsc, hnp, ⟨hp, hb, hrest⟩ => by
    have hcl := inlineMapValid_closed hvalid
    have hbV := inlineCallsM_vars hcl b c
    rw [inlineCallsArmsM_run_cons]
    refine ⟨hp, noLetShadow_inlineCallsM hvalid c (fun s hs => ?_) (exprNoPrefixGe_arm_body hnp) hb,
      noLetShadowArms_inlineCallsArmsM hvalid _ (fun s hs => (hsc s hs).mono hbV.1)
        ((armsNoPrefixGe_tail hnp).mono hbV.1) hrest⟩
    rcases List.mem_append.mp hs with h1 | h2
    · exact hnp.2 s (by simp [hasBoundVarArms, h1])
    · exact hsc s h2
termination_by structural _ arms _ _ _ _ => arms

end

mutual

/-- `literalsBounded` and `noInlinableInBoundedCalls` preservation for `inlineCallsM`! -/
theorem literalsBounded_inlineCallsM {F : Type} [Field F] [DecidableEq F]
    {world : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {e : Expr} (c : Nat),
      literalsBounded e = true →
      noInlinableInBoundedCalls e = true →
      literalsBounded ((inlineCallsM imap e).run c).1 = true ∧
      noInlinableInBoundedCalls ((inlineCallsM imap e).run c).1 = true
  | .literal _, _, _, _ | .var _, _, _, _ | .global _ _, _, _, _ => ⟨rfl, rfl⟩
  | .control _ _, _, hlb, hni => ⟨hlb, hni⟩
  | .tuple xs, c, hlb, hni => by rw [inlineCallsM_run_tuple]; exact literalsBoundedList_inlineCallsListM hvalid c hlb hni
  | .array xs, c, hlb, hni => by rw [inlineCallsM_run_array]; exact literalsBoundedList_inlineCallsListM hvalid c hlb hni
  | .construct _ _ _ xs, c, hlb, hni => by rw [inlineCallsM_run_construct]; exact literalsBoundedList_inlineCallsListM hvalid c hlb hni
  | .constructAs _ _ _ xs, c, hlb, hni => by rw [inlineCallsM_run_constructAs]; exact literalsBoundedList_inlineCallsListM hvalid c hlb hni
  | .record _ xs, c, hlb, hni => by rw [inlineCallsM_run_record]; exact literalsBoundedList_inlineCallsListM hvalid c hlb hni
  | .update _ xs, c, hlb, hni => by rw [inlineCallsM_run_update]; exact literalsBoundedList_inlineCallsListM hvalid c hlb hni
  | .builtin _ xs, c, hlb, hni => by rw [inlineCallsM_run_builtin]; exact literalsBoundedList_inlineCallsListM hvalid c hlb hni
  | .repeat x _, c, hlb, hni => by rw [inlineCallsM_run_repeat]; exact literalsBounded_inlineCallsM hvalid c (e := x) hlb hni
  | .index x _, c, hlb, hni => by rw [inlineCallsM_run_index]; exact literalsBounded_inlineCallsM hvalid c (e := x) hlb hni
  | .slice x _ _, c, hlb, hni => by rw [inlineCallsM_run_slice]; exact literalsBounded_inlineCallsM hvalid c (e := x) hlb hni
  | .member x _, c, hlb, hni => by rw [inlineCallsM_run_member]; exact literalsBounded_inlineCallsM hvalid c (e := x) hlb hni
  | .project x _, c, hlb, hni => by rw [inlineCallsM_run_project]; exact literalsBounded_inlineCallsM hvalid c (e := x) hlb hni
  | .store x, c, hlb, hni => by rw [inlineCallsM_run_store]; exact literalsBounded_inlineCallsM hvalid c (e := x) hlb hni
  | .load x, c, hlb, hni => by rw [inlineCallsM_run_load]; exact literalsBounded_inlineCallsM hvalid c (e := x) hlb hni
  | .hint _ x _, c, hlb, hni => by rw [inlineCallsM_run_hint]; exact literalsBounded_inlineCallsM hvalid c (e := x) hlb hni
  | .neg x, c, hlb, hni => by rw [inlineCallsM_run_neg]; exact literalsBounded_inlineCallsM hvalid c (e := x) hlb hni
  | .binary _ l r, c, hlb, hni => by
    simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true] at hlb hni
    rw [inlineCallsM_run_binary]
    have hl := literalsBounded_inlineCallsM hvalid c hlb.1 hni.1
    have hr := literalsBounded_inlineCallsM hvalid ((inlineCallsM imap l).run c).2 hlb.2 hni.2
    simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true]
    exact ⟨⟨hl.1, hr.1⟩, ⟨hl.2, hr.2⟩⟩
  | .letValue _ v b, c, hlb, hni => by
    simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true] at hlb hni
    rw [inlineCallsM_run_letValue]
    have hv := literalsBounded_inlineCallsM hvalid c hlb.1 hni.1
    have hb := literalsBounded_inlineCallsM hvalid ((inlineCallsM imap v).run c).2 hlb.2 hni.2
    simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true]
    exact ⟨⟨hv.1, hb.1⟩, ⟨hv.2, hb.2⟩⟩
  | .matchValue s arms, c, hlb, hni => by
    simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true] at hlb hni
    rw [inlineCallsM_run_matchValue]
    have hs := literalsBounded_inlineCallsM hvalid c hlb.1 hni.1
    have ha := literalsBoundedArms_inlineCallsArmsM hvalid ((inlineCallsM imap s).run c).2 hlb.2 hni.2
    simp only [literalsBounded, noInlinableInBoundedCalls, Bool.and_eq_true]
    exact ⟨⟨hs.1, ha.1⟩, ⟨hs.2, ha.2⟩⟩
  | .call nm targs xs, c, hlb, hni => by
    have hnames : ∀ nm' cal, imap.lookup nm' = some cal → (nm'.startsWith "f" || nm'.startsWith "j") = true :=
      fun nm' cal hl => (hvalid.mem nm' cal hl).2.2.1
    have hxs := literalsBoundedList_inlineCallsListM hvalid c (literalsBounded_call_args hlb)
      (noInlinableInBoundedCalls_call_args hni)
    cases targs with
    | none => rw [inlineCallsM_run_call_none]; exact hxs
    | some ts =>
      cases ts with
      | cons _ _ => rw [inlineCallsM_run_call_cons]; exact hxs
      | nil =>
        cases hl : imap.lookup nm with
        | some callee =>
          by_cases hlen : callee.params.length = ((inlineCallsListM imap xs).run c).1.length
          · rw [inlineCallsM_run_call_inline imap nm xs c callee hl hlen]
            obtain ⟨_, _, _, _, _, _, _, _, _, hlbCal, hniCal⟩ := hvalid.mem nm callee hl
            refine ⟨literalsBounded_bindParams _ _ _ _ (by simp [hlen]) hxs.1
                (by rw [literalsBounded_prefixExpr]; exact hlbCal),
              noInlinableInBoundedCalls_bindParams _ _ _ _ (by simp [hlen]) hxs.2
                (by rw [noInlinableInBoundedCalls_prefixExpr]; exact hniCal)⟩
          · rw [inlineCallsM_run_call_len_ne imap nm xs c callee hl hlen]
            cases xs with
            | nil => exact ⟨rfl, rfl⟩
            | cons x rest =>
              cases rest with
              | cons y rest2 => exact hxs
              | nil =>
                have hnotB : (nm == "u32_of_field" || nm == "Prog::u32_of_field" || nm == "UInt32::from_field") = false := by
                  have hst := hnames nm callee hl
                  have h1 : (nm == "u32_of_field") = false := by
                    cases hc : (nm == "u32_of_field"); · rfl
                    simp only [beq_iff_eq] at hc; subst hc; simp at hst
                  have h2 : (nm == "Prog::u32_of_field") = false := by
                    cases hc : (nm == "Prog::u32_of_field"); · rfl
                    simp only [beq_iff_eq] at hc; subst hc; simp at hst
                  have h3 : (nm == "UInt32::from_field") = false := by
                    cases hc : (nm == "UInt32::from_field"); · rfl
                    simp only [beq_iff_eq] at hc; subst hc; simp at hst
                  simp [h1, h2, h3]
                simp only [Bool.or_eq_false_iff] at hnotB
                have hx1 := literalsBounded_inlineCallsM hvalid c
                  (by simpa [literalsBounded, hnotB.1.1, hnotB.1.2, hnotB.2] using hlb)
                  (by simpa [noInlinableInBoundedCalls, hnotB.1.1, hnotB.1.2, hnotB.2] using hni)
                rw [inlineCallsListM_run_cons, inlineCallsListM_run_nil]
                simpa [literalsBounded, noInlinableInBoundedCalls, hnotB.1.1, hnotB.1.2, hnotB.2] using hx1
        | none =>
          rw [inlineCallsM_run_call_lookup_none imap nm xs c hl]
          cases xs with
          | nil => exact ⟨rfl, rfl⟩
          | cons x rest =>
            cases rest with
            | cons y rest2 => exact hxs
            | nil =>
              rw [inlineCallsListM_run_cons, inlineCallsListM_run_nil]
              cases h1 : (nm == "u32_of_field" || nm == "Prog::u32_of_field") with
              | true =>
                have hniX : noInlinableCalls x = true := by
                  simpa [noInlinableInBoundedCalls, h1] using hni
                rw [inlineCallsM_of_noInlinableCalls hnames c hniX]
                exact ⟨hlb, hni⟩
              | false =>
                cases h2 : (nm == "UInt32::from_field") with
                | true =>
                  have hniX : noInlinableCalls x = true := by
                    simpa [noInlinableInBoundedCalls, h1, h2] using hni
                  rw [inlineCallsM_of_noInlinableCalls hnames c hniX]
                  exact ⟨hlb, hni⟩
                | false =>
                  have hlbX : literalsBounded x = true := by
                    simpa [literalsBounded, h1, h2] using hlb
                  have hniX : noInlinableInBoundedCalls x = true := by
                    simpa [noInlinableInBoundedCalls, h1, h2] using hni
                  have hx' := literalsBounded_inlineCallsM hvalid c hlbX hniX
                  simpa [literalsBounded, noInlinableInBoundedCalls, h1, h2] using hx'
termination_by structural e _ _ _ => e

theorem literalsBoundedList_inlineCallsListM {F : Type} [Field F] [DecidableEq F]
    {world : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {xs : List Expr} (c : Nat),
      literalsBoundedList xs = true →
      noInlinableInBoundedCallsList xs = true →
      literalsBoundedList ((inlineCallsListM imap xs).run c).1 = true ∧
      noInlinableInBoundedCallsList ((inlineCallsListM imap xs).run c).1 = true
  | [], _, _, _ => ⟨rfl, rfl⟩
  | x :: xs, c, hlb, hni => by
    simp only [literalsBoundedList, noInlinableInBoundedCallsList, Bool.and_eq_true] at hlb hni
    rw [inlineCallsListM_run_cons]
    have hx := literalsBounded_inlineCallsM hvalid c hlb.1 hni.1
    have hxs := literalsBoundedList_inlineCallsListM hvalid ((inlineCallsM imap x).run c).2 hlb.2 hni.2
    simp only [literalsBoundedList, noInlinableInBoundedCallsList, Bool.and_eq_true]
    exact ⟨⟨hx.1, hxs.1⟩, ⟨hx.2, hxs.2⟩⟩
termination_by structural xs _ _ _ => xs

theorem literalsBoundedArms_inlineCallsArmsM {F : Type} [Field F] [DecidableEq F]
    {world : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {arms : List (Pat × Expr)} (c : Nat),
      literalsBoundedArms arms = true →
      noInlinableInBoundedCallsArms arms = true →
      literalsBoundedArms ((inlineCallsArmsM imap arms).run c).1 = true ∧
      noInlinableInBoundedCallsArms ((inlineCallsArmsM imap arms).run c).1 = true
  | [], _, _, _ => ⟨rfl, rfl⟩
  | (p, b) :: rest, c, hlb, hni => by
    simp only [literalsBoundedArms, noInlinableInBoundedCallsArms, Bool.and_eq_true] at hlb hni
    rw [inlineCallsArmsM_run_cons]
    have hb := literalsBounded_inlineCallsM hvalid c hlb.1 hni.1
    have hr := literalsBoundedArms_inlineCallsArmsM hvalid ((inlineCallsM imap b).run c).2 hlb.2 hni.2
    simp only [literalsBoundedArms, noInlinableInBoundedCallsArms, Bool.and_eq_true]
    exact ⟨⟨hb.1, hr.1⟩, ⟨hb.2, hr.2⟩⟩
termination_by structural arms _ _ _ => arms

end

section InlineCallsEval

variable {F : Type} [Field F] [DecidableEq F]

private theorem inlineCallsM_counter_le_uncond (imap : List (String × Fn)) :
    ∀ (e : Expr) (c : Nat), c ≤ ((inlineCallsM imap e).run c).2
  | .literal _, c | .var _, c | .global _ _, c | .control _ _, c => Nat.le_refl c
  | .tuple xs, c => by rw [inlineCallsM_run_tuple]; exact inlineCallsListM_counter_le_uncond imap xs c
  | .array xs, c => by rw [inlineCallsM_run_array]; exact inlineCallsListM_counter_le_uncond imap xs c
  | .construct _ _ _ xs, c => by rw [inlineCallsM_run_construct]; exact inlineCallsListM_counter_le_uncond imap xs c
  | .constructAs _ _ _ xs, c => by rw [inlineCallsM_run_constructAs]; exact inlineCallsListM_counter_le_uncond imap xs c
  | .record _ xs, c => by rw [inlineCallsM_run_record]; exact inlineCallsListM_counter_le_uncond imap xs c
  | .update _ xs, c => by rw [inlineCallsM_run_update]; exact inlineCallsListM_counter_le_uncond imap xs c
  | .builtin _ xs, c => by rw [inlineCallsM_run_builtin]; exact inlineCallsListM_counter_le_uncond imap xs c
  | .repeat x _, c => by rw [inlineCallsM_run_repeat]; exact inlineCallsM_counter_le_uncond imap x c
  | .index x _, c => by rw [inlineCallsM_run_index]; exact inlineCallsM_counter_le_uncond imap x c
  | .slice x _ _, c => by rw [inlineCallsM_run_slice]; exact inlineCallsM_counter_le_uncond imap x c
  | .member x _, c => by rw [inlineCallsM_run_member]; exact inlineCallsM_counter_le_uncond imap x c
  | .project x _, c => by rw [inlineCallsM_run_project]; exact inlineCallsM_counter_le_uncond imap x c
  | .store x, c => by rw [inlineCallsM_run_store]; exact inlineCallsM_counter_le_uncond imap x c
  | .load x, c => by rw [inlineCallsM_run_load]; exact inlineCallsM_counter_le_uncond imap x c
  | .hint _ x _, c => by rw [inlineCallsM_run_hint]; exact inlineCallsM_counter_le_uncond imap x c
  | .neg x, c => by rw [inlineCallsM_run_neg]; exact inlineCallsM_counter_le_uncond imap x c
  | .binary _ l r, c => by
    rw [inlineCallsM_run_binary]
    exact Nat.le_trans (inlineCallsM_counter_le_uncond imap l c) (inlineCallsM_counter_le_uncond imap r _)
  | .letValue _ v b, c => by
    rw [inlineCallsM_run_letValue]
    exact Nat.le_trans (inlineCallsM_counter_le_uncond imap v c) (inlineCallsM_counter_le_uncond imap b _)
  | .matchValue s arms, c => by
    rw [inlineCallsM_run_matchValue]
    exact Nat.le_trans (inlineCallsM_counter_le_uncond imap s c) (inlineCallsArmsM_counter_le_uncond imap arms _)
  | .call nm targs xs, c => by
    have h1 := inlineCallsListM_counter_le_uncond imap xs c
    rcases inlineCallsM_run_call_cases imap nm targs xs c with hno | ⟨_, _, _, _, hres⟩
    · rw [hno]; exact h1
    · rw [hres]; exact Nat.le_trans h1 (Nat.le_succ _)
where
  inlineCallsListM_counter_le_uncond (imap : List (String × Fn)) :
      ∀ (xs : List Expr) (c : Nat), c ≤ ((inlineCallsListM imap xs).run c).2
    | [], c => Nat.le_refl c
    | x :: xs, c => by
      rw [inlineCallsListM_run_cons]
      exact Nat.le_trans (inlineCallsM_counter_le_uncond imap x c) (inlineCallsListM_counter_le_uncond imap xs _)
  inlineCallsArmsM_counter_le_uncond (imap : List (String × Fn)) :
      ∀ (arms : List (Pat × Expr)) (c : Nat), c ≤ ((inlineCallsArmsM imap arms).run c).2
    | [], c => Nat.le_refl c
    | (_, b) :: rest, c => by
      rw [inlineCallsArmsM_run_cons]
      exact Nat.le_trans (inlineCallsM_counter_le_uncond imap b c) (inlineCallsArmsM_counter_le_uncond imap rest _)

private theorem selectArm_inlineCallsArmsM {world : World F} {h : Heap F}
    {imap : List (String × Fn)} :
    ∀ {arms : List (Pat × Expr)} (c : Nat) {v : SourceValue F} {bs : Environment F Nat}
      {branch' : Aiur.Generic.Expr F},
      SourceSemantics.selectArm world [] h v
          (((inlineCallsArmsM imap arms).run c).1.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
        .ok (some (bs, branch')) →
      ∃ p b c_b, (p, b) ∈ arms ∧ c ≤ c_b ∧
        branch' = qualifyExprF F ((inlineCallsM imap b).run c_b).1 ∧
        world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) ∧
        SourceSemantics.selectArm world [] h v
          (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some (bs, qualifyExprF F b))
  | [], _, _, _, _, hsel => by simp [inlineCallsArmsM, StateT.run, pure, StateT.pure, SourceSemantics.selectArm, Except.pure] at hsel
  | (p, b) :: rest, c, v, bs, branch', hsel => by
    rw [inlineCallsArmsM_run_cons] at hsel
    simp only [List.map_cons, SourceSemantics.selectArm] at hsel ⊢
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error err => simp [hm, bind, Except.bind] at hsel
    | ok opt =>
      cases opt with
      | none =>
        simp only [hm, bind, Except.bind] at hsel ⊢
        obtain ⟨p0, b0, cb, hmem, hle, hbr, hm0, hsel0⟩ :=
          selectArm_inlineCallsArmsM (c := ((inlineCallsM imap b).run c).2) hsel
        exact ⟨p0, b0, cb, List.mem_cons_of_mem _ hmem,
          Nat.le_trans (inlineCallsM_counter_le_uncond imap b c) hle, hbr, hm0, hsel0⟩
      | some bs0 =>
        simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
          Prod.mk.injEq] at hsel ⊢
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, c, List.mem_cons_self, Nat.le_refl c, rfl, hm, ⟨rfl, rfl⟩⟩

mutual

/-- **Stage 5 (`inlineCallsM`) Backward Soundness:**
Any `EvalExpr` derivation on `(inlineCallsM imap e).run c` lifts backward to `EvalExpr` on `e`
in the same world (constructing the original `EvalFn` derivations for all inlined calls)! -/
theorem evalExpr_inlineCallsM_backward {world : World F} {sigs : FnSigs}
    {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {e : Expr} {t : Lower.Ty} (c : Nat)
      {h h' : Heap F} {r : SourceValue F},
      ExprNoPrefixGe c e →
      HasTy sigs enums Γ e t →
      EvalExpr world [] locals (qualifyExprF F ((inlineCallsM imap e).run c).1) h r h' →
      EvalExpr world [] locals (qualifyExprF F e) h r h'
  | _, _, _, _, _, _, _, _, _, .literal, ev => ev
  | _, _, _, _, _, _, _, _, _, .var _, ev => ev
  | _, _, _, _, c, _, _, _, hnp, .tuple items, ev => by
    rw [inlineCallsM_run_tuple] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgs_inlineCallsListM_backward hvalid c hnp items evs)
  | _, _, _, _, c, _, _, _, hnp, .array _ items, ev => by
    rw [inlineCallsM_run_array] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgs_inlineCallsListM_backward hvalid c hnp items evs)
  | _, _, _, _, c, _, _, _, hnp, .repeat hx, ev => by
    rw [inlineCallsM_run_repeat] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExpr_inlineCallsM_backward hvalid c hnp hx item)
  | _, _, _, _, c, _, _, _, hnp, .index hx, ev => by
    rw [inlineCallsM_run_index] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExpr_inlineCallsM_backward hvalid c hnp hx item) hp
  | _, _, _, _, c, _, _, _, hnp, .project hx _, ev => by
    rw [inlineCallsM_run_project] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExpr_inlineCallsM_backward hvalid c hnp hx item) hp
  | _, _, _, _, c, _, _, _, hnp, .slice _ hx, ev => by
    rw [inlineCallsM_run_slice] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExpr_inlineCallsM_backward hvalid c hnp hx item) hs
  | _, _, _, _, c, _, _, _, hnp, .construct _ _ _ _ _ items, ev => by
    rw [inlineCallsM_run_construct] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgs_inlineCallsListM_backward hvalid c hnp items evs)
  | _, _, _, _, c, _, _, _, hnp, .builtin items, ev => by
    rw [inlineCallsM_run_builtin] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgs_inlineCallsListM_backward hvalid c hnp items evs) ha
  | _, _, _, _, c, _, _, _, hnp, .store hx, ev => by
    rw [inlineCallsM_run_store] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExpr_inlineCallsM_backward hvalid c hnp hx item)
  | _, _, _, _, c, _, _, _, hnp, .load hx, ev => by
    rw [inlineCallsM_run_load] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExpr_inlineCallsM_backward hvalid c hnp hx item) hl
  | _, _, .hint _ x _, _, c, _, _, _, hnp, .hint _ hx, ev => by
    rw [inlineCallsM_run_hint] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExpr_inlineCallsM_backward hvalid c (e := x) hnp hx item) ht
  | _, _, _, _, c, _, _, _, hnp, .neg hx, ev => by
    rw [inlineCallsM_run_neg] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExpr_inlineCallsM_backward hvalid c hnp hx item) hop
  | _, _, .binary _ l r, _, c, _, _, _, hnp, .binary hl hr, ev => by
    have hcl := inlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl l c).1
    have hnpL : ExprNoPrefixGe c l :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    have hnpR : ExprNoPrefixGe ((inlineCallsM imap l).run c).2 r :=
      (ExprNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩)
    rw [inlineCallsM_run_binary] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      exact .binary
        (evalExpr_inlineCallsM_backward hvalid c hnpL hl evL)
        (evalExpr_inlineCallsM_backward hvalid _ hnpR hr evR) hop
  | _, _, .letValue _ v _, _, c, _, _, _, hnp, .letValue hx _ hb, ev => by
    have hcl := inlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl v c).1
    rw [inlineCallsM_run_letValue] at ev
    rw [qualifyExprF_letValue] at ev ⊢
    cases ev with | letValue evX hm evB =>
      exact .letValue
        (evalExpr_inlineCallsM_backward hvalid c (exprNoPrefixGe_letValue_rhs hnp) hx evX)
        hm
        (evalExpr_inlineCallsM_backward hvalid _ ((exprNoPrefixGe_letValue_body hnp).mono hle) hb evB)
  | _, _, .matchValue s _, _, c, _, _, _, hnp, .matchValue hs harms, ev => by
    have hcl := inlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl s c).1
    rw [inlineCallsM_run_matchValue] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS hsel evB =>
      have evSOrig := evalExpr_inlineCallsM_backward hvalid c (exprNoPrefixGe_matchValue_scrut hnp) hs evS
      rw [map_qualifyArmsF] at hsel
      obtain ⟨p, b, cb, hmem, hleCb, rfl, _, hselOrig⟩ :=
        selectArm_inlineCallsArmsM (c := ((inlineCallsM imap s).run c).2) hsel
      obtain ⟨_, _, hb⟩ := harms.mem hmem
      have hnpB := (armsNoPrefixGe_mem (armsNoPrefixGe_matchValue hnp) hmem).mono (Nat.le_trans hle hleCb)
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evSOrig hselOrig (evalExpr_inlineCallsM_backward hvalid cb hnpB hb evB)
  | Γ, locals, .call nm (some []) xs, t, c, h, h', r, hnp, .call hsig items, ev => by
    have hcl := inlineMapValid_closed hvalid
    have hxsV := inlineCallsListM_vars hcl xs c
    have hxsTy := hasTyList_inlineCallsListM hvalid c hnp items
    rcases inlineCallsM_run_call_cases imap nm (some []) xs c with hno | ⟨callee, _, hl, hlen, hres⟩
    · rw [hno] at ev
      rw [qualifyExprF_call] at ev ⊢
      cases ev with | call evs hfn =>
        exact .call (evalArgs_inlineCallsListM_backward hvalid c hnp items evs) hfn
    · rw [hres] at ev
      obtain ⟨_, _, _, hnoCol, hdist, _, hprovCal, htyCal, _, _, _⟩ := hvalid.mem nm callee hl
      let c1 := ((inlineCallsListM imap xs).run c).2
      let xs' := ((inlineCallsListM imap xs).run c).1
      let pNames := callee.params.map Prod.fst
      have hlen' : pNames.length = xs'.length := by simp [pNames, xs', hlen]
      have hnf : ∀ p ∈ pNames, hasFreeVarList (inlinePfx c1 ++ p) xs' = false := by
        intro p _
        cases hf : hasFreeVarList (inlinePfx c1 ++ p) xs' with
        | false => rfl
        | true =>
          exact absurd rfl (ne_inlinePfx_of_noPrefixGe (hnp.1 _ (hxsV.2.1 _ hf)) hxsV.1 p)
      obtain ⟨vs, hm, hlenVs, evArgs', evBodyPref⟩ :=
        evalExpr_bindParams_inv (inlinePfx c1) pNames xs'
          (prefixExpr (inlinePfx c1) pNames callee.body) hlen' hxsTy.isClean hnf ev
      have evArgsOrig := evalArgs_inlineCallsListM_backward hvalid c hnp items evArgs'
      have hnd : pNames.Nodup := nodup_of_allDistinct hdist
      have hndPref : ((pNames.map (inlinePfx c1 ++ ·)).zip vs |>.map Prod.fst).Nodup := by
        have hmapEq : ((pNames.map (inlinePfx c1 ++ ·)).zip vs).map Prod.fst = pNames.map (inlinePfx c1 ++ ·) :=
          List.map_fst_zip (by simp [hlen', hlenVs])
        rw [hmapEq]
        exact hnd.map fun _ _ heq => string_append_left_inj heq
      have evBodyOrig : EvalExpr world [] (pNames.zip vs) (qualifyExprF F callee.body) hm r h' := by
        refine evalExpr_prefixExpr_backward (inlinePfx c1) pNames htyCal.isClean (fun x hfx => ?_) evBodyPref
        have hxMem : x ∈ pNames := hasFreeVar_of_hasTy htyCal x hfx
        refine ⟨hxMem, ?_⟩
        have hmemRev : inlinePfx c1 ++ x ∈
            (((pNames.map (inlinePfx c1 ++ ·)).zip vs).reverse).map Prod.fst := by
          rw [List.map_reverse]
          refine List.mem_reverse.mpr ?_
          rw [List.map_fst_zip (by simp [hlen', hlenVs])]
          exact List.mem_map.mpr ⟨x, hxMem, rfl⟩
        have hfindApp : ((((pNames.map (inlinePfx c1 ++ ·)).zip vs).reverse ++ locals).find?
            (·.1 == inlinePfx c1 ++ x)) =
            (((pNames.map (inlinePfx c1 ++ ·)).zip vs).reverse).find? (·.1 == inlinePfx c1 ++ x) :=
          find?_append_of_mem_poly hmemRev
        rw [hfindApp, find?_reverse_of_nodup hndPref]
        have hzipMap : (pNames.map (inlinePfx c1 ++ ·)).zip vs =
            (pNames.zip vs).map (fun q => (inlinePfx c1 ++ q.1, q.2)) := by
          clear hmemRev hfindApp hndPref hnd hlen' hlenVs evArgs' evBodyPref evArgsOrig
          induction pNames generalizing vs with
          | nil => cases vs <;> rfl
          | cons p ps ih =>
            cases vs with
            | nil => rfl
            | cons v vs' => simp [ih]
        rw [hzipMap]
        have hfindPref : ∀ (l : List (String × SourceValue F)),
            ((l.map fun q => (inlinePfx c1 ++ q.1, q.2)).find? (·.1 == inlinePfx c1 ++ x)).map Prod.snd =
            (l.find? (·.1 == x)).map Prod.snd := by
          intro l; induction l with
          | nil => rfl
          | cons hd tl ih =>
            rcases hd with ⟨k, v⟩
            simp only [List.map_cons, List.find?_cons]
            by_cases hkx : k = x
            · subst hkx; simp
            · have hne : inlinePfx c1 ++ k ≠ inlinePfx c1 ++ x := fun heq => hkx (string_append_left_inj heq)
              simp only [beq_false_of_ne hkx, beq_false_of_ne hne]; exact ih
        exact (hfindPref (pNames.zip vs)).symm
      have hq : qualifyName nm = qualified nm := by simp [qualifyName, hnoCol]
      rw [qualifyExprF_call]
      refine .call evArgsOrig ?_
      rw [hq]
      have hfn : EvalFn world (qualified nm) vs hm r h' :=
        .intro (hprovCal vs (by rw [hlenVs, ← hlen'])) evBodyOrig
      simpa [instanceName, Instance.symbol] using hfn
termination_by _ _ e _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals try simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgs_inlineCallsListM_backward {world : World F} {sigs : FnSigs}
    {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {xs : List Expr} {ts : List Lower.Ty} (c : Nat)
      {h h' : Heap F} {vs : List (SourceValue F)},
      ListNoPrefixGe c xs →
      HasTyList sigs enums Γ xs ts →
      EvalArgs world [] locals (((inlineCallsListM imap xs).run c).1.map (qualifyExprF F)) h vs h' →
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, .nil, ev => by cases ev; exact .nil
  | _, _, x :: xs, _, c, _, _, _, hnp, .cons hd tl, ev => by
    have hcl := inlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl x c).1
    have hnpH : ExprNoPrefixGe c x :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    have hnpT : ListNoPrefixGe ((inlineCallsM imap x).run c).2 xs :=
      (ListNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩)
    rw [inlineCallsListM_run_cons] at ev
    simp only [List.map_cons] at ev ⊢
    cases ev with | cons evH evT =>
      exact .cons (evalExpr_inlineCallsM_backward hvalid c hnpH hd evH)
        (evalArgs_inlineCallsListM_backward hvalid _ hnpT tl evT)
termination_by _ _ xs _ _ _ _ _ _ _ _ => sizeOf xs

end

end InlineCallsEval

end InlineCallsProof


end IxCC.AiurBackend.InlineFuseProof
