import IxCCAiur.WorldTransform
import IxCCAiur.TypedGadgets
import IxCCAiur.Peephole
import Batteries.Tactic.OpenPrivate

set_option linter.unusedTactic false

/-! # Certified Backward Simulation for `IxCCAiur.InlineFuse`

Proves complete, end-to-end backward simulation from
`Aiur.Generic.SourceSemantics.{EvalExpr, EvalFn}` on programs optimized by
`IxCC.AiurBackend.InlineFuse.optimizeFns` + `pruneUnreachable` back to the
unoptimized `TypedLower` program:

1. **World infrastructure & `pruneUnreachable` soundness** (`evalFn_of_worldSub`,
   `overlayWorld`, `pruneUnreachable_backward`, `world_transformBodies_backward`).
2. **Clean expressions, free/bound variables & local-environment congruence**
   (`isSimplePat`, `isCleanExpr`, `matchPattern_names_of_simple`,
   `evalExpr_localsAgree`).
3. **Sound `UInt32` value typing (`ValOk`, `HasTy`, `U32WorldSpec`)**:
   automatically establishes `Peephole.isU32Val` for every `UInt32::U32`-typed
   value and variable from program well-typedness (`evalExpr_valOk`), together
   with constructive bridge theorems (`evalFn_u32_of_field_mk`,
   `evalFn_compact_field_mk`, `evalFn_compact_mk`, `evalFn_from_fields_mk`,
   `evalFn_from_field_mk`) and `world_transformBodies_typed_backward`.
4. **`foldConstU32OfField` backward soundness** (`evalExpr_foldConstU32OfField_backward`).
5. **`Peephole.rewriteExpr` full `UInt32` backward soundness**
   (`evalExpr_lowerByteShifts_backward`, `evalExpr_fuseExpr_backward`,
   `evalExpr_peephole_backward`), composing directly with `Peephole.lean`'s
   proved `EvalExpr` soundness theorems.
6. **`flattenLets` backward soundness** (`evalExpr_flattenLets_backward`).
7. **`inlineCallsM` & `prefixExpr` alpha-renaming backward soundness**
   (`evalExpr_prefixExpr_backward`, `evalExpr_inlineCallsM_backward`).
8. **`simpExpr` backward soundness** (`evalExpr_simpExpr_backward`): covers
   copy propagation, known-constructor `matchValue` folding, dead pure `let`
   elimination, eta-reduction, and `u32_of_field`/`UInt32::from_field`
   round-trip cancellation (`compact_field (compact x)`).
9. **Top-level composition** (`inlineAndFoldOnce_backward`,
   `optimizeFns_backward`, `inlineFuse_backward`, `inlineFuse_entry_backward`).

Strictly zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
zero `bv_decide`, zero `partial`, zero `unsafe`. -/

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

open private find?_eq_of_nodup from IxCCAiur.WorldTransform

/-! ## Section 2: Clean Expressions, Pattern Bindings & `EvalExpr` Local-Env Congruence -/

section CleanAndLocals

mutual

/-- Simple patterns emitted by `TypedLower` (no `.global`, `.orElse`, `.load`, `.repeat`,
`.record`, or `.constructAs`). -/
def isSimplePat : Pat → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .tuple ps | .array ps | .construct _ _ ps => isSimplePatList ps
  | _ => false

def isSimplePatList : List Pat → Bool
  | [] => true
  | p :: ps => isSimplePat p && isSimplePatList ps

end

mutual

/-- Plain expressions (`isPlainExpr`) whose `letValue` and `matchValue` patterns are all
`isSimplePat`. -/
def isCleanExpr : Expr → Bool
  | .control .. | .global .. => false
  | .literal _ | .var _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => isCleanList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => isCleanExpr x
  | .binary _ l r => isCleanExpr l && isCleanExpr r
  | .letValue p v b => isSimplePat p && isCleanExpr v && isCleanExpr b
  | .matchValue s arms => isCleanExpr s && isCleanArms arms

def isCleanList : List Expr → Bool
  | [] => true
  | x :: xs => isCleanExpr x && isCleanList xs

def isCleanArms : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest => isSimplePat p && isCleanExpr b && isCleanArms rest

end

theorem isSimplePatList_iff {ps : List Pat} :
    isSimplePatList ps = true ↔ ∀ p ∈ ps, isSimplePat p = true := by
  induction ps with
  | nil => simp [isSimplePatList]
  | cons p tl ih =>
    simp only [isSimplePatList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

theorem isCleanList_iff {xs : List Expr} :
    isCleanList xs = true ↔ ∀ x ∈ xs, isCleanExpr x = true := by
  induction xs with
  | nil => simp [isCleanList]
  | cons x tl ih =>
    simp only [isCleanList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

theorem isCleanArms_iff {arms : List (Pat × Expr)} :
    isCleanArms arms = true ↔ ∀ a ∈ arms, isSimplePat a.1 = true ∧ isCleanExpr a.2 = true := by
  induction arms with
  | nil => simp [isCleanArms]
  | cons a tl ih =>
    rcases a with ⟨p, b⟩
    simp only [isCleanArms, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, ih]

mutual

theorem isPlainExpr_of_isCleanExpr : ∀ {e : Expr}, isCleanExpr e = true → isPlainExpr e = true
  | .control .., h | .global .., h => by simp [isCleanExpr] at h
  | .literal _, _ | .var _, _ => rfl
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h | .call _ _ xs, h =>
    isPlainList_of_isCleanList h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    isPlainExpr_of_isCleanExpr (e := x) h
  | .binary _ l r, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    simp [isPlainExpr, isPlainExpr_of_isCleanExpr h.1, isPlainExpr_of_isCleanExpr h.2]
  | .letValue _ v b, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    simp [isPlainExpr, isPlainExpr_of_isCleanExpr h.1.2, isPlainExpr_of_isCleanExpr h.2]
  | .matchValue s arms, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    simp [isPlainExpr, isPlainExpr_of_isCleanExpr h.1, isPlainArms_of_isCleanArms h.2]

theorem isPlainList_of_isCleanList : ∀ {xs : List Expr}, isCleanList xs = true → isPlainList xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isCleanList, Bool.and_eq_true] at h
    simp [isPlainList, isPlainExpr_of_isCleanExpr h.1, isPlainList_of_isCleanList h.2]

theorem isPlainArms_of_isCleanArms :
    ∀ {arms : List (Pat × Expr)}, isCleanArms arms = true → isPlainArms arms = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [isCleanArms, Bool.and_eq_true] at h
    simp [isPlainArms, isPlainExpr_of_isCleanExpr h.1.2, isPlainArms_of_isCleanArms h.2]

end

mutual

/-- On simple patterns, `InlineFuse.patBoundVars` and `Peephole.patBoundNames` coincide. -/
theorem patBoundVars_eq_patBoundNames :
    ∀ {p : Pat}, isSimplePat p = true → patBoundVars p = Peephole.patBoundNames p
  | .literal _, _ | .wildcard, _ | .bind _, _ => rfl
  | .tuple ps, h | .array ps, h | .construct _ _ ps, h =>
    patListBoundVars_eq_patBoundNamesList h
  | .global .., h | .load _, h | .orElse .., h | .repeat .., h
  | .record .., h | .constructAs .., h => by simp [isSimplePat] at h

theorem patListBoundVars_eq_patBoundNamesList :
    ∀ {ps : List Pat}, isSimplePatList ps = true → patListBoundVars ps = Peephole.patBoundNamesList ps
  | [], _ => rfl
  | p :: ps, h => by
    simp only [isSimplePatList, Bool.and_eq_true] at h
    simp [patListBoundVars, Peephole.patBoundNamesList,
      patBoundVars_eq_patBoundNames h.1, patListBoundVars_eq_patBoundNamesList h.2]

end

mutual

/-- On clean expressions, `InlineFuse.hasFreeVar` and `Peephole.occursFree` coincide. -/
theorem hasFreeVar_eq_occursFree (v : String) :
    ∀ {e : Expr}, isCleanExpr e = true → hasFreeVar v e = Peephole.occursFree v e
  | .control .., h | .global .., h => by simp [isCleanExpr] at h
  | .literal _, _ | .var _, _ => rfl
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h | .call _ _ xs, h =>
    hasFreeVarList_eq_occursFreeList v h
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h =>
    hasFreeVar_eq_occursFree v (e := x) h
  | .binary _ l r, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    simp [hasFreeVar, Peephole.occursFree,
      hasFreeVar_eq_occursFree v h.1, hasFreeVar_eq_occursFree v h.2]
  | .letValue p x b, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    simp [hasFreeVar, Peephole.occursFree, patBoundVars_eq_patBoundNames h.1.1,
      hasFreeVar_eq_occursFree v h.1.2, hasFreeVar_eq_occursFree v h.2]
  | .matchValue s arms, h => by
    simp only [isCleanExpr, Bool.and_eq_true] at h
    simp [hasFreeVar, Peephole.occursFree,
      hasFreeVar_eq_occursFree v h.1, hasFreeVarArms_eq_occursFreeArms v h.2]

theorem hasFreeVarList_eq_occursFreeList (v : String) :
    ∀ {xs : List Expr}, isCleanList xs = true → hasFreeVarList v xs = Peephole.occursFreeList v xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isCleanList, Bool.and_eq_true] at h
    simp [hasFreeVarList, Peephole.occursFreeList,
      hasFreeVar_eq_occursFree v h.1, hasFreeVarList_eq_occursFreeList v h.2]

theorem hasFreeVarArms_eq_occursFreeArms (v : String) :
    ∀ {arms : List (Pat × Expr)}, isCleanArms arms = true →
      hasFreeVarArms v arms = Peephole.occursFreeArms v arms
  | [], _ => rfl
  | (p, b) :: rest, h => by
    simp only [isCleanArms, Bool.and_eq_true] at h
    simp [hasFreeVarArms, Peephole.occursFreeArms, patBoundVars_eq_patBoundNames h.1.1,
      hasFreeVar_eq_occursFree v h.1.2, hasFreeVarArms_eq_occursFreeArms v h.2]

end

section PatternAndLocals

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
theorem matchListWith_map {α β : Type}
    (f : β → SourceValue F → Except EvalError (Option (Environment F Nat))) (g : α → β) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith f (l.map g) vs = matchListWith (fun a v => f (g a) v) l vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: tl, v :: vt => by
    simp only [List.map_cons, matchListWith, bind, Except.bind]
    cases f (g a) v with
    | error _ => rfl
    | ok o => cases o <;> simp [matchListWith_map]

omit [Field F] [DecidableEq F] in
theorem matchListWith_attach {α : Type}
    (f : α → SourceValue F → Except EvalError (Option (Environment F Nat))) :
    ∀ (l : List α) (vs : List (SourceValue F)),
      matchListWith (fun p val => f p.val val) l.attach vs = matchListWith f l vs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: tl, v :: vt => by
    simp only [List.attach_cons, matchListWith, bind, Except.bind]
    cases f a v with
    | error _ => rfl
    | ok o =>
      cases o with
      | none => rfl
      | some _ =>
        rw [matchListWith_map, matchListWith_attach f tl vt]

omit [DecidableEq F] in
omit [Field F] [DecidableEq F] in
theorem find?_append_agree {bs loc1 loc2 : Environment F Nat} {x : String}
    (h : x ∉ bs.map Prod.fst → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) :
    (bs ++ loc1).find? (·.1 == x) = (bs ++ loc2).find? (·.1 == x) := by
  rw [List.find?_append, List.find?_append]
  cases hf : bs.find? (·.1 == x) with
  | some _ => rfl
  | none =>
    simp only [Option.none_or]
    apply h
    intro hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    have hnone := List.find?_eq_none.mp hf p hp
    simp at hnone

mutual

/-- Every simple pattern binds the exact list of variable names in `patBoundVars`. -/
theorem matchPattern_names_of_simple {world : World F} {h : Heap F} :
    ∀ {p : Pat} {v : SourceValue F} {bs : Environment F Nat},
      isSimplePat p = true →
      world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) →
      bs.map Prod.fst = patBoundVars p
  | .literal c, v, bs, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    cases v with
    | field x =>
      by_cases hx : (c : F) = x
      · subst hx; simp [Aiur.Pattern.bindings] at hm; subst hm; rfl
      · simp [Aiur.Pattern.bindings, hx] at hm
    | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
  | .wildcard, _, bs, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; rfl
  | .bind x, _, bs, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; rfl
  | .tuple ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
    | tuple vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases hlen : (ps.length != vals.length) = true
      · simp [hlen, pure, Except.pure] at hm
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        exact matchPatternList_names_of_simple hs hm
  | .array ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
    | tuple vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases hlen : (ps.length != vals.length) = true
      · simp [hlen, pure, Except.pure] at hm
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        exact matchPatternList_names_of_simple hs hm
  | .construct ty ctor ps, v, bs, hs, hm => by
    cases v with
    | field _ | ptr _ _ | tuple _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
    | construct nm c vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases htest : (nm != constructorName [] (qualifyTy ty) || c != ctor || (ps.length != vals.length)) = true
      · simp [htest, pure, Except.pure] at hm
      · simp only [htest, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        exact matchPatternList_names_of_simple hs hm
  | .global .., _, _, hs, _ | .load _, _, _, hs, _ | .orElse .., _, _, hs, _
  | .repeat .., _, _, hs, _ | .record .., _, _, hs, _ | .constructAs .., _, _, hs, _ => by
    simp [isSimplePat] at hs

theorem matchPatternList_names_of_simple {world : World F} {h : Heap F} :
    ∀ {qs : List Pat} {vs : List (SourceValue F)} {bs : Environment F Nat},
      isSimplePatList qs = true →
      matchListWith (fun q val => world.matchPattern [] h (qualifyPatF F q) val) qs vs = .ok (some bs) →
      bs.map Prod.fst = patListBoundVars qs
  | [], [], bs, _, hml => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
    subst hml; rfl
  | [], _ :: _, _, _, hml | _ :: _, [], _, _, hml => by
    simp [matchListWith, pure, Except.pure] at hml
  | q :: qt, v :: vt, bs, hsp, hml => by
    simp only [isSimplePatList, Bool.and_eq_true] at hsp
    simp only [matchListWith, bind, Except.bind] at hml
    cases h1 : world.matchPattern [] h (qualifyPatF F q) v with
    | error _ => simp [h1] at hml
    | ok o1 =>
      cases o1 with
      | none => simp [h1, pure, Except.pure] at hml
      | some b1 =>
        simp only [h1] at hml
        cases h2 : matchListWith (fun q val => world.matchPattern [] h (qualifyPatF F q) val) qt vt with
        | error _ => simp [h2] at hml
        | ok o2 =>
          cases o2 with
          | none => simp [h2, pure, Except.pure] at hml
          | some b2 =>
            simp only [h2, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
            subst hml
            simp [patListBoundVars,
              matchPattern_names_of_simple hsp.1 h1,
              matchPatternList_names_of_simple hsp.2 h2]

end

theorem selectArm_map_inv {world : World F} {h : Heap F} {v : SourceValue F} :
    ∀ {arms : List (Pat × Expr)} {bs : Environment F Nat} {bodyF : Aiur.Generic.Expr F},
      SourceSemantics.selectArm world [] h v
        (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) = .ok (some (bs, bodyF)) →
      ∃ p b, (p, b) ∈ arms ∧ bodyF = qualifyExprF F b ∧
        world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs)
  | [], _, _, hsel => by simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, bs, bodyF, hsel => by
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error _ => simp [hm] at hsel
    | ok o =>
      cases o with
      | some bs' =>
        simp only [hm, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, List.mem_cons_self, rfl, hm⟩
      | none =>
        simp only [hm] at hsel
        obtain ⟨p', b', hmem, heq, hm'⟩ := selectArm_map_inv hsel
        exact ⟨p', b', List.mem_cons_of_mem _ hmem, heq, hm'⟩

mutual

/-- Local-environment congruence for `EvalExpr`: if `loc1` and `loc2` agree on all
free variables of a clean expression `e`, any `EvalExpr` derivation in `loc1` transfers to `loc2`. -/
theorem evalExpr_localsAgree {world : World F} :
    ∀ {e : Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      (∀ x, hasFreeVar x e = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalExpr world [] loc1 (qualifyExprF F e) h r h' →
      EvalExpr world [] loc2 (qualifyExprF F e) h r h'
  | .control .., _, _, _, _, _, hc, _, _ | .global .., _, _, _, _, _, hc, _, _ => by
    simp [isCleanExpr] at hc
  | .literal _, _, _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev
    exact .literal
  | .var nm, _, _, _, _, _, _, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨hl, rfl⟩ := evalExpr_var_inv ev
    exact .var (by rw [← hag nm (by simp [hasFreeVar])]; exact hl)
  | .tuple xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgs_localsAgree hc (fun x hx => hag x hx) items)
  | .array xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgs_localsAgree hc (fun x hx => hag x hx) items)
  | .repeat x n, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExpr_localsAgree hc hag item)
  | .index x i, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExpr_localsAgree hc hag item) hp
  | .slice x s t, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExpr_localsAgree hc hag item) hs
  | .builtin op xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgs_localsAgree hc (fun x hx => hag x hx) items) ha
  | .update ps xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgs_localsAgree hc (fun x hx => hag x hx) items) ha
  | .record hd xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgs_localsAgree hc (fun x hx => hag x hx) items)
  | .member x f, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExpr_localsAgree hc hag item) hp
  | .construct n ts c xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgs_localsAgree hc (fun x hx => hag x hx) items)
  | .constructAs ps t c xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgs_localsAgree hc (fun x hx => hag x hx) items)
  | .project x i, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExpr_localsAgree hc hag item) hp
  | .store x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExpr_localsAgree hc hag item)
  | .load x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExpr_localsAgree hc hag item) hl
  | .hint t x ch, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExpr_localsAgree (e := x) hc hag item) ht
  | .neg x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExpr_localsAgree hc hag item) hop
  | .binary op l r, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary
        (evalExpr_localsAgree hc.1 (fun x hx => hag x (by simp [hasFreeVar, hx])) el)
        (evalExpr_localsAgree hc.2 (fun x hx => hag x (by simp [hasFreeVar, hx])) er) hop
  | .call nm ts xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call items hcal => exact .call (evalArgs_localsAgree hc (fun x hx => hag x hx) items) hcal
  | .letValue p v b, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    obtain ⟨⟨hp, hv⟩, hb⟩ := hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evV hm evB =>
      have hnames := matchPattern_names_of_simple hp hm
      refine .letValue
        (evalExpr_localsAgree hv (fun x hx => hag x (by simp [hasFreeVar, hx])) evV) hm ?_
      apply evalExpr_localsAgree hb _ evB
      intro x hx
      apply find?_append_agree
      intro hnotmem
      rw [hnames] at hnotmem
      exact hag x (by simp [hasFreeVar, hnotmem, hx])
  | .matchValue s arms, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      have hsel' := hsel
      rw [map_qualifyArmsF] at hsel'
      obtain ⟨p, b, hmem, rfl, hm⟩ := selectArm_map_inv hsel'
      have hpa := (isCleanArms_iff.mp hc.2) (p, b) hmem
      have hnames := matchPattern_names_of_simple hpa.1 hm
      refine .matchValue
        (evalExpr_localsAgree hc.1 (fun x hx => hag x (by simp [hasFreeVar, hx])) evS) hsel ?_
      apply evalExpr_localsAgree hpa.2 _ evB
      intro x hx
      apply find?_append_agree
      intro hnotmem
      rw [hnames] at hnotmem
      have hmemArm : hasFreeVarArms x arms = true := by
        clear evS hsel hsel' evB hm hnames hc hag
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          rcases List.mem_cons.mp hmem with rfl | htl
          · simp [hasFreeVarArms, hnotmem, hx]
          · simp [hasFreeVarArms, ih htl]
      exact hag x (by simp [hasFreeVar, hmemArm])
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hmem; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgs_localsAgree {world : World F} :
    ∀ {xs : List Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F} {ws : List (SourceValue F)},
      isCleanList xs = true →
      (∀ x, hasFreeVarList x xs = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalArgs world [] loc1 (xs.map (qualifyExprF F)) h ws h' →
      EvalArgs world [] loc2 (xs.map (qualifyExprF F)) h ws h'
  | [], _, _, _, _, _, _, _, ev => by cases ev; exact .nil
  | a :: tl, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    cases ev with
    | cons hd rest =>
      exact .cons
        (evalExpr_localsAgree hc.1 (fun x hx => hag x (by simp [hasFreeVarList, hx])) hd)
        (evalArgs_localsAgree hc.2 (fun x hx => hag x (by simp [hasFreeVarList, hx])) rest)
termination_by xs => sizeOf xs

end

end PatternAndLocals

end CleanAndLocals

/-! ## Section 3: Sound `UInt32` Value Typing (`ValOk`, `HasTy`, `U32WorldSpec`) -/

section TypingAndU32Spec

/-- `UInt32::Compact` opaque type name. -/
def compactTy : Lower.Ty := .named "UInt32::Compact" []

/-- Function signature table mapping qualified function names to `(paramTys, retTy)`. -/
abbrev FnSigs := String → Option (List Lower.Ty × Lower.Ty)

/-- Local typing environment mapping variable names to `Lower.Ty`. -/
abbrev TyEnv := List (String × Lower.Ty)

/-- Look up constructor field types in `enums`. -/
def findCtorFields (enums : List Aiur.Generic.EnumDecl) (en ctor : String) : Option (List Lower.Ty) :=
  match enums.find? (·.name == en) with
  | some ed => (ed.constructors.find? (·.name == ctor)).map (·.fields)
  | none => none

/-- Types built solely from raw `Field`s (safe as `.hint` target types: `ValOk` is trivially `True`). -/
def isFieldOnlyTy : Lower.Ty → Bool
  | .field => true
  | .array t _ => isFieldOnlyTy t
  | .tuple ts => isFieldOnlyTyList ts
  | _ => false
where
  isFieldOnlyTyList : List Lower.Ty → Bool
    | [] => true
    | t :: ts => isFieldOnlyTy t && isFieldOnlyTyList ts

mutual

/-- Whether `ValOk enums h b t v` holds unconditionally for every heap `h`, bound `b`,
and value `v`. Covers `.field`, `UInt64::U64`, library nominal types absent from `enums`
(such as `Bytes::Stream`, `Lists::List<UInt64::U64>`), parameterized named types, and
tuples/arrays thereof (excluding `[UInt8::U8; 4]`). -/
def isValOkTrivial (enums : List Aiur.Generic.EnumDecl) : Lower.Ty → Bool
  | .field => true
  | .param _ => true
  | .named en [] =>
    en != "UInt32::U32" && en != "UInt32::Compact" && en != "UInt8::U8" &&
      (en == "UInt64::U64" || (enums.find? (·.name == en)).isNone)
  | .named _ (_ :: _) => true
  | .array t n => !(t == u8Ty && n == 4) && isValOkTrivial enums t
  | .tuple ts => isValOkTrivialList enums ts
  | .ptr _ => false

def isValOkTrivialList (enums : List Aiur.Generic.EnumDecl) : List Lower.Ty → Bool
  | [] => true
  | t :: ts => isValOkTrivial enums t && isValOkTrivialList enums ts

end

theorem isValOkTrivial_of_mem {enums : List Aiur.Generic.EnumDecl} :
    ∀ {ts : List Lower.Ty}, isValOkTrivialList enums ts = true →
      ∀ t ∈ ts, isValOkTrivial enums t = true
  | [], _, _, hm => by cases hm
  | t :: ts, h, x, hm => by
    simp only [isValOkTrivialList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1
    · exact isValOkTrivial_of_mem h.2 x htl

theorem isValOkTrivial_of_isFieldOnlyTy {enums : List Aiur.Generic.EnumDecl} :
    ∀ {t : Lower.Ty}, isFieldOnlyTy t = true → isValOkTrivial enums t = true
  | .field, _ => rfl
  | .array t n, h => by
    simp only [isFieldOnlyTy] at h
    have hne : (t == u8Ty) = false := by
      cases t <;> simp [isFieldOnlyTy] at h <;> simp [u8Ty]
    simp [isValOkTrivial, hne, isValOkTrivial_of_isFieldOnlyTy h]
  | .tuple ts, h => by
    simp only [isFieldOnlyTy] at h
    simp only [isValOkTrivial]
    exact go ts h
  | .ptr _, h | .param _, h | .named _ _, h => by simp [isFieldOnlyTy] at h
where
  go : ∀ (ts : List Lower.Ty), isFieldOnlyTy.isFieldOnlyTyList ts = true →
      isValOkTrivialList enums ts = true
    | [], _ => rfl
    | t :: ts, h => by
      simp only [isFieldOnlyTy.isFieldOnlyTyList, Bool.and_eq_true] at h
      simp only [isValOkTrivialList, Bool.and_eq_true]
      exact ⟨isValOkTrivial_of_isFieldOnlyTy h.1, go ts h.2⟩

/-- Extra non-`"Prog::"` function signature table (`qnm ↦ (paramTys, resultTy)`). -/
abbrev ExtraSigs := List (String × List Lower.Ty × Lower.Ty)

/-- Fixed signatures of `UInt8` / `UInt32` / `UInt64` / `U8Byte` library functions. -/
def libFnSig : FnSigs
  | "UInt32::add" | "UInt32::sub" | "UInt32::xor" | "UInt32::and" | "UInt32::or"
  | "UInt32::xor_rotr7" | "UInt32::xor_rotr12" => some ([u32Ty, u32Ty], u32Ty)
  | "UInt32::add3" => some ([u32Ty, u32Ty, u32Ty], u32Ty)
  | "UInt32::rotr8" | "UInt32::rotr16" => some ([u32Ty], u32Ty)
  | "UInt32::to_bytes" => some ([u32Ty], .array u8Ty 4)
  | "UInt32::from_bytes" => some ([.array u8Ty 4], u32Ty)
  | "UInt32::compact" => some ([u32Ty], compactTy)
  | "UInt32::compact_field" => some ([compactTy], .field)
  | "UInt32::from_fields" => some ([.array .field 4], u32Ty)
  | "UInt32::from_field" => some ([.field], u32Ty)
  | "UInt32::less_than" => some ([u32Ty, u32Ty], .field)
  | "UInt32::sub_borrow" => some ([compactTy, compactTy], .tuple [u32Ty, .field])
  | "UInt32::compact_less_than" => some ([compactTy, compactTy], .field)
  | "UInt32::less_than_fields" => some ([.field, .field], .field)
  | "UInt32::compact_from_field" => some ([.field], compactTy)
  | "UInt32::expand" => some ([compactTy], u32Ty)
  | "UInt8::from_fields" => some ([.field, .field], .tuple [u8Ty, u8Ty])
  | "UInt8::to_field" => some ([u8Ty], .field)
  | "UInt8::xor" | "UInt8::and" | "UInt8::or" => some ([u8Ty, u8Ty], u8Ty)
  | "U8Byte::check" => some ([.field], .tuple [])
  | "UInt64::from_field" => some ([.field], u64Ty)
  | "UInt64::to_field" | "UInt64::is_zero" => some ([u64Ty], .field)
  | "UInt64::sub_with_borrow" => some ([u64Ty, u64Ty], .tuple [u64Ty, .field])
  | "UInt64::mul" => some ([u64Ty, u64Ty], .tuple [u64Ty, u64Ty])
  | "UInt64::and" | "UInt64::or" | "UInt64::xor" => some ([u64Ty, u64Ty], u64Ty)
  | _ => none

theorem libFnSig_nonProg {qnm : String} {sig : List Lower.Ty × Lower.Ty}
    (h : libFnSig qnm = some sig) : isProgQName qnm = false := by
  unfold libFnSig at h
  split at h <;> try cases h
  all_goals rfl

/-- Combined signature lookup for `Prog` functions `fns` plus standard library functions. -/
def fnSigsOf (fns : List Fn) : FnSigs := fun qnm =>
  match fns.find? (fun f => qualified f.name == qnm) with
  | some f => some (f.params.map Prod.snd, f.result)
  | none => libFnSig qnm

/-- Extended library signature lookup: prioritizes standard `libFnSig` (`UInt8`/`UInt32`/
`UInt64`/`U8Byte`), falling back to `extra` for non-`"Prog::"` callees whose return type is
unconditionally `ValOk`-trivial (`isValOkTrivial enums rty = true`). Reduces definitionally
to `libFnSig` when `extra = []`. -/
def libFnSigExt (enums : List Aiur.Generic.EnumDecl) (extra : ExtraSigs) : FnSigs :=
  match extra with
  | [] => libFnSig
  | _ => fun qnm =>
    match libFnSig qnm with
    | some sig => some sig
    | none =>
      if isProgQName qnm then none
      else match extra.lookup qnm with
        | some (ptys, rty) => if isValOkTrivial enums rty then some (ptys, rty) else none
        | none => none

theorem libFnSigExt_nil (enums : List Aiur.Generic.EnumDecl) :
    libFnSigExt enums [] = libFnSig := rfl

theorem libFnSigExt_of_libFnSig {enums : List Aiur.Generic.EnumDecl} {extra : ExtraSigs}
    {qnm : String} {sig : List Lower.Ty × Lower.Ty} (h : libFnSig qnm = some sig) :
    libFnSigExt enums extra qnm = some sig := by
  cases extra with
  | nil => exact h
  | cons hd tl => simp [libFnSigExt, h]

theorem libFnSigExt_nonProg {enums : List Aiur.Generic.EnumDecl} {extra : ExtraSigs}
    {qnm : String} {sig : List Lower.Ty × Lower.Ty}
    (h : libFnSigExt enums extra qnm = some sig) : isProgQName qnm = false := by
  cases extra with
  | nil => exact libFnSig_nonProg h
  | cons hd tl =>
    unfold libFnSigExt at h
    dsimp only at h
    cases hlib : libFnSig qnm with
    | some s => exact libFnSig_nonProg hlib
    | none =>
      rw [hlib] at h
      by_cases hp : isProgQName qnm = true
      · simp [hp] at h
      · exact Bool.eq_false_iff.mpr hp

/-- Combined signature lookup for `Prog` functions `fns` plus standard library functions and
`ValOk`-trivial non-`"Prog::"` signatures from `extra`. Reduces definitionally to
`fnSigsOf fns` when `extra = []`. -/
def fnSigsOfExt (enums : List Aiur.Generic.EnumDecl) (extra : ExtraSigs) (fns : List Fn) :
    FnSigs := fun qnm =>
  match fns.find? (fun f => qualified f.name == qnm) with
  | some f => some (f.params.map Prod.snd, f.result)
  | none => libFnSigExt enums extra qnm

theorem fnSigsOfExt_nil (enums : List Aiur.Generic.EnumDecl) (fns : List Fn) :
    fnSigsOfExt enums [] fns = fnSigsOf fns := rfl

theorem fnSigsOfExt_prog (enums : List Aiur.Generic.EnumDecl) (extra : ExtraSigs) (fns : List Fn)
    {qnm : String} (hp : isProgQName qnm = true) :
    fnSigsOfExt enums extra fns qnm = fnSigsOf fns qnm := by
  unfold fnSigsOfExt fnSigsOf
  cases fns.find? (fun f => qualified f.name == qnm) with
  | some _ => rfl
  | none =>
    cases extra with
    | nil => rfl
    | cons _ _ =>
      unfold libFnSigExt
      dsimp only
      cases hlib : libFnSig qnm with
      | some _ =>
        have hnp := libFnSig_nonProg hlib
        exact absurd (hp.symm.trans hnp) (by decide)
      | none => simp [hp]

theorem fnSigsOfExt_lib {enums : List Aiur.Generic.EnumDecl} {extra : ExtraSigs} (fns : List Fn)
    {qnm : String} (hlib : (libFnSig qnm).isSome = true) :
    fnSigsOfExt enums extra fns qnm = libFnSig qnm := by
  cases hl : libFnSig qnm with
  | none => rw [hl] at hlib; cases hlib
  | some sig =>
    have hnp := libFnSig_nonProg hl
    unfold fnSigsOfExt
    have hnone : fns.find? (fun f => qualified f.name == qnm) = none := by
      rw [List.find?_eq_none]
      intro f _
      simp only [beq_iff_eq]
      intro heq
      subst heq
      rw [isProgQName_qualified] at hnp
      cases hnp
    simp [hnone, libFnSigExt_of_libFnSig hl]

theorem fnSigsOf_eq_of_sameSigs {fns1 fns2 : List Fn}
    (h : List.Forall₂ (fun f1 f2 => f2.name = f1.name ∧ f2.params = f1.params ∧ f2.result = f1.result)
      fns1 fns2) :
    fnSigsOf fns2 = fnSigsOf fns1 := by
  funext qnm
  unfold fnSigsOf
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    simp only [List.find?_cons, h1.1]
    cases (qualified _ == qnm)
    · exact ih
    · simp [h1.2.1, h1.2.2]

theorem fnSigsOfExt_eq_of_sameSigs {enums : List Aiur.Generic.EnumDecl} {extra : ExtraSigs}
    {fns1 fns2 : List Fn}
    (h : List.Forall₂ (fun f1 f2 => f2.name = f1.name ∧ f2.params = f1.params ∧ f2.result = f1.result)
      fns1 fns2) :
    fnSigsOfExt enums extra fns2 = fnSigsOfExt enums extra fns1 := by
  funext qnm
  unfold fnSigsOfExt
  induction h with
  | nil => rfl
  | cons h1 _ ih =>
    simp only [List.find?_cons, h1.1]
    cases (qualified _ == qnm)
    · exact ih
    · simp [h1.2.1, h1.2.2]

private theorem mem_zip_of_getElem? {α β : Type} {xs : List α} {ys : List β} {i : Nat}
    {a : α} {b : β} (hx : xs[i]? = some a) (hy : ys[i]? = some b) :
    (a, b) ∈ xs.zip ys := by
  obtain ⟨hi1, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨hi2, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  rw [List.mem_iff_getElem]
  exact ⟨i, by simp [hi1, hi2], by simp⟩

section ValOkDef

variable {F : Type} [Field F]

/-- Sound `UInt32` value validity invariant indexed by `(bound, sizeOf v)` so recursive
enum pointers (`&Obj`, `&D<d>`) terminate cleanly without coinduction or separate heap invariants:
- `UInt32::U32` and `[UInt8::U8; 4]`: exact `∃ n, isU32Val n v` (4 bytes `< 256`);
- `UInt32::Compact`: `∃ n < 2^32, v = .field n`;
- `UInt8::U8`: `∃ b < 256, v = .field b`;
- `.field`, `UInt64::U64`, `.array .field n`, `.tuple [.field, ...]`: trivially `True`! -/
def ValOk (enums : List Aiur.Generic.EnumDecl) (h : Heap F) (bound : Nat) :
    Lower.Ty → SourceValue F → Prop
  | .named en [], v =>
    if en == "UInt32::U32" then ∃ n, isU32Val n v
    else if en == "UInt32::Compact" then ∃ n : Nat, n < U32.base ∧ v = .field (n : F)
    else if en == "UInt8::U8" then ∃ b : Nat, b < 256 ∧ v = .field (b : F)
    else if en == "UInt64::U64" then True
    else match v with
      | .construct qen ctor vs =>
        qen = qualifyName en →
        match findCtorFields enums en ctor with
        | some fts => ∀ p ∈ fts.zip vs, ValOk enums h bound p.1 p.2
        | none => True
      | _ => True
  | .array t n, v =>
    if t == u8Ty && n == 4 then ∃ k, isU32Val k v
    else match v with
      | .tuple vs => ∀ x ∈ vs, ValOk enums h bound t x
      | _ => True
  | .tuple ts, v =>
    match v with
    | .tuple vs => ∀ p ∈ ts.zip vs, ValOk enums h bound p.1 p.2
    | _ => True
  | .ptr t, v =>
    match v with
    | .ptr _ addr => ∃ (_ : addr < bound) (w : SourceValue F), h[addr]? = some w ∧ ValOk enums h addr t w
    | _ => True
  | _, _ => True
termination_by _ v => (bound, sizeOf v)
decreasing_by
  all_goals simp_wf
  · right
    have hmem : p.2 ∈ vs := (List.of_mem_zip ‹_›).2
    have h1 := List.sizeOf_lt_of_mem hmem
    have _ : sizeOf vs < sizeOf (Value.construct qen ctor vs) := by
      simp [Value.construct.sizeOf_spec]
    omega
  · right
    have h1 := List.sizeOf_lt_of_mem ‹_ ∈ _›
    have _ : sizeOf vs < sizeOf (Value.tuple vs) := by
      simp [Value.tuple.sizeOf_spec]
    omega
  · right
    have hmem : p.2 ∈ vs := (List.of_mem_zip ‹_›).2
    have h1 := List.sizeOf_lt_of_mem hmem
    have _ : sizeOf vs < sizeOf (Value.tuple vs) := by
      simp [Value.tuple.sizeOf_spec]
    omega
  · left; assumption

@[simp] theorem ValOk_field (enums : List Aiur.Generic.EnumDecl) (h : Heap F) (b : Nat)
    (v : SourceValue F) : ValOk enums h b .field v ↔ True := by
  unfold ValOk; simp

@[simp] theorem ValOk_u32 (enums : List Aiur.Generic.EnumDecl) (h : Heap F) (b : Nat)
    (v : SourceValue F) : ValOk enums h b u32Ty v ↔ ∃ n, isU32Val n v := by
  unfold ValOk; simp [u32Ty]

@[simp] theorem ValOk_compact (enums : List Aiur.Generic.EnumDecl) (h : Heap F) (b : Nat)
    (v : SourceValue F) : ValOk enums h b compactTy v ↔ ∃ n : Nat, n < U32.base ∧ v = .field (n : F) := by
  unfold ValOk; simp [compactTy]

@[simp] theorem ValOk_u8 (enums : List Aiur.Generic.EnumDecl) (h : Heap F) (b : Nat)
    (v : SourceValue F) : ValOk enums h b u8Ty v ↔ ∃ k : Nat, k < 256 ∧ v = .field (k : F) := by
  unfold ValOk; simp [u8Ty]

@[simp] theorem ValOk_u8Array4 (enums : List Aiur.Generic.EnumDecl) (h : Heap F) (b : Nat)
    (v : SourceValue F) : ValOk enums h b (.array u8Ty 4) v ↔ ∃ n, isU32Val n v := by
  unfold ValOk; simp [u8Ty]

@[simp] theorem ValOk_u64 (enums : List Aiur.Generic.EnumDecl) (h : Heap F) (b : Nat)
    (v : SourceValue F) : ValOk enums h b u64Ty v ↔ True := by
  unfold ValOk; simp [u64Ty]

theorem ValOk.mono {enums : List Aiur.Generic.EnumDecl} {h1 h2 : Heap F}
    (hext : Heap.Extends h1 h2) :
    ∀ {b1 b2 : Nat} {t : Lower.Ty} {v : SourceValue F},
      b1 ≤ b2 → ValOk enums h1 b1 t v → ValOk enums h2 b2 t v
  | b1, b2, .named en [], v, hle, hv => by
    unfold ValOk at hv ⊢
    by_cases h1 : en = "UInt32::U32"
    · subst h1; simpa using hv
    · by_cases h2 : en = "UInt32::Compact"
      · subst h2; simpa using hv
      · by_cases h3 : en = "UInt8::U8"
        · subst h3; simpa using hv
        · by_cases h4 : en = "UInt64::U64"
          · subst h4; simp
          · simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
              beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte] at hv ⊢
            cases v with
            | construct qen ctor vs =>
              intro hq
              have hv' := hv hq
              cases hf : findCtorFields enums en ctor with
              | none => trivial
              | some fts =>
                rw [hf] at hv'
                intro p hp
                have _ : sizeOf p.2 < sizeOf (Value.construct qen ctor vs) := by
                  have := List.sizeOf_lt_of_mem (List.of_mem_zip hp).2
                  simp [Value.construct.sizeOf_spec]; omega
                exact ValOk.mono hext hle (hv' p hp)
            | field _ | tuple _ | ptr _ _ => trivial
  | b1, b2, .array t n, v, hle, hv => by
    unfold ValOk at hv ⊢
    by_cases hc : (t == u8Ty && n == 4) = true
    · simp only [hc, ↓reduceIte] at hv ⊢; exact hv
    · simp only [hc] at hv ⊢
      cases v with
      | tuple vs =>
        intro x hx
        have _ : sizeOf x < sizeOf (Value.tuple vs) := by
          have := List.sizeOf_lt_of_mem hx; simp [Value.tuple.sizeOf_spec]; omega
        exact ValOk.mono hext hle (hv x hx)
      | field _ | construct _ _ _ | ptr _ _ => trivial
  | b1, b2, .tuple ts, v, hle, hv => by
    unfold ValOk at hv ⊢
    cases v with
    | tuple vs =>
      intro p hp
      have _ : sizeOf p.2 < sizeOf (Value.tuple vs) := by
        have := List.sizeOf_lt_of_mem (List.of_mem_zip hp).2
        simp [Value.tuple.sizeOf_spec]; omega
      exact ValOk.mono hext hle (hv p hp)
    | field _ | construct _ _ _ | ptr _ _ => trivial
  | b1, b2, .ptr t, v, hle, hv => by
    unfold ValOk at hv ⊢
    cases v with
    | ptr pt addr =>
      obtain ⟨hlt, w, hget, hw⟩ := hv
      exact ⟨lt_of_lt_of_le hlt hle, w, hext.getElem?_eq hget, ValOk.mono hext (Nat.le_refl addr) hw⟩
    | field _ | tuple _ | construct _ _ _ => trivial
  | _, _, .field, _, _, _ | _, _, .param _, _, _, _ | _, _, .named _ (_ :: _), _, _, _ => by
    unfold ValOk; trivial
termination_by b1 _ _ v => (b1, sizeOf v)

theorem ValOk_of_isFieldOnlyTy {enums : List Aiur.Generic.EnumDecl} {h : Heap F} {b : Nat} :
    ∀ {t : Lower.Ty} (v : SourceValue F), isFieldOnlyTy t = true → ValOk enums h b t v
  | .field, _, _ => by simp
  | .array t n, v, hf => by
    simp only [isFieldOnlyTy] at hf
    have hne : (t == u8Ty && n == 4) = false := by
      cases t with
      | named nm ts => simp [isFieldOnlyTy] at hf
      | _ => simp [u8Ty]
    unfold ValOk
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | tuple vs => intro x _; exact ValOk_of_isFieldOnlyTy x hf
    | _ => trivial
  | .tuple ts, v, hf => by
    simp only [isFieldOnlyTy] at hf
    unfold ValOk
    cases v with
    | tuple vs =>
      intro p hp
      have hmem : p.1 ∈ ts := (List.of_mem_zip hp).1
      have hfp1 : isFieldOnlyTy p.1 = true := by
        clear hp
        induction ts with
        | nil => cases hmem
        | cons a tl ih =>
          simp only [isFieldOnlyTy.isFieldOnlyTyList, Bool.and_eq_true] at hf
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact hf.1
          · exact ih hf.2 htl
      have _ : sizeOf p.1 < sizeOf (Aiur.Generic.Ty.tuple ts) := by
        have := List.sizeOf_lt_of_mem hmem; simp [Aiur.Generic.Ty.tuple.sizeOf_spec]; omega
      exact ValOk_of_isFieldOnlyTy p.2 hfp1
    | _ => trivial
  | .param _, _, hf | .ptr _, _, hf | .named _ _, _, hf => by simp [isFieldOnlyTy] at hf
termination_by t _ _ => sizeOf t

theorem valOk_of_isValOkTrivial {enums : List Aiur.Generic.EnumDecl}
    {h : Heap F} {b : Nat} :
    ∀ {t : Lower.Ty} (v : SourceValue F), isValOkTrivial enums t = true → ValOk enums h b t v
  | .field, _, _ => by simp
  | .param _, _, _ => by unfold ValOk; trivial
  | .named en [], v, ht => by
    simp only [isValOkTrivial, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none] at ht
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht
    unfold ValOk
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
      Bool.false_eq_true, ↓reduceIte]
    rcases h4 with rfl | hnone
    · simp
    · split
      · trivial
      · cases v with
        | construct qen ctor vs =>
          intro _
          simp [findCtorFields, hnone]
        | field _ | ptr _ _ | tuple _ => trivial
  | .named _ (_ :: _), _, _ => by unfold ValOk; trivial
  | .array t n, v, ht => by
    simp only [isValOkTrivial, Bool.and_eq_true, Bool.not_eq_true'] at ht
    unfold ValOk
    simp only [ht.1, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | tuple vs =>
      intro x _
      exact valOk_of_isValOkTrivial x ht.2
    | field _ | ptr _ _ | construct _ _ _ => trivial
  | .tuple ts, v, ht => by
    simp only [isValOkTrivial] at ht
    unfold ValOk
    cases v with
    | tuple vs =>
      intro p hp
      have hm := (List.of_mem_zip hp).1
      exact valOk_of_isValOkTrivial p.2 (isValOkTrivial_of_mem ht p.1 hm)
    | field _ | ptr _ _ | construct _ _ _ => trivial
  | .ptr _, _, ht => by simp [isValOkTrivial] at ht
termination_by t _ _ => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hm; omega)

theorem ValOk_array_elem {enums : List Aiur.Generic.EnumDecl} {h : Heap F} {b : Nat}
    {t : Lower.Ty} {n : Nat} {vs : List (SourceValue F)}
    (hv : ValOk enums h b (.array t n) (.tuple vs)) :
    ∀ x ∈ vs, ValOk enums h b t x := by
  unfold ValOk at hv
  split at hv
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨rfl, rfl⟩
    obtain ⟨_, b0, b1, b2, b3, h0, h1, h2, h3, _, heq⟩ := hv
    simp only [Value.tuple.injEq] at heq
    subst heq
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [ValOk_u8]; exact ⟨b0, h0, rfl⟩
    · simp [ValOk_u8]; exact ⟨b1, h1, rfl⟩
    · simp [ValOk_u8]; exact ⟨b2, h2, rfl⟩
    · simp [ValOk_u8]; exact ⟨b3, h3, rfl⟩
  · exact hv

theorem ValOk_array_of_elems {enums : List Aiur.Generic.EnumDecl} {h : Heap F} {b : Nat}
    {t : Lower.Ty} {n : Nat} {vs : List (SourceValue F)}
    (hlen : vs.length = n) (helems : ∀ x ∈ vs, ValOk enums h b t x) :
    ValOk enums h b (.array t n) (.tuple vs) := by
  unfold ValOk
  split
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨rfl, rfl⟩
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨b0, hb0, rfl⟩ := (ValOk_u8 enums h b v0).mp (helems _ (by simp))
    obtain ⟨b1, hb1, rfl⟩ := (ValOk_u8 enums h b v1).mp (helems _ (by simp))
    obtain ⟨b2, hb2, rfl⟩ := (ValOk_u8 enums h b v2).mp (helems _ (by simp))
    obtain ⟨b3, hb3, rfl⟩ := (ValOk_u8 enums h b v3).mp (helems _ (by simp))
    exact ⟨U32.pack b0 b1 b2 b3, b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  · exact helems

/-- Local environment typing invariant: every variable in `Γ` is bound in `locals`
with a valid value for its type. -/
def EnvOk (enums : List Aiur.Generic.EnumDecl) (h : Heap F) (b : Nat)
    (Γ : TyEnv) (locals : Environment F Nat) : Prop :=
  ∀ x t, Γ.lookup x = some t →
    ∃ v, locals.find? (·.1 == x) = some (x, v) ∧ ValOk enums h b t v

theorem EnvOk.mono {enums : List Aiur.Generic.EnumDecl} {h1 h2 : Heap F}
    (hext : Heap.Extends h1 h2) {b1 b2 : Nat} (hle : b1 ≤ b2)
    {Γ : TyEnv} {locals : Environment F Nat}
    (henv : EnvOk enums h1 b1 Γ locals) : EnvOk enums h2 b2 Γ locals := by
  intro x t hl
  obtain ⟨v, hv, hok⟩ := henv x t hl
  exact ⟨v, hv, hok.mono hext hle⟩

theorem envOk_zip {enums : List Aiur.Generic.EnumDecl} {h : Heap F} {b : Nat}
    {params : List (String × Lower.Ty)} {args : List (SourceValue F)}
    (hall : List.Forall₂ (ValOk enums h b) (params.map Prod.snd) args) :
    EnvOk enums h b params ((params.map Prod.fst).zip args) := by
  induction params generalizing args with
  | nil =>
    cases hall
    intro x t hl; simp at hl
  | cons hd tl ih =>
    cases args with
    | nil => cases hall
    | cons a rest =>
      cases hall with
      | cons hhd htl =>
        intro x t hl
        rcases hd with ⟨nm, ty⟩
        simp only [List.lookup, List.map_cons, List.zip_cons_cons, List.find?_cons] at hl ⊢
        by_cases hx : x = nm
        · subst hx
          simp only [beq_self_eq_true, Option.some.injEq] at hl ⊢
          subst hl
          exact ⟨a, rfl, hhd⟩
        · have hne1 : (x == nm) = false := beq_false_of_ne hx
          have hne2 : (nm == x) = false := beq_false_of_ne (Ne.symm hx)
          simp only [hne1] at hl
          simp only [hne2]
          exact ih htl x t hl

theorem envOk_append {enums : List Aiur.Generic.EnumDecl} {h : Heap F} {b : Nat}
    {Δ Γ : TyEnv} {bs locals : Environment F Nat}
    (h1 : List.Forall₂ (fun p d => p.1 = d.1 ∧ ValOk enums h b d.2 p.2) bs Δ)
    (h2 : EnvOk enums h b Γ locals) :
    EnvOk enums h b (Δ ++ Γ) (bs ++ locals) := by
  induction h1 with
  | nil => exact h2
  | @cons p d ps ds hd _ ih =>
    rcases p with ⟨nm, v⟩
    rcases d with ⟨nm', ty⟩
    rcases hd with ⟨hnm, hval⟩
    dsimp only at hnm hval
    subst hnm
    intro x t hl
    simp only [List.cons_append, List.lookup, List.find?_cons] at hl ⊢
    by_cases hx : x = nm
    · subst hx
      simp only [beq_self_eq_true, Option.some.injEq] at hl ⊢
      subst hl
      exact ⟨v, rfl, hval⟩
    · have hne1 : (x == nm) = false := beq_false_of_ne hx
      have hne2 : (nm == x) = false := beq_false_of_ne (Ne.symm hx)
      simp only [hne1] at hl
      simp only [hne2]
      exact ih x t hl

end ValOkDef

/-! ### Complete `UInt32` World Specification (`U32WorldSpec`) + Constructive Bridges -/

section U32Spec

variable {F : Type} [Field F] [DecidableEq F]

/-- Combined soundness + constructive forward-evaluation contract for all `UInt8`/`UInt32`
primitives used across `TypedLower`, `Peephole`, and `InlineFuse`.
Reuses `Peephole.U32Contracts` and `TypedGadgets.U32Contracts` directly! -/
structure U32WorldSpec (world : World F) : Prop where
  fc : FieldCompatible64 F
  peep : Peephole.U32Contracts world
  tg : TypedGadgets.U32Contracts world
  -- Soundness of remaining U32/U8 operations (for `ValOk` preservation & `isHeapPure`):
  from_fields_any : ∀ v h r h',
    EvalFn world "UInt32::from_fields" [v] h r h' →
    (∃ n, isU32Val n r) ∧ h' = h
  sub : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::sub" [wa, wb] h r h' →
    isU32Val ((U32.base + a - b) % U32.base) r ∧ h' = h
  and : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world "UInt32::and" [wa, wb] h r h' →
    isU32Val (a &&& b) r ∧ h' = h
  u32_of_field : ∀ v h r h',
    EvalFn world (qualified "u32_of_field") [v] h r h' →
    (∃ k : Nat, k < natLimit ∧ v = .field (k : F) ∧ isU32Val (k % U32.base) r) ∧ h' = h
  u32_mul : ∀ a b wa wb h r h', isU32Val a wa → isU32Val b wb →
    EvalFn world (qualified "u32_mul") [wa, wb] h r h' →
    isU32Val ((a * b) % U32.base) r ∧ h' = h
  u32_sub_borrow : ∀ (a b : Nat) h r h', a < U32.base → b < U32.base →
    EvalFn world "UInt32::sub_borrow" [.field (a : F), .field (b : F)] h r h' →
    (∃ w vf, r = .tuple [w, vf] ∧ ∃ n, isU32Val n w) ∧ h' = h
  u32_expand : ∀ (a : Nat) h r h', a < U32.base →
    EvalFn world "UInt32::expand" [.field (a : F)] h r h' →
    isU32Val a r ∧ h' = h
  u32_compact_from_field : ∀ v h r h',
    EvalFn world "UInt32::compact_from_field" [v] h r h' →
    (∃ n : Nat, n < U32.base ∧ r = .field (n : F)) ∧ h' = h
  u8_xor : ∀ (a b : Nat) h r h', a < 256 → b < 256 →
    EvalFn world "UInt8::xor" [.field (a : F), .field (b : F)] h r h' →
    (∃ k : Nat, k < 256 ∧ r = .field (k : F)) ∧ h' = h
  u8_and : ∀ (a b : Nat) h r h', a < 256 → b < 256 →
    EvalFn world "UInt8::and" [.field (a : F), .field (b : F)] h r h' →
    (∃ k : Nat, k < 256 ∧ r = .field (k : F)) ∧ h' = h
  u8_or : ∀ (a b : Nat) h r h', a < 256 → b < 256 →
    EvalFn world "UInt8::or" [.field (a : F), .field (b : F)] h r h' →
    (∃ k : Nat, k < 256 ∧ r = .field (k : F)) ∧ h' = h
  -- Constructive forward builders (for backward simulation of folds, fusions & cancellations):
  compact_mk : ∀ n w h, isU32Val n w →
    EvalFn world "UInt32::compact" [w] h (.field (n : F)) h
  compact_field_mk : ∀ (x : F) h,
    EvalFn world "UInt32::compact_field" [.field x] h (.field x) h
  from_fields_mk : ∀ n w h, isU32Val n w →
    EvalFn world "UInt32::from_fields" [w] h w h
  from_field_mk : ∀ n w h, isU32Val n w →
    EvalFn world "UInt32::from_field" [.field (n : F)] h w h
  u32_of_field_mk : ∀ n w h, n < natLimit → isU32Val (n % U32.base) w →
    EvalFn world (qualified "u32_of_field") [.field (n : F)] h w h
  add_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val ((a + b) % U32.base) wr →
    EvalFn world "UInt32::add" [wa, wb] h wr h
  sub_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val ((U32.base + a - b) % U32.base) wr →
    EvalFn world "UInt32::sub" [wa, wb] h wr h
  xor_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (Nat.xor a b) wr →
    EvalFn world "UInt32::xor" [wa, wb] h wr h
  or_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a ||| b) wr →
    EvalFn world "UInt32::or" [wa, wb] h wr h
  shr_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a >>> (b % 32)) wr →
    EvalFn world (qualified "u32_shr") [wa, wb] h wr h
  shl_mk : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val ((a <<< (b % 32)) % U32.base) wr →
    EvalFn world (qualified "u32_shl") [wa, wb] h wr h

/-- Constructive `UInt32::compact_field` bridge directly from its library body
(typed on `Field`, matching `opaque type Compact = Field` in `Aiur.Library.U32`). -/
theorem evalFn_compact_field_mk {world : World F}
    (hprov : WorldProvidesFnTyped world "UInt32::compact_field" [("word", .field)] (.var "word"))
    (x : F) (h : Heap F) :
    EvalFn world "UInt32::compact_field" [.field x] h (.field x) h :=
  .intro (hprov [.field x] (by simp [Value.type])) (.var (by simp))

/-- Constructive `UInt32::compact` bridge directly from its library body. -/
theorem evalFn_compact_mk {world : World F}
    (hprov : WorldProvidesFn world "UInt32::compact" ["word"]
      (.binary .add
        (.binary .add
          (.binary .add
            (.call "UInt8::to_field" (some []) [.index (.var "word") 0])
            (.binary .mul (.literal ((256 : Nat) : F))
              (.call "UInt8::to_field" (some []) [.index (.var "word") 1])))
          (.binary .mul (.literal ((65536 : Nat) : F))
            (.call "UInt8::to_field" (some []) [.index (.var "word") 2])))
        (.binary .mul (.literal ((16777216 : Nat) : F))
          (.call "UInt8::to_field" (some []) [.index (.var "word") 3]))))
    (hu8 : ∀ b : Nat, b < 256 → ∀ h, EvalFn world "UInt8::to_field" [.field (b : F)] h (.field (b : F)) h)
    {n : Nat} {w : SourceValue F} (hw : isU32Val n w) (h : Heap F) :
    EvalFn world "UInt32::compact" [w] h (.field (n : F)) h := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩ := hw
  refine .intro (hprov _ rfl) ?_
  let tup : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  have hvar : EvalExpr world [] [("word", tup)] (.var "word") h tup h := .var (by simp)
  have mkByte : ∀ (idx bi : Nat), bi < 256 →
      ([.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] :
        List (SourceValue F))[idx]? = some (.field (bi : F)) →
      EvalExpr world [] [("word", tup)]
        (.call "UInt8::to_field" (some []) [.index (.var "word") idx]) h (.field (bi : F)) h := by
    intro idx bi hbi hget
    refine .call (.cons (.index hvar (by simp [tup, projectValue, hget]; rfl)) .nil) ?_
    simpa [instanceName, Instance.symbol] using hu8 bi hbi h
  refine .binary (.binary (.binary (mkByte 0 b0 h0 (by simp))
    (.binary .literal (mkByte 1 b1 h1 (by simp)) (by simp [evalBinOp]; rfl))
    (by simp [evalBinOp]; rfl))
    (.binary .literal (mkByte 2 b2 h2 (by simp)) (by simp [evalBinOp]; rfl))
    (by simp [evalBinOp]; rfl))
    (.binary .literal (mkByte 3 b3 h3 (by simp)) (by simp [evalBinOp]; rfl)) ?_
  simp only [evalBinOp, U32.pack, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

omit [Field F] in
private theorem matchPattern_tuple_binds2 {world : World F} {h : Heap F}
    (x y : String) (vx vy : SourceValue F) :
    world.matchPattern [] h (.tuple [.bind x, .bind y]) (.tuple [vx, vy]) =
      .ok (some [(x, vx), (y, vy)]) := by
  simp only [World.matchPattern]
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith]
  simp only [pure, Except.pure]
  rw [matchPatternWith]
  simp only [pure, Except.pure, List.cons_append, List.nil_append]

omit [Field F] in
private theorem matchPattern_array_binds8 {world : World F} {h : Heap F}
    (n0 n1 n2 n3 n4 n5 n6 n7 : String) (v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F) :
    world.matchPattern [] h
      (.array [.bind n0, .bind n1, .bind n2, .bind n3, .bind n4, .bind n5, .bind n6, .bind n7])
      (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) =
      .ok (some [(n0, v0), (n1, v1), (n2, v2), (n3, v3), (n4, v4), (n5, v5), (n6, v6), (n7, v7)]) := by
  simp only [World.matchPattern]
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure]
  repeat (rw [matchPatternWith]; simp only [pure, Except.pure, List.cons_append, List.nil_append])

/-- Constructive `UInt32::from_fields` bridge directly from its library body. -/
theorem evalFn_from_fields_mk {world : World F}
    (hprov : WorldProvidesFn world "UInt32::from_fields" ["raw"]
      (.letValue (.tuple [.bind "b0", .bind "b1"])
        (.call "UInt8::from_fields" (some []) [.index (.var "raw") 0, .index (.var "raw") 1])
        (.letValue (.tuple [.bind "b2", .bind "b3"])
          (.call "UInt8::from_fields" (some []) [.index (.var "raw") 2, .index (.var "raw") 3])
          (.array [.var "b0", .var "b1", .var "b2", .var "b3"]))))
    (hu8 : ∀ a b : Nat, a < 256 → b < 256 → ∀ h,
      EvalFn world "UInt8::from_fields" [.field (a : F), .field (b : F)] h
        (.tuple [.field (a : F), .field (b : F)]) h)
    {n : Nat} {w : SourceValue F} (hw : isU32Val n w) (h : Heap F) :
    EvalFn world "UInt32::from_fields" [w] h w h := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩ := hw
  refine .intro (hprov _ rfl) ?_
  let tup : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  have hraw0 : EvalExpr world [] [("raw", tup)] (.var "raw") h tup h := .var (by simp)
  refine .letValue (bindings := [("b0", .field (b0 : F)), ("b1", .field (b1 : F))])
    (.call (.cons (.index hraw0 (by simp [tup, projectValue]; rfl))
           (.cons (.index hraw0 (by simp [tup, projectValue]; rfl)) .nil))
      (by simpa [instanceName, Instance.symbol] using hu8 b0 b1 h0 h1 h))
    (matchPattern_tuple_binds2 "b0" "b1" _ _) ?_
  have hraw1 : EvalExpr world []
      ([("b0", .field (b0 : F)), ("b1", .field (b1 : F))] ++ [("raw", tup)])
      (.var "raw") h tup h := .var (by simp)
  refine .letValue (bindings := [("b2", .field (b2 : F)), ("b3", .field (b3 : F))])
    (.call (.cons (.index hraw1 (by simp [tup, projectValue]; rfl))
           (.cons (.index hraw1 (by simp [tup, projectValue]; rfl)) .nil))
      (by simpa [instanceName, Instance.symbol] using hu8 b2 b3 h2 h3 h))
    (matchPattern_tuple_binds2 "b2" "b3" _ _) ?_
  exact .array (.cons (.var (by simp)) (.cons (.var (by simp))
    (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))

/-- Constructive `UInt32::from_field` bridge directly from its library body. -/
theorem evalFn_from_field_mk {world : World F}
    (hprov : WorldProvidesFn world "UInt32::from_field" ["value"]
      (.letValue (.bind "raw") (.hint (.array .field 4) (.var "value") "u32.bytes")
        (.letValue (.bind "word") (.call "UInt32::from_fields" (some []) [.var "raw"])
          (.letValue .wildcard
            (.builtin (.assertEq { message := some "u32 decomposition" })
              [.call "UInt32::compact" (some []) [.var "word"], .var "value"])
            (.var "word")))))
    (htyped4 : ∀ b0 b1 b2 b3 : F,
      world.typed ((Aiur.Generic.Ty.array .field 4).subst []).toCore
        (.tuple [.field b0, .field b1, .field b2, .field b3]) = true)
    (hff : ∀ n w h, isU32Val n w → EvalFn world "UInt32::from_fields" [w] h w h)
    (hcmp : ∀ n w h, isU32Val n w → EvalFn world "UInt32::compact" [w] h (.field (n : F)) h)
    {n : Nat} {w : SourceValue F} (hw : isU32Val n w) (h : Heap F) :
    EvalFn world "UInt32::from_field" [.field (n : F)] h w h := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩ := hw
  have hw' : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩
  refine .intro (hprov _ rfl) ?_
  let wit : Constant F := Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  have hvalEq : (wit.toValue : SourceValue F) =
      Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  have hv0 : EvalExpr world [] (["value"].zip [Value.field ((U32.pack b0 b1 b2 b3 : Nat) : F)])
      (.var "value") h (Value.field ((U32.pack b0 b1 b2 b3 : Nat) : F)) h := .var (by simp)
  refine .letValue (bindings := [("raw", Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])])
    (hvalEq ▸ EvalExpr.hint hv0 (htyped4 (b0 : F) (b1 : F) (b2 : F) (b3 : F)))
    (by simp [World.matchPattern, matchPatternWith]) ?_
  refine .letValue (bindings := [("word", Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])])
    (.call (.cons (.var (by simp; rfl)) .nil)
      (by simpa [instanceName, Instance.symbol] using hff _ _ h hw'))
    (by simp [World.matchPattern, matchPatternWith]) ?_
  refine .letValue (bindings := [])
    (.builtin (.cons (.call (.cons (.var (by simp; rfl)) .nil)
      (by simpa [instanceName, Instance.symbol] using hcmp _ _ h hw'))
      (.cons (.var (by simp; rfl)) .nil))
      (by simp [Builtin.apply, evalAssertEq, Value.pointerFree]; rfl))
    (by simp [World.matchPattern, matchPatternWith]) ?_
  exact .var (by simp)

private theorem body_u32OfFieldFn :
    u32OfFieldFn.body =
      .letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                         .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
        (.hint (.array .field 8) (.var "x") "bytes_le")
        (.letValue (.bind "lo")
          (.call "UInt32::from_fields" (some []) [.array [.var "h0", .var "h1", .var "h2", .var "h3"]])
          (.letValue (.bind "hi")
            (.call "UInt32::from_fields" (some []) [.array [.var "h4", .var "h5", .var "h6", .var "h7"]])
            (.letValue .wildcard
              (.builtin (.assertEq (Lower.assertion "u32_of_field: top byte zero")) [.var "h7", .literal 0])
              (.letValue .wildcard
                (.builtin (.assertEq (Lower.assertion "u32_of_field: recomposition"))
                  [.binary .add
                    (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "lo"]])
                    (.binary .mul (.literal (2 ^ 32))
                      (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "hi"]])),
                   .var "x"])
                (.var "lo"))))) := rfl

/-- Constructive `Prog::u32_of_field` bridge directly from `TypedLower.u32OfFieldFn`:
for any `n < 2^56` and checked 4-byte `w` packing `n % 2^32`, builds a complete
`EvalFn` derivation of `Prog::u32_of_field [.field (n : F)]` returning `w` with unchanged heap! -/
theorem evalFn_u32_of_field_mk {world : World F}
    (hprov : WorldProvidesFn world (qualified "u32_of_field") ["x"]
      (qualifyExprF F u32OfFieldFn.body))
    (htyped8 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 : F,
      world.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore
        (.tuple [.field c0, .field c1, .field c2, .field c3,
                 .field c4, .field c5, .field c6, .field c7]) = true)
    (hff : ∀ k w h, isU32Val k w → EvalFn world "UInt32::from_fields" [w] h w h)
    (hcmp : ∀ k w h, isU32Val k w → EvalFn world "UInt32::compact" [w] h (.field (k : F)) h)
    (hcf : ∀ (x : F) h, EvalFn world "UInt32::compact_field" [.field x] h (.field x) h)
    {n : Nat} (hn : n < natLimit) {w : SourceValue F} (hw : isU32Val (n % U32.base) w)
    (h : Heap F) :
    EvalFn world (qualified "u32_of_field") [.field (n : F)] h w h := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, hloPack, rfl⟩ := hw
  set hi := n / U32.base
  have hhiLt : hi < 2 ^ 24 := by unfold hi U32.base natLimit at *; omega
  set b4 := hi % 256
  set b5 := (hi / 256) % 256
  set b6 := (hi / 65536) % 256
  have h4 : b4 < 256 := Nat.mod_lt _ (by omega)
  have h5 : b5 < 256 := Nat.mod_lt _ (by omega)
  have h6 : b6 < 256 := Nat.mod_lt _ (by omega)
  have hhiPack : hi = U32.pack b4 b5 b6 0 := by
    have hdiv : hi / 256 / 256 = hi / 65536 := by rw [Nat.div_div_eq_div_mul]
    have h6eq : b6 = hi / 65536 := Nat.mod_eq_of_lt (by omega)
    unfold b4 b5 U32.pack
    omega
  have hrecomp : U32.pack b0 b1 b2 b3 + 2 ^ 32 * U32.pack b4 b5 b6 0 = n := by
    rw [← hloPack, ← hhiPack]; unfold hi U32.base; omega
  have hloVal : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩
  have hhiVal : isU32Val (U32.pack b4 b5 b6 0)
      (.tuple [.field (b4 : F), .field (b5 : F), .field (b6 : F), .field ((0 : Nat) : F)]) :=
    ⟨b4, b5, b6, 0, h4, h5, h6, by omega, rfl, rfl⟩
  refine .intro (hprov _ rfl) ?_
  rw [body_u32OfFieldFn]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    TypedGadgets.qualifyName_u32_from_fields,
    TypedGadgets.qualifyName_u32_compact_field,
    TypedGadgets.qualifyName_u32_compact,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map]
  let wit : Constant F := Value.tuple
    [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
     .field (b4 : F), .field (b5 : F), .field (b6 : F), .field ((0 : Nat) : F)]
  have hvalEq : (wit.toValue : SourceValue F) =
      Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
                   .field (b4 : F), .field (b5 : F), .field (b6 : F), .field ((0 : Nat) : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  have hv0 : EvalExpr world [] (["x"].zip [Value.field (n : F)])
      (.var "x") h (Value.field (n : F)) h := .var (by simp)
  refine .letValue (bindings :=
      [("h0", .field (b0 : F)), ("h1", .field (b1 : F)), ("h2", .field (b2 : F)), ("h3", .field (b3 : F)),
       ("h4", .field (b4 : F)), ("h5", .field (b5 : F)), ("h6", .field (b6 : F)), ("h7", .field ((0 : Nat) : F))])
    (hvalEq ▸ EvalExpr.hint hv0
      (htyped8 (b0 : F) (b1 : F) (b2 : F) (b3 : F) (b4 : F) (b5 : F) (b6 : F) ((0 : Nat) : F)))
    (matchPattern_array_binds8 "h0" "h1" "h2" "h3" "h4" "h5" "h6" "h7" _ _ _ _ _ _ _ _) ?_
  refine .letValue (bindings := [("lo", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])])
    (.call (.cons (.array (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl))
      (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl)) .nil))))) .nil)
      (by simpa [instanceName, Instance.symbol] using hff _ _ h hloVal))
    (by simp [World.matchPattern, matchPatternWith]) ?_
  refine .letValue (bindings := [("hi", .tuple [.field (b4 : F), .field (b5 : F), .field (b6 : F), .field ((0 : Nat) : F)])])
    (.call (.cons (.array (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl))
      (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl)) .nil))))) .nil)
      (by simpa [instanceName, Instance.symbol] using hff _ _ h hhiVal))
    (by simp [World.matchPattern, matchPatternWith]) ?_
  refine .letValue (bindings := [])
    (.builtin (.cons (.var (by simp; rfl)) (.cons .literal .nil))
      (by simp [Builtin.apply, evalAssertEq, Value.pointerFree]; rfl))
    (by simp [World.matchPattern, matchPatternWith]) ?_
  have hcast : ((U32.pack b0 b1 b2 b3 : Nat) : F) +
      ((4294967296 : Nat) : F) * ((U32.pack b4 b5 b6 0 : Nat) : F) = (n : F) := by
    rw [← Nat.cast_mul, ← Nat.cast_add]; exact congrArg Nat.cast hrecomp
  have hcast' : ((U32.pack b0 b1 b2 b3 : Nat) : F) +
      (4294967296 : F) * ((U32.pack b4 b5 b6 0 : Nat) : F) = (n : F) := by
    simpa only [Nat.cast_ofNat] using hcast
  refine .letValue (bindings := [])
    (.builtin (.cons
      (.binary
        (.call (.cons (.call (.cons (.var (by simp; rfl)) .nil)
          (by simpa [instanceName, Instance.symbol] using hcmp _ _ h hloVal)) .nil)
          (by simpa [instanceName, Instance.symbol] using hcf _ h))
        (.binary .literal
          (.call (.cons (.call (.cons (.var (by simp; rfl)) .nil)
            (by simpa [instanceName, Instance.symbol] using hcmp _ _ h hhiVal)) .nil)
            (by simpa [instanceName, Instance.symbol] using hcf _ h))
          (by simp [evalBinOp]; rfl))
        (by simp [evalBinOp]; rfl))
      (.cons (.var (by simp; rfl)) .nil))
      (by simp [Builtin.apply, evalAssertEq, Value.pointerFree, hcast']; rfl))
    (by simp [World.matchPattern, matchPatternWith]) ?_
  exact .var (by simp)

/-- Standard-library self-containment: any evaluation of a non-`"Prog::"` function
transfers between worlds agreeing with `w0` on auxiliary tables and non-`"Prog::"`
definitions. -/
def LibSelfContained (w0 : World F) : Prop :=
  ∀ (w1 w2 : World F) (nm : String) (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
    SameAuxWorld w1 w0 → SameAuxWorld w2 w0 →
    (∀ m a, isProgQName m = false → w1.prepare m a = w0.prepare m a) →
    (∀ m a, isProgQName m = false → w2.prepare m a = w0.prepare m a) →
    isProgQName nm = false →
    EvalFn w1 nm args h r h' → EvalFn w2 nm args h r h'

mutual

/-- Syntactic predicate: `e` contains no calls to inlinable user functions (`f*` / `jp*`). -/
def noInlinableCalls : Expr → Bool
  | .call nm _ xs =>
    !(nm.startsWith "f" || nm.startsWith "j") && noInlinableCallsList xs
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => noInlinableCallsList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => noInlinableCalls x
  | .binary _ l r => noInlinableCalls l && noInlinableCalls r
  | .letValue _ v b => noInlinableCalls v && noInlinableCalls b
  | .matchValue s arms => noInlinableCalls s && noInlinableCallsArms arms
  | .literal _ | .var _ | .global _ _ => true

def noInlinableCallsList : List Expr → Bool
  | [] => true
  | x :: xs => noInlinableCalls x && noInlinableCallsList xs

def noInlinableCallsArms : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => noInlinableCalls b && noInlinableCallsArms rest

end

/-- An arithmetic helper function whose body has no calls to inlinable `f*`/`jp*` functions
and is already a fixpoint of `simpExpr 16` and `simpExpr 32`. -/
def IsFixedHelper (f : Fn) : Prop :=
  noInlinableCalls f.body = true ∧
  simpExpr 16 [] [] [] f.body = f.body ∧
  simpExpr 32 [] [] [] f.body = f.body

/-- Arithmetic-helper self-containment: evaluations of `Prog::u32_of_field`, `Prog::u32_shr`,
`Prog::u32_shl`, and `Prog::u32_mul` transfer between worlds agreeing with `w0` on auxiliary
tables, non-`"Prog::"` definitions, and all `IsFixedHelper` functions in `fns`. -/
def HelpersSelfContained (w0 : World F) (fns : List Fn) : Prop :=
  ∀ (w1 w2 : World F) (nm : String) (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
    SameAuxWorld w1 w0 → SameAuxWorld w2 w0 →
    (∀ m a, isProgQName m = false → w1.prepare m a = w0.prepare m a) →
    (∀ m a, isProgQName m = false → w2.prepare m a = w0.prepare m a) →
    (∀ f ∈ fns, IsFixedHelper f → ∀ a, w1.prepare (qualified f.name) a = w0.prepare (qualified f.name) a) →
    (∀ f ∈ fns, IsFixedHelper f → ∀ a, w2.prepare (qualified f.name) a = w0.prepare (qualified f.name) a) →
    (nm = qualified "u32_of_field" ∨ nm = qualified "u32_shr" ∨
     nm = qualified "u32_shl" ∨ nm = qualified "u32_mul") →
    EvalFn w1 nm args h r h' → EvalFn w2 nm args h r h'

/-- Transfer `U32WorldSpec` from `w0` to any world `w'` agreeing with `w0` on auxiliary tables,
non-`"Prog::"` definitions, and `IsFixedHelper` functions in `fns`. -/
theorem U32WorldSpec.transfer {w0 w' : World F} {fns : List Fn}
    (spec : U32WorldSpec w0)
    (hLib : LibSelfContained w0)
    (hHelp : HelpersSelfContained w0 fns)
    (haux : SameAuxWorld w' w0)
    (hNonProg : ∀ m a, isProgQName m = false → w'.prepare m a = w0.prepare m a)
    (hFixed : ∀ f ∈ fns, IsFixedHelper f → ∀ a, w'.prepare (qualified f.name) a = w0.prepare (qualified f.name) a) :
    U32WorldSpec w' := by
  have toW0 : ∀ nm args h r h', isProgQName nm = false → EvalFn w' nm args h r h' → EvalFn w0 nm args h r h' :=
    fun nm args h r h' hnp ev => hLib w' w0 nm args h h' r haux (.refl w0) hNonProg (fun _ _ _ => rfl) hnp ev
  have toW' : ∀ nm args h r h', isProgQName nm = false → EvalFn w0 nm args h r h' → EvalFn w' nm args h r h' :=
    fun nm args h r h' hnp ev => hLib w0 w' nm args h h' r (.refl w0) haux (fun _ _ _ => rfl) hNonProg hnp ev
  have hToW0 : ∀ nm args h r h',
      (nm = qualified "u32_of_field" ∨ nm = qualified "u32_shr" ∨
       nm = qualified "u32_shl" ∨ nm = qualified "u32_mul") →
      EvalFn w' nm args h r h' → EvalFn w0 nm args h r h' :=
    fun nm args h r h' hnm ev =>
      hHelp w' w0 nm args h h' r haux (.refl w0) hNonProg (fun _ _ _ => rfl) hFixed (fun _ _ _ _ => rfl) hnm ev
  have hToW' : ∀ nm args h r h',
      (nm = qualified "u32_of_field" ∨ nm = qualified "u32_shr" ∨
       nm = qualified "u32_shl" ∨ nm = qualified "u32_mul") →
      EvalFn w0 nm args h r h' → EvalFn w' nm args h r h' :=
    fun nm args h r h' hnm ev =>
      hHelp w0 w' nm args h h' r (.refl w0) haux (fun _ _ _ => rfl) hNonProg (fun _ _ _ _ => rfl) hFixed hnm ev
  refine
    { fc := spec.fc
      peep :=
        { add := fun a b wa wb h r h' ha hb ev => spec.peep.add a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
          add3 := fun a b c wa wb wc h r h' ha hb hc ev => spec.peep.add3 a b c wa wb wc h r h' ha hb hc (toW0 _ _ _ _ _ rfl ev)
          xor := fun a b wa wb h r h' ha hb ev => spec.peep.xor a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
          or := fun a b wa wb h r h' ha hb ev => spec.peep.or a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
          rotr8 := fun a wa h r h' ha ev => spec.peep.rotr8 a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          rotr16 := fun a wa h r h' ha ev => spec.peep.rotr16 a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          xor_rotr7 := fun a b wa wb h r h' ha hb ev => spec.peep.xor_rotr7 a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
          xor_rotr12 := fun a b wa wb h r h' ha hb ev => spec.peep.xor_rotr12 a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
          to_bytes := fun a wa h r h' ha ev => spec.peep.to_bytes a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          from_bytes := fun a wa h r h' ha ev => spec.peep.from_bytes a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          u8_from_fields := fun v1 v2 h r h' ev => spec.peep.u8_from_fields v1 v2 h r h' (toW0 _ _ _ _ _ rfl ev)
          shr := fun a b wa wb h r h' ha hb ev => spec.peep.shr a b wa wb h r h' ha hb (hToW0 _ _ _ _ _ (Or.inr (Or.inl rfl)) ev)
          shl := fun a b wa wb h r h' ha hb ev => spec.peep.shl a b wa wb h r h' ha hb (hToW0 _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))) ev) }
      tg :=
        { compact := fun a wa h r h' ha ev => spec.tg.compact a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          compact_field := fun v h r h' ev => spec.tg.compact_field v h r h' (toW0 _ _ _ _ _ rfl ev)
          from_fields := fun b0 b1 b2 b3 h r h' ev => spec.tg.from_fields b0 b1 b2 b3 h r h' (toW0 _ _ _ _ _ rfl ev)
          from_field := fun v h r h' ev => spec.tg.from_field v h r h' (toW0 _ _ _ _ _ rfl ev)
          to_bytes := fun a wa h r h' ha ev => spec.tg.to_bytes a wa h r h' ha (toW0 _ _ _ _ _ rfl ev)
          u8_to_field := fun b h r h' ev => spec.tg.u8_to_field b h r h' (toW0 _ _ _ _ _ rfl ev) }
      from_fields_any := fun v h r h' ev => spec.from_fields_any v h r h' (toW0 _ _ _ _ _ rfl ev)
      sub := fun a b wa wb h r h' ha hb ev => spec.sub a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      and := fun a b wa wb h r h' ha hb ev => spec.and a b wa wb h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      u32_of_field := fun v h r h' ev => spec.u32_of_field v h r h' (hToW0 _ _ _ _ _ (Or.inl rfl) ev)
      u32_mul := fun a b wa wb h r h' ha hb ev => spec.u32_mul a b wa wb h r h' ha hb (hToW0 _ _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))) ev)
      u32_sub_borrow := fun a b h r h' ha hb ev => spec.u32_sub_borrow a b h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      u32_expand := fun a h r h' ha ev => spec.u32_expand a h r h' ha (toW0 _ _ _ _ _ rfl ev)
      u32_compact_from_field := fun v h r h' ev => spec.u32_compact_from_field v h r h' (toW0 _ _ _ _ _ rfl ev)
      u8_xor := fun a b h r h' ha hb ev => spec.u8_xor a b h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      u8_and := fun a b h r h' ha hb ev => spec.u8_and a b h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      u8_or := fun a b h r h' ha hb ev => spec.u8_or a b h r h' ha hb (toW0 _ _ _ _ _ rfl ev)
      compact_mk := fun n w h hw => toW' _ _ _ _ _ rfl (spec.compact_mk n w h hw)
      compact_field_mk := fun x h => toW' _ _ _ _ _ rfl (spec.compact_field_mk x h)
      from_fields_mk := fun n w h hw => toW' _ _ _ _ _ rfl (spec.from_fields_mk n w h hw)
      from_field_mk := fun n w h hw => toW' _ _ _ _ _ rfl (spec.from_field_mk n w h hw)
      u32_of_field_mk := fun n w h hn hw => hToW' _ _ _ _ _ (Or.inl rfl) (spec.u32_of_field_mk n w h hn hw)
      add_mk := fun a b wa wb wr h ha hb hr => toW' _ _ _ _ _ rfl (spec.add_mk a b wa wb wr h ha hb hr)
      sub_mk := fun a b wa wb wr h ha hb hr => toW' _ _ _ _ _ rfl (spec.sub_mk a b wa wb wr h ha hb hr)
      xor_mk := fun a b wa wb wr h ha hb hr => toW' _ _ _ _ _ rfl (spec.xor_mk a b wa wb wr h ha hb hr)
      or_mk := fun a b wa wb wr h ha hb hr => toW' _ _ _ _ _ rfl (spec.or_mk a b wa wb wr h ha hb hr)
      shr_mk := fun a b wa wb wr h ha hb hr => hToW' _ _ _ _ _ (Or.inr (Or.inl rfl)) (spec.shr_mk a b wa wb wr h ha hb hr)
      shl_mk := fun a b wa wb wr h ha hb hr => hToW' _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))) (spec.shl_mk a b wa wb wr h ha hb hr) }

end U32Spec

/-! ### Typing Judgment (`PatHasTy`, `HasTy`, `ProgWellTyped`) & Soundness (`evalExpr_valOk`) -/

section HasTyDef

mutual

/-- Typing judgment for simple patterns: `PatHasTy enums p t Δ` checks `p` against `t`
and produces the ordered list of newly bound variable types `Δ`. -/
inductive PatHasTy (enums : List Aiur.Generic.EnumDecl) : Pat → Lower.Ty → TyEnv → Prop where
  | wildcard {t : Lower.Ty} : PatHasTy enums .wildcard t []
  | literal {n : Nat} : PatHasTy enums (.literal n) .field []
  | bind {x : String} {t : Lower.Ty} : PatHasTy enums (.bind x) t [(x, t)]
  | tuple {ps : List Pat} {ts : List Lower.Ty} {Δ : TyEnv}
      (items : PatListHasTy enums ps ts Δ) :
      PatHasTy enums (.tuple ps) (.tuple ts) Δ
  | array {ps : List Pat} {t : Lower.Ty} {n : Nat} {Δ : TyEnv}
      (items : PatListHasTy enums ps (List.replicate ps.length t) Δ) :
      PatHasTy enums (.array ps) (.array t n) Δ
  | construct {en ctor : String} {ps : List Pat} {fts : List Lower.Ty} {Δ : TyEnv}
      (hne4 : en ≠ "UInt64::U64")
      (hctor : findCtorFields enums en ctor = some fts)
      (items : PatListHasTy enums ps fts Δ) :
      PatHasTy enums (.construct (.named en []) ctor ps) (.named en []) Δ

inductive PatListHasTy (enums : List Aiur.Generic.EnumDecl) :
    List Pat → List Lower.Ty → TyEnv → Prop where
  | nil : PatListHasTy enums [] [] []
  | cons {p : Pat} {t : Lower.Ty} {Δ1 : TyEnv} {ps : List Pat} {ts : List Lower.Ty} {Δ2 : TyEnv}
      (hd : PatHasTy enums p t Δ1)
      (tl : PatListHasTy enums ps ts Δ2) :
      PatListHasTy enums (p :: ps) (t :: ts) (Δ1 ++ Δ2)

end

mutual

theorem PatHasTy.isSimple {enums : List Aiur.Generic.EnumDecl} :
    ∀ {p : Pat} {t : Lower.Ty} {Δ : TyEnv}, PatHasTy enums p t Δ → isSimplePat p = true
  | _, _, _, .wildcard => rfl
  | _, _, _, .literal => rfl
  | _, _, _, .bind => rfl
  | _, _, _, .tuple items => items.isSimple
  | _, _, _, .array items => items.isSimple
  | _, _, _, .construct _ _ items => items.isSimple

theorem PatListHasTy.isSimple {enums : List Aiur.Generic.EnumDecl} :
    ∀ {ps : List Pat} {ts : List Lower.Ty} {Δ : TyEnv}, PatListHasTy enums ps ts Δ → isSimplePatList ps = true
  | _, _, _, .nil => rfl
  | _, _, _, .cons hd tl => by simp [isSimplePatList, hd.isSimple, tl.isSimple]

end

mutual

theorem PatHasTy.dom_eq {enums : List Aiur.Generic.EnumDecl} :
    ∀ {p : Pat} {t : Lower.Ty} {Δ : TyEnv}, PatHasTy enums p t Δ → Δ.map Prod.fst = patBoundVars p
  | _, _, _, .wildcard => rfl
  | _, _, _, .literal => rfl
  | _, _, _, .bind => rfl
  | _, _, _, .tuple items => items.dom_eq
  | _, _, _, .array items => items.dom_eq
  | _, _, _, .construct _ _ items => items.dom_eq

theorem PatListHasTy.dom_eq {enums : List Aiur.Generic.EnumDecl} :
    ∀ {ps : List Pat} {ts : List Lower.Ty} {Δ : TyEnv},
      PatListHasTy enums ps ts Δ → Δ.map Prod.fst = patListBoundVars ps
  | _, _, _, .nil => rfl
  | _, _, _, .cons hd tl => by simp [patListBoundVars, hd.dom_eq, tl.dom_eq]

end

/-- Result type of an Aiur `Builtin`: `.ptrEq` yields a boolean `.field` (`0`/`1`), while
assertions/debug/ascribe yield unit `.tuple []`. Both are unconditionally `ValOk`-trivial. -/
def builtinResultTy : Builtin → Lower.Ty
  | .ptrEq => .field
  | _ => .tuple []

mutual

/-- Sound typing judgment for plain `TypedLower` / `InlineFuse` / `Peephole` expressions. -/
inductive HasTy (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl) :
    TyEnv → Expr → Lower.Ty → Prop where
  | literal {Γ : TyEnv} {n : Nat} : HasTy sigs enums Γ (.literal n) .field
  | var {Γ : TyEnv} {x : String} {t : Lower.Ty} (hl : Γ.lookup x = some t) :
      HasTy sigs enums Γ (.var x) t
  | tuple {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty}
      (items : HasTyList sigs enums Γ xs ts) :
      HasTy sigs enums Γ (.tuple xs) (.tuple ts)
  | array {Γ : TyEnv} {xs : List Expr} {t : Lower.Ty} {n : Nat}
      (hlen : xs.length = n)
      (items : HasTyList sigs enums Γ xs (List.replicate n t)) :
      HasTy sigs enums Γ (.array xs) (.array t n)
  | «repeat» {Γ : TyEnv} {x : Expr} {t : Lower.Ty} {n : Nat}
      (hx : HasTy sigs enums Γ x t) :
      HasTy sigs enums Γ (.repeat x n) (.array t n)
  | index {Γ : TyEnv} {x : Expr} {t : Lower.Ty} {n i : Nat}
      (hx : HasTy sigs enums Γ x (.array t n)) :
      HasTy sigs enums Γ (.index x i) t
  | project {Γ : TyEnv} {x : Expr} {ts : List Lower.Ty} {i : Nat} {ti : Lower.Ty}
      (hx : HasTy sigs enums Γ x (.tuple ts))
      (hget : ts[i]? = some ti) :
      HasTy sigs enums Γ (.project x i) ti
  | slice {Γ : TyEnv} {x : Expr} {t : Lower.Ty} {n m a : Nat} {b : Option Nat}
      (hnot : t ≠ u8Ty)
      (hx : HasTy sigs enums Γ x (.array t n)) :
      HasTy sigs enums Γ (.slice x a b) (.array t m)
  | construct {Γ : TyEnv} {en ctor : String} {xs : List Expr} {fts : List Lower.Ty}
      (hne1 : en ≠ "UInt32::U32") (hne2 : en ≠ "UInt32::Compact")
      (hne3 : en ≠ "UInt8::U8") (hne4 : en ≠ "UInt64::U64")
      (hctor : findCtorFields enums en ctor = some fts)
      (items : HasTyList sigs enums Γ xs fts) :
      HasTy sigs enums Γ (.construct en (some []) ctor xs) (.named en [])
  | builtin {Γ : TyEnv} {op : Builtin} {xs : List Expr} {ts : List Lower.Ty}
      (items : HasTyList sigs enums Γ xs ts) :
      HasTy sigs enums Γ (.builtin op xs) (builtinResultTy op)
  | store {Γ : TyEnv} {x : Expr} {t : Lower.Ty}
      (hx : HasTy sigs enums Γ x t) :
      HasTy sigs enums Γ (.store x) (.ptr t)
  | load {Γ : TyEnv} {x : Expr} {t : Lower.Ty}
      (hx : HasTy sigs enums Γ x (.ptr t)) :
      HasTy sigs enums Γ (.load x) t
  | hint {Γ : TyEnv} {t tx : Lower.Ty} {x : Expr} {ch : String}
      (hfo : isFieldOnlyTy t = true)
      (hx : HasTy sigs enums Γ x tx) :
      HasTy sigs enums Γ (.hint t x ch) t
  | neg {Γ : TyEnv} {x : Expr}
      (hx : HasTy sigs enums Γ x .field) :
      HasTy sigs enums Γ (.neg x) .field
  | binary {Γ : TyEnv} {op : BinOp} {l r : Expr}
      (hl : HasTy sigs enums Γ l .field)
      (hr : HasTy sigs enums Γ r .field) :
      HasTy sigs enums Γ (.binary op l r) .field
  | call {Γ : TyEnv} {nm : String} {xs : List Expr} {ptys : List Lower.Ty} {rty : Lower.Ty}
      (hsig : sigs (qualifyName nm) = some (ptys, rty))
      (items : HasTyList sigs enums Γ xs ptys) :
      HasTy sigs enums Γ (.call nm (some []) xs) rty
  | letValue {Γ : TyEnv} {p : Pat} {x b : Expr} {tx tb : Lower.Ty} {Δ : TyEnv}
      (hx : HasTy sigs enums Γ x tx)
      (hp : PatHasTy enums p tx Δ)
      (hb : HasTy sigs enums (Δ ++ Γ) b tb) :
      HasTy sigs enums Γ (.letValue p x b) tb
  | matchValue {Γ : TyEnv} {s : Expr} {arms : List (Pat × Expr)} {ts tb : Lower.Ty}
      (hs : HasTy sigs enums Γ s ts)
      (harms : HasTyArms sigs enums Γ ts arms tb) :
      HasTy sigs enums Γ (.matchValue s arms) tb

inductive HasTyList (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl) :
    TyEnv → List Expr → List Lower.Ty → Prop where
  | nil {Γ : TyEnv} : HasTyList sigs enums Γ [] []
  | cons {Γ : TyEnv} {x : Expr} {t : Lower.Ty} {xs : List Expr} {ts : List Lower.Ty}
      (hd : HasTy sigs enums Γ x t)
      (tl : HasTyList sigs enums Γ xs ts) :
      HasTyList sigs enums Γ (x :: xs) (t :: ts)

inductive HasTyArms (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl) :
    TyEnv → Lower.Ty → List (Pat × Expr) → Lower.Ty → Prop where
  | nil {Γ : TyEnv} {ts tb : Lower.Ty} : HasTyArms sigs enums Γ ts [] tb
  | cons {Γ : TyEnv} {p : Pat} {b : Expr} {rest : List (Pat × Expr)}
      {ts tb : Lower.Ty} {Δ : TyEnv}
      (hp : PatHasTy enums p ts Δ)
      (hb : HasTy sigs enums (Δ ++ Γ) b tb)
      (tl : HasTyArms sigs enums Γ ts rest tb) :
      HasTyArms sigs enums Γ ts ((p, b) :: rest) tb

end

mutual

theorem HasTy.isClean {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {e : Expr} {t : Lower.Ty}, HasTy sigs enums Γ e t → isCleanExpr e = true
  | _, _, _, .literal | _, _, _, .var _ => rfl
  | _, _, _, .tuple items | _, _, _, .array _ items | _, _, _, .construct _ _ _ _ _ items
  | _, _, _, .builtin items | _, _, _, .call _ items => items.isClean
  | _, _, _, .repeat hx | _, _, _, .index hx | _, _, _, .project hx _
  | _, _, _, .slice _ hx | _, _, _, .store hx | _, _, _, .load hx
  | _, _, _, .hint _ hx | _, _, _, .neg hx => hx.isClean
  | _, _, _, .binary hl hr => by simp [isCleanExpr, hl.isClean, hr.isClean]
  | _, _, _, .letValue hx hp hb => by simp [isCleanExpr, hp.isSimple, hx.isClean, hb.isClean]
  | _, _, _, .matchValue hs harms => by simp [isCleanExpr, hs.isClean, harms.isClean]

theorem HasTyList.isClean {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty}, HasTyList sigs enums Γ xs ts → isCleanList xs = true
  | _, _, _, .nil => rfl
  | _, _, _, .cons hd tl => by simp [isCleanList, hd.isClean, tl.isClean]

theorem HasTyArms.isClean {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {ts : Lower.Ty} {arms : List (Pat × Expr)} {tb : Lower.Ty},
      HasTyArms sigs enums Γ ts arms tb → isCleanArms arms = true
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons hp hb tl => by simp [isCleanArms, hp.isSimple, hb.isClean, tl.isClean]

end

theorem HasTy.isPlain {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {e : Expr} {t : Lower.Ty} (h : HasTy sigs enums Γ e t) :
    isPlainExpr e = true :=
  isPlainExpr_of_isCleanExpr h.isClean

theorem HasTyList.length_eq {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      HasTyList sigs enums Γ xs ts → xs.length = ts.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ tl => congrArg Nat.succ tl.length_eq

theorem HasTyArms.mem {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {ts tb : Lower.Ty} :
    ∀ {arms : List (Pat × Expr)} {p : Pat} {b : Expr},
      HasTyArms sigs enums Γ ts arms tb → (p, b) ∈ arms →
      ∃ Δ, PatHasTy enums p ts Δ ∧ HasTy sigs enums (Δ ++ Γ) b tb
  | _, _, _, .nil, hmem => by cases hmem
  | _, _, _, .cons hp hb tl, hmem => by
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨_, hp, hb⟩
    · exact tl.mem htl

theorem lookup_append_agree {Δ Γ1 Γ2 : TyEnv} {x : String}
    (h : x ∉ Δ.map Prod.fst → Γ1.lookup x = Γ2.lookup x) :
    (Δ ++ Γ1).lookup x = (Δ ++ Γ2).lookup x := by
  induction Δ with
  | nil => exact h (by simp)
  | cons hd tl ih =>
    rcases hd with ⟨nm, ty⟩
    simp only [List.cons_append, List.lookup]
    by_cases hx : x = nm
    · subst hx; simp
    · simp only [beq_false_of_ne hx]
      exact ih fun hnot => h (by simp [hx, hnot])

mutual

/-- Typing environment congruence: if `Γ1` and `Γ2` agree on all free variables of `e`,
then `HasTy sigs enums Γ1 e t` transfers to `Γ2`. -/
theorem hasTy_envAgree {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ1 Γ2 : TyEnv} {e : Expr} {t : Lower.Ty},
      HasTy sigs enums Γ1 e t →
      (∀ x, hasFreeVar x e = true → Γ1.lookup x = Γ2.lookup x) →
      HasTy sigs enums Γ2 e t
  | _, _, _, _, .literal, _ => .literal
  | _, _, _, _, .var hl, hag => .var (by rw [← hag _ (by simp [hasFreeVar])]; exact hl)
  | _, _, _, _, .tuple items, hag => .tuple (hasTyList_envAgree items hag)
  | _, _, _, _, .array hlen items, hag => .array hlen (hasTyList_envAgree items hag)
  | _, _, _, _, .repeat hx, hag => .repeat (hasTy_envAgree hx hag)
  | _, _, _, _, .index hx, hag => .index (hasTy_envAgree hx hag)
  | _, _, _, _, .project hx hget, hag => .project (hasTy_envAgree hx hag) hget
  | _, _, _, _, .slice hnot hx, hag => .slice hnot (hasTy_envAgree hx hag)
  | _, _, _, _, .construct h1 h2 h3 h4 hctor items, hag =>
    .construct h1 h2 h3 h4 hctor (hasTyList_envAgree items hag)
  | _, _, _, _, .builtin items, hag => .builtin (hasTyList_envAgree items hag)
  | _, _, _, _, .store hx, hag => .store (hasTy_envAgree hx hag)
  | _, _, _, _, .load hx, hag => .load (hasTy_envAgree hx hag)
  | _, _, _, _, .hint hfo hx, hag => .hint hfo (hasTy_envAgree hx hag)
  | _, _, _, _, .neg hx, hag => .neg (hasTy_envAgree hx hag)
  | _, _, _, _, .binary hl hr, hag =>
    .binary
      (hasTy_envAgree hl fun x hx => hag x (by simp [hasFreeVar, hx]))
      (hasTy_envAgree hr fun x hx => hag x (by simp [hasFreeVar, hx]))
  | _, _, _, _, .call hsig items, hag => .call hsig (hasTyList_envAgree items hag)
  | _, _, _, _, .letValue hx hp hb, hag =>
    .letValue
      (hasTy_envAgree hx fun x hfx => hag x (by simp [hasFreeVar, hfx]))
      hp
      (hasTy_envAgree hb fun x hfb => lookup_append_agree fun hnot => by
        rw [hp.dom_eq] at hnot
        exact hag x (by simp [hasFreeVar, hnot, hfb]))
  | _, _, _, _, .matchValue hs harms, hag =>
    .matchValue
      (hasTy_envAgree hs fun x hfs => hag x (by simp [hasFreeVar, hfs]))
      (hasTyArms_envAgree harms fun x hfa => hag x (by simp [hasFreeVar, hfa]))

theorem hasTyList_envAgree {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ1 Γ2 : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      HasTyList sigs enums Γ1 xs ts →
      (∀ x, hasFreeVarList x xs = true → Γ1.lookup x = Γ2.lookup x) →
      HasTyList sigs enums Γ2 xs ts
  | _, _, _, _, .nil, _ => .nil
  | _, _, _, _, .cons hd tl, hag =>
    .cons
      (hasTy_envAgree hd fun x hx => hag x (by simp [hasFreeVarList, hx]))
      (hasTyList_envAgree tl fun x hx => hag x (by simp [hasFreeVarList, hx]))

theorem hasTyArms_envAgree {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ {Γ1 Γ2 : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)},
      HasTyArms sigs enums Γ1 ts arms tb →
      (∀ x, hasFreeVarArms x arms = true → Γ1.lookup x = Γ2.lookup x) →
      HasTyArms sigs enums Γ2 ts arms tb
  | _, _, _, _, _, .nil, _ => .nil
  | _, _, _, _, _, .cons hp hb tl, hag =>
    .cons hp
      (hasTy_envAgree hb fun x hx => lookup_append_agree fun hnot => by
        rw [hp.dom_eq] at hnot
        exact hag x (by simp [hasFreeVarArms, hnot, hx]))
      (hasTyArms_envAgree tl fun x hx => hag x (by simp [hasFreeVarArms, hx]))

end

/-- Every function in `fns` is well-typed with respect to `sigs` and `enums`. -/
def ProgWellTyped (sigs : FnSigs) (enums : List Aiur.Generic.EnumDecl) (fns : List Fn) : Prop :=
  ∀ f ∈ fns, HasTy sigs enums f.params f.body f.result

/-! ### Typing Soundness & Typed World-Transfer (`evalExprN_transfer_typed`, `evalExpr_valOk`) -/

section EvalValOk

variable {F : Type} [Field F] [DecidableEq F]

private theorem forall₂_append {α β : Type} {R : α → β → Prop} {l1 l3 : List α} {l2 l4 : List β}
    (h1 : List.Forall₂ R l1 l2) (h2 : List.Forall₂ R l3 l4) :
    List.Forall₂ R (l1 ++ l3) (l2 ++ l4) := by
  induction h1 with
  | nil => exact h2
  | cons hd _ ih => exact .cons hd ih

mutual

/-- Matching a typed pattern `p` against a valid value `v` yields valid bindings for `Δ`. -/
theorem patHasTy_matchPattern {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {h : Heap F} {b : Nat} :
    ∀ {p : Pat} {t : Lower.Ty} {Δ : TyEnv} {v : SourceValue F} {bs : Environment F Nat},
      PatHasTy enums p t Δ →
      ValOk enums h b t v →
      world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) →
      List.Forall₂ (fun x d => x.1 = d.1 ∧ ValOk enums h b d.2 x.2) bs Δ
  | _, _, _, _, _, .wildcard, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; exact .nil
  | .literal n, _, _, v, _, .literal, _, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
    cases v with
    | field x =>
      by_cases hx : (n : F) = x
      · subst hx; simp [Aiur.Pattern.bindings] at hm; subst hm; exact .nil
      · simp [Aiur.Pattern.bindings, hx] at hm
    | _ => simp [Aiur.Pattern.bindings] at hm
  | _, _, _, _, _, .bind, hv, hm => by
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm; exact .cons ⟨rfl, hv⟩ .nil
  | _, _, _, v, _, .tuple (ps := ps) (ts := ts) items, hv, hm => by
    cases v with
    | tuple vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases hlen : (ps.length != vals.length) = true
      · simp [hlen, pure, Except.pure] at hm
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        have hlenEq : ps.length = vals.length := by
          simpa [bne_iff_ne] using hlen
        have hpts : ps.length = ts.length := patListHasTy_length items
        have htsLen : ts.length = vals.length := hpts.symm.trans hlenEq
        unfold ValOk at hv
        have hvalAll : List.Forall₂ (ValOk enums h b) ts vals :=
          List.forall₂_iff_get.mpr ⟨htsLen, fun i hi1 hi2 =>
            hv (ts[i], vals[i]) (mem_zip_of_getElem? (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2))⟩
        exact patListHasTy_matchList items hvalAll hm
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
  | _, _, _, v, _, .array (ps := ps) (t := t) (n := n) items, hv, hm => by
    cases v with
    | tuple vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases hlen : (ps.length != vals.length) = true
      · simp [hlen, pure, Except.pure] at hm
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        have hlenEq : ps.length = vals.length := by simpa [bne_iff_ne] using hlen
        have helems := ValOk_array_elem hv
        have hvalAll : List.Forall₂ (ValOk enums h b) (List.replicate ps.length t) vals :=
          List.forall₂_iff_get.mpr ⟨by simp [hlenEq], fun i hi1 hi2 => by
            simp only [List.get_eq_getElem, List.getElem_replicate]
            exact helems vals[i] (List.getElem_mem hi2)⟩
        exact patListHasTy_matchList items hvalAll hm
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
  | _, _, _, v, _, .construct (en := en) (ctor := ctor) (ps := ps) (fts := fts) hne4 hctor items, hv, hm => by
    cases v with
    | construct qen c vals =>
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, List.length_map] at hm
      by_cases htest : (qen != constructorName [] (qualifyTy (.named en [])) ||
          c != ctor || (ps.length != vals.length)) = true
      · simp [htest, pure, Except.pure] at hm
      · simp only [htest, Bool.false_eq_true, ↓reduceIte] at hm
        rw [matchListWith_attach, matchListWith_map, matchListWith_map] at hm
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at htest
        obtain ⟨⟨hqen, rfl⟩, hlenEq⟩ := htest
        have hcn : constructorName [] (qualifyTy (.named en [])) = qualifyName en := by
          simp [constructorName, qualifyTy, Aiur.Generic.Ty.toCore, Instance.symbol]
        rw [hcn] at hqen
        have hpts : ps.length = fts.length := patListHasTy_length items
        have hftsLen : fts.length = vals.length := hpts.symm.trans hlenEq
        unfold ValOk at hv
        by_cases he1 : en = "UInt32::U32"
        · subst he1; simp at hv; obtain ⟨_, _, _, _, _, _, _, _, _, _, hbad⟩ := hv; cases hbad
        · by_cases he2 : en = "UInt32::Compact"
          · subst he2; simp at hv
          · by_cases he3 : en = "UInt8::U8"
            · subst he3; simp at hv
            · simp only [beq_false_of_ne he1, beq_false_of_ne he2, beq_false_of_ne he3,
                beq_false_of_ne hne4, Bool.false_eq_true, ↓reduceIte] at hv
              have hv' := hv hqen
              rw [hctor] at hv'
              have hvalAll : List.Forall₂ (ValOk enums h b) fts vals :=
                List.forall₂_iff_get.mpr ⟨hftsLen, fun i hi1 hi2 =>
                  hv' (fts[i], vals[i]) (mem_zip_of_getElem? (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2))⟩
              exact patListHasTy_matchList items hvalAll hm
    | field _ | ptr _ _ | tuple _ =>
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm

theorem patListHasTy_matchList {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {h : Heap F} {b : Nat} :
    ∀ {ps : List Pat} {ts : List Lower.Ty} {Δ : TyEnv} {vs : List (SourceValue F)} {bs : Environment F Nat},
      PatListHasTy enums ps ts Δ →
      List.Forall₂ (ValOk enums h b) ts vs →
      matchListWith (fun q val => world.matchPattern [] h (qualifyPatF F q) val) ps vs = .ok (some bs) →
      List.Forall₂ (fun x d => x.1 = d.1 ∧ ValOk enums h b d.2 x.2) bs Δ
  | _, _, _, _, _, .nil, .nil, hml => by
    simp only [matchListWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
    subst hml; exact .nil
  | p :: ps, _ :: _, _, v :: vs, _, .cons hd tl, .cons hv hvs, hml => by
    simp only [matchListWith, bind, Except.bind] at hml
    cases h1 : world.matchPattern [] h (qualifyPatF F p) v with
    | error _ => rw [h1] at hml; cases hml
    | ok o1 =>
      cases o1 with
      | none => rw [h1] at hml; cases hml
      | some b1 =>
        rw [h1] at hml
        cases h2 : matchListWith (fun q val => world.matchPattern [] h (qualifyPatF F q) val) ps vs with
        | error _ => rw [h2] at hml; cases hml
        | ok o2 =>
          cases o2 with
          | none => rw [h2] at hml; cases hml
          | some b2 =>
            rw [h2] at hml
            simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hml
            subst hml
            exact forall₂_append (patHasTy_matchPattern hd hv h1) (patListHasTy_matchList tl hvs h2)

theorem patListHasTy_length {enums : List Aiur.Generic.EnumDecl} :
    ∀ {ps : List Pat} {ts : List Lower.Ty} {Δ : TyEnv},
      PatListHasTy enums ps ts Δ → ps.length = ts.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ tl => congrArg Nat.succ (patListHasTy_length tl)

end

/-- Library function calls preserve `ValOk` under `U32WorldSpec`. -/
theorem libFnSig_valOk {world : World F} {enums : List Aiur.Generic.EnumDecl}
    (spec : U32WorldSpec world) {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : libFnSig qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFn world qnm args h r h') :
    ValOk enums h' h'.length rty r := by
  unfold libFnSig at hsig
  split at hsig
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨b, hb'⟩ := (ValOk_u32 ..).mp hb
    obtain ⟨hr, _⟩ := spec.peep.add a b _ _ _ _ _ ha' hb' ev
    exact (ValOk_u32 ..).mpr ⟨_, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨b, hb'⟩ := (ValOk_u32 ..).mp hb
    obtain ⟨hr, _⟩ := spec.sub a b _ _ _ _ _ ha' hb' ev
    exact (ValOk_u32 ..).mpr ⟨_, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨b, hb'⟩ := (ValOk_u32 ..).mp hb
    obtain ⟨hr, _⟩ := spec.peep.xor a b _ _ _ _ _ ha' hb' ev
    exact (ValOk_u32 ..).mpr ⟨_, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨b, hb'⟩ := (ValOk_u32 ..).mp hb
    obtain ⟨hr, _⟩ := spec.and a b _ _ _ _ _ ha' hb' ev
    exact (ValOk_u32 ..).mpr ⟨_, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨b, hb'⟩ := (ValOk_u32 ..).mp hb
    obtain ⟨hr, _⟩ := spec.peep.or a b _ _ _ _ _ ha' hb' ev
    exact (ValOk_u32 ..).mpr ⟨_, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨b, hb'⟩ := (ValOk_u32 ..).mp hb
    obtain ⟨hr, _⟩ := spec.peep.xor_rotr7 a b _ _ _ _ _ ha' hb' ev
    exact (ValOk_u32 ..).mpr ⟨_, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨b, hb'⟩ := (ValOk_u32 ..).mp hb
    obtain ⟨hr, _⟩ := spec.peep.xor_rotr12 a b _ _ _ _ _ ha' hb' ev
    exact (ValOk_u32 ..).mpr ⟨_, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨b, hb'⟩ := (ValOk_u32 ..).mp hb
    obtain ⟨c, hc'⟩ := (ValOk_u32 ..).mp hc
    obtain ⟨hr, _⟩ := spec.peep.add3 a b c _ _ _ _ _ _ ha' hb' hc' ev
    exact (ValOk_u32 ..).mpr ⟨_, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | _⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨hr, _⟩ := spec.peep.rotr8 a _ _ _ _ ha' ev
    exact (ValOk_u32 ..).mpr ⟨_, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | _⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨hr, _⟩ := spec.peep.rotr16 a _ _ _ _ ha' ev
    exact (ValOk_u32 ..).mpr ⟨_, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | _⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨rfl, _⟩ := spec.peep.to_bytes a _ _ _ _ ha' ev
    exact (ValOk_u8Array4 ..).mpr ⟨a, ha'⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | _⟩
    obtain ⟨a, ha'⟩ := (ValOk_u8Array4 ..).mp ha
    obtain ⟨rfl, _⟩ := spec.peep.from_bytes a _ _ _ _ ha' ev
    exact (ValOk_u32 ..).mpr ⟨a, ha'⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | _⟩
    obtain ⟨a, ha'⟩ := (ValOk_u32 ..).mp ha
    obtain ⟨rfl, _⟩ := spec.tg.compact a _ _ _ _ ha' ev
    exact (ValOk_compact ..).mpr ⟨a, isU32Val_lt ha', rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨_, _ | _⟩
    obtain ⟨hr, _⟩ := spec.from_fields_any _ _ _ _ ev
    exact (ValOk_u32 ..).mpr hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨_, _ | _⟩
    obtain ⟨n, _, _, hr, _⟩ := spec.tg.from_field _ _ _ _ ev
    exact (ValOk_u32 ..).mpr ⟨n, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    obtain ⟨a, haLt, rfl⟩ := (ValOk_compact ..).mp ha
    obtain ⟨b, hbLt, rfl⟩ := (ValOk_compact ..).mp hb
    obtain ⟨⟨w, vf, rfl, n, hn⟩, _⟩ := spec.u32_sub_borrow a b h r h' haLt hbLt ev
    unfold ValOk
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (ValOk_u32 ..).mpr ⟨n, hn⟩
    · simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨_, _ | _⟩
    obtain ⟨hr, _⟩ := spec.u32_compact_from_field _ _ _ _ ev
    exact (ValOk_compact ..).mpr hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | _⟩
    obtain ⟨a, haLt, rfl⟩ := (ValOk_compact ..).mp ha
    obtain ⟨hr, _⟩ := spec.u32_expand a h r h' haLt ev
    exact (ValOk_u32 ..).mpr ⟨a, hr⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
    obtain ⟨_, a, b, haLt, hbLt, rfl, rfl, rfl⟩ := spec.peep.u8_from_fields _ _ _ _ _ ev
    unfold ValOk
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (ValOk_u8 ..).mpr ⟨a, haLt, rfl⟩
    · exact (ValOk_u8 ..).mpr ⟨b, hbLt, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    obtain ⟨a, haLt, rfl⟩ := (ValOk_u8 ..).mp ha
    obtain ⟨b, hbLt, rfl⟩ := (ValOk_u8 ..).mp hb
    obtain ⟨hr, _⟩ := spec.u8_xor a b h r h' haLt hbLt ev
    exact (ValOk_u8 ..).mpr hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    obtain ⟨a, haLt, rfl⟩ := (ValOk_u8 ..).mp ha
    obtain ⟨b, hbLt, rfl⟩ := (ValOk_u8 ..).mp hb
    obtain ⟨hr, _⟩ := spec.u8_and a b h r h' haLt hbLt ev
    exact (ValOk_u8 ..).mpr hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
    obtain ⟨a, haLt, rfl⟩ := (ValOk_u8 ..).mp ha
    obtain ⟨b, hbLt, rfl⟩ := (ValOk_u8 ..).mp hb
    obtain ⟨hr, _⟩ := spec.u8_or a b h r h' haLt hbLt ev
    exact (ValOk_u8 ..).mpr hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    unfold ValOk; cases r <;> simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    unfold ValOk; cases r <;> try trivial
    intro p hp
    have hm := (List.of_mem_zip hp).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 <;> rw [h1] <;> simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    unfold ValOk; cases r <;> try trivial
    intro p hp
    have hm := (List.of_mem_zip hp).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 <;> rw [h1] <;> simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
    simp
  · cases hsig

/-- Extended library function calls preserve `ValOk`: standard `libFnSig` callees use
`libFnSig_valOk`, while `extra` callees carry an explicit `isValOkTrivial enums rty = true`
guard discharging `ValOk` unconditionally via `valOk_of_isValOkTrivial`. -/
theorem libFnSigExt_valOk {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {extra : ExtraSigs} (spec : U32WorldSpec world) {qnm : String}
    {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : libFnSigExt enums extra qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFn world qnm args h r h') :
    ValOk enums h' h'.length rty r := by
  cases extra with
  | nil => exact libFnSig_valOk spec hsig hargs ev
  | cons hd tl =>
    unfold libFnSigExt at hsig
    dsimp only at hsig
    cases hlib : libFnSig qnm with
    | some sig =>
      rw [hlib, Option.some.injEq] at hsig
      subst hsig
      exact libFnSig_valOk spec hlib hargs ev
    | none =>
      rw [hlib] at hsig
      by_cases hp : isProgQName qnm = true
      · simp [hp] at hsig
      · have hnp : isProgQName qnm = false := Bool.eq_false_iff.mpr hp
        simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hsig
        cases hlk : (hd :: tl).lookup qnm with
        | none => rw [hlk] at hsig; cases hsig
        | some s =>
          rw [hlk] at hsig
          rcases s with ⟨pt, rt⟩
          cases htriv : isValOkTrivial enums rt with
          | false => simp [htriv] at hsig
          | true =>
            simp only [htriv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsig
            obtain ⟨rfl, rfl⟩ := hsig
            exact valOk_of_isValOkTrivial r htriv

section TransferTyped

set_option linter.unusedSectionVars false

private theorem transfer_matchPattern {w1 w2 : World F} (haux : SameAuxWorld w1 w2)
    {h : Heap F} {p : Pat} {v : SourceValue F} {bs : Environment F Nat}
    (hm : w1.matchPattern [] h (qualifyPatF F p) v = .ok (some bs)) :
    w2.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) := by
  rw [← haux.matchPattern_eq]; exact hm

private theorem transfer_selectArm {w1 w2 : World F} (haux : SameAuxWorld w1 w2)
    {h : Heap F} {v : SourceValue F} {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {res : Environment F Nat × Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm w1 [] h v arms = .ok (some res)) :
    SourceSemantics.selectArm w2 [] h v arms = .ok (some res) := by
  rw [← haux.selectArm_eq]; exact hsel

private theorem transfer_typed {w1 w2 : World F} (haux : SameAuxWorld w1 w2)
    {t : Aiur.Ty} {v : Constant F} (ht : w1.typed t v = true) :
    w2.typed t v = true := by
  rw [← haux.typed_eq]; exact ht

variable {w1 w2 : World F} {d : Nat} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl}
  (haux : SameAuxWorld w1 w2)
  (hcall : ∀ d' < d, ∀ qnm ptys rty args h r h',
    sigs qnm = some (ptys, rty) →
    List.Forall₂ (ValOk enums h h.length) ptys args →
    EvalFnN w1 d' qnm args h r h' →
    EvalFn w2 qnm args h r h' ∧ ValOk enums h' h'.length rty r)

include haux hcall in
mutual

/-- Simultaneous depth-indexed world transfer AND `ValOk` preservation for well-typed expressions. -/
theorem evalExprN_transfer_typed :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {e : Expr} {t : Lower.Ty}
      {h h' : Heap F} {r : SourceValue F},
      HasTy sigs enums Γ e t →
      EnvOk enums h h.length Γ locals →
      EvalExprN w1 d [] locals (qualifyExprF F e) h r h' →
      EvalExpr w2 [] locals (qualifyExprF F e) h r h' ∧ ValOk enums h' h'.length t r
  | _, _, _, _, _, _, _, .literal, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev
    exact ⟨.literal, by simp⟩
  | _, _, _, _, _, _, _, .var hl, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | var hfound =>
      obtain ⟨v, hv, hok⟩ := henv _ _ hl
      rw [hfound, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨_, rfl⟩ := hv
      exact ⟨.var hfound, hok⟩
  | _, _, _, _, _, _, _, .tuple items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | tuple xs =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed items henv xs
      refine ⟨.tuple xs2, ?_⟩
      unfold ValOk
      intro p hp
      obtain ⟨i, hi1, hpi⟩ := List.mem_iff_getElem.mp hp
      rw [List.getElem_zip] at hpi
      rw [← hpi]
      have hget := (List.forall₂_iff_get.mp hvals).2 i (by simp at hi1; omega) (by simp at hi1; omega)
      simpa [List.get_eq_getElem] using hget
  | _, _, _, _, _, _, _, .array (t := t) (n := n) hlen items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | array xs =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed items henv xs
      refine ⟨.array xs2, ValOk_array_of_elems ?_ ?_⟩
      · have := hvals.length_eq
        simp at this
        exact this.symm
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        have hlenEq := hvals.length_eq
        have hi' : i < (List.replicate n t).length := by omega
        have hget := (List.forall₂_iff_get.mp hvals).2 i hi' hi
        simpa [List.get_eq_getElem, List.getElem_replicate] using hget
  | _, _, _, _, _, _, _, .repeat hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | «repeat» item =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed hx henv item
      refine ⟨.repeat item2, ValOk_array_of_elems (List.length_replicate) ?_⟩
      intro x hxMem
      rw [List.eq_of_mem_replicate hxMem]
      exact hok
  | _, _, _, _, _, _, _, .index (i := idx) hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | index item hproj =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed hx henv item
      refine ⟨.index item2 hproj, ?_⟩
      rename_i val
      cases val with
      | tuple vs =>
        simp only [projectValue] at hproj
        cases hget : vs[idx]? with
        | none => rw [hget] at hproj; cases hproj
        | some res =>
          rw [hget] at hproj
          simp only [pure, Except.pure, Except.ok.injEq] at hproj
          subst hproj
          exact ValOk_array_elem hok _ (List.mem_of_getElem? hget)
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hproj
  | _, _, _, _, _, _, _, .project (i := idx) hx hget, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | project item hproj =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed hx henv item
      refine ⟨.project item2 hproj, ?_⟩
      rename_i val
      cases val with
      | tuple vs =>
        simp only [projectValue] at hproj
        cases hgv : vs[idx]? with
        | none => rw [hgv] at hproj; cases hproj
        | some res =>
          rw [hgv] at hproj
          simp only [pure, Except.pure, Except.ok.injEq] at hproj
          subst hproj
          unfold ValOk at hok
          exact hok (_, _) (mem_zip_of_getElem? hget hgv)
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hproj
  | _, _, _, _, _, _, _, .slice (t := t) (m := m) hnot hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | slice item hsliced =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed hx henv item
      refine ⟨.slice item2 hsliced, ?_⟩
      rename_i val
      cases val with
      | tuple vs =>
        simp only [sliceValue, bind, Except.bind, pure, Except.pure] at hsliced
        split at hsliced
        · cases hsliced
        · simp only [Except.ok.injEq] at hsliced
          subst hsliced
          unfold ValOk
          have hne : (t == u8Ty && m == 4) = false := by
            simp [beq_false_of_ne hnot]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          intro x hxMem
          exact ValOk_array_elem hok x (List.mem_of_mem_drop (List.mem_of_mem_take hxMem))
      | field _ | ptr _ _ | construct _ _ _ => simp [sliceValue] at hsliced
  | _, _, _, _, _, _, _, .construct h1 h2 h3 h4 hctor items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | construct xs =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed items henv xs
      refine ⟨.construct xs2, ?_⟩
      unfold ValOk
      simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
        beq_false_of_ne h4, Bool.false_eq_true, ↓reduceIte]
      intro _
      rw [hctor]
      intro p hp
      obtain ⟨i, hi1, hpi⟩ := List.mem_iff_getElem.mp hp
      rw [List.getElem_zip] at hpi
      rw [← hpi]
      have hget := (List.forall₂_iff_get.mp hvals).2 i (by simp at hi1; omega) (by simp at hi1; omega)
      simpa [List.get_eq_getElem] using hget
  | _, _, _, _, _, _, r, .builtin (op := op) items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | builtin xs ha =>
      obtain ⟨xs2, _⟩ := evalArgsN_transfer_typed items henv xs
      refine ⟨.builtin xs2 ha, ?_⟩
      cases op <;> (unfold builtinResultTy ValOk; cases r <;> simp)
  | _, _, _, _, _, _, _, .store hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | store item =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed hx henv item
      refine ⟨.store item2, ?_⟩
      unfold ValOk
      refine ⟨by simp, _, by simp, hok.mono (Heap.Extends.snoc _ _) (Nat.le_refl _)⟩
  | _, _, _, _, _, _, _, .load hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | load item hload =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed hx henv item
      refine ⟨.load item2 hload, ?_⟩
      rename_i val
      cases val with
      | ptr pt addr =>
        unfold ValOk at hok
        obtain ⟨hlt, w, hget, hw⟩ := hok
        simp only [loadValue, hget, pure, Except.pure] at hload
        split at hload
        · cases hload
        · simp only [bind, Except.bind, Except.ok.injEq] at hload
          subst hload
          exact hw.mono (Heap.Extends.refl _) (Nat.le_of_lt hlt)
      | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hload
  | _, _, _, _, _, _, _, .hint hfo hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | hint item ht =>
      obtain ⟨item2, _⟩ := evalExprN_transfer_typed hx henv item
      exact ⟨.hint item2 (transfer_typed haux ht), ValOk_of_isFieldOnlyTy _ hfo⟩
  | _, _, _, _, _, _, _, .neg hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | neg item hop =>
      obtain ⟨item2, _⟩ := evalExprN_transfer_typed hx henv item
      exact ⟨.neg item2 hop, by simp⟩
  | _, _, _, _, _, _, _, .binary hl hr, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      obtain ⟨el2, _⟩ := evalExprN_transfer_typed hl henv el
      have hext := el2.heap_extends
      obtain ⟨er2, _⟩ := evalExprN_transfer_typed hr (henv.mono hext hext.length_le) er
      exact ⟨.binary el2 er2 hop, by simp⟩
  | _, _, _, _, _, _, _, .call (nm := nm) hsig items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | call hlt xs cal =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed items henv xs
      have hinst : instanceName [] (qualifyName nm) (Option.map (List.map qualifyTy) (some [])) =
          qualifyName nm := by
        simp [instanceName, Instance.symbol]
      rw [hinst] at cal
      obtain ⟨cal2, hok⟩ := hcall _ hlt _ _ _ _ _ _ _ hsig hvals cal
      exact ⟨.call xs2 (by rw [hinst]; exact cal2), hok⟩
  | _, _, _, _, _, _, _, .letValue hx hp hb, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evX hm evB =>
      obtain ⟨evX2, hokX⟩ := evalExprN_transfer_typed hx henv evX
      have hext := evX2.heap_extends
      have hm2 := transfer_matchPattern haux hm
      have hbs := patHasTy_matchPattern hp hokX hm2
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      obtain ⟨evB2, hokB⟩ := evalExprN_transfer_typed hb henvB evB
      exact ⟨.letValue evX2 hm2 evB2, hokB⟩
  | _, _, _, _, _, _, _, .matchValue hs harms, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      obtain ⟨evS2, hokS⟩ := evalExprN_transfer_typed hs henv evS
      have hext := evS2.heap_extends
      have hsel2 := transfer_selectArm haux hsel
      have hsel2' := hsel2
      rw [map_qualifyArmsF] at hsel2'
      obtain ⟨p, b, hmem, rfl, hm⟩ := selectArm_map_inv hsel2'
      obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
      have hbs := patHasTy_matchPattern hp hokS hm
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      obtain ⟨evB2, hokB⟩ := evalExprN_transfer_typed hb henvB evB
      exact ⟨.matchValue evS2 hsel2 evB2, hokB⟩
termination_by _ _ e _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgsN_transfer_typed :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {xs : List Expr} {ts : List Lower.Ty}
      {h h' : Heap F} {vs : List (SourceValue F)},
      HasTyList sigs enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      EvalArgsN w1 d [] locals (xs.map (qualifyExprF F)) h vs h' →
      EvalArgs w2 [] locals (xs.map (qualifyExprF F)) h vs h' ∧
        List.Forall₂ (ValOk enums h' h'.length) ts vs
  | _, _, _, _, _, _, _, .nil, _, ev => by
    cases ev; exact ⟨.nil, .nil⟩
  | _, _, _, _, _, _, _, .cons hd tl, henv, ev => by
    cases ev with
    | cons evH evT =>
      obtain ⟨evH2, hokH⟩ := evalExprN_transfer_typed hd henv evH
      have hext1 := evH2.heap_extends
      obtain ⟨evT2, hokT⟩ := evalArgsN_transfer_typed tl (henv.mono hext1 hext1.length_le) evT
      have hext2 := evT2.heap_extends
      exact ⟨.cons evH2 evT2, .cons (hokH.mono hext2 hext2.length_le) hokT⟩
termination_by _ _ xs _ _ _ _ _ _ _ => sizeOf xs

end

end TransferTyped

variable {extra : ExtraSigs}

/-- **Generic Typed Program-Body Transformation Lifting Lemma:**
Lifts any per-function same-world body backward simulation (which may assume `EnvOk`
for all parameters and `HasTy`) to a full world-level `EvalFn wOpt → EvalFn wOrig ∧ ValOk`! -/
theorem world_transformBodies_typed_backward {wOpt wOrig : World F}
    {enums : List Aiur.Generic.EnumDecl} {fns fns' : List Fn}
    (haux : SameAuxWorld wOpt wOrig)
    (hnd : (fns.map (·.name)).Nodup)
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result)
      fns fns')
    (hOptHas : WorldHasFns wOpt fns')
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wOpt.prepare m a = wOrig.prepare m a)
    (hLib : LibSelfContained wOrig)
    (spec : U32WorldSpec wOrig)
    (hWT' : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns')
    (hBodySim : ∀ f f', f ∈ fns → f' ∈ fns' →
      f'.name = f.name → f'.params = f.params → f'.result = f.result →
      ∀ args h r h',
        List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
        EvalExpr wOrig [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExpr wOrig [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFn wOpt qnm args h r h') :
    EvalFn wOrig qnm args h r h' ∧ ValOk enums h' h'.length rty r := by
  have hPair : ∀ f' ∈ fns', ∃ f ∈ fns, f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result := by
    clear hnd hOptHas hOrigProv hNonProg hLib spec hWT' hBodySim hsig hargs ev
    induction hrel with
    | nil => intro _ h; cases h
    | cons h1 _ ih =>
      intro f' hf'
      rcases List.mem_cons.mp hf' with rfl | htl
      · exact ⟨_, List.mem_cons_self, h1.1, h1.2.1, h1.2.2⟩
      · obtain ⟨f, hf, hn, hp, hr⟩ := ih f' htl
        exact ⟨f, List.mem_cons_of_mem _ hf, hn, hp, hr⟩
  have hPairRev : ∀ f ∈ fns, ∃ f' ∈ fns', f'.name = f.name := by
    clear hPair hnd hOptHas hOrigProv hNonProg hLib spec hWT' hBodySim hsig hargs ev
    induction hrel with
    | nil => intro _ h; cases h
    | cons h1 _ ih =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | htl
      · exact ⟨_, List.mem_cons_self, h1.1⟩
      · obtain ⟨f', hf', hn⟩ := ih f htl
        exact ⟨f', List.mem_cons_of_mem _ hf', hn⟩
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  revert qnm ptys rty hsig args h h' r hargs ev evN
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro qnm ptys rty hsig args h h' r hargs _ evN
    have hcall : ∀ d' < d, ∀ qnm' ptys' rty' args' h1 r1 h2,
        fnSigsOfExt enums extra fns qnm' = some (ptys', rty') →
        List.Forall₂ (ValOk enums h1 h1.length) ptys' args' →
        EvalFnN wOpt d' qnm' args' h1 r1 h2 →
        EvalFn wOrig qnm' args' h1 r1 h2 ∧ ValOk enums h2 h2.length rty' r1 :=
      fun d' hlt qnm' ptys' rty' args' h1 r1 h2 hs' ha' e =>
        ih d' hlt hs' ha' e.toEvalFn e
    by_cases hex : ∃ f' ∈ fns', qualified f'.name = qnm
    · obtain ⟨f', hf', rfl⟩ := hex
      obtain ⟨f, hf, hnm, hpar, hres⟩ := hPair f' hf'
      have hfind : fns.find? (fun g => qualified g.name == qualified f'.name) = some f := by
        rw [hnm]; exact find?_eq_of_nodup hnd hf
      unfold fnSigsOfExt at hsig
      rw [hfind] at hsig
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      cases evN with
      | intro prep body =>
        obtain ⟨rfl, hlen, rfl, rfl⟩ := hOptHas f' hf' args _ _ _ prep
        have henv : EnvOk enums h h.length f'.params ((f'.params.map Prod.fst).zip args) := by
          rw [hpar]; exact envOk_zip hargs
        have ⟨bodyOrig, hok⟩ := evalExprN_transfer_typed haux hcall (hWT' f' hf') henv body
        have bodyOrig' : EvalExpr wOrig [] ((f.params.map Prod.fst).zip args)
            (qualifyExprF F f'.body) h r h' := by
          rw [← hpar]; exact bodyOrig
        have bodySim := hBodySim f f' hf hf' hnm hpar hres args h r h' hargs bodyOrig'
        have prepOrig : wOrig.prepare (qualified f'.name) args =
            .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F f.body) := by
          rw [hnm]
          exact hOrigProv f hf args (by rw [← hpar]; exact hlen)
        exact ⟨.intro prepOrig bodySim, by rw [← hres]; exact hok⟩
      | returned prep body =>
        obtain ⟨rfl, _, rfl, rfl⟩ := hOptHas f' hf' args _ _ _ prep
        exact False.elim (no_evalExit_of_plain
          (by rw [isPlainExpr_qualifyExprF]; exact (hWT' f' hf').isPlain) body.toEvalExit)
    · have hnotFns : ∀ f ∈ fns, qualified f.name ≠ qnm := by
        intro f hf heq
        obtain ⟨f', hf', hnm⟩ := hPairRev f hf
        exact hex ⟨f', hf', by rw [hnm]; exact heq⟩
      have hfindNone : fns.find? (fun f => qualified f.name == qnm) = none := by
        rw [List.find?_eq_none]
        intro f hf
        simp [beq_false_of_ne (hnotFns f hf)]
      unfold fnSigsOfExt at hsig
      rw [hfindNone] at hsig
      have hnp := libFnSigExt_nonProg hsig
      have evOrig : EvalFn wOrig qnm args h r h' :=
        hLib wOpt wOrig qnm args h h' r haux (.refl wOrig) hNonProg (fun _ _ _ => rfl) hnp evN.toEvalFn
      exact ⟨evOrig, libFnSigExt_valOk spec hsig hargs evOrig⟩

/-- **Single-world `EvalFn` Typing Soundness:**
Every call to a typed function in a well-typed program preserves `ValOk`. -/
theorem evalFn_valOk {world : World F} {enums : List Aiur.Generic.EnumDecl} {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns)
    (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world)
    (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFn world qnm args h r h') :
    ValOk enums h' h'.length rty r :=
  (world_transformBodies_typed_backward (.refl world) hnd
    (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩)
    hHas hProv (fun _ _ _ => rfl) hLib spec hWT
    (fun f f' hf hf' hnm hpar _ args h r h' _ evB => by
      have heq : f' = f := by
        have h1 := find?_eq_of_nodup hnd hf
        have h2 := find?_eq_of_nodup hnd hf'
        rw [hnm] at h2
        rw [h1, Option.some.injEq] at h2
        exact h2.symm
      subst heq; exact evB)
    hsig hargs ev).2

/-- **Single-world `EvalExpr` Typing Soundness:**
Every well-typed expression evaluated in a valid environment returns a `ValOk` value!
In particular, any `u32Ty`-typed expression returns a verified `∃ n, isU32Val n r`. -/
theorem evalExpr_valOk {world : World F} {enums : List Aiur.Generic.EnumDecl} {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns)
    (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world)
    (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns)
    {Γ : TyEnv} {locals : Environment F Nat} {e : Expr} {t : Lower.Ty}
    {h h' : Heap F} {r : SourceValue F}
    (hty : HasTy (fnSigsOfExt enums extra fns) enums Γ e t)
    (henv : EnvOk enums h h.length Γ locals)
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ValOk enums h' h'.length t r := by
  obtain ⟨d, evN⟩ := EvalExprN.ofEvalExpr ev
  exact (evalExprN_transfer_typed (SameAuxWorld.refl world)
    (fun _ _ qnm ptys rty args h1 r1 h2 hsig hargs cal =>
      ⟨cal.toEvalFn, evalFn_valOk hnd hHas hProv hLib spec hWT hsig hargs cal.toEvalFn⟩)
    hty henv evN).2

end EvalValOk

end HasTyDef

end TypingAndU32Spec

/-! ## Section 4: `foldConstU32OfField` Backward Soundness -/

section FoldConstU32

variable {extra : ExtraSigs}

/-- Standard signatures of any `Prog` `UInt32` helpers present in `fns`. -/
def HasU32HelperSigs (fns : List Fn) : Prop :=
  (∀ {enums extra} ptys rty, fnSigsOfExt enums extra fns (qualified "u32_of_field") = some (ptys, rty) →
    ptys = [.field] ∧ rty = u32Ty) ∧
  (∀ {enums extra} ptys rty, fnSigsOfExt enums extra fns (qualified "u32_shr") = some (ptys, rty) →
    ptys = [u32Ty, u32Ty] ∧ rty = u32Ty) ∧
  (∀ {enums extra} ptys rty, fnSigsOfExt enums extra fns (qualified "u32_shl") = some (ptys, rty) →
    ptys = [u32Ty, u32Ty] ∧ rty = u32Ty) ∧
  (∀ {enums extra} ptys rty, fnSigsOfExt enums extra fns (qualified "u32_mul") = some (ptys, rty) →
    ptys = [u32Ty, u32Ty] ∧ rty = u32Ty)

theorem fnSigsOf_nonProg (fns : List Fn) {qnm : String} (hnp : isProgQName qnm = false) :
    fnSigsOf fns qnm = libFnSig qnm := by
  unfold fnSigsOf
  have hnone : fns.find? (fun f => qualified f.name == qnm) = none := by
    rw [List.find?_eq_none]
    intro f _
    simp only [beq_iff_eq]
    intro heq
    subst heq
    rw [isProgQName_qualified] at hnp
    cases hnp
  rw [hnone]

theorem foldConstU32OfFieldList_length :
    ∀ (xs : List Expr), (foldConstU32OfFieldList xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (foldConstU32OfFieldList_length xs)

mutual

/-- `foldConstU32OfField` preserves `HasTy`. -/
theorem hasTy_foldConstU32OfField {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ {Γ : TyEnv} {e : Expr} {t : Lower.Ty},
      HasTy (fnSigsOfExt enums extra fns) enums Γ e t →
      HasTy (fnSigsOfExt enums extra fns) enums Γ (foldConstU32OfField e) t
  | _, _, _, .literal => .literal
  | _, _, _, .var hl => .var hl
  | _, _, _, .tuple items => .tuple (hasTy_foldConstU32OfFieldList hSigs items)
  | _, _, _, .array hlen items =>
    .array (by rw [foldConstU32OfFieldList_length]; exact hlen)
      (hasTy_foldConstU32OfFieldList hSigs items)
  | _, _, _, .repeat hx => .repeat (hasTy_foldConstU32OfField hSigs hx)
  | _, _, _, .index hx => .index (hasTy_foldConstU32OfField hSigs hx)
  | _, _, _, .project hx hget => .project (hasTy_foldConstU32OfField hSigs hx) hget
  | _, _, _, .slice hnot hx => .slice hnot (hasTy_foldConstU32OfField hSigs hx)
  | _, _, _, .construct h1 h2 h3 h4 hctor items =>
    .construct h1 h2 h3 h4 hctor (hasTy_foldConstU32OfFieldList hSigs items)
  | _, _, _, .builtin items => .builtin (hasTy_foldConstU32OfFieldList hSigs items)
  | _, _, _, .store hx => .store (hasTy_foldConstU32OfField hSigs hx)
  | _, _, _, .load hx => .load (hasTy_foldConstU32OfField hSigs hx)
  | _, _, _, .hint hfo hx => .hint hfo (hasTy_foldConstU32OfField hSigs hx)
  | _, _, _, .neg hx => .neg (hasTy_foldConstU32OfField hSigs hx)
  | _, _, _, .binary hl hr =>
    .binary (hasTy_foldConstU32OfField hSigs hl) (hasTy_foldConstU32OfField hSigs hr)
  | _, _, _, .call (nm := nm) (xs := xs) hsig items => by
    unfold foldConstU32OfField
    split
    · next n =>
      split
      · have hq : qualifyName "u32_of_field" = qualified "u32_of_field" := rfl
        rw [hq] at hsig
        obtain ⟨_, rfl⟩ := hSigs.1 _ _ hsig
        refine .call (ptys := [.array .field 4]) ?_ ?_
        · rw [TypedGadgets.qualifyName_u32_from_fields, fnSigsOfExt_lib fns rfl]; rfl
        · exact .cons (.array rfl (.cons .literal (.cons .literal (.cons .literal (.cons .literal .nil))))) .nil
      · exact .call hsig (hasTy_foldConstU32OfFieldList hSigs items)
    · exact .call hsig (hasTy_foldConstU32OfFieldList hSigs items)
  | _, _, _, .letValue hx hp hb =>
    .letValue (hasTy_foldConstU32OfField hSigs hx) hp (hasTy_foldConstU32OfField hSigs hb)
  | _, _, _, .matchValue hs harms =>
    .matchValue (hasTy_foldConstU32OfField hSigs hs) (hasTy_foldConstU32OfFieldArms hSigs harms)

theorem hasTy_foldConstU32OfFieldList {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      HasTyList (fnSigsOfExt enums extra fns) enums Γ xs ts →
      HasTyList (fnSigsOfExt enums extra fns) enums Γ (foldConstU32OfFieldList xs) ts
  | _, _, _, .nil => .nil
  | _, _, _, .cons hd tl =>
    .cons (hasTy_foldConstU32OfField hSigs hd) (hasTy_foldConstU32OfFieldList hSigs tl)

theorem hasTy_foldConstU32OfFieldArms {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) :
    ∀ {Γ : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)},
      HasTyArms (fnSigsOfExt enums extra fns) enums Γ ts arms tb →
      HasTyArms (fnSigsOfExt enums extra fns) enums Γ ts (foldConstU32OfFieldArms arms) tb
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons hp hb tl =>
    .cons hp (hasTy_foldConstU32OfField hSigs hb) (hasTy_foldConstU32OfFieldArms hSigs tl)

end

section FoldConstEval

variable {F : Type} [Field F] [DecidableEq F]

/-- Generic `selectArm` transfer when a transformation only rewrites arm bodies (keeping
patterns identical). Reused across `foldConstU32OfField`, `Peephole`, `flattenLets`,
`inlineCallsM`, and `simpExpr`! -/
theorem selectArm_mapBody {world : World F} {h : Heap F} {v : SourceValue F}
    (f : Pat → Expr → Expr) :
    ∀ {arms : List (Pat × Expr)} {bs : Environment F Nat} {bodyF : Aiur.Generic.Expr F},
      SourceSemantics.selectArm world [] h v
        (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F (f arm.1 arm.2))) =
        .ok (some (bs, bodyF)) →
      ∃ p b, (p, b) ∈ arms ∧ bodyF = qualifyExprF F (f p b) ∧
        world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) ∧
        SourceSemantics.selectArm world [] h v
          (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some (bs, qualifyExprF F b))
  | [], _, _, hsel => by simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, bs, bodyF, hsel => by
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel ⊢
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error _ => rw [hm] at hsel; cases hsel
    | ok o =>
      cases o with
      | some bs' =>
        rw [hm] at hsel
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, List.mem_cons_self, rfl, hm, rfl⟩
      | none =>
        rw [hm] at hsel
        obtain ⟨p', b', hmem, heq, hm', hsel'⟩ := selectArm_mapBody f hsel
        exact ⟨p', b', List.mem_cons_of_mem _ hmem, heq, hm', hsel'⟩

private theorem foldConstU32OfFieldArms_eq_map (arms : List (Pat × Expr)) :
    foldConstU32OfFieldArms arms = arms.map fun arm => (arm.1, foldConstU32OfField arm.2) := by
  induction arms with
  | nil => rfl
  | cons a tl ih => rcases a with ⟨p, b⟩; simp [foldConstU32OfFieldArms, ih]

private theorem foldConstU32OfFieldList_eq_map (xs : List Expr) :
    foldConstU32OfFieldList xs = xs.map foldConstU32OfField := by
  induction xs with
  | nil => rfl
  | cons x tl ih => simp [foldConstU32OfFieldList, ih]

mutual

/-- **Stage 2 (`foldConstU32OfField`) Same-World Backward Soundness:**
Any `EvalExpr` derivation on `foldConstU32OfField e` lifts to `EvalExpr` on `e`
with identical locals, heap, and return value! -/
theorem evalExpr_foldConstU32OfField_backward {world : World F} (spec : U32WorldSpec world) :
    ∀ {e : Expr} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      EvalExpr world [] locals (qualifyExprF F (foldConstU32OfField e)) h r h' →
      EvalExpr world [] locals (qualifyExprF F e) h r h'
  | .literal _, _, _, _, _, ev | .var _, _, _, _, _, ev
  | .global _ _, _, _, _, _, ev | .control _ _, _, _, _, _, ev => ev
  | .tuple xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgs_foldConstU32OfField_backward spec items)
  | .array xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgs_foldConstU32OfField_backward spec items)
  | .construct ty targs nm xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgs_foldConstU32OfField_backward spec items)
  | .constructAs ps ty nm xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgs_foldConstU32OfField_backward spec items)
  | .record hd xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgs_foldConstU32OfField_backward spec items)
  | .update ps xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgs_foldConstU32OfField_backward spec items) ha
  | .builtin op xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgs_foldConstU32OfField_backward spec items) ha
  | .repeat x n, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExpr_foldConstU32OfField_backward spec item)
  | .index x i, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExpr_foldConstU32OfField_backward spec item) hp
  | .slice x a b, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExpr_foldConstU32OfField_backward spec item) hs
  | .member x f, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExpr_foldConstU32OfField_backward spec item) hp
  | .project x i, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExpr_foldConstU32OfField_backward spec item) hp
  | .store x, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExpr_foldConstU32OfField_backward spec item)
  | .load x, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExpr_foldConstU32OfField_backward spec item) hl
  | .hint ty x ch, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExpr_foldConstU32OfField_backward spec item) ht
  | .neg x, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExpr_foldConstU32OfField_backward spec item) hop
  | .binary op l r, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary
        (evalExpr_foldConstU32OfField_backward spec el)
        (evalExpr_foldConstU32OfField_backward spec er) hop
  | .letValue p x b, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evX hm evB =>
      exact .letValue
        (evalExpr_foldConstU32OfField_backward spec evX) hm
        (evalExpr_foldConstU32OfField_backward spec evB)
  | .matchValue s arms, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      rw [map_qualifyArmsF, foldConstU32OfFieldArms_eq_map, List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F (foldConstU32OfField arm.2))) =
          .ok (some (_, _)) := hsel
      obtain ⟨p, b, hmem, rfl, _, hselOrig⟩ :=
        selectArm_mapBody (fun _ b => foldConstU32OfField b) hsel'
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue
        (evalExpr_foldConstU32OfField_backward spec evS)
        hselOrig
        (evalExpr_foldConstU32OfField_backward spec evB)
  | .call nm targs xs, _, _, _, _, ev => by
    unfold foldConstU32OfField at ev
    split at ev
    · next n =>
      split at ev
      · next hn =>
        simp only [qualifyExprF, qualifyExpr, TypedGadgets.qualifyName_u32_from_fields,
          TypedGadgets.qualifyName_u32_of_field, Option.map_some, List.map,
          Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨varr, hm, evArr, hfn⟩ := evalExpr_call1_inv ev
        obtain ⟨v0, v1, v2, v3, h1, h2, h3, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evArr
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e3
        obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, he0, he1, he2, he3, hrU32, rfl⟩ :=
          spec.tg.from_fields _ _ _ _ _ _ _ hfn
        set m := n % 4294967296
        have hmEq : m = n % U32.base := rfl
        have hlt : m < 4294967296 := Nat.mod_lt n (by omega)
        have hb0 : m % 256 < 256 := Nat.mod_lt _ (by omega)
        have hb1 : (m / 256) % 256 < 256 := Nat.mod_lt _ (by omega)
        have hb2 : (m / 65536) % 256 < 256 := Nat.mod_lt _ (by omega)
        have hb3 : (m / 16777216) % 256 < 256 := Nat.mod_lt _ (by omega)
        have injByte : ∀ {a b : Nat}, a < 256 → b < 256 →
            (Value.field (a : F) : SourceValue F) = .field (b : F) → a = b := fun ha hb he =>
          spec.fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega) (Value.field.inj he)
        have ec0 : m % 256 = c0 := injByte hb0 hc0 he0
        have ec1 : (m / 256) % 256 = c1 := injByte hb1 hc1 he1
        have ec2 : (m / 65536) % 256 = c2 := injByte hb2 hc2 he2
        have ec3 : (m / 16777216) % 256 = c3 := injByte hb3 hc3 he3
        subst ec0; subst ec1; subst ec2; subst ec3
        have hpack : n % U32.base =
            U32.pack (m % 256) ((m / 256) % 256) ((m / 65536) % 256) ((m / 16777216) % 256) := by
          have hd1 : m / 256 / 256 = m / 65536 := by rw [Nat.div_div_eq_div_mul]
          have hd2 : m / 65536 / 256 = m / 16777216 := by rw [Nat.div_div_eq_div_mul]
          have hd3 : (m / 16777216) % 256 = m / 16777216 := Nat.mod_eq_of_lt (by omega)
          rw [← hmEq]; unfold U32.pack; omega
        rw [← hpack] at hrU32
        exact .call (.cons .literal .nil)
          (by simpa [instanceName, Instance.symbol] using spec.u32_of_field_mk n _ _ hn hrU32)
      · simpa only [foldConstU32OfFieldList, foldConstU32OfField] using ev
    · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      rw [map_qualifyExprF] at ev ⊢
      cases ev with | call items hcal =>
        exact .call (evalArgs_foldConstU32OfField_backward spec items) hcal
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgs_foldConstU32OfField_backward {world : World F} (spec : U32WorldSpec world) :
    ∀ {xs : List Expr} {locals : Environment F Nat} {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgs world [] locals ((foldConstU32OfFieldList xs).map (qualifyExprF F)) h vs h' →
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs h'
  | [], _, _, _, _, ev => by cases ev; exact .nil
  | x :: xs, _, _, _, _, ev => by
    cases ev with
    | cons hd tl =>
      exact .cons
        (evalExpr_foldConstU32OfField_backward spec hd)
        (evalArgs_foldConstU32OfField_backward spec tl)
termination_by xs => sizeOf xs

end

end FoldConstEval

end FoldConstU32

/-! ## Section 5: `flattenLets` Backward Soundness -/

section FlattenLetsProof

theorem hasFreeVar_not_in_pat {v : String} {p : Pat} {e : Expr}
    (h : (patBoundVars p).all (fun u => !hasFreeVar u e) = true) (hv : hasFreeVar v e = true) :
    v ∉ patBoundVars p := by
  intro hmem
  have h1 := List.all_eq_true.mp h v hmem
  simp [hv] at h1

theorem lookup_append_of_not_mem {Δ Γ : TyEnv} {x : String} (h : x ∉ Δ.map Prod.fst) :
    (Δ ++ Γ).lookup x = Γ.lookup x := by
  induction Δ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨nm, ty⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, List.lookup, beq_false_of_ne h.1]
    exact ih h.2

theorem find?_append_of_not_mem {F : Type} {bs locals : Environment F Nat} {x : String}
    (h : x ∉ bs.map Prod.fst) :
    (bs ++ locals).find? (·.1 == x) = locals.find? (·.1 == x) := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨nm, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, List.find?_cons, beq_false_of_ne (Ne.symm h.1)]
    exact ih h.2

private theorem flattenLetsList_length (fuel : Nat) :
    ∀ (xs : List Expr), (flattenLetsList fuel xs).length = xs.length
  | [] => by simp [flattenLetsList]
  | _ :: xs => by simp [flattenLetsList, flattenLetsList_length fuel xs]

private theorem flattenLetsArms_eq_map (fuel : Nat) (arms : List (Pat × Expr)) :
    flattenLetsArms fuel arms = arms.map fun arm => (arm.1, flattenLets fuel arm.2) := by
  induction arms with
  | nil => simp [flattenLetsArms]
  | cons a tl ih => rcases a with ⟨p, b⟩; simp [flattenLetsArms, ih]

private theorem flattenLets_letValue_other (fuel : Nat) (p : Pat) (x body : Expr)
    (hx : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1) :
    flattenLets fuel (.letValue p x body) =
      .letValue p (flattenLets fuel x) (flattenLets fuel body) := by
  cases x <;> first | exact absurd rfl (hx _ _ _) | simp only [flattenLets]

private theorem qualifyExprF_letValue (F : Type) [Field F] (p : Pat) (x b : Expr) :
    qualifyExprF F (.letValue p x b) =
      .letValue (qualifyPatF F p) (qualifyExprF F x) (qualifyExprF F b) := by
  simp [qualifyExprF, qualifyPatF, qualifyExpr, Aiur.Generic.Expr.map]

mutual

/-- `flattenLets` preserves `HasTy`. -/
theorem hasTy_flattenLets {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ (fuel : Nat) {Γ : TyEnv} {e : Expr} {t : Lower.Ty},
      HasTy sigs enums Γ e t →
      HasTy sigs enums Γ (flattenLets fuel e) t
  | _, _, _, _, .literal => by simp only [flattenLets]; exact .literal
  | _, _, _, _, .var hl => by simp only [flattenLets]; exact .var hl
  | fuel, _, _, _, .tuple items => by
    simp only [flattenLets]; exact .tuple (hasTy_flattenLetsList fuel items)
  | fuel, _, _, _, .array hlen items => by
    simp only [flattenLets]
    exact .array (by rw [flattenLetsList_length]; exact hlen) (hasTy_flattenLetsList fuel items)
  | fuel, _, _, _, .repeat hx => by simp only [flattenLets]; exact .repeat (hasTy_flattenLets fuel hx)
  | fuel, _, _, _, .index hx => by simp only [flattenLets]; exact .index (hasTy_flattenLets fuel hx)
  | fuel, _, _, _, .project hx hget => by
    simp only [flattenLets]; exact .project (hasTy_flattenLets fuel hx) hget
  | fuel, _, _, _, .slice hnot hx => by
    simp only [flattenLets]; exact .slice hnot (hasTy_flattenLets fuel hx)
  | fuel, _, _, _, .construct h1 h2 h3 h4 hctor items => by
    simp only [flattenLets]; exact .construct h1 h2 h3 h4 hctor (hasTy_flattenLetsList fuel items)
  | fuel, _, _, _, .builtin items => by
    simp only [flattenLets]; exact .builtin (hasTy_flattenLetsList fuel items)
  | fuel, _, _, _, .store hx => by simp only [flattenLets]; exact .store (hasTy_flattenLets fuel hx)
  | fuel, _, _, _, .load hx => by simp only [flattenLets]; exact .load (hasTy_flattenLets fuel hx)
  | fuel, _, _, _, .hint hfo hx => by
    simp only [flattenLets]; exact .hint hfo (hasTy_flattenLets fuel hx)
  | fuel, _, _, _, .neg hx => by simp only [flattenLets]; exact .neg (hasTy_flattenLets fuel hx)
  | fuel, _, _, _, .binary hl hr => by
    simp only [flattenLets]; exact .binary (hasTy_flattenLets fuel hl) (hasTy_flattenLets fuel hr)
  | fuel, _, _, _, .call hsig items => by
    simp only [flattenLets]; exact .call hsig (hasTy_flattenLetsList fuel items)
  | fuel, _, _, _, .matchValue hs harms => by
    simp only [flattenLets]
    exact .matchValue (hasTy_flattenLets fuel hs) (hasTy_flattenLetsArms fuel harms)
  | fuel, Γ, _, tb, .letValue (p := p) (x := x) (b := body) (Δ := Δ) hx hp hb => by
    by_cases hlet : ∃ p1 rhs1 body1, x = .letValue p1 rhs1 body1
    · obtain ⟨p1, rhs1, body1, rfl⟩ := hlet
      cases fuel with
      | zero =>
        rw [flattenLets]
        exact .letValue (hasTy_flattenLets 0 hx) hp (hasTy_flattenLets 0 hb)
      | succ fuel' =>
        rw [flattenLets]
        dsimp only
        split
        · next hfresh =>
          cases hx with
          | letValue hrhs1 hp1 hbody1 =>
            rename_i Δ1
            have hbody' : HasTy sigs enums (Δ ++ (Δ1 ++ Γ)) body tb := by
              refine hasTy_envAgree hb fun z hz => ?_
              refine lookup_append_agree fun _ => ?_
              have hnot1 : z ∉ Δ1.map Prod.fst := by
                rw [hp1.dom_eq]
                exact hasFreeVar_not_in_pat hfresh hz
              exact (lookup_append_of_not_mem hnot1).symm
            exact hasTy_flattenLets fuel' (.letValue hrhs1 hp1 (.letValue hbody1 hp hbody'))
        · exact .letValue (hasTy_flattenLets (fuel' + 1) hx) hp (hasTy_flattenLets (fuel' + 1) hb)
    · have hnot : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1 := fun p1 rhs1 body1 heq =>
        hlet ⟨p1, rhs1, body1, heq⟩
      rw [flattenLets_letValue_other fuel p x body hnot]
      exact .letValue (hasTy_flattenLets fuel hx) hp (hasTy_flattenLets fuel hb)
termination_by fuel _ e _ _ => (fuel, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals try subst_vars
  all_goals try simp only [Aiur.Generic.Expr.letValue.sizeOf_spec]
  all_goals omega

theorem hasTy_flattenLetsList {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ (fuel : Nat) {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      HasTyList sigs enums Γ xs ts →
      HasTyList sigs enums Γ (flattenLetsList fuel xs) ts
  | _, _, _, _, .nil => by simp only [flattenLetsList]; exact .nil
  | fuel, _, _, _, .cons hd tl => by
    simp only [flattenLetsList]
    exact .cons (hasTy_flattenLets fuel hd) (hasTy_flattenLetsList fuel tl)
termination_by fuel _ xs _ _ => (fuel, sizeOf xs)

theorem hasTy_flattenLetsArms {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} :
    ∀ (fuel : Nat) {Γ : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)},
      HasTyArms sigs enums Γ ts arms tb →
      HasTyArms sigs enums Γ ts (flattenLetsArms fuel arms) tb
  | _, _, _, _, _, .nil => by simp only [flattenLetsArms]; exact .nil
  | fuel, _, _, _, _, .cons hp hb tl => by
    simp only [flattenLetsArms]
    exact .cons hp (hasTy_flattenLets fuel hb) (hasTy_flattenLetsArms fuel tl)
termination_by fuel _ _ _ arms _ => (fuel, sizeOf arms)

end

section FlattenEval

variable {F : Type} [Field F] [DecidableEq F]

mutual

/-- **Stage 4 (`flattenLets`) Same-World Backward Soundness:**
Hoisting nested `let p := (let p1 := rhs1; body1); body` → `let p1 := rhs1; let p := body1; body`
when `p1`'s binders are not free in `body` preserves `EvalExpr` backward! -/
theorem evalExpr_flattenLets_backward {world : World F} :
    ∀ (fuel : Nat) {e : Expr} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      EvalExpr world [] locals (qualifyExprF F (flattenLets fuel e)) h r h' →
      EvalExpr world [] locals (qualifyExprF F e) h r h'
  | _, .control .., _, _, _, _, hc, _ | _, .global .., _, _, _, _, hc, _ => by
    simp [isCleanExpr] at hc
  | _, .literal _, _, _, _, _, _, ev | _, .var _, _, _, _, _, _, ev => by
    simpa only [flattenLets] using ev
  | fuel, .tuple xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgs_flattenLets_backward fuel hc items)
  | fuel, .array xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgs_flattenLets_backward fuel hc items)
  | fuel, .construct ty targs nm xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgs_flattenLets_backward fuel hc items)
  | fuel, .constructAs ps ty nm xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgs_flattenLets_backward fuel hc items)
  | fuel, .record hd xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgs_flattenLets_backward fuel hc items)
  | fuel, .update ps xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgs_flattenLets_backward fuel hc items) ha
  | fuel, .builtin op xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgs_flattenLets_backward fuel hc items) ha
  | fuel, .call nm targs xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call items hcal => exact .call (evalArgs_flattenLets_backward fuel hc items) hcal
  | fuel, .repeat x n, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExpr_flattenLets_backward fuel hc item)
  | fuel, .index x i, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExpr_flattenLets_backward fuel hc item) hp
  | fuel, .slice x a b, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExpr_flattenLets_backward fuel hc item) hs
  | fuel, .member x f, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExpr_flattenLets_backward fuel hc item) hp
  | fuel, .project x i, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExpr_flattenLets_backward fuel hc item) hp
  | fuel, .store x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExpr_flattenLets_backward fuel hc item)
  | fuel, .load x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExpr_flattenLets_backward fuel hc item) hl
  | fuel, .hint ty x ch, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExpr_flattenLets_backward fuel (e := x) hc item) ht
  | fuel, .neg x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExpr_flattenLets_backward fuel hc item) hop
  | fuel, .binary op l r, _, _, _, _, hc, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary
        (evalExpr_flattenLets_backward fuel hc.1 el)
        (evalExpr_flattenLets_backward fuel hc.2 er) hop
  | fuel, .matchValue s arms, _, _, _, _, hc, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      rw [map_qualifyArmsF, flattenLetsArms_eq_map, List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F (flattenLets fuel arm.2))) =
          .ok (some (_, _)) := hsel
      obtain ⟨p, b, hmem, rfl, _, hselOrig⟩ :=
        selectArm_mapBody (fun _ b => flattenLets fuel b) hsel'
      have hcb := ((isCleanArms_iff.mp hc.2) (p, b) hmem).2
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue
        (evalExpr_flattenLets_backward fuel hc.1 evS)
        hselOrig
        (evalExpr_flattenLets_backward fuel hcb evB)
  | fuel, .letValue p x body, _, _, _, _, hc, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    obtain ⟨⟨hp, hx⟩, hb⟩ := hc
    by_cases hlet : ∃ p1 rhs1 body1, x = .letValue p1 rhs1 body1
    · obtain ⟨p1, rhs1, body1, rfl⟩ := hlet
      simp only [isCleanExpr, Bool.and_eq_true] at hx
      obtain ⟨⟨hp1, hrhs1⟩, hbody1⟩ := hx
      have hxc : isCleanExpr (.letValue p1 rhs1 body1) = true := by
        simp [isCleanExpr, hp1, hrhs1, hbody1]
      cases fuel with
      | zero =>
        rw [flattenLets] at ev
        rw [qualifyExprF_letValue] at ev ⊢
        cases ev with
        | letValue evX hm evB =>
          exact .letValue
            (evalExpr_flattenLets_backward 0 hxc evX) hm
            (evalExpr_flattenLets_backward 0 hb evB)
      | succ fuel' =>
        rw [flattenLets] at ev
        dsimp only at *
        split at ev
        · next hfresh =>
          have hcHoist : isCleanExpr (.letValue p1 rhs1 (.letValue p body1 body)) = true := by
            simp [isCleanExpr, hp1, hrhs1, hp, hbody1, hb]
          have evHoist := evalExpr_flattenLets_backward fuel' hcHoist ev
          rw [qualifyExprF_letValue, qualifyExprF_letValue] at evHoist ⊢
          cases evHoist with
          | letValue evRhs1 hm1 evInner =>
            rename_i _ _ bs1
            cases evInner with
            | letValue evBody1 hm evBody =>
              have hnames1 := matchPattern_names_of_simple hp1 hm1
              refine .letValue (.letValue evRhs1 hm1 evBody1) hm ?_
              refine evalExpr_localsAgree hb ?_ evBody
              intro z hz
              refine find?_append_agree fun _ => ?_
              have hnot1 : z ∉ bs1.map Prod.fst := by
                rw [hnames1]
                exact hasFreeVar_not_in_pat hfresh hz
              exact find?_append_of_not_mem hnot1
        · rw [qualifyExprF_letValue] at ev ⊢
          cases ev with
          | letValue evX hm evB =>
            exact .letValue
              (evalExpr_flattenLets_backward (fuel' + 1) hxc evX) hm
              (evalExpr_flattenLets_backward (fuel' + 1) hb evB)
    · have hnot : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1 := fun p1 rhs1 body1 heq =>
        hlet ⟨p1, rhs1, body1, heq⟩
      rw [flattenLets_letValue_other fuel p x body hnot] at ev
      rw [qualifyExprF_letValue] at ev ⊢
      cases ev with
      | letValue evX hm evB =>
        exact .letValue
          (evalExpr_flattenLets_backward fuel hx evX) hm
          (evalExpr_flattenLets_backward fuel hb evB)
termination_by fuel e _ _ _ _ _ _ => (fuel, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals try subst_vars
  all_goals try simp only [Aiur.Generic.Expr.letValue.sizeOf_spec]
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgs_flattenLets_backward {world : World F} :
    ∀ (fuel : Nat) {xs : List Expr} {locals : Environment F Nat} {h h' : Heap F} {vs : List (SourceValue F)},
      isCleanList xs = true →
      EvalArgs world [] locals ((flattenLetsList fuel xs).map (qualifyExprF F)) h vs h' →
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, [], _, _, _, _, _, ev => by
    simp only [flattenLetsList, List.map_nil] at ev ⊢
    cases ev; exact .nil
  | fuel, x :: xs, _, _, _, _, hc, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    simp only [flattenLetsList, List.map_cons] at ev ⊢
    cases ev with
    | cons hd tl =>
      exact .cons
        (evalExpr_flattenLets_backward fuel hc.1 hd)
        (evalArgs_flattenLets_backward fuel hc.2 tl)
termination_by fuel xs _ _ _ _ _ _ => (fuel, sizeOf xs)

end

end FlattenEval

end FlattenLetsProof

/-! ## Section 6: `Peephole.rewriteExpr` Full `UInt32` Backward Soundness -/

section PeepholeProof

variable {extra : ExtraSigs}

/-! ### Part 6A: `u32ValOfNat`, `sigsWithU32OfField`, `literalsBounded`, `NoLetShadow`, `ConstEnvOk` -/

/-- Constructive 4-byte `UInt32` `SourceValue F` for any `n < 2^32`. -/
def u32ValOfNat (F : Type) [NatCast F] (n : Nat) : SourceValue F :=
  .tuple [.field ((n % 256 : Nat) : F),
          .field (((n / 256) % 256 : Nat) : F),
          .field (((n / 65536) % 256 : Nat) : F),
          .field (((n / 16777216) % 256 : Nat) : F)]

theorem isU32Val_u32ValOfNat {F : Type} [Field F] {n : Nat} (hn : n < U32.base) :
    isU32Val n (u32ValOfNat F n) := by
  refine ⟨n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256,
    Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
    Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_, rfl⟩
  have hd1 : n / 256 / 256 = n / 65536 := by rw [Nat.div_div_eq_div_mul]
  have hd2 : n / 65536 / 256 = n / 16777216 := by rw [Nat.div_div_eq_div_mul]
  have hlt3 : n / 16777216 < 256 := by unfold U32.base at hn; omega
  have hm3 : (n / 16777216) % 256 = n / 16777216 := Nat.mod_eq_of_lt hlt3
  unfold U32.pack U32.base at *; omega

/-- Extend a signature table with the standard signature of `Prog::u32_of_field`,
used internally between `Peephole.fuseExpr` and `foldConstU32OfField`. -/
def sigsWithU32OfField (sigs : FnSigs) : FnSigs :=
  fun qnm => if qnm == qualified "u32_of_field" then some ([.field], u32Ty) else sigs qnm

theorem sigsWithU32OfField_u32_of_field (sigs : FnSigs) :
    sigsWithU32OfField sigs (qualified "u32_of_field") = some ([.field], u32Ty) := by
  simp [sigsWithU32OfField]

theorem sigsWithU32OfField_nonProg (fns : List Fn) {qnm : String} (hnp : isProgQName qnm = false) :
    sigsWithU32OfField (fnSigsOf fns) qnm = libFnSig qnm := by
  have hne : qnm ≠ qualified "u32_of_field" := by
    intro h; subst h; simp [isProgQName_qualified] at hnp
  simp [sigsWithU32OfField, hne, fnSigsOf_nonProg fns hnp]

theorem sigsWithU32OfField_ext_lib {enums : List Aiur.Generic.EnumDecl} {extra : ExtraSigs}
    (fns : List Fn) {qnm : String} (hlib : (libFnSig qnm).isSome = true) :
    sigsWithU32OfField (fnSigsOfExt enums extra fns) qnm = libFnSig qnm := by
  cases hl : libFnSig qnm with
  | none => rw [hl] at hlib; cases hlib
  | some sig =>
    have hnp := libFnSig_nonProg hl
    have hne : qnm ≠ qualified "u32_of_field" := by
      intro h; subst h; simp [isProgQName_qualified] at hnp
    simp [sigsWithU32OfField, hne, fnSigsOfExt_lib fns hlib, hl]

theorem sigsWithU32OfField_of_ne (sigs : FnSigs) {qnm : String} (hne : qnm ≠ qualified "u32_of_field") :
    sigsWithU32OfField sigs qnm = sigs qnm := by
  simp [sigsWithU32OfField, hne]

mutual

/-- Monotonicity of `HasTy` under pointwise signature table extension. -/
theorem hasTy_mono_sigs {sigs1 sigs2 : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    (hmono : ∀ qnm v, sigs1 qnm = some v → sigs2 qnm = some v) :
    ∀ {Γ : TyEnv} {e : Expr} {t : Lower.Ty},
      HasTy sigs1 enums Γ e t → HasTy sigs2 enums Γ e t
  | _, _, _, .literal => .literal
  | _, _, _, .var hl => .var hl
  | _, _, _, .tuple items => .tuple (hasTyList_mono_sigs hmono items)
  | _, _, _, .array hlen items => .array hlen (hasTyList_mono_sigs hmono items)
  | _, _, _, .repeat hx => .repeat (hasTy_mono_sigs hmono hx)
  | _, _, _, .index hx => .index (hasTy_mono_sigs hmono hx)
  | _, _, _, .project hx hget => .project (hasTy_mono_sigs hmono hx) hget
  | _, _, _, .slice hnot hx => .slice hnot (hasTy_mono_sigs hmono hx)
  | _, _, _, .construct h1 h2 h3 h4 hctor items =>
    .construct h1 h2 h3 h4 hctor (hasTyList_mono_sigs hmono items)
  | _, _, _, .builtin items => .builtin (hasTyList_mono_sigs hmono items)
  | _, _, _, .store hx => .store (hasTy_mono_sigs hmono hx)
  | _, _, _, .load hx => .load (hasTy_mono_sigs hmono hx)
  | _, _, _, .hint hfo hx => .hint hfo (hasTy_mono_sigs hmono hx)
  | _, _, _, .neg hx => .neg (hasTy_mono_sigs hmono hx)
  | _, _, _, .binary hl hr => .binary (hasTy_mono_sigs hmono hl) (hasTy_mono_sigs hmono hr)
  | _, _, _, .call hsig items => .call (hmono _ _ hsig) (hasTyList_mono_sigs hmono items)
  | _, _, _, .letValue hx hp hb => .letValue (hasTy_mono_sigs hmono hx) hp (hasTy_mono_sigs hmono hb)
  | _, _, _, .matchValue hs harms =>
    .matchValue (hasTy_mono_sigs hmono hs) (hasTyArms_mono_sigs hmono harms)

theorem hasTyList_mono_sigs {sigs1 sigs2 : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    (hmono : ∀ qnm v, sigs1 qnm = some v → sigs2 qnm = some v) :
    ∀ {Γ : TyEnv} {xs : List Expr} {ts : List Lower.Ty},
      HasTyList sigs1 enums Γ xs ts → HasTyList sigs2 enums Γ xs ts
  | _, _, _, .nil => .nil
  | _, _, _, .cons hd tl => .cons (hasTy_mono_sigs hmono hd) (hasTyList_mono_sigs hmono tl)

theorem hasTyArms_mono_sigs {sigs1 sigs2 : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    (hmono : ∀ qnm v, sigs1 qnm = some v → sigs2 qnm = some v) :
    ∀ {Γ : TyEnv} {ts tb : Lower.Ty} {arms : List (Pat × Expr)},
      HasTyArms sigs1 enums Γ ts arms tb → HasTyArms sigs2 enums Γ ts arms tb
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons hp hb tl =>
    .cons hp (hasTy_mono_sigs hmono hb) (hasTyArms_mono_sigs hmono tl)

end

theorem hasTy_to_sigsWithU32OfField {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) {Γ : TyEnv} {e : Expr} {t : Lower.Ty}
    (h : HasTy (fnSigsOfExt enums extra fns) enums Γ e t) :
    HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t := by
  refine hasTy_mono_sigs ?_ h
  intro qnm v hv
  unfold sigsWithU32OfField
  by_cases hq : qnm = qualified "u32_of_field"
  · subst hq
    simp only [beq_self_eq_true, ↓reduceIte]
    rcases v with ⟨ptys, rty⟩
    obtain ⟨rfl, rfl⟩ := hSigs.1 ptys rty hv
    rfl
  · simp [hq, hv]

theorem qualifyName_of_isShrName {nm : String} (h : Peephole.isShrName nm = true) :
    qualifyName nm = qualified "u32_shr" := by
  simp only [Peephole.isShrName, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> rfl

theorem qualifyName_of_isShlName {nm : String} (h : Peephole.isShlName nm = true) :
    qualifyName nm = qualified "u32_shl" := by
  simp only [Peephole.isShlName, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> rfl

theorem qualifyName_of_isU32OfFieldName {nm : String} (h : Peephole.isU32OfFieldName nm = true) :
    qualifyName nm = qualified "u32_of_field" ∨ qualifyName nm = "UInt32::from_field" := by
  simp only [Peephole.isU32OfFieldName, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem qualifyExprF_call (F : Type) [Field F] (nm : String) (targs : Option (List Lower.Ty))
    (xs : List Expr) :
    qualifyExprF F (.call nm targs xs) =
      .call (qualifyName nm) (targs.map (List.map qualifyTy)) (xs.map (qualifyExprF F)) := by
  simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map, Function.comp_def]

theorem qualifyExprF_var (F : Type) [Field F] (x : String) :
    qualifyExprF F (.var x) = .var x := by
  simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

theorem qualifyExprF_literal (F : Type) [Field F] (n : Nat) :
    qualifyExprF F (.literal n) = .literal (n : F) := by
  simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

theorem qualifyExprF_array (F : Type) [Field F] (xs : List Expr) :
    qualifyExprF F (.array xs) = .array (xs.map (qualifyExprF F)) := by
  simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map, Function.comp_def]

theorem qualifyExprF_index (F : Type) [Field F] (x : Expr) (i : Nat) :
    qualifyExprF F (.index x i) = .index (qualifyExprF F x) i := by
  simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

section ValOkExt

variable {F : Type} [Field F] [DecidableEq F]

/-- `EvalExpr` typing soundness under `sigsWithU32OfField (fnSigsOfExt enums extra fns)`. -/
theorem evalExpr_valOk_ext {world : World F} {enums : List Aiur.Generic.EnumDecl} {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns)
    (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world)
    (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns)
    {Γ : TyEnv} {locals : Environment F Nat} {e : Expr} {t : Lower.Ty}
    {h h' : Heap F} {r : SourceValue F}
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t)
    (henv : EnvOk enums h h.length Γ locals)
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ValOk enums h' h'.length t r := by
  obtain ⟨d, evN⟩ := EvalExprN.ofEvalExpr ev
  refine (evalExprN_transfer_typed (SameAuxWorld.refl world) ?_ hty henv evN).2
  intro _ _ qnm ptys rty args h1 r1 h2 hsig hargs cal
  by_cases hq : qnm = qualified "u32_of_field"
  · subst hq
    rw [sigsWithU32OfField_u32_of_field] at hsig
    simp only [Option.some.injEq, Prod.mk.injEq] at hsig
    obtain ⟨rfl, rfl⟩ := hsig
    rcases hargs with _ | ⟨_, _ | _⟩
    obtain ⟨⟨k, _, _, hr⟩, _⟩ := spec.u32_of_field _ _ _ _ cal.toEvalFn
    exact ⟨cal.toEvalFn, (ValOk_u32 ..).mpr ⟨_, hr⟩⟩
  · rw [sigsWithU32OfField_of_ne _ hq] at hsig
    exact ⟨cal.toEvalFn, evalFn_valOk hnd hHas hProv hLib spec hWT hsig hargs cal.toEvalFn⟩

theorem evalArgs_valOk_ext {world : World F} {enums : List Aiur.Generic.EnumDecl} {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns)
    (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world)
    (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {xs : List Expr} {ts : List Lower.Ty}
      {h h' : Heap F} {vs : List (SourceValue F)},
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs h' →
      List.Forall₂ (ValOk enums h' h'.length) ts vs
  | _, _, _, _, _, _, _, .nil, _, ev => by cases ev; exact .nil
  | _, _, _, _, _, _, _, .cons hd tl, henv, ev => by
    cases ev with
    | cons evH evT =>
      have hokH := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hd henv evH
      have hext1 := evH.heap_extends
      have hokT := evalArgs_valOk_ext hnd hHas hProv hLib spec hWT tl
        (henv.mono hext1 hext1.length_le) evT
      have hext2 := evT.heap_extends
      exact .cons (hokH.mono hext2 hext2.length_le) hokT

end ValOkExt

mutual

/-- Every `.literal n` occurring anywhere in `e` satisfies `n < bound`. -/
def allLitsLt (bound : Nat) : Expr → Bool
  | .literal n => decide (n < bound)
  | .var _ | .global _ _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => allLitsLtList bound xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => allLitsLt bound x
  | .binary _ l r => allLitsLt bound l && allLitsLt bound r
  | .letValue _ v b => allLitsLt bound v && allLitsLt bound b
  | .matchValue s arms => allLitsLt bound s && allLitsLtArms bound arms

def allLitsLtList (bound : Nat) : List Expr → Bool
  | [] => true
  | x :: xs => allLitsLt bound x && allLitsLtList bound xs

def allLitsLtArms (bound : Nat) : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => allLitsLt bound b && allLitsLtArms bound rest

end

theorem allLitsLt_mem_arms {bound : Nat} {arms : List (Pat × Expr)} {p : Pat} {b : Expr}
    (h : allLitsLtArms bound arms = true) (hmem : (p, b) ∈ arms) :
    allLitsLt bound b = true := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    simp only [allLitsLtArms, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h.1
    · exact ih h.2 htl

theorem noInlinableCalls_mem_arms {arms : List (Pat × Expr)} {p : Pat} {b : Expr}
    (h : noInlinableCallsArms arms = true) (hmem : (p, b) ∈ arms) :
    noInlinableCalls b = true := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    simp only [noInlinableCallsArms, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h.1
    · exact ih h.2 htl

mutual

theorem allLitsLt_flattenLets (bound : Nat) :
    ∀ (fuel : Nat) {e : Expr}, allLitsLt bound e = true → allLitsLt bound (flattenLets fuel e) = true
  | _, .literal _, h => by simpa [flattenLets] using h
  | _, .var _, _ | _, .global _ _, _ => by simp [flattenLets, allLitsLt]
  | _, .control _ _, h => by simpa [flattenLets] using h
  | fuel, .tuple xs, h | fuel, .array xs, h | fuel, .construct _ _ _ xs, h
  | fuel, .constructAs _ _ _ xs, h | fuel, .record _ xs, h | fuel, .update _ xs, h
  | fuel, .builtin _ xs, h | fuel, .call _ _ xs, h => by
    simp only [flattenLets, allLitsLt] at h ⊢; exact allLitsLt_flattenLetsList bound fuel h
  | fuel, .repeat x _, h | fuel, .index x _, h | fuel, .slice x _ _, h
  | fuel, .member x _, h | fuel, .project x _, h | fuel, .store x, h
  | fuel, .load x, h | fuel, .hint _ x _, h | fuel, .neg x, h => by
    simp only [flattenLets, allLitsLt] at h ⊢; exact allLitsLt_flattenLets bound fuel h
  | fuel, .binary _ l r, h => by
    simp only [flattenLets, allLitsLt, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_flattenLets bound fuel h.1, allLitsLt_flattenLets bound fuel h.2⟩
  | fuel, .matchValue s arms, h => by
    simp only [flattenLets, allLitsLt, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_flattenLets bound fuel h.1, allLitsLt_flattenLetsArms bound fuel h.2⟩
  | fuel, .letValue p x body, h => by
    simp only [allLitsLt, Bool.and_eq_true] at h
    by_cases hlet : ∃ p1 rhs1 body1, x = .letValue p1 rhs1 body1
    · obtain ⟨p1, rhs1, body1, rfl⟩ := hlet
      cases fuel with
      | zero =>
        rw [flattenLets]; simp only [allLitsLt, Bool.and_eq_true]
        exact ⟨allLitsLt_flattenLets bound 0 h.1, allLitsLt_flattenLets bound 0 h.2⟩
      | succ fuel' =>
        rw [flattenLets]; dsimp only; split
        · simp only [allLitsLt, Bool.and_eq_true] at h
          exact allLitsLt_flattenLets bound fuel' (by simp [allLitsLt, h.1.1, h.1.2, h.2])
        · simp only [allLitsLt, Bool.and_eq_true]
          exact ⟨allLitsLt_flattenLets bound (fuel' + 1) h.1, allLitsLt_flattenLets bound (fuel' + 1) h.2⟩
    · have hnot : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1 := fun a b c he => hlet ⟨a, b, c, he⟩
      rw [flattenLets_letValue_other fuel p x body hnot]
      simp only [allLitsLt, Bool.and_eq_true]
      exact ⟨allLitsLt_flattenLets bound fuel h.1, allLitsLt_flattenLets bound fuel h.2⟩
termination_by fuel e _ => (fuel, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals try subst_vars
  all_goals try simp only [Aiur.Generic.Expr.letValue.sizeOf_spec]
  all_goals omega

theorem allLitsLt_flattenLetsList (bound : Nat) :
    ∀ (fuel : Nat) {xs : List Expr},
      allLitsLtList bound xs = true → allLitsLtList bound (flattenLetsList fuel xs) = true
  | _, [], _ => by simp [flattenLetsList, allLitsLtList]
  | fuel, x :: xs, h => by
    simp only [flattenLetsList, allLitsLtList, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_flattenLets bound fuel h.1, allLitsLt_flattenLetsList bound fuel h.2⟩
termination_by fuel xs _ => (fuel, sizeOf xs)

theorem allLitsLt_flattenLetsArms (bound : Nat) :
    ∀ (fuel : Nat) {arms : List (Pat × Expr)},
      allLitsLtArms bound arms = true → allLitsLtArms bound (flattenLetsArms fuel arms) = true
  | _, [], _ => by simp [flattenLetsArms, allLitsLtArms]
  | fuel, (p, b) :: rest, h => by
    simp only [flattenLetsArms, allLitsLtArms, Bool.and_eq_true] at h ⊢
    exact ⟨allLitsLt_flattenLets bound fuel h.1, allLitsLt_flattenLetsArms bound fuel h.2⟩
termination_by fuel arms _ => (fuel, sizeOf arms)

end

mutual

theorem noInlinableCalls_flattenLets :
    ∀ (fuel : Nat) {e : Expr}, noInlinableCalls e = true → noInlinableCalls (flattenLets fuel e) = true
  | _, .literal _, _ | _, .var _, _ | _, .global _ _, _ => by simp [flattenLets, noInlinableCalls]
  | _, .control _ _, h => by simpa [flattenLets] using h
  | fuel, .tuple xs, h | fuel, .array xs, h | fuel, .construct _ _ _ xs, h
  | fuel, .constructAs _ _ _ xs, h | fuel, .record _ xs, h | fuel, .update _ xs, h
  | fuel, .builtin _ xs, h => by
    simp only [flattenLets, noInlinableCalls] at h ⊢; exact noInlinableCalls_flattenLetsList fuel h
  | fuel, .call _ _ xs, h => by
    simp only [flattenLets, noInlinableCalls, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, noInlinableCalls_flattenLetsList fuel h.2⟩
  | fuel, .repeat x _, h | fuel, .index x _, h | fuel, .slice x _ _, h
  | fuel, .member x _, h | fuel, .project x _, h | fuel, .store x, h
  | fuel, .load x, h | fuel, .hint _ x _, h | fuel, .neg x, h => by
    simp only [flattenLets, noInlinableCalls] at h ⊢; exact noInlinableCalls_flattenLets fuel h
  | fuel, .binary _ l r, h => by
    simp only [flattenLets, noInlinableCalls, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableCalls_flattenLets fuel h.1, noInlinableCalls_flattenLets fuel h.2⟩
  | fuel, .matchValue s arms, h => by
    simp only [flattenLets, noInlinableCalls, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableCalls_flattenLets fuel h.1, noInlinableCalls_flattenLetsArms fuel h.2⟩
  | fuel, .letValue p x body, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    by_cases hlet : ∃ p1 rhs1 body1, x = .letValue p1 rhs1 body1
    · obtain ⟨p1, rhs1, body1, rfl⟩ := hlet
      cases fuel with
      | zero =>
        rw [flattenLets]; simp only [noInlinableCalls, Bool.and_eq_true]
        exact ⟨noInlinableCalls_flattenLets 0 h.1, noInlinableCalls_flattenLets 0 h.2⟩
      | succ fuel' =>
        rw [flattenLets]; dsimp only; split
        · simp only [noInlinableCalls, Bool.and_eq_true] at h
          exact noInlinableCalls_flattenLets fuel' (by simp [noInlinableCalls, h.1.1, h.1.2, h.2])
        · simp only [noInlinableCalls, Bool.and_eq_true]
          exact ⟨noInlinableCalls_flattenLets (fuel' + 1) h.1, noInlinableCalls_flattenLets (fuel' + 1) h.2⟩
    · have hnot : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1 := fun a b c he => hlet ⟨a, b, c, he⟩
      rw [flattenLets_letValue_other fuel p x body hnot]
      simp only [noInlinableCalls, Bool.and_eq_true]
      exact ⟨noInlinableCalls_flattenLets fuel h.1, noInlinableCalls_flattenLets fuel h.2⟩
termination_by fuel e _ => (fuel, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals try subst_vars
  all_goals try simp only [Aiur.Generic.Expr.letValue.sizeOf_spec]
  all_goals omega

theorem noInlinableCalls_flattenLetsList :
    ∀ (fuel : Nat) {xs : List Expr},
      noInlinableCallsList xs = true → noInlinableCallsList (flattenLetsList fuel xs) = true
  | _, [], _ => by simp [flattenLetsList, noInlinableCallsList]
  | fuel, x :: xs, h => by
    simp only [flattenLetsList, noInlinableCallsList, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableCalls_flattenLets fuel h.1, noInlinableCalls_flattenLetsList fuel h.2⟩
termination_by fuel xs _ => (fuel, sizeOf xs)

theorem noInlinableCalls_flattenLetsArms :
    ∀ (fuel : Nat) {arms : List (Pat × Expr)},
      noInlinableCallsArms arms = true → noInlinableCallsArms (flattenLetsArms fuel arms) = true
  | _, [], _ => by simp [flattenLetsArms, noInlinableCallsArms]
  | fuel, (p, b) :: rest, h => by
    simp only [flattenLetsArms, noInlinableCallsArms, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableCalls_flattenLets fuel h.1, noInlinableCalls_flattenLetsArms fuel h.2⟩
termination_by fuel arms _ => (fuel, sizeOf arms)

end

mutual

/-- Every argument to `u32_of_field` has all literals `< 2^56` (`natLimit`), and every
argument to `UInt32::from_field` has all literals `< 2^32` (`U32.base`). Guaranteed on all
`TypedLower` outputs and preserved purely syntactically by every `InlineFuse` + `Peephole` pass! -/
def literalsBounded : Expr → Bool
  | .call nm (some []) [arg] =>
    if nm == "u32_of_field" || nm == "Prog::u32_of_field" then
      allLitsLt natLimit arg && literalsBounded arg
    else if nm == "UInt32::from_field" then
      allLitsLt U32.base arg && literalsBounded arg
    else literalsBounded arg
  | .call _ _ xs | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => literalsBoundedList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => literalsBounded x
  | .binary _ l r => literalsBounded l && literalsBounded r
  | .letValue _ v b => literalsBounded v && literalsBounded b
  | .matchValue s arms => literalsBounded s && literalsBoundedArms arms
  | .literal _ | .var _ | .global _ _ => true

def literalsBoundedList : List Expr → Bool
  | [] => true
  | x :: xs => literalsBounded x && literalsBoundedList xs

def literalsBoundedArms : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => literalsBounded b && literalsBoundedArms rest

end

theorem literalsBounded_mem_arms {arms : List (Pat × Expr)} {p : Pat} {b : Expr}
    (h : literalsBoundedArms arms = true) (hmem : (p, b) ∈ arms) :
    literalsBounded b = true := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    simp only [literalsBoundedArms, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h.1
    · exact ih h.2 htl

theorem literalsBounded_call_args {nm : String} {targs : Option (List Lower.Ty)} {xs : List Expr}
    (h : literalsBounded (.call nm targs xs) = true) :
    literalsBoundedList xs = true := by
  cases targs with
  | none => simpa [literalsBounded] using h
  | some ts =>
    cases ts with
    | cons _ _ => simpa [literalsBounded] using h
    | nil =>
      cases xs with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | cons _ _ => simpa [literalsBounded] using h
        | nil =>
          simp only [literalsBounded] at h
          simp only [literalsBoundedList, Bool.and_true]
          split at h
          · exact (Bool.and_eq_true _ _ |>.mp h).2
          · split at h
            · exact (Bool.and_eq_true _ _ |>.mp h).2
            · exact h

mutual

theorem literalsBounded_flattenLets :
    ∀ (fuel : Nat) {e : Expr}, literalsBounded e = true → literalsBounded (flattenLets fuel e) = true
  | _, .literal _, _ | _, .var _, _ | _, .global _ _, _ => by simp [flattenLets, literalsBounded]
  | _, .control _ _, h => by simpa [flattenLets] using h
  | fuel, .tuple xs, h | fuel, .array xs, h | fuel, .construct _ _ _ xs, h
  | fuel, .constructAs _ _ _ xs, h | fuel, .record _ xs, h | fuel, .update _ xs, h
  | fuel, .builtin _ xs, h => by
    simp only [flattenLets, literalsBounded] at h ⊢; exact literalsBounded_flattenLetsList fuel h
  | fuel, .call nm targs xs, h => by
    cases targs with
    | none =>
      simp only [flattenLets, literalsBounded] at h ⊢; exact literalsBounded_flattenLetsList fuel h
    | some ts =>
      cases ts with
      | cons _ _ =>
        simp only [flattenLets, literalsBounded] at h ⊢; exact literalsBounded_flattenLetsList fuel h
      | nil =>
        cases xs with
        | nil => simp [flattenLets, flattenLetsList, literalsBounded, literalsBoundedList]
        | cons x rest =>
          cases rest with
          | cons y rest2 =>
            simp only [flattenLets, flattenLetsList, literalsBounded, literalsBoundedList,
              Bool.and_eq_true] at h ⊢
            exact ⟨literalsBounded_flattenLets fuel h.1,
              literalsBounded_flattenLets fuel h.2.1,
              literalsBounded_flattenLetsList fuel h.2.2⟩
          | nil =>
            simp only [flattenLets, flattenLetsList, literalsBounded] at h ⊢
            cases h1 : (nm == "u32_of_field" || nm == "Prog::u32_of_field") with
            | true =>
              simp only [h1, ↓reduceIte, Bool.and_eq_true] at h ⊢
              exact ⟨allLitsLt_flattenLets natLimit fuel h.1, literalsBounded_flattenLets fuel h.2⟩
            | false =>
              simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases h2 : (nm == "UInt32::from_field") with
              | true =>
                simp only [h2, ↓reduceIte, Bool.and_eq_true] at h ⊢
                exact ⟨allLitsLt_flattenLets U32.base fuel h.1, literalsBounded_flattenLets fuel h.2⟩
              | false =>
                simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
                exact literalsBounded_flattenLets fuel h
  | fuel, .repeat x _, h | fuel, .index x _, h | fuel, .slice x _ _, h
  | fuel, .member x _, h | fuel, .project x _, h | fuel, .store x, h
  | fuel, .load x, h | fuel, .hint _ x _, h | fuel, .neg x, h => by
    simp only [flattenLets, literalsBounded] at h ⊢; exact literalsBounded_flattenLets fuel h
  | fuel, .binary _ l r, h => by
    simp only [flattenLets, literalsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_flattenLets fuel h.1, literalsBounded_flattenLets fuel h.2⟩
  | fuel, .matchValue s arms, h => by
    simp only [flattenLets, literalsBounded, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_flattenLets fuel h.1, literalsBounded_flattenLetsArms fuel h.2⟩
  | fuel, .letValue p x body, h => by
    simp only [literalsBounded, Bool.and_eq_true] at h
    by_cases hlet : ∃ p1 rhs1 body1, x = .letValue p1 rhs1 body1
    · obtain ⟨p1, rhs1, body1, rfl⟩ := hlet
      cases fuel with
      | zero =>
        rw [flattenLets]; simp only [literalsBounded, Bool.and_eq_true]
        exact ⟨literalsBounded_flattenLets 0 h.1, literalsBounded_flattenLets 0 h.2⟩
      | succ fuel' =>
        rw [flattenLets]; dsimp only; split
        · simp only [literalsBounded, Bool.and_eq_true] at h
          exact literalsBounded_flattenLets fuel' (by simp [literalsBounded, h.1.1, h.1.2, h.2])
        · simp only [literalsBounded, Bool.and_eq_true]
          exact ⟨literalsBounded_flattenLets (fuel' + 1) h.1, literalsBounded_flattenLets (fuel' + 1) h.2⟩
    · have hnot : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1 := fun a b c he => hlet ⟨a, b, c, he⟩
      rw [flattenLets_letValue_other fuel p x body hnot]
      simp only [literalsBounded, Bool.and_eq_true]
      exact ⟨literalsBounded_flattenLets fuel h.1, literalsBounded_flattenLets fuel h.2⟩
termination_by fuel e _ => (fuel, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals try subst_vars
  all_goals try simp only [Aiur.Generic.Expr.letValue.sizeOf_spec, List.cons.sizeOf_spec]
  all_goals omega

theorem literalsBounded_flattenLetsList :
    ∀ (fuel : Nat) {xs : List Expr},
      literalsBoundedList xs = true → literalsBoundedList (flattenLetsList fuel xs) = true
  | _, [], _ => by simp [flattenLetsList, literalsBoundedList]
  | fuel, x :: xs, h => by
    simp only [flattenLetsList, literalsBoundedList, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_flattenLets fuel h.1, literalsBounded_flattenLetsList fuel h.2⟩
termination_by fuel xs _ => (fuel, sizeOf xs)

theorem literalsBounded_flattenLetsArms :
    ∀ (fuel : Nat) {arms : List (Pat × Expr)},
      literalsBoundedArms arms = true → literalsBoundedArms (flattenLetsArms fuel arms) = true
  | _, [], _ => by simp [flattenLetsArms, literalsBoundedArms]
  | fuel, (p, b) :: rest, h => by
    simp only [flattenLetsArms, literalsBoundedArms, Bool.and_eq_true] at h ⊢
    exact ⟨literalsBounded_flattenLets fuel h.1, literalsBounded_flattenLetsArms fuel h.2⟩
termination_by fuel arms _ => (fuel, sizeOf arms)

end

mutual

/-- Non-shadowing / disjoint-let-RHS structural invariant:
no binder in `e` rebinds any name in `scope`, and sibling/let-RHS subexpressions have
disjoint bound variables. Preserved across `inlineCallsM`, `simpExpr`, and `flattenLets`,
and ensures `Peephole.fuseExpr`'s `ConstEnv` is never shadowed inside ANF let-chains. -/
def NoLetShadow (scope : List String) : Expr → Prop
  | .literal _ | .var _ | .global _ _ | .control _ _ => True
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs =>
    NoLetShadowList scope xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x => NoLetShadow scope x
  | .binary _ l r =>
    (∀ v, hasBoundVar v l = true → hasBoundVar v r = false) ∧
    NoLetShadow scope l ∧ NoLetShadow scope r
  | .letValue p x b =>
    (∀ v ∈ patBoundVars p, v ∉ scope) ∧
    (∀ v, hasBoundVar v x = true → v ∉ patBoundVars p ∧ hasBoundVar v b = false) ∧
    NoLetShadow scope x ∧ NoLetShadow (patBoundVars p ++ scope) b
  | .matchValue s arms =>
    NoLetShadow scope s ∧ NoLetShadowArms scope arms

def NoLetShadowList (scope : List String) : List Expr → Prop
  | [] => True
  | x :: xs =>
    (∀ v, hasBoundVar v x = true → hasBoundVarList v xs = false) ∧
    NoLetShadow scope x ∧ NoLetShadowList scope xs

def NoLetShadowArms (scope : List String) : List (Pat × Expr) → Prop
  | [] => True
  | (p, b) :: rest =>
    (∀ v ∈ patBoundVars p, v ∉ scope) ∧
    NoLetShadow (patBoundVars p ++ scope) b ∧
    NoLetShadowArms scope rest

end

mutual

/-- Shrinking `scope` (or replacing it by any list containing no bound variables of `e`)
preserves `NoLetShadow`. -/
theorem noLetShadow_scope_imp :
    ∀ {s1 s2 : List String} {e : Expr},
      (∀ v, v ∈ s2 → v ∈ s1 ∨ hasBoundVar v e = false) →
      NoLetShadow s1 e → NoLetShadow s2 e
  | _, _, .literal _, _, _ | _, _, .var _, _, _ | _, _, .global _ _, _, _ | _, _, .control _ _, _, _ => trivial
  | _, _, .tuple xs, hsub, h | _, _, .array xs, hsub, h | _, _, .construct _ _ _ xs, hsub, h
  | _, _, .constructAs _ _ _ xs, hsub, h | _, _, .record _ xs, hsub, h | _, _, .update _ xs, hsub, h
  | _, _, .builtin _ xs, hsub, h | _, _, .call _ _ xs, hsub, h =>
    noLetShadowList_scope_imp hsub h
  | _, _, .repeat x _, hsub, h | _, _, .index x _, hsub, h | _, _, .slice x _ _, hsub, h
  | _, _, .member x _, hsub, h | _, _, .project x _, hsub, h | _, _, .store x, hsub, h
  | _, _, .load x, hsub, h | _, _, .hint _ x _, hsub, h | _, _, .neg x, hsub, h =>
    noLetShadow_scope_imp (e := x) hsub h
  | _, _, .binary _ l r, hsub, ⟨hdisj, hl, hr⟩ => by
    refine ⟨hdisj,
      noLetShadow_scope_imp (fun v hv => ?_) hl,
      noLetShadow_scope_imp (fun v hv => ?_) hr⟩
    · rcases hsub v hv with h1 | h2
      · exact Or.inl h1
      · simp only [hasBoundVar, Bool.or_eq_false_iff] at h2; exact Or.inr h2.1
    · rcases hsub v hv with h1 | h2
      · exact Or.inl h1
      · simp only [hasBoundVar, Bool.or_eq_false_iff] at h2; exact Or.inr h2.2
  | _, _, .letValue p x b, hsub, ⟨hp, hdisj, hx, hb⟩ => by
    refine ⟨fun v hvp hvs2 => ?_, hdisj,
      noLetShadow_scope_imp (fun v hv => ?_) hx,
      noLetShadow_scope_imp (fun v hv => ?_) hb⟩
    · rcases hsub v hvs2 with h1 | h2
      · exact hp v hvp h1
      · simp only [hasBoundVar, Bool.or_eq_false_iff] at h2
        have : (patBoundVars p).contains v = true := List.contains_iff_mem.mpr hvp
        rw [this] at h2; cases h2.1.1
    · rcases hsub v hv with h1 | h2
      · exact Or.inl h1
      · simp only [hasBoundVar, Bool.or_eq_false_iff] at h2; exact Or.inr h2.1.2
    · rcases List.mem_append.mp hv with hvp | hvs2
      · exact Or.inl (List.mem_append_left _ hvp)
      · rcases hsub v hvs2 with h1 | h2
        · exact Or.inl (List.mem_append_right _ h1)
        · simp only [hasBoundVar, Bool.or_eq_false_iff] at h2; exact Or.inr h2.2
  | _, _, .matchValue s arms, hsub, ⟨hs, harms⟩ => by
    refine ⟨noLetShadow_scope_imp (fun v hv => ?_) hs,
      noLetShadowArms_scope_imp (fun v hv => ?_) harms⟩
    · rcases hsub v hv with h1 | h2
      · exact Or.inl h1
      · simp only [hasBoundVar, Bool.or_eq_false_iff] at h2; exact Or.inr h2.1
    · rcases hsub v hv with h1 | h2
      · exact Or.inl h1
      · simp only [hasBoundVar, Bool.or_eq_false_iff] at h2; exact Or.inr h2.2
termination_by structural _ _ e _ _ => e

theorem noLetShadowList_scope_imp :
    ∀ {s1 s2 : List String} {xs : List Expr},
      (∀ v, v ∈ s2 → v ∈ s1 ∨ hasBoundVarList v xs = false) →
      NoLetShadowList s1 xs → NoLetShadowList s2 xs
  | _, _, [], _, _ => trivial
  | _, _, x :: xs, hsub, ⟨hdisj, hx, hxs⟩ => by
    refine ⟨hdisj,
      noLetShadow_scope_imp (fun v hv => ?_) hx,
      noLetShadowList_scope_imp (fun v hv => ?_) hxs⟩
    · rcases hsub v hv with h1 | h2
      · exact Or.inl h1
      · simp only [hasBoundVarList, Bool.or_eq_false_iff] at h2; exact Or.inr h2.1
    · rcases hsub v hv with h1 | h2
      · exact Or.inl h1
      · simp only [hasBoundVarList, Bool.or_eq_false_iff] at h2; exact Or.inr h2.2
termination_by structural _ _ xs _ _ => xs

theorem noLetShadowArms_scope_imp :
    ∀ {s1 s2 : List String} {arms : List (Pat × Expr)},
      (∀ v, v ∈ s2 → v ∈ s1 ∨ hasBoundVarArms v arms = false) →
      NoLetShadowArms s1 arms → NoLetShadowArms s2 arms
  | _, _, [], _, _ => trivial
  | _, _, (p, b) :: rest, hsub, ⟨hp, hb, hrest⟩ => by
    refine ⟨fun v hvp hvs2 => ?_,
      noLetShadow_scope_imp (fun v hv => ?_) hb,
      noLetShadowArms_scope_imp (fun v hv => ?_) hrest⟩
    · rcases hsub v hvs2 with h1 | h2
      · exact hp v hvp h1
      · simp only [hasBoundVarArms, Bool.or_eq_false_iff] at h2
        have : (patBoundVars p).contains v = true := List.contains_iff_mem.mpr hvp
        rw [this] at h2; cases h2.1.1
    · rcases List.mem_append.mp hv with hvp | hvs2
      · exact Or.inl (List.mem_append_left _ hvp)
      · rcases hsub v hvs2 with h1 | h2
        · exact Or.inl (List.mem_append_right _ h1)
        · simp only [hasBoundVarArms, Bool.or_eq_false_iff] at h2; exact Or.inr h2.1.2
    · rcases hsub v hv with h1 | h2
      · exact Or.inl h1
      · simp only [hasBoundVarArms, Bool.or_eq_false_iff] at h2; exact Or.inr h2.2
termination_by structural _ _ arms _ _ => arms

end

mutual

/-- `NoLetShadow scope e` guarantees no variable in `scope` is bound anywhere inside `e`. -/
theorem noLetShadow_implies_noBoundVar :
    ∀ {scope : List String} {e : Expr},
      NoLetShadow scope e → ∀ v ∈ scope, hasBoundVar v e = false
  | _, .literal _, _, _, _ | _, .var _, _, _, _ | _, .global _ _, _, _, _ | _, .control _ _, _, _, _ => rfl
  | _, .tuple xs, h, v, hv | _, .array xs, h, v, hv | _, .construct _ _ _ xs, h, v, hv
  | _, .constructAs _ _ _ xs, h, v, hv | _, .record _ xs, h, v, hv | _, .update _ xs, h, v, hv
  | _, .builtin _ xs, h, v, hv | _, .call _ _ xs, h, v, hv =>
    noLetShadowList_implies_noBoundVar h v hv
  | _, .repeat x _, h, v, hv | _, .index x _, h, v, hv | _, .slice x _ _, h, v, hv
  | _, .member x _, h, v, hv | _, .project x _, h, v, hv | _, .store x, h, v, hv
  | _, .load x, h, v, hv | _, .hint _ x _, h, v, hv | _, .neg x, h, v, hv =>
    noLetShadow_implies_noBoundVar (e := x) h v hv
  | _, .binary _ l r, ⟨_, hl, hr⟩, v, hv => by
    simp [hasBoundVar, noLetShadow_implies_noBoundVar hl v hv, noLetShadow_implies_noBoundVar hr v hv]
  | _, .letValue p x b, ⟨hp, _, hx, hb⟩, v, hv => by
    simp [hasBoundVar, noLetShadow_implies_noBoundVar hx v hv,
      noLetShadow_implies_noBoundVar hb v (List.mem_append_right _ hv)]
    exact fun hmem => hp v hmem hv
  | _, .matchValue s arms, ⟨hs, harms⟩, v, hv => by
    simp [hasBoundVar, noLetShadow_implies_noBoundVar hs v hv,
      noLetShadowArms_implies_noBoundVar harms v hv]
termination_by structural _ e _ _ _ => e

theorem noLetShadowList_implies_noBoundVar :
    ∀ {scope : List String} {xs : List Expr},
      NoLetShadowList scope xs → ∀ v ∈ scope, hasBoundVarList v xs = false
  | _, [], _, _, _ => rfl
  | _, x :: xs, ⟨_, hx, hxs⟩, v, hv => by
    simp [hasBoundVarList, noLetShadow_implies_noBoundVar hx v hv,
      noLetShadowList_implies_noBoundVar hxs v hv]
termination_by structural _ xs _ _ _ => xs

theorem noLetShadowArms_implies_noBoundVar :
    ∀ {scope : List String} {arms : List (Pat × Expr)},
      NoLetShadowArms scope arms → ∀ v ∈ scope, hasBoundVarArms v arms = false
  | _, [], _, _, _ => rfl
  | _, (p, b) :: rest, ⟨hp, hb, hrest⟩, v, hv => by
    simp [hasBoundVarArms,
      noLetShadow_implies_noBoundVar hb v (List.mem_append_right _ hv),
      noLetShadowArms_implies_noBoundVar hrest v hv]
    exact fun hmem => hp v hmem hv
termination_by structural _ arms _ _ _ => arms

end

theorem noLetShadowArms_mem {scope : List String} {arms : List (Pat × Expr)} {p : Pat} {b : Expr}
    (h : NoLetShadowArms scope arms) (hmem : (p, b) ∈ arms) :
    (∀ v ∈ patBoundVars p, v ∉ scope) ∧ NoLetShadow (patBoundVars p ++ scope) b := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    rcases h with ⟨hp0, hb0, htl⟩
    rcases List.mem_cons.mp hmem with heq | hmemTl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨hp0, hb0⟩
    · exact ih htl hmemTl

mutual

theorem hasBoundVar_flattenLets_sub (v : String) :
    ∀ (fuel : Nat) (e : Expr),
      hasBoundVar v (flattenLets fuel e) = true → hasBoundVar v e = true
  | _, .literal _, h | _, .var _, h | _, .global _ _, h | _, .control _ _, h => by
    simp [flattenLets, hasBoundVar] at h
  | fuel, .tuple xs, h | fuel, .array xs, h | fuel, .construct _ _ _ xs, h
  | fuel, .constructAs _ _ _ xs, h | fuel, .record _ xs, h | fuel, .update _ xs, h
  | fuel, .builtin _ xs, h | fuel, .call _ _ xs, h => by
    simp only [flattenLets, hasBoundVar] at h ⊢
    exact hasBoundVarList_flattenLets_sub v fuel xs h
  | fuel, .repeat x _, h | fuel, .index x _, h | fuel, .slice x _ _, h
  | fuel, .member x _, h | fuel, .project x _, h | fuel, .store x, h
  | fuel, .load x, h | fuel, .hint _ x _, h | fuel, .neg x, h => by
    simp only [flattenLets, hasBoundVar] at h ⊢
    exact hasBoundVar_flattenLets_sub v fuel x h
  | fuel, .binary _ l r, h => by
    simp only [flattenLets, hasBoundVar, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasBoundVar_flattenLets_sub v fuel l h1)
    · exact Or.inr (hasBoundVar_flattenLets_sub v fuel r h2)
  | fuel, .matchValue s arms, h => by
    simp only [flattenLets, hasBoundVar, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasBoundVar_flattenLets_sub v fuel s h1)
    · exact Or.inr (hasBoundVarArms_flattenLets_sub v fuel arms h2)
  | fuel, .letValue p x body, h => by
    by_cases hlet : ∃ p1 rhs1 body1, x = .letValue p1 rhs1 body1
    · obtain ⟨p1, rhs1, body1, rfl⟩ := hlet
      cases fuel with
      | zero =>
        rw [flattenLets] at h
        simp only [hasBoundVar, Bool.or_eq_true] at h ⊢
        rcases h with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · have h2' := hasBoundVar_flattenLets_sub v 0 (.letValue p1 rhs1 body1) h2
          simp only [hasBoundVar, Bool.or_eq_true] at h2'
          exact Or.inl (Or.inr h2')
        · exact Or.inr (hasBoundVar_flattenLets_sub v 0 body h3)
      | succ fuel' =>
        rw [flattenLets] at h
        dsimp only at *
        split at h
        · have h' := hasBoundVar_flattenLets_sub v fuel' _ h
          simp only [hasBoundVar, Bool.or_eq_true] at h' ⊢
          rcases h' with (h1 | h2) | ((h3 | h4) | h5)
          · exact Or.inl (Or.inr (Or.inl (Or.inl h1)))
          · exact Or.inl (Or.inr (Or.inl (Or.inr h2)))
          · exact Or.inl (Or.inl h3)
          · exact Or.inl (Or.inr (Or.inr h4))
          · exact Or.inr h5
        · simp only [hasBoundVar, Bool.or_eq_true] at h ⊢
          rcases h with (h1 | h2) | h3
          · exact Or.inl (Or.inl h1)
          · have h2' := hasBoundVar_flattenLets_sub v (fuel' + 1) (.letValue p1 rhs1 body1) h2
            simp only [hasBoundVar, Bool.or_eq_true] at h2'
            exact Or.inl (Or.inr h2')
          · exact Or.inr (hasBoundVar_flattenLets_sub v (fuel' + 1) body h3)
    · have hnot : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1 := fun a b c he => hlet ⟨a, b, c, he⟩
      rw [flattenLets_letValue_other fuel p x body hnot] at h
      simp only [hasBoundVar, Bool.or_eq_true] at h ⊢
      rcases h with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (hasBoundVar_flattenLets_sub v fuel x h2))
      · exact Or.inr (hasBoundVar_flattenLets_sub v fuel body h3)
termination_by fuel e _ => (fuel, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals try subst_vars
  all_goals try simp only [Aiur.Generic.Expr.letValue.sizeOf_spec]
  all_goals omega

theorem hasBoundVarList_flattenLets_sub (v : String) :
    ∀ (fuel : Nat) (xs : List Expr),
      hasBoundVarList v (flattenLetsList fuel xs) = true → hasBoundVarList v xs = true
  | _, [], h => by simp [flattenLetsList, hasBoundVarList] at h
  | fuel, x :: xs, h => by
    simp only [flattenLetsList, hasBoundVarList, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasBoundVar_flattenLets_sub v fuel x h1)
    · exact Or.inr (hasBoundVarList_flattenLets_sub v fuel xs h2)
termination_by fuel xs _ => (fuel, sizeOf xs)

theorem hasBoundVarArms_flattenLets_sub (v : String) :
    ∀ (fuel : Nat) (arms : List (Pat × Expr)),
      hasBoundVarArms v (flattenLetsArms fuel arms) = true → hasBoundVarArms v arms = true
  | _, [], h => by simp [flattenLetsArms, hasBoundVarArms] at h
  | fuel, (p, b) :: rest, h => by
    simp only [flattenLetsArms, hasBoundVarArms, Bool.or_eq_true] at h ⊢
    rcases h with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (hasBoundVar_flattenLets_sub v fuel b h2))
    · exact Or.inr (hasBoundVarArms_flattenLets_sub v fuel rest h3)
termination_by fuel arms _ => (fuel, sizeOf arms)

end

mutual

/-- `flattenLets` preserves `NoLetShadow`! -/
theorem noLetShadow_flattenLets :
    ∀ (fuel : Nat) {scope : List String} {e : Expr},
      NoLetShadow scope e → NoLetShadow scope (flattenLets fuel e)
  | _, _, .literal _, _ | _, _, .var _, _ | _, _, .global _ _, _ | _, _, .control _ _, _ => by
    simp [flattenLets, NoLetShadow]
  | fuel, _, .tuple xs, h | fuel, _, .array xs, h | fuel, _, .construct _ _ _ xs, h
  | fuel, _, .constructAs _ _ _ xs, h | fuel, _, .record _ xs, h | fuel, _, .update _ xs, h
  | fuel, _, .builtin _ xs, h | fuel, _, .call _ _ xs, h => by
    simp only [flattenLets, NoLetShadow]; exact noLetShadow_flattenLetsList fuel h
  | fuel, _, .repeat x _, h | fuel, _, .index x _, h | fuel, _, .slice x _ _, h
  | fuel, _, .member x _, h | fuel, _, .project x _, h | fuel, _, .store x, h
  | fuel, _, .load x, h | fuel, _, .hint _ x _, h | fuel, _, .neg x, h => by
    simp only [flattenLets, NoLetShadow]; exact noLetShadow_flattenLets fuel h
  | fuel, _, .binary _ l r, ⟨hdisj, hl, hr⟩ => by
    simp only [flattenLets, NoLetShadow]
    refine ⟨fun v hv => ?_, noLetShadow_flattenLets fuel hl, noLetShadow_flattenLets fuel hr⟩
    by_contra hne
    have htr : hasBoundVar v (flattenLets fuel r) = true := by
      cases h : hasBoundVar v (flattenLets fuel r) <;> simp_all
    have h1 := hasBoundVar_flattenLets_sub v fuel l hv
    have h2 := hasBoundVar_flattenLets_sub v fuel r htr
    rw [hdisj v h1] at h2; cases h2
  | fuel, _, .matchValue s arms, ⟨hs, harms⟩ => by
    simp only [flattenLets, NoLetShadow]
    exact ⟨noLetShadow_flattenLets fuel hs, noLetShadow_flattenLetsArms fuel harms⟩
  | fuel, scope, .letValue p x body, ⟨hp, hdisj, hx, hb⟩ => by
    by_cases hlet : ∃ p1 rhs1 body1, x = .letValue p1 rhs1 body1
    · obtain ⟨p1, rhs1, body1, rfl⟩ := hlet
      cases fuel with
      | zero =>
        rw [flattenLets]
        refine ⟨hp, fun v hv => ?_, noLetShadow_flattenLets 0 hx, noLetShadow_flattenLets 0 hb⟩
        have hv' := hasBoundVar_flattenLets_sub v 0 _ hv
        obtain ⟨hnp, hnb⟩ := hdisj v hv'
        refine ⟨hnp, ?_⟩
        cases hfb : hasBoundVar v (flattenLets 0 body) with
        | false => rfl
        | true => rw [hasBoundVar_flattenLets_sub v 0 body hfb] at hnb; cases hnb
      | succ fuel' =>
        rw [flattenLets]
        dsimp only
        split
        · rcases hx with ⟨hp1, hdisj1, hrhs1, hbody1⟩
          refine noLetShadow_flattenLets fuel' ?_
          have hdisjP1 : ∀ v ∈ patBoundVars p1, v ∉ patBoundVars p ∧ hasBoundVar v body = false :=
            fun v hv => hdisj v (by simp [hasBoundVar, hv])
          have hdisjRhs1 : ∀ v, hasBoundVar v rhs1 = true → v ∉ patBoundVars p ∧ hasBoundVar v body = false :=
            fun v hv => hdisj v (by simp [hasBoundVar, hv])
          have hdisjBody1 : ∀ v, hasBoundVar v body1 = true → v ∉ patBoundVars p ∧ hasBoundVar v body = false :=
            fun v hv => hdisj v (by simp [hasBoundVar, hv])
          refine ⟨hp1, fun v hv => ?_, hrhs1, ?_⟩
          · obtain ⟨hnp1, hnb1⟩ := hdisj1 v hv
            obtain ⟨hnp, hnb⟩ := hdisjRhs1 v hv
            exact ⟨hnp1, by simp [hasBoundVar, hnp, hnb1, hnb]⟩
          · refine ⟨fun v hvp hmem => ?_, hdisjBody1, hbody1, ?_⟩
            · rcases List.mem_append.mp hmem with h1 | h2
              · exact (hdisjP1 v h1).1 hvp
              · exact hp v hvp h2
            · refine noLetShadow_scope_imp (fun v hv => ?_) hb
              rcases List.mem_append.mp hv with hvp | hrest
              · exact Or.inl (List.mem_append_left _ hvp)
              · rcases List.mem_append.mp hrest with hvp1 | hvs
                · exact Or.inr (hdisjP1 v hvp1).2
                · exact Or.inl (List.mem_append_right _ hvs)
        · refine ⟨hp, fun v hv => ?_,
            noLetShadow_flattenLets (fuel' + 1) hx, noLetShadow_flattenLets (fuel' + 1) hb⟩
          have hv' := hasBoundVar_flattenLets_sub v (fuel' + 1) _ hv
          obtain ⟨hnp, hnb⟩ := hdisj v hv'
          refine ⟨hnp, ?_⟩
          cases hfb : hasBoundVar v (flattenLets (fuel' + 1) body) with
          | false => rfl
          | true => rw [hasBoundVar_flattenLets_sub v (fuel' + 1) body hfb] at hnb; cases hnb
    · have hnot : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1 := fun a b c he => hlet ⟨a, b, c, he⟩
      rw [flattenLets_letValue_other fuel p x body hnot]
      refine ⟨hp, fun v hv => ?_, noLetShadow_flattenLets fuel hx, noLetShadow_flattenLets fuel hb⟩
      have hv' := hasBoundVar_flattenLets_sub v fuel x hv
      obtain ⟨hnp, hnb⟩ := hdisj v hv'
      refine ⟨hnp, ?_⟩
      cases hfb : hasBoundVar v (flattenLets fuel body) with
      | false => rfl
      | true => rw [hasBoundVar_flattenLets_sub v fuel body hfb] at hnb; cases hnb
termination_by fuel _ e _ => (fuel, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals try subst_vars
  all_goals try simp only [Aiur.Generic.Expr.letValue.sizeOf_spec]
  all_goals omega

theorem noLetShadow_flattenLetsList :
    ∀ (fuel : Nat) {scope : List String} {xs : List Expr},
      NoLetShadowList scope xs → NoLetShadowList scope (flattenLetsList fuel xs)
  | _, _, [], _ => by simp [flattenLetsList, NoLetShadowList]
  | fuel, _, x :: xs, ⟨hdisj, hx, hxs⟩ => by
    simp only [flattenLetsList, NoLetShadowList]
    refine ⟨fun v hv => ?_, noLetShadow_flattenLets fuel hx, noLetShadow_flattenLetsList fuel hxs⟩
    cases hfl : hasBoundVarList v (flattenLetsList fuel xs) with
    | false => rfl
    | true =>
      have h1 := hasBoundVar_flattenLets_sub v fuel x hv
      have h2 := hasBoundVarList_flattenLets_sub v fuel xs hfl
      rw [hdisj v h1] at h2; cases h2
termination_by fuel _ xs _ => (fuel, sizeOf xs)

theorem noLetShadow_flattenLetsArms :
    ∀ (fuel : Nat) {scope : List String} {arms : List (Pat × Expr)},
      NoLetShadowArms scope arms → NoLetShadowArms scope (flattenLetsArms fuel arms)
  | _, _, [], _ => by simp [flattenLetsArms, NoLetShadowArms]
  | fuel, _, (p, b) :: rest, ⟨hp, hb, hrest⟩ => by
    simp only [flattenLetsArms, NoLetShadowArms]
    exact ⟨hp, noLetShadow_flattenLets fuel hb, noLetShadow_flattenLetsArms fuel hrest⟩
termination_by fuel _ arms _ => (fuel, sizeOf arms)

end

section ConstEnvAndPurity

variable {F : Type} [Field F] [DecidableEq F]

/-- Soundness invariant for `Peephole.ConstEnv`: every entry `(nm, k)` in `env` is bound
in `locals` to a value `v`, and whenever `Γ` types `nm` as `u32Ty`, `isU32Val k v` holds! -/
def ConstEnvOk (env : Peephole.ConstEnv) (locals : Environment F Nat) (Γ : TyEnv) : Prop :=
  ∀ nm k, env.lookup nm = some k →
    ∃ v, locals.find? (·.1 == nm) = some (nm, v) ∧
      (Γ.lookup nm = some u32Ty → isU32Val k v)

omit [DecidableEq F] in
theorem constEnvOk_nil (locals : Environment F Nat) (Γ : TyEnv) :
    ConstEnvOk [] locals Γ := by
  intro _ _ h; cases h

omit [Field F] [DecidableEq F] in
theorem lookup_envRemove_eq {names : List String} {env : Peephole.ConstEnv} {x : String} {k : Nat}
    (h : (Peephole.envRemove names env).lookup x = some k) :
    x ∉ names ∧ env.lookup x = some k := by
  induction env with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨nm, v⟩
    simp only [Peephole.envRemove, List.filter_cons] at h
    by_cases hmem : names.contains nm
    · simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hxnot, hlook⟩ := ih h
      have hne : x ≠ nm := fun heq => by
        subst heq; exact hxnot (List.contains_iff_mem.mp hmem)
      exact ⟨hxnot, by simp [List.lookup, beq_false_of_ne hne, hlook]⟩
    · simp only [hmem, Bool.not_false, ↓reduceIte, List.lookup] at h
      by_cases hxeq : x = nm
      · subst hxeq
        simp only [beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact ⟨fun hm => hmem (List.contains_iff_mem.mpr hm), by simp [List.lookup]⟩
      · simp only [beq_false_of_ne hxeq] at h
        obtain ⟨hxnot, hlook⟩ := ih h
        exact ⟨hxnot, by simp [List.lookup, beq_false_of_ne hxeq, hlook]⟩

omit [DecidableEq F] in
theorem constEnvOk_envRemove {env : Peephole.ConstEnv} {locals bs : Environment F Nat}
    {Γ Δ : TyEnv} {names : List String}
    (hdomB : bs.map Prod.fst = names) (hdomD : Δ.map Prod.fst = names)
    (hok : ConstEnvOk env locals Γ) :
    ConstEnvOk (Peephole.envRemove names env) (bs ++ locals) (Δ ++ Γ) := by
  intro x k hl
  obtain ⟨hnot, hl'⟩ := lookup_envRemove_eq hl
  obtain ⟨v, hv, hu⟩ := hok x k hl'
  refine ⟨v, ?_, ?_⟩
  · rw [find?_append_of_not_mem (by rw [hdomB]; exact hnot)]; exact hv
  · rw [lookup_append_of_not_mem (by rw [hdomD]; exact hnot)]; exact hu

omit [DecidableEq F] in
theorem constEnvOk_cons_val {env : Peephole.ConstEnv} {locals : Environment F Nat}
    {Γ : TyEnv} {nm : String} {k : Nat} {val : SourceValue F} {tv : Lower.Ty}
    (hok : ConstEnvOk env locals Γ)
    (hval : tv = u32Ty → isU32Val k val) :
    ConstEnvOk ((nm, k) :: Peephole.envRemove [nm] env) ((nm, val) :: locals) ((nm, tv) :: Γ) := by
  intro x k' hl
  by_cases hx : x = nm
  · subst hx
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hl
    subst hl
    refine ⟨val, by simp, ?_⟩
    intro hty
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hty
    exact hval hty
  · simp only [List.lookup, beq_false_of_ne hx] at hl
    obtain ⟨_, hl'⟩ := lookup_envRemove_eq hl
    obtain ⟨v, hv, hu⟩ := hok x k' hl'
    refine ⟨v, by simp [beq_false_of_ne (Ne.symm hx), hv], ?_⟩
    simp only [List.lookup, beq_false_of_ne hx]
    exact hu

omit [DecidableEq F] in
theorem constEnvOk_cons_not_mem {env : Peephole.ConstEnv} {locals : Environment F Nat}
    {Γ : TyEnv} {nm : String} {val : SourceValue F} {tv : Lower.Ty}
    (hok : ConstEnvOk env locals Γ) (hnot : nm ∉ env.map Prod.fst) :
    ConstEnvOk env ((nm, val) :: locals) ((nm, tv) :: Γ) := by
  have lookupMem : ∀ {l : Peephole.ConstEnv} {x : String} {k : Nat},
      l.lookup x = some k → x ∈ l.map Prod.fst := by
    intro l x k hl
    induction l with
    | nil => cases hl
    | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      simp only [List.lookup] at hl
      by_cases hxa : x = a
      · subst hxa; simp
      · simp only [beq_false_of_ne hxa] at hl
        exact List.mem_cons_of_mem _ (ih hl)
  intro x k hl
  have hne : x ≠ nm := fun heq => hnot (heq ▸ lookupMem hl)
  obtain ⟨v, hv, hu⟩ := hok x k hl
  refine ⟨v, by simp [beq_false_of_ne (Ne.symm hne), hv], ?_⟩
  simp only [List.lookup, beq_false_of_ne hne]
  exact hu

omit [Field F] [DecidableEq F] in
theorem envRemove_subset {names : List String} {env : Peephole.ConstEnv} {x : String}
    (hx : x ∈ (Peephole.envRemove names env).map Prod.fst) :
    x ∈ env.map Prod.fst := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩

mutual

/-- **Soundness of `Peephole.isHeapPure`**: any well-typed expression with `isHeapPure e = true`
leaves the heap unchanged! -/
theorem evalExpr_isHeapPure {world : World F} {enums : List Aiur.Generic.EnumDecl} {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {e : Expr} {t : Lower.Ty}
      {h h' : Heap F} {r : SourceValue F},
      Peephole.isHeapPure e = true →
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t →
      EnvOk enums h h.length Γ locals →
      EvalExpr world [] locals (qualifyExprF F e) h r h' →
      h' = h
  | _, _, .literal _, _, _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev; cases ev; rfl
  | _, _, .var _, _, _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev; cases ev; rfl
  | _, _, .tuple xs, _, _, _, _, hp, hty, henv, ev => by
    cases hty with | tuple items =>
    simp only [Peephole.isHeapPure] at hp
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    rw [map_qualifyExprF] at ev
    cases ev with | tuple evs =>
    exact evalArgs_isHeapPure hnd hHas hProv hLib spec hWT hSigs hp items henv evs
  | _, _, .array xs, _, _, _, _, hp, hty, henv, ev => by
    cases hty with | array _ items =>
    simp only [Peephole.isHeapPure] at hp
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    rw [map_qualifyExprF] at ev
    cases ev with | array evs =>
    exact evalArgs_isHeapPure hnd hHas hProv hLib spec hWT hSigs hp items henv evs
  | _, _, .index x _, _, _, _, _, hp, hty, henv, ev => by
    cases hty with | index hx =>
    simp only [Peephole.isHeapPure] at hp
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with | index evX _ =>
    exact evalExpr_isHeapPure hnd hHas hProv hLib spec hWT hSigs hp hx henv evX
  | _, _, .project x _, _, _, _, _, hp, hty, henv, ev => by
    cases hty with | project hx _ =>
    simp only [Peephole.isHeapPure] at hp
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with | project evX _ =>
    exact evalExpr_isHeapPure hnd hHas hProv hLib spec hWT hSigs hp hx henv evX
  | _, _, .neg x, _, _, _, _, hp, hty, henv, ev => by
    cases hty with | neg hx =>
    simp only [Peephole.isHeapPure] at hp
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with | neg evX _ =>
    exact evalExpr_isHeapPure hnd hHas hProv hLib spec hWT hSigs hp hx henv evX
  | _, _, .binary _ l r, _, _, _, _, hp, hty, henv, ev => by
    simp only [Peephole.isHeapPure, Bool.and_eq_true] at hp
    cases hty with | binary hl hr =>
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    cases ev with | binary evL evR _ =>
    have h1 := evalExpr_isHeapPure hnd hHas hProv hLib spec hWT hSigs hp.1 hl henv evL
    subst h1
    exact evalExpr_isHeapPure hnd hHas hProv hLib spec hWT hSigs hp.2 hr henv evR
  | _, _, .call nm targs xs, _, _, _, _, hp, hty, henv, ev => by
    cases targs with
    | none => simp [Peephole.isHeapPure] at hp
    | some ts =>
      cases ts with
      | cons _ _ => simp [Peephole.isHeapPure] at hp
      | nil =>
        simp only [Peephole.isHeapPure, Bool.and_eq_true] at hp
        obtain ⟨hcal, hpxs⟩ := hp
        cases hty with | call hsig items =>
        rw [qualifyExprF_call] at ev
        cases ev with | call evArgs hfn =>
        have h1 := evalArgs_isHeapPure hnd hHas hProv hLib spec hWT hSigs hpxs items henv evArgs
        subst h1
        have hvals := evalArgs_valOk_ext hnd hHas hProv hLib spec hWT items henv evArgs
        have hinst : instanceName [] (qualifyName nm) (Option.map (List.map qualifyTy) (some [])) =
            qualifyName nm := by simp [instanceName, Instance.symbol]
        rw [hinst] at hfn
        simp only [Peephole.isPureU32Callee, Bool.or_eq_true, beq_iff_eq] at hcal
        rcases hcal with (((((((((((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
        · -- UInt32::add
          rw [show qualifyName "UInt32::add" = "UInt32::add" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.peep.add _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- UInt32::add3
          rw [show qualifyName "UInt32::add3" = "UInt32::add3" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          obtain ⟨_, hc'⟩ := (ValOk_u32 ..).mp hc
          exact (spec.peep.add3 _ _ _ _ _ _ _ _ _ ha' hb' hc' hfn).2
        · -- UInt32::sub
          rw [show qualifyName "UInt32::sub" = "UInt32::sub" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.sub _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- UInt32::xor
          rw [show qualifyName "UInt32::xor" = "UInt32::xor" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.peep.xor _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- UInt32::and
          rw [show qualifyName "UInt32::and" = "UInt32::and" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.and _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- UInt32::or
          rw [show qualifyName "UInt32::or" = "UInt32::or" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.peep.or _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- UInt32::rotr8
          rw [show qualifyName "UInt32::rotr8" = "UInt32::rotr8" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | _⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha
          exact (spec.peep.rotr8 _ _ _ _ _ ha' hfn).2
        · -- UInt32::rotr16
          rw [show qualifyName "UInt32::rotr16" = "UInt32::rotr16" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | _⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha
          exact (spec.peep.rotr16 _ _ _ _ _ ha' hfn).2
        · -- UInt32::xor_rotr7
          rw [show qualifyName "UInt32::xor_rotr7" = "UInt32::xor_rotr7" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.peep.xor_rotr7 _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- UInt32::xor_rotr12
          rw [show qualifyName "UInt32::xor_rotr12" = "UInt32::xor_rotr12" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.peep.xor_rotr12 _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- UInt32::from_bytes
          rw [show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | _⟩
          obtain ⟨_, ha'⟩ := (ValOk_u8Array4 ..).mp ha
          exact (spec.peep.from_bytes _ _ _ _ _ ha' hfn).2
        · -- UInt32::to_bytes
          rw [show qualifyName "UInt32::to_bytes" = "UInt32::to_bytes" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | _⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha
          exact (spec.peep.to_bytes _ _ _ _ _ ha' hfn).2
        · -- UInt32::from_field
          rw [show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨_, _ | _⟩
          obtain ⟨_, _, _, _, hr⟩ := spec.tg.from_field _ _ _ _ hfn
          exact hr
        · -- UInt32::from_fields
          rw [show qualifyName "UInt32::from_fields" = "UInt32::from_fields" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨_, _ | _⟩
          exact (spec.from_fields_any _ _ _ _ hfn).2
        · -- UInt32::compact
          rw [show qualifyName "UInt32::compact" = "UInt32::compact" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨ha, _ | _⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha
          exact (spec.tg.compact _ _ _ _ _ ha' hfn).2
        · -- UInt8::from_fields
          rw [show qualifyName "UInt8::from_fields" = "UInt8::from_fields" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
          exact (spec.peep.u8_from_fields _ _ _ _ _ hfn).1
        · -- UInt8::to_field
          rw [show qualifyName "UInt8::to_field" = "UInt8::to_field" from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
          simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨_, _ | _⟩
          exact (spec.tg.u8_to_field _ _ _ _ hfn).2
        · -- u32_of_field
          rw [show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl, sigsWithU32OfField_u32_of_field] at hsig
          simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨_, _ | _⟩
          exact (spec.u32_of_field _ _ _ _ hfn).2
        · -- Prog::u32_of_field
          rw [show qualifyName "Prog::u32_of_field" = qualified "u32_of_field" from rfl, sigsWithU32OfField_u32_of_field] at hsig
          simp only [Option.some.injEq, Prod.mk.injEq] at hsig; obtain ⟨rfl, rfl⟩ := hsig
          rcases hvals with _ | ⟨_, _ | _⟩
          exact (spec.u32_of_field _ _ _ _ hfn).2
        · -- u32_shr
          rw [show qualifyName "u32_shr" = qualified "u32_shr" from rfl, sigsWithU32OfField_of_ne _ (by decide)] at hsig
          obtain ⟨rfl, rfl⟩ := hSigs.2.1 _ _ hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.peep.shr _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- Prog::u32_shr
          rw [show qualifyName "Prog::u32_shr" = qualified "u32_shr" from rfl, sigsWithU32OfField_of_ne _ (by decide)] at hsig
          obtain ⟨rfl, rfl⟩ := hSigs.2.1 _ _ hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.peep.shr _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- u32_shl
          rw [show qualifyName "u32_shl" = qualified "u32_shl" from rfl, sigsWithU32OfField_of_ne _ (by decide)] at hsig
          obtain ⟨rfl, rfl⟩ := hSigs.2.2.1 _ _ hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.peep.shl _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- Prog::u32_shl
          rw [show qualifyName "Prog::u32_shl" = qualified "u32_shl" from rfl, sigsWithU32OfField_of_ne _ (by decide)] at hsig
          obtain ⟨rfl, rfl⟩ := hSigs.2.2.1 _ _ hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.peep.shl _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- u32_mul
          rw [show qualifyName "u32_mul" = qualified "u32_mul" from rfl, sigsWithU32OfField_of_ne _ (by decide)] at hsig
          obtain ⟨rfl, rfl⟩ := hSigs.2.2.2 _ _ hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.u32_mul _ _ _ _ _ _ _ ha' hb' hfn).2
        · -- Prog::u32_mul
          rw [show qualifyName "Prog::u32_mul" = qualified "u32_mul" from rfl, sigsWithU32OfField_of_ne _ (by decide)] at hsig
          obtain ⟨rfl, rfl⟩ := hSigs.2.2.2 _ _ hsig
          rcases hvals with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩
          obtain ⟨_, ha'⟩ := (ValOk_u32 ..).mp ha; obtain ⟨_, hb'⟩ := (ValOk_u32 ..).mp hb
          exact (spec.u32_mul _ _ _ _ _ _ _ ha' hb' hfn).2
  | _, _, .global .., _, _, _, _, hp, _, _, _ | _, _, .repeat .., _, _, _, _, hp, _, _, _
  | _, _, .slice .., _, _, _, _, hp, _, _, _ | _, _, .construct .., _, _, _, _, hp, _, _, _
  | _, _, .constructAs .., _, _, _, _, hp, _, _, _ | _, _, .record .., _, _, _, _, hp, _, _, _
  | _, _, .member .., _, _, _, _, hp, _, _, _ | _, _, .update .., _, _, _, _, hp, _, _, _
  | _, _, .builtin .., _, _, _, _, hp, _, _, _ | _, _, .store .., _, _, _, _, hp, _, _, _
  | _, _, .load .., _, _, _, _, hp, _, _, _ | _, _, .hint .., _, _, _, _, hp, _, _, _
  | _, _, .letValue .., _, _, _, _, hp, _, _, _ | _, _, .matchValue .., _, _, _, _, hp, _, _, _
  | _, _, .control .., _, _, _, _, hp, _, _, _ => by simp [Peephole.isHeapPure] at hp
termination_by structural _ _ e _ _ _ _ _ _ _ _ => e

theorem evalArgs_isHeapPure {world : World F} {enums : List Aiur.Generic.EnumDecl} {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {xs : List Expr} {ts : List Lower.Ty}
      {h h' : Heap F} {vs : List (SourceValue F)},
      Peephole.isHeapPureList xs = true →
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs h' →
      h' = h
  | _, _, [], _, _, _, _, _, _, _, ev => by cases ev; rfl
  | _, _, x :: xs, _, _, _, _, hp, hty, henv, ev => by
    simp only [Peephole.isHeapPureList, Bool.and_eq_true] at hp
    cases hty with | cons hd tl =>
    cases ev with | cons evH evT =>
    have h1 := evalExpr_isHeapPure hnd hHas hProv hLib spec hWT hSigs hp.1 hd henv evH
    subst h1
    exact evalArgs_isHeapPure hnd hHas hProv hLib spec hWT hSigs hp.2 tl henv evT
termination_by structural _ _ xs _ _ _ _ _ _ _ _ => xs

end

/-- Any pure `UInt32` atom (`isPureU32Atom e = true`) leaves the heap unchanged and can be
re-evaluated at any other heap `h2` yielding the exact same value! -/
theorem evalExpr_isPureU32Atom_heapIndep {world : World F} (spec : U32WorldSpec world)
    {locals : Environment F Nat} {e : Expr} {h h' h2 : Heap F} {r : SourceValue F}
    (hatom : Peephole.isPureU32Atom e = true)
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    h' = h ∧ EvalExpr world [] locals (qualifyExprF F e) h2 r h2 := by
  unfold Peephole.isPureU32Atom at hatom
  split at hatom
  · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | var hl => exact ⟨rfl, .var hl⟩
  · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact ⟨rfl, .literal⟩
  · next nm n =>
    simp only [Bool.or_eq_true, beq_iff_eq] at hatom
    rw [qualifyExprF_call] at ev ⊢
    simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_literal] at ev ⊢
    obtain ⟨v0, hm, evL, hfn⟩ := evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL
    have hinst : instanceName [] (qualifyName nm) (some []) = qualifyName nm := by
      simp [instanceName, Instance.symbol]
    rcases hatom with (rfl | rfl) | rfl
    · obtain ⟨⟨k, hk, hfeq, hr⟩, rfl⟩ := spec.u32_of_field _ _ _ _ hfn
      refine ⟨rfl, .call (.cons .literal .nil) ?_⟩
      rw [hinst, show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl, hfeq]
      exact spec.u32_of_field_mk k r h2 hk hr
    · obtain ⟨⟨k, hk, hfeq, hr⟩, rfl⟩ := spec.u32_of_field _ _ _ _ hfn
      refine ⟨rfl, .call (.cons .literal .nil) ?_⟩
      rw [hinst, show qualifyName "Prog::u32_of_field" = qualified "u32_of_field" from rfl, hfeq]
      exact spec.u32_of_field_mk k r h2 hk hr
    · obtain ⟨k, _, hfeq, hr, rfl⟩ := spec.tg.from_field _ _ _ _ hfn
      refine ⟨rfl, .call (.cons .literal .nil) ?_⟩
      rw [hinst, show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl, hfeq]
      exact spec.from_field_mk k r h2 hr
  · cases hatom

omit [Field F] [DecidableEq F] in
private theorem extractU32Const?_inv {env : Peephole.ConstEnv} {e : Expr} {k : Nat}
    (h : Peephole.extractU32Const? env e = some k) :
    (∃ n, e = .literal n ∧ k = n % U32.base) ∨
    (∃ nm, e = .var nm ∧ env.lookup nm = some k) ∨
    (∃ nm n, e = .call nm (some []) [.literal n] ∧ Peephole.isU32OfFieldName nm = true ∧ k = n % U32.base) ∨
    (∃ b0 b1 b2 b3, e = .call "UInt32::from_fields" (some [])
      [.array [.literal b0, .literal b1, .literal b2, .literal b3]] ∧
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧ k = U32.pack b0 b1 b2 b3) ∨
    (∃ a b va vb, e = .call "UInt32::sub" (some []) [a, b] ∧
      Peephole.extractU32Const? env a = some va ∧
      Peephole.extractU32Const? env b = some vb ∧
      k = (U32.base + va - vb) % U32.base) := by
  unfold Peephole.extractU32Const? at h
  split at h
  · simp only [Option.some.injEq] at h; exact Or.inl ⟨_, rfl, h.symm⟩
  · exact Or.inr (Or.inl ⟨_, rfl, h⟩)
  · split at h
    · next his => simp only [Option.some.injEq] at h; exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, his, h.symm⟩))
    · cases h
  · split at h
    · next hlt =>
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, rfl,
        hlt.1.1.1, hlt.1.1.2, hlt.1.2, hlt.2, h.symm⟩)))
    · cases h
  · next a b =>
    cases ha : Peephole.extractU32Const? env a with
    | none => simp [ha] at h
    | some va =>
      cases hb : Peephole.extractU32Const? env b with
      | none => simp [ha, hb] at h
      | some vb =>
        rw [ha, hb] at h; simp only [Option.some.injEq] at h
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, va, vb, rfl, ha, hb, h.symm⟩)))
  · cases h

/-- Soundness of `Peephole.extractU32Const?` on any `u32Ty`-typed expression that evaluates. -/
theorem evalExpr_extractU32Const?_sound {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} (spec : U32WorldSpec world) {env : Peephole.ConstEnv}
    {Γ : TyEnv} {locals : Environment F Nat}
    {e : Expr} {k : Nat} {h h' : Heap F} {v : SourceValue F}
    (hex : Peephole.extractU32Const? env e = some k)
    (hlb : literalsBounded e = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e u32Ty)
    (hce : ConstEnvOk env locals Γ)
    (ev : EvalExpr world [] locals (qualifyExprF F e) h v h') :
    isU32Val k v ∧ h' = h := by
  rcases extractU32Const?_inv hex with
    ⟨n, rfl, rfl⟩ |
    ⟨nm, rfl, hlook⟩ |
    ⟨nm, n, rfl, his, rfl⟩ |
    ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3, rfl⟩ |
    ⟨a, b, va, vb, rfl, ha, hb, rfl⟩
  · cases hty
  · cases hty with | var hl =>
    obtain ⟨v0, hfound, hu⟩ := hce nm k hlook
    rw [qualifyExprF_var] at ev
    obtain ⟨hfound', rfl⟩ := evalExpr_var_inv ev
    rw [hfound, Option.some.injEq, Prod.mk.injEq] at hfound'
    obtain ⟨_, rfl⟩ := hfound'
    exact ⟨hu hl, rfl⟩
  · rw [qualifyExprF_call] at ev
    simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_literal] at ev
    obtain ⟨v0, hm, evL, hfn⟩ := evalExpr_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evL
    simp only [Peephole.isU32OfFieldName, Bool.or_eq_true, beq_iff_eq] at his
    rcases his with (rfl | rfl) | rfl
    · simp only [literalsBounded, allLitsLt, beq_self_eq_true, Bool.true_or, ↓reduceIte,
        Bool.and_true, decide_eq_true_eq] at hlb
      obtain ⟨⟨k', hk', hfeq, hr⟩, rfl⟩ := spec.u32_of_field _ _ _ _ hfn
      have heq : n = k' := spec.fc.natCast_inj56 hlb hk' (Value.field.inj hfeq)
      subst heq; exact ⟨hr, rfl⟩
    · simp only [literalsBounded, allLitsLt, beq_self_eq_true, Bool.or_true, ↓reduceIte,
        Bool.and_true, decide_eq_true_eq] at hlb
      obtain ⟨⟨k', hk', hfeq, hr⟩, rfl⟩ := spec.u32_of_field _ _ _ _ hfn
      have heq : n = k' := spec.fc.natCast_inj56 hlb hk' (Value.field.inj hfeq)
      subst heq; exact ⟨hr, rfl⟩
    · simp [literalsBounded, allLitsLt] at hlb
      obtain ⟨k', hk', hfeq, hr, rfl⟩ := spec.tg.from_field _ _ _ _ hfn
      have heq : n = k' := spec.fc.natCast_inj56
        (lt_trans hlb (by decide)) (lt_trans hk' (by decide)) (Value.field.inj hfeq)
      subst heq
      rw [Nat.mod_eq_of_lt hlb]
      exact ⟨hr, rfl⟩
  · rw [qualifyExprF_call] at ev
    simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_array,
      qualifyExprF_literal, TypedGadgets.qualifyName_u32_from_fields] at ev
    obtain ⟨varr, hm, evArr, hfn⟩ := evalExpr_call1_inv ev
    obtain ⟨w0, w1, w2, w3, h1, h2, h3, e0, e1, e2, e3, rfl⟩ := evalExpr_array4_inv evArr
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e2
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e3
    obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, he0, he1, he2, he3, hr, rfl⟩ :=
      spec.tg.from_fields _ _ _ _ _ _ _ hfn
    have injByte : ∀ {a b : Nat}, a < 256 → b < 256 →
        (Value.field (a : F) : SourceValue F) = .field (b : F) → a = b := fun ha hb he =>
      spec.fc.natCast_inj56 (by unfold natLimit; omega) (by unfold natLimit; omega) (Value.field.inj he)
    rw [injByte hb0 hc0 he0, injByte hb1 hc1 he1, injByte hb2 hc2 he2, injByte hb3 hc3 he3]
    exact ⟨hr, rfl⟩
  · cases hty with | call hsig items =>
    rw [show qualifyName "UInt32::sub" = "UInt32::sub" from rfl,
        sigsWithU32OfField_ext_lib fns rfl] at hsig
    simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig
    obtain ⟨rfl, _⟩ := hsig
    cases items with | cons htyA items1 =>
    cases items1 with | cons htyB items2 =>
    have hlbArgs := literalsBounded_call_args hlb
    simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
    rw [qualifyExprF_call] at ev
    simp only [Option.map_some, List.map_nil, List.map_cons,
      show qualifyName "UInt32::sub" = "UInt32::sub" from rfl] at ev
    obtain ⟨wa, wb, h1, hm, evA, evB, hfn⟩ := evalExpr_call2_inv ev
    obtain ⟨hwa, rfl⟩ := evalExpr_extractU32Const?_sound spec ha hlbArgs.1 htyA hce evA
    obtain ⟨hwb, rfl⟩ := evalExpr_extractU32Const?_sound spec hb hlbArgs.2.1 htyB hce evB
    exact spec.sub va vb wa wb _ v h' hwa hwb hfn
termination_by sizeOf e
decreasing_by
  all_goals try subst_vars
  all_goals simp only [Aiur.Generic.Expr.call.sizeOf_spec, List.cons.sizeOf_spec]
  all_goals omega

/-- Constructive evaluation builder for any expression recognized by `Peephole.extractU32Const?`! -/
theorem evalExpr_extractU32Const?_mk {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} (spec : U32WorldSpec world) {env : Peephole.ConstEnv}
    {Γ : TyEnv} {locals : Environment F Nat}
    {e : Expr} {k : Nat} {t : Lower.Ty} (h : Heap F)
    (hex : Peephole.extractU32Const? env e = some k)
    (hlb : literalsBounded e = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t)
    (hce : ConstEnvOk env locals Γ) :
    ∃ v, EvalExpr world [] locals (qualifyExprF F e) h v h ∧
      (t = u32Ty → isU32Val k v) := by
  rcases extractU32Const?_inv hex with
    ⟨n, rfl, rfl⟩ |
    ⟨nm, rfl, hlook⟩ |
    ⟨nm, n, rfl, his, rfl⟩ |
    ⟨b0, b1, b2, b3, rfl, hb0, hb1, hb2, hb3, rfl⟩ |
    ⟨a, b, va, vb, rfl, ha, hb, rfl⟩
  · cases hty
    exact ⟨.field (n : F), by rw [qualifyExprF_literal]; exact .literal, fun hbad => by cases hbad⟩
  · cases hty with | var hl =>
    obtain ⟨v0, hfound, hu⟩ := hce nm k hlook
    exact ⟨v0, by rw [qualifyExprF_var]; exact .var hfound, fun ht => by subst ht; exact hu hl⟩
  · have hw : isU32Val (n % U32.base) (u32ValOfNat F (n % U32.base)) :=
      isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    refine ⟨u32ValOfNat F (n % U32.base), ?_, fun _ => hw⟩
    rw [qualifyExprF_call]
    simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_literal]
    simp only [Peephole.isU32OfFieldName, Bool.or_eq_true, beq_iff_eq] at his
    rcases his with (rfl | rfl) | rfl
    · simp only [literalsBounded, allLitsLt, beq_self_eq_true, Bool.true_or, ↓reduceIte,
        Bool.and_true, decide_eq_true_eq] at hlb
      exact .call (.cons .literal .nil)
        (by simpa [instanceName, Instance.symbol] using spec.u32_of_field_mk n _ h hlb hw)
    · simp only [literalsBounded, allLitsLt, beq_self_eq_true, Bool.or_true, ↓reduceIte,
        Bool.and_true, decide_eq_true_eq] at hlb
      exact .call (.cons .literal .nil)
        (by simpa [instanceName, Instance.symbol, show qualifyName "Prog::u32_of_field" = qualified "u32_of_field" from rfl] using
          spec.u32_of_field_mk n _ h hlb hw)
    · simp [literalsBounded, allLitsLt] at hlb
      have hw' : isU32Val n (u32ValOfNat F (n % U32.base)) := by
        rw [Nat.mod_eq_of_lt hlb]; exact isU32Val_u32ValOfNat hlb
      exact .call (.cons .literal .nil)
        (by simpa [instanceName, Instance.symbol] using spec.from_field_mk n _ h hw')
  · let w : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
    have hw : isU32Val (U32.pack b0 b1 b2 b3) w := ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
    refine ⟨w, ?_, fun _ => hw⟩
    rw [qualifyExprF_call]
    simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_array,
      qualifyExprF_literal, TypedGadgets.qualifyName_u32_from_fields]
    exact .call (.cons (.array (.cons .literal (.cons .literal (.cons .literal (.cons .literal .nil))))) .nil)
      (by simpa [instanceName, Instance.symbol] using spec.from_fields_mk _ w h hw)
  · cases hty with | call hsig items =>
    rw [show qualifyName "UInt32::sub" = "UInt32::sub" from rfl,
        sigsWithU32OfField_ext_lib fns rfl] at hsig
    simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig
    obtain ⟨rfl, rfl⟩ := hsig
    cases items with | cons htyA items1 =>
    cases items1 with | cons htyB items2 =>
    have hlbArgs := literalsBounded_call_args hlb
    simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
    obtain ⟨wa, evA, hwa⟩ := evalExpr_extractU32Const?_mk spec h ha hlbArgs.1 htyA hce
    obtain ⟨wb, evB, hwb⟩ := evalExpr_extractU32Const?_mk spec h hb hlbArgs.2.1 htyB hce
    let wr := u32ValOfNat F ((U32.base + va - vb) % U32.base)
    have hwr : isU32Val ((U32.base + va - vb) % U32.base) wr :=
      isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    refine ⟨wr, ?_, fun _ => hwr⟩
    rw [qualifyExprF_call]
    simp only [Option.map_some, List.map_nil, List.map_cons,
      show qualifyName "UInt32::sub" = "UInt32::sub" from rfl]
    exact .call (.cons evA (.cons evB .nil))
      (by simpa [instanceName, Instance.symbol] using
        spec.sub_mk va vb wa wb wr h (hwa rfl) (hwb rfl) hwr)
termination_by sizeOf e
decreasing_by
  all_goals try subst_vars
  all_goals simp only [Aiur.Generic.Expr.call.sizeOf_spec, List.cons.sizeOf_spec]
  all_goals omega

end ConstEnvAndPurity


section BindQualHelpers

variable {F : Type} [Field F] [DecidableEq F]

private theorem matchPattern_bind_ok {world : World F} {h : Heap F} (nm : String) (v : SourceValue F) :
    world.matchPattern [] h (qualifyPatF F (.bind nm)) v = .ok (some [(nm, v)]) := by
  simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]

private theorem evalExpr_let_bind_qual_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {v b : Expr} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (.letValue (.bind nm) v b)) h r h') :
    ∃ val hm, EvalExpr world [] locals (qualifyExprF F v) h val hm ∧
      EvalExpr world [] ((nm, val) :: locals) (qualifyExprF F b) hm r h' := by
  rw [qualifyExprF_letValue] at ev
  simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map] at ev
  exact evalExpr_let_bind_inv ev


end BindQualHelpers

end PeepholeProof

/-! ## Section 7: Stage 5 (`inlineCallsM` & `prefixExpr` Alpha-Renaming) Backward Soundness -/

section InlineCallsProof

/-! ### Part 7A: Prefix Algebra (`inlinePfx`, `inlinePfx_inj`, `NoPrefixGe`) -/

/-- Exact alpha-renaming prefix emitted by `inlineCallsM` at counter value `k`. -/
def inlinePfx (k : Nat) : String := s!"_i{k}_"

private theorem inlinePfx_eq (k : Nat) : inlinePfx k = "_i" ++ Nat.repr k ++ "_" := rfl

theorem string_append_left_inj {pfx a b : String} (h : pfx ++ a = pfx ++ b) : a = b := by
  have h1 := congrArg String.toList h
  simp only [String.toList_append] at h1
  exact String.ext (List.append_cancel_left h1)

private def parseDecDigits (acc : Nat) : List Char → Nat :=
  List.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) acc

private theorem digitChar_parse {d : Nat} (hd : d < 10) :
    (Nat.digitChar d).toNat - '0'.toNat = d ∧ Nat.digitChar d ≠ '_' := by
  match d, hd with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide
  | 8, _ => decide
  | 9, _ => decide
  | _ + 10, h => omega

private theorem toDigitsCore_spec :
    ∀ (fuel n : Nat) (ds : List Char), n < fuel → (∀ c ∈ ds, c ≠ '_') →
      (∀ c ∈ Nat.toDigitsCore 10 fuel n ds, c ≠ '_') ∧
      parseDecDigits 0 (Nat.toDigitsCore 10 fuel n ds) = parseDecDigits n ds
  | 0, _, _, hlt, _ => by omega
  | fuel + 1, n, ds, hlt, hds => by
    simp only [Nat.toDigitsCore]
    have hdLt : n % 10 < 10 := Nat.mod_lt n (by omega)
    obtain ⟨hdParse, hdNe⟩ := digitChar_parse hdLt
    by_cases hz : n / 10 = 0
    · simp only [hz, ↓reduceIte]
      have hnEq : n = n % 10 := by omega
      refine ⟨fun c hc => ?_, ?_⟩
      · rcases List.mem_cons.mp hc with rfl | htl
        · exact hdNe
        · exact hds c htl
      · simp only [parseDecDigits, List.foldl_cons, Nat.zero_mul, Nat.zero_add, hdParse]
        rw [← hnEq]
    · simp only [hz, ↓reduceIte]
      have hdivLt : n / 10 < fuel := by omega
      have hds' : ∀ c ∈ Nat.digitChar (n % 10) :: ds, c ≠ '_' := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | htl
        · exact hdNe
        · exact hds c htl
      obtain ⟨hchars, hparse⟩ := toDigitsCore_spec fuel (n / 10) (Nat.digitChar (n % 10) :: ds) hdivLt hds'
      refine ⟨hchars, ?_⟩
      rw [hparse]
      simp only [parseDecDigits, List.foldl_cons, hdParse]
      have hrecomp : n / 10 * 10 + n % 10 = n := by omega
      rw [hrecomp]

private theorem nat_repr_spec (k : Nat) :
    (∀ c ∈ (Nat.repr k).toList, c ≠ '_') ∧ parseDecDigits 0 (Nat.repr k).toList = k := by
  have h := toDigitsCore_spec (k + 1) k [] (Nat.lt_succ_self k) (fun _ hc => by cases hc)
  simpa [Nat.repr, Nat.toDigits, parseDecDigits] using h

private theorem list_append_sep_inj {α : Type} {sep : α} :
    ∀ {l1 l2 r1 r2 : List α},
      (∀ x ∈ l1, x ≠ sep) → (∀ x ∈ l2, x ≠ sep) →
      l1 ++ sep :: r1 = l2 ++ sep :: r2 → l1 = l2 ∧ r1 = r2
  | [], [], _, _, _, _, heq => by
    simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq.2⟩
  | [], h :: _, _, _, _, h2, heq => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    exact absurd heq.1.symm (h2 h List.mem_cons_self)
  | h :: _, [], _, _, h1, _, heq => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    exact absurd heq.1 (h1 h List.mem_cons_self)
  | a :: t1, b :: t2, r1, r2, h1, h2, heq => by
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, htl⟩ := heq
    obtain ⟨hl, hr⟩ := list_append_sep_inj
      (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) htl
    exact ⟨congrArg (a :: ·) hl, hr⟩

/-- `inlinePfx` is jointly injective on both the counter id and the suffix! -/
theorem inlinePfx_inj {k1 k2 : Nat} {r1 r2 : String}
    (h : inlinePfx k1 ++ r1 = inlinePfx k2 ++ r2) : k1 = k2 ∧ r1 = r2 := by
  rw [inlinePfx_eq, inlinePfx_eq] at h
  have h1 := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc] at h1
  have h2 : (Nat.repr k1).toList ++ ('_' :: r1.toList) = (Nat.repr k2).toList ++ ('_' :: r2.toList) := by
    have hdrop := List.append_cancel_left (as := ['_', 'i']) (by simpa [List.append_assoc] using h1)
    simpa [List.append_assoc] using hdrop
  obtain ⟨hchars1, hparse1⟩ := nat_repr_spec k1
  obtain ⟨hchars2, hparse2⟩ := nat_repr_spec k2
  obtain ⟨hrepr, hr⟩ := list_append_sep_inj hchars1 hchars2 h2
  refine ⟨?_, String.ext hr⟩
  rw [← hparse1, ← hparse2, hrepr]

/-- String `s` does not carry any inline-prefix `_i{k}_` with `k ≥ c`. -/
def NoPrefixGe (c : Nat) (s : String) : Prop :=
  ∀ k, c ≤ k → ∀ rest, s ≠ inlinePfx k ++ rest

theorem NoPrefixGe.mono {c1 c2 : Nat} (hle : c1 ≤ c2) {s : String} (h : NoPrefixGe c1 s) :
    NoPrefixGe c2 s :=
  fun k hk => h k (Nat.le_trans hle hk)

theorem noPrefixGe_inlinePfx_lt {k c : Nat} (hlt : k < c) (u : String) :
    NoPrefixGe c (inlinePfx k ++ u) := by
  intro k' hk' rest heq
  obtain ⟨rfl, _⟩ := inlinePfx_inj heq
  omega

theorem ne_inlinePfx_of_noPrefixGe {c k : Nat} {s : String}
    (h : NoPrefixGe c s) (hle : c ≤ k) (u : String) : s ≠ inlinePfx k ++ u :=
  h k hle u

/-- All free and bound variables in `e` satisfy `NoPrefixGe c`. -/
def ExprNoPrefixGe (c : Nat) (e : Expr) : Prop :=
  (∀ v, hasFreeVar v e = true → NoPrefixGe c v) ∧
  (∀ v, hasBoundVar v e = true → NoPrefixGe c v)

def ListNoPrefixGe (c : Nat) (xs : List Expr) : Prop :=
  (∀ v, hasFreeVarList v xs = true → NoPrefixGe c v) ∧
  (∀ v, hasBoundVarList v xs = true → NoPrefixGe c v)

def ArmsNoPrefixGe (c : Nat) (arms : List (Pat × Expr)) : Prop :=
  (∀ v, hasFreeVarArms v arms = true → NoPrefixGe c v) ∧
  (∀ v, hasBoundVarArms v arms = true → NoPrefixGe c v)

theorem ExprNoPrefixGe.mono {c1 c2 : Nat} (hle : c1 ≤ c2) {e : Expr} (h : ExprNoPrefixGe c1 e) :
    ExprNoPrefixGe c2 e :=
  ⟨fun v hv => (h.1 v hv).mono hle, fun v hv => (h.2 v hv).mono hle⟩

theorem ListNoPrefixGe.mono {c1 c2 : Nat} (hle : c1 ≤ c2) {xs : List Expr} (h : ListNoPrefixGe c1 xs) :
    ListNoPrefixGe c2 xs :=
  ⟨fun v hv => (h.1 v hv).mono hle, fun v hv => (h.2 v hv).mono hle⟩

theorem ArmsNoPrefixGe.mono {c1 c2 : Nat} (hle : c1 ≤ c2) {arms : List (Pat × Expr)}
    (h : ArmsNoPrefixGe c1 arms) : ArmsNoPrefixGe c2 arms :=
  ⟨fun v hv => (h.1 v hv).mono hle, fun v hv => (h.2 v hv).mono hle⟩

theorem exprNoPrefixGe_letValue_rhs {c : Nat} {p : Pat} {x b : Expr}
    (h : ExprNoPrefixGe c (.letValue p x b)) : ExprNoPrefixGe c x :=
  ⟨fun v hv => h.1 v (by simp [hasFreeVar, hv]),
   fun v hv => h.2 v (by simp [hasBoundVar, hv])⟩

theorem exprNoPrefixGe_letValue_body {c : Nat} {p : Pat} {x b : Expr}
    (h : ExprNoPrefixGe c (.letValue p x b)) : ExprNoPrefixGe c b := by
  refine ⟨fun v hv => ?_, fun v hv => h.2 v (by simp [hasBoundVar, hv])⟩
  by_cases hp : v ∈ patBoundVars p
  · exact h.2 v (by simp [hasBoundVar, hp])
  · exact h.1 v (by simp [hasFreeVar, hp, hv])

theorem exprNoPrefixGe_matchValue_scrut {c : Nat} {s : Expr} {arms : List (Pat × Expr)}
    (h : ExprNoPrefixGe c (.matchValue s arms)) : ExprNoPrefixGe c s :=
  ⟨fun v hv => h.1 v (by simp [hasFreeVar, hv]),
   fun v hv => h.2 v (by simp [hasBoundVar, hv])⟩

theorem armsNoPrefixGe_matchValue {c : Nat} {s : Expr} {arms : List (Pat × Expr)}
    (h : ExprNoPrefixGe c (.matchValue s arms)) : ArmsNoPrefixGe c arms :=
  ⟨fun v hv => h.1 v (by simp [hasFreeVar, hv]),
   fun v hv => h.2 v (by simp [hasBoundVar, hv])⟩

theorem exprNoPrefixGe_arm_body {c : Nat} {p : Pat} {b : Expr} {rest : List (Pat × Expr)}
    (h : ArmsNoPrefixGe c ((p, b) :: rest)) : ExprNoPrefixGe c b := by
  refine ⟨fun v hv => ?_, fun v hv => h.2 v (by simp [hasBoundVarArms, hv])⟩
  by_cases hp : v ∈ patBoundVars p
  · exact h.2 v (by simp [hasBoundVarArms, hp])
  · exact h.1 v (by simp [hasFreeVarArms, hp, hv])

theorem armsNoPrefixGe_tail {c : Nat} {p : Pat} {b : Expr} {rest : List (Pat × Expr)}
    (h : ArmsNoPrefixGe c ((p, b) :: rest)) : ArmsNoPrefixGe c rest :=
  ⟨fun v hv => h.1 v (by simp [hasFreeVarArms, hv]),
   fun v hv => h.2 v (by simp [hasBoundVarArms, hv])⟩

private theorem armsNoPrefixGe_mem {c : Nat} {arms : List (Pat × Expr)} {p : Pat} {b : Expr}
    (h : ArmsNoPrefixGe c arms) (hmem : (p, b) ∈ arms) : ExprNoPrefixGe c b := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact exprNoPrefixGe_arm_body h
    · exact ih (armsNoPrefixGe_tail h) htl

mutual

/-- Syntactic predicate: every `u32_of_field`, `Prog::u32_of_field`, and `UInt32::from_field`
argument contains no calls to inlinable `f*`/`jp*` functions (so `inlineCallsM` is the identity
on bounded-literal call arguments, preserving `literalsBounded` unconditionally). -/
def noInlinableInBoundedCalls : Expr → Bool
  | .call nm (some []) [arg] =>
    if nm == "u32_of_field" || nm == "Prog::u32_of_field" || nm == "UInt32::from_field" then
      noInlinableCalls arg
    else
      noInlinableInBoundedCalls arg
  | .call _ _ xs | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => noInlinableInBoundedCallsList xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => noInlinableInBoundedCalls x
  | .binary _ l r => noInlinableInBoundedCalls l && noInlinableInBoundedCalls r
  | .letValue _ v b => noInlinableInBoundedCalls v && noInlinableInBoundedCalls b
  | .matchValue s arms => noInlinableInBoundedCalls s && noInlinableInBoundedCallsArms arms
  | .literal _ | .var _ | .global _ _ => true

def noInlinableInBoundedCallsList : List Expr → Bool
  | [] => true
  | x :: xs => noInlinableInBoundedCalls x && noInlinableInBoundedCallsList xs

def noInlinableInBoundedCallsArms : List (Pat × Expr) → Bool
  | [] => true
  | (_, b) :: rest => noInlinableInBoundedCalls b && noInlinableInBoundedCallsArms rest

end

mutual

theorem noInlinableInBoundedCalls_of_noInlinableCalls :
    ∀ {e : Expr}, noInlinableCalls e = true → noInlinableInBoundedCalls e = true
  | .literal _, _ | .var _, _ | .global _ _, _ => rfl
  | .repeat x _, h | .index x _, h | .slice x _ _, h | .member x _, h | .project x _, h
  | .store x, h | .load x, h | .hint _ x _, h | .neg x, h | .control _ x, h =>
    noInlinableInBoundedCalls_of_noInlinableCalls (e := x) h
  | .tuple xs, h | .array xs, h | .construct _ _ _ xs, h | .constructAs _ _ _ xs, h
  | .record _ xs, h | .update _ xs, h | .builtin _ xs, h =>
    noInlinableInBoundedCallsList_of_noInlinableCalls h
  | .binary _ l r, h => by
    simp only [noInlinableCalls, noInlinableInBoundedCalls, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableInBoundedCalls_of_noInlinableCalls h.1,
           noInlinableInBoundedCalls_of_noInlinableCalls h.2⟩
  | .letValue _ v b, h => by
    simp only [noInlinableCalls, noInlinableInBoundedCalls, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableInBoundedCalls_of_noInlinableCalls h.1,
           noInlinableInBoundedCalls_of_noInlinableCalls h.2⟩
  | .matchValue s arms, h => by
    simp only [noInlinableCalls, noInlinableInBoundedCalls, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableInBoundedCalls_of_noInlinableCalls h.1,
           noInlinableInBoundedCallsArms_of_noInlinableCalls h.2⟩
  | .call nm targs xs, h => by
    simp only [noInlinableCalls, Bool.and_eq_true] at h
    cases targs with
    | none => exact noInlinableInBoundedCallsList_of_noInlinableCalls h.2
    | some ts =>
      cases ts with
      | cons _ _ => exact noInlinableInBoundedCallsList_of_noInlinableCalls h.2
      | nil =>
        cases xs with
        | nil => rfl
        | cons x rest =>
          cases rest with
          | cons _ _ => exact noInlinableInBoundedCallsList_of_noInlinableCalls h.2
          | nil =>
            simp only [noInlinableCallsList, Bool.and_true] at h
            simp only [noInlinableInBoundedCalls]
            split
            · exact h.2
            · exact noInlinableInBoundedCalls_of_noInlinableCalls h.2
termination_by structural e _ => e

theorem noInlinableInBoundedCallsList_of_noInlinableCalls :
    ∀ {xs : List Expr}, noInlinableCallsList xs = true → noInlinableInBoundedCallsList xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [noInlinableCallsList, noInlinableInBoundedCallsList, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableInBoundedCalls_of_noInlinableCalls h.1,
           noInlinableInBoundedCallsList_of_noInlinableCalls h.2⟩
termination_by structural xs _ => xs

theorem noInlinableInBoundedCallsArms_of_noInlinableCalls :
    ∀ {arms : List (Pat × Expr)}, noInlinableCallsArms arms = true → noInlinableInBoundedCallsArms arms = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [noInlinableCallsArms, noInlinableInBoundedCallsArms, Bool.and_eq_true] at h ⊢
    exact ⟨noInlinableInBoundedCalls_of_noInlinableCalls h.1,
           noInlinableInBoundedCallsArms_of_noInlinableCalls h.2⟩
termination_by structural arms _ => arms

end

theorem noInlinableInBoundedCalls_call_args {nm : String} {targs : Option (List Lower.Ty)} {xs : List Expr}
    (h : noInlinableInBoundedCalls (.call nm targs xs) = true) :
    noInlinableInBoundedCallsList xs = true := by
  cases targs with
  | none => exact h
  | some ts =>
    cases ts with
    | cons _ _ => exact h
    | nil =>
      cases xs with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | cons _ _ => exact h
        | nil =>
          simp only [noInlinableInBoundedCalls] at h
          simp only [noInlinableInBoundedCallsList, Bool.and_true]
          split at h
          · exact noInlinableInBoundedCalls_of_noInlinableCalls h
          · exact h

private theorem lookup_append_of_not_mem_poly {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∉ l1.map Prod.fst → (l1 ++ l2).lookup x = l2.lookup x
  | [], _, _, _ => rfl
  | (k, _) :: tl, l2, x, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.cons_append, List.lookup, beq_false_of_ne hnot.1]
    exact lookup_append_of_not_mem_poly hnot.2

private theorem lookup_append_of_mem_poly {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∈ l1.map Prod.fst → (l1 ++ l2).lookup x = l1.lookup x
  | [], _, _, hmem => by cases hmem
  | (k, _) :: tl, l2, x, hmem => by
    simp only [List.cons_append, List.lookup]
    by_cases hx : x = k
    · subst hx; simp
    · simp only [beq_false_of_ne hx]
      simp only [List.map_cons, List.mem_cons] at hmem
      exact lookup_append_of_mem_poly (hmem.resolve_left hx)

private theorem find?_append_of_not_mem_poly {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∉ l1.map Prod.fst → (l1 ++ l2).find? (·.1 == x) = l2.find? (·.1 == x)
  | [], _, _, _ => rfl
  | (k, _) :: tl, l2, x, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.cons_append, List.find?_cons, beq_false_of_ne (Ne.symm hnot.1)]
    exact find?_append_of_not_mem_poly hnot.2

private theorem find?_append_of_mem_poly {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∈ l1.map Prod.fst → (l1 ++ l2).find? (·.1 == x) = l1.find? (·.1 == x)
  | [], _, _, hmem => by cases hmem
  | (k, _) :: tl, l2, x, hmem => by
    simp only [List.cons_append, List.find?_cons]
    by_cases hx : k = x
    · subst hx; simp
    · simp only [beq_false_of_ne hx]
      simp only [List.map_cons, List.mem_cons] at hmem
      exact find?_append_of_mem_poly (hmem.resolve_left (Ne.symm hx))

private theorem map_qualifyPatF_eq {F : Type} [Field F] (ps : List Pat) :
    List.map (Aiur.Generic.Pattern.map (Nat.cast : Nat → F)) (List.map qualifyPat ps) =
      ps.map (qualifyPatF F) := by
  induction ps with
  | nil => rfl
  | cons p tl ih => simp [qualifyPatF, ih]

end InlineCallsProof

end IxCC.AiurBackend.InlineFuseProof
