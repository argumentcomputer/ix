import Aiur.Generic.ExactSemantics
import Aiur.Generic.NativeCompleteness

/-!
# Exact-Address Completeness for Generic Compilation (No `ptrEqFree` Restriction)

Establishes end-to-end exact-address completeness from `SourceSemantics.ExactEvalFn`
through preparation, control lowering, expression lowering, and specialization to
`Aiur.ExactEvalFn`, with zero `ptrEqFree` restriction.

The proof uses call-tagging commutation (`tagPtrEqSrc` / `tagPtrEqCore`):
replacing every `ptrEq` operation with a call to a fresh tag interpreted via
`exactPtrEqCall` reduces exact-address preparation, control lowering, and every
compound lowering pass directly to the existing theorems in
`PreparationExpressionFacts`, `ControlLoweringFacts`, `ArrayFacts`, `SliceFacts`,
`StructFacts`, `UpdateFacts`, and `PatternLoweringFacts`.
-/

namespace Aiur.Generic

/-! ## 1. Tagged Call Relation and Fresh Tags -/

/-- Interpret a distinguished fresh function name `ptrTag` as exact-address
`Builtin.ptrEqExact`, delegating all other function names to `calls`. -/
def exactPtrEqCall [Field F] [DecidableEq F] (ptrTag : String) (calls : CallRelation F) :
    CallRelation F :=
  fun name args before result after =>
    if name = ptrTag then
      Builtin.ptrEqExact after args result ∧ before = after
    else
      calls name args before result after

private def maxStrLen : List String → Nat
  | [] => 0
  | s :: xs => max s.length (maxStrLen xs)

private theorem maxStrLen_ge {names : List String} {s : String} (h : s ∈ names) :
    s.length ≤ maxStrLen names := by
  induction names with
  | nil => simp at h
  | cons a xs ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- A fresh tag strictly longer than every name in `names` and starting with `'p'`
(never `'$'`), so it cannot collide with any bare name in `names` or any
type-instantiated `Instance.symbol`. -/
def freshPtrTag (names : List String) : String :=
  String.ofList ('p' :: List.replicate (maxStrLen names) '_')

private theorem freshPtrTag_toList (names : List String) :
    (freshPtrTag names).toList = 'p' :: List.replicate (maxStrLen names) '_' := by
  simp [freshPtrTag, String.toList_ofList]

theorem freshPtrTag_not_mem (names : List String) : freshPtrTag names ∉ names := by
  intro hmem
  have hle : (freshPtrTag names).length ≤ maxStrLen names := maxStrLen_ge hmem
  have hlen : (freshPtrTag names).length = maxStrLen names + 1 := by
    rw [← String.length_toList, freshPtrTag_toList]
    simp
  omega

theorem freshPtrTag_head_ne_dollar (names : List String) :
    (freshPtrTag names).toList.head? ≠ some '$' := by
  simp [freshPtrTag_toList]

private theorem instanceName_ne_of_fresh (types : SourceSemantics.Types) (name : String)
    (args : Option (List Ty)) {ptrTag : String}
    (hne : name ≠ ptrTag) (hhead : ptrTag.toList.head? ≠ some '$') :
    SourceSemantics.instanceName types name args ≠ ptrTag := by
  unfold SourceSemantics.instanceName Instance.symbol
  split
  · exact hne
  · intro heq
    apply hhead
    rw [← heq]
    simp [String.toList_ofList]

@[simp] private theorem instanceName_ptrTag (types : SourceSemantics.Types) (ptrTag : String) :
    SourceSemantics.instanceName types ptrTag (some []) = ptrTag := by
  simp [SourceSemantics.instanceName, Instance.symbol]

/-! ## 2. Source Tagging (`tagPtrEqSrc`), Preparation, and Control Lowering -/

/-- All bare function names occurring in `.call` nodes of a generic expression. -/
def sourceCallNames : Expr α → List String
  | .literal _ | .var _ | .global _ _ => []
  | .call name _ xs => name :: xs.flatMap sourceCallNames
  | .tuple xs | .array xs | .builtin _ xs | .update _ xs | .record _ xs
  | .construct _ _ _ xs | .constructAs _ _ _ xs => xs.flatMap sourceCallNames
  | .control _ x | .repeat x _ | .index x _ | .slice x _ _ | .member x _
  | .project x _ | .store x | .load x | .hint _ x _ | .neg x => sourceCallNames x
  | .letValue _ x b | .binary _ x b => sourceCallNames x ++ sourceCallNames b
  | .matchValue x arms => sourceCallNames x ++ arms.flatMap (fun a => sourceCallNames a.2)
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

private def Builtin.isPtrEq : Builtin → Bool
  | .ptrEq => true
  | _ => false

/-- Replace every `.builtin .ptrEq xs` in a generic expression with
`.call ptrTag (some []) (xs.map (tagPtrEqSrc ptrTag))`. -/
def tagPtrEqSrc (ptrTag : String) : Expr α → Expr α
  | .literal x => .literal x
  | .var n => .var n
  | .global n t => .global n t
  | .control kind b => .control kind (tagPtrEqSrc ptrTag b)
  | .tuple xs => .tuple (xs.map (tagPtrEqSrc ptrTag))
  | .array xs => .array (xs.map (tagPtrEqSrc ptrTag))
  | .repeat x n => .repeat (tagPtrEqSrc ptrTag x) n
  | .index x i => .index (tagPtrEqSrc ptrTag x) i
  | .slice x s e => .slice (tagPtrEqSrc ptrTag x) s e
  | .construct n ts c xs => .construct n ts c (xs.map (tagPtrEqSrc ptrTag))
  | .constructAs ps t c xs => .constructAs ps t c (xs.map (tagPtrEqSrc ptrTag))
  | .record h xs => .record h (xs.map (tagPtrEqSrc ptrTag))
  | .member x f => .member (tagPtrEqSrc ptrTag x) f
  | .update ps xs => .update ps (xs.map (tagPtrEqSrc ptrTag))
  | .builtin op xs =>
      if op.isPtrEq then .call ptrTag (some []) (xs.map (tagPtrEqSrc ptrTag))
      else .builtin op (xs.map (tagPtrEqSrc ptrTag))
  | .project x i => .project (tagPtrEqSrc ptrTag x) i
  | .letValue p x b => .letValue p (tagPtrEqSrc ptrTag x) (tagPtrEqSrc ptrTag b)
  | .store x => .store (tagPtrEqSrc ptrTag x)
  | .load x => .load (tagPtrEqSrc ptrTag x)
  | .hint t x ch => .hint t (tagPtrEqSrc ptrTag x) ch
  | .neg x => .neg (tagPtrEqSrc ptrTag x)
  | .binary op l r => .binary op (tagPtrEqSrc ptrTag l) (tagPtrEqSrc ptrTag r)
  | .call n ts xs => .call n ts (xs.map (tagPtrEqSrc ptrTag))
  | .matchValue x arms =>
      .matchValue (tagPtrEqSrc ptrTag x) (arms.map fun arm => (arm.1, tagPtrEqSrc ptrTag arm.2))
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

/-- Freshness condition ensuring `ptrTag` cannot collide with any `.call` in `expr`. -/
def tagFreshSrc (ptrTag : String) (expr : Expr α) : Prop :=
  ptrTag.toList.head? ≠ some '$' ∧ ptrTag ∉ sourceCallNames expr

private theorem Consts.Closed.sourceCallNames_eq {expr : Expr F} (closed : Consts.Closed expr) :
    sourceCallNames expr = [] := by
  induction closed with
  | literal | global => simp [sourceCallNames]
  | «repeat» _ ih | store _ ih => simpa only [sourceCallNames] using ih
  | tuple _ ih | array _ ih | construct _ ih | record _ ih | constructAs _ ih =>
      simp only [sourceCallNames, List.flatMap_eq_nil_iff]
      exact ih

private theorem list_map_id_of_mem {A : Type} {f : A → A} {xs : List A}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private theorem Consts.Closed.tagPtrEqSrc_eq (ptrTag : String) {expr : Expr F}
    (closed : Consts.Closed expr) : tagPtrEqSrc ptrTag expr = expr := by
  induction closed with
  | literal | global => simp [tagPtrEqSrc]
  | «repeat» _ ih | store _ ih => simp [tagPtrEqSrc, ih]
  | tuple _ ih | array _ ih | construct _ ih | record _ ih | constructAs _ ih =>
      simp only [tagPtrEqSrc]
      congr 1
      exact list_map_id_of_mem ih

private theorem selectArm_map_src [DecidableEq F] {world : SourceSemantics.World F}
    {types : SourceSemantics.Types} {heap : Heap F} {input : SourceValue F}
    (f : Expr F → Expr F) (arms : List (Pattern F × Expr F)) :
    SourceSemantics.selectArm world types heap input (arms.map fun arm => (arm.1, f arm.2)) =
      (SourceSemantics.selectArm world types heap input arms).map
        (Option.map fun selected => (selected.1, f selected.2)) := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
      rcases arm with ⟨pat, body⟩
      simp only [List.map_cons, SourceSemantics.selectArm]
      cases h : world.matchPattern types heap pat input with
      | error e => simp [bind, Except.bind, Except.map]
      | ok res =>
          cases res with
          | none => simpa [bind, Except.bind] using ih
          | some bs => simp [bind, Except.bind, pure, Except.pure, Except.map]

namespace OpenSource

section Tagging
variable {F : Type} [Field F] [DecidableEq F] {world : SourceSemantics.World F} {calls : CallRelation F}

mutual
  private theorem ExactEvalExpr.toTagged {ptrTag : String}
      (hhead : ptrTag.toList.head? ≠ some '$')
      {types : SourceSemantics.Types} {locals : Environment F Nat}
      {expr : Expr F} {before after : Heap F} {result : SourceValue F} :
      ExactEvalExpr world calls types locals expr before result after →
      ptrTag ∉ sourceCallNames expr →
      EvalExpr world (exactPtrEqCall ptrTag calls) types locals (tagPtrEqSrc ptrTag expr) before result after
    | .block b, h => by rw [tagPtrEqSrc]; exact .block (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .blockExit b, h => by rw [tagPtrEqSrc]; exact .blockExit (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .literal, _ => by rw [tagPtrEqSrc]; exact .literal
    | .var found, _ => by rw [tagPtrEqSrc]; exact .var found
    | .global lookup interpreted b, _ => by
        rw [tagPtrEqSrc]
        have hclosed := Consts.toExpr_closed _ interpreted
        have hbody := b.toTagged hhead (by simp [hclosed.sourceCallNames_eq])
        rw [hclosed.tagPtrEqSrc_eq] at hbody
        exact .global lookup interpreted hbody
    | .tuple items, h => by
        rw [tagPtrEqSrc]
        exact .tuple (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .array items, h => by
        rw [tagPtrEqSrc]
        exact .array (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .repeat b, h => by rw [tagPtrEqSrc]; exact .repeat (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .index b op, h => by rw [tagPtrEqSrc]; exact .index (b.toTagged hhead (by simpa only [sourceCallNames] using h)) op
    | .slice b op, h => by rw [tagPtrEqSrc]; exact .slice (b.toTagged hhead (by simpa only [sourceCallNames] using h)) op
    | .builtin (operation := op) items applied, h => by
        cases op with
        | ptrEq =>
            simp only [tagPtrEqSrc, Builtin.isPtrEq, ↓reduceIte]
            exact .call (items.toTagged hhead (by simpa [sourceCallNames] using h))
              (by simp [exactPtrEqCall, applied])
        | ascribe _ | debug _ | assertEq _ =>
            simp only [tagPtrEqSrc, Builtin.isPtrEq, Bool.false_eq_true, ↓reduceIte]
            exact .builtin (items.toTagged hhead (by simpa [sourceCallNames] using h)) applied
    | .update items op, h => by
        rw [tagPtrEqSrc]
        exact .update (items.toTagged hhead (by simpa [sourceCallNames] using h)) op
    | .record items, h => by
        rw [tagPtrEqSrc]
        exact .record (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .member b op, h => by rw [tagPtrEqSrc]; exact .member (b.toTagged hhead (by simpa only [sourceCallNames] using h)) op
    | .construct items, h => by
        rw [tagPtrEqSrc]
        exact .construct (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .constructAs items, h => by
        rw [tagPtrEqSrc]
        exact .constructAs (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .project b op, h => by rw [tagPtrEqSrc]; exact .project (b.toTagged hhead (by simpa only [sourceCallNames] using h)) op
    | .letValue b1 matched b2, h => by
        rw [tagPtrEqSrc]
        simp only [sourceCallNames, List.mem_append, not_or] at h
        exact .letValue (b1.toTagged hhead h.1) matched (b2.toTagged hhead h.2)
    | .store b, h => by rw [tagPtrEqSrc]; exact .store (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .load b op, h => by rw [tagPtrEqSrc]; exact .load (b.toTagged hhead (by simpa only [sourceCallNames] using h)) op
    | .hint b typed, h => by rw [tagPtrEqSrc]; exact .hint (b.toTagged hhead (by simpa only [sourceCallNames] using h)) typed
    | .neg b op, h => by rw [tagPtrEqSrc]; exact .neg (b.toTagged hhead (by simpa only [sourceCallNames] using h)) op
    | .binary b1 b2 op, h => by
        rw [tagPtrEqSrc]
        simp only [sourceCallNames, List.mem_append, not_or] at h
        exact .binary (b1.toTagged hhead h.1) (b2.toTagged hhead h.2) op
    | .call (name := name) (typeArgs := typeArgs) args callee, h => by
        rw [tagPtrEqSrc]
        simp only [sourceCallNames, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at h
        have hne := instanceName_ne_of_fresh types name typeArgs (Ne.symm h.1) hhead
        exact .call (args.toTagged hhead h.2) (by simp [exactPtrEqCall, hne, callee])
    | .matchValue (input := input) (middle := middle) (arms := arms) (bindings := bindings) (body := body) b1 selected b2, h => by
        rw [tagPtrEqSrc]
        simp only [sourceCallNames, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at h
        obtain ⟨pat, hmem⟩ := selected_member selected
        have hsel : SourceSemantics.selectArm world types middle input
            (arms.map fun arm => (arm.1, tagPtrEqSrc ptrTag arm.2)) =
            .ok (some (bindings, tagPtrEqSrc ptrTag body)) := by
          rw [selectArm_map_src, selected]; rfl
        exact .matchValue (b1.toTagged hhead h.1) hsel (b2.toTagged hhead (h.2 (pat, body) hmem))

  private theorem ExactEvalArgs.toTagged {ptrTag : String}
      (hhead : ptrTag.toList.head? ≠ some '$')
      {types : SourceSemantics.Types} {locals : Environment F Nat}
      {exprs : List (Expr F)} {before after : Heap F} {values : List (SourceValue F)} :
      ExactEvalArgs world calls types locals exprs before values after →
      (∀ e ∈ exprs, ptrTag ∉ sourceCallNames e) →
      EvalArgs world (exactPtrEqCall ptrTag calls) types locals (exprs.map (tagPtrEqSrc ptrTag)) before values after
    | .nil, _ => .nil
    | .cons hd tl, h =>
        .cons (hd.toTagged hhead (h _ (by simp)))
          (tl.toTagged hhead (fun e he => h e (by simp [he])))

  private theorem ExactEvalExit.toTagged {ptrTag : String}
      (hhead : ptrTag.toList.head? ≠ some '$')
      {types : SourceSemantics.Types} {locals : Environment F Nat}
      {expr : Expr F} {before after : Heap F} {target : ExitTarget} {result : SourceValue F} :
      ExactEvalExit world calls types locals expr before target result after →
      ptrTag ∉ sourceCallNames expr →
      EvalExit world (exactPtrEqCall ptrTag calls) types locals (tagPtrEqSrc ptrTag expr) before target result after
    | .exit b, h => by rw [tagPtrEqSrc]; exact .exit (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .exitPayload b, h => by rw [tagPtrEqSrc]; exact .exitPayload (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .fromBlock diff b, h => by rw [tagPtrEqSrc]; exact .fromBlock diff (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .fromGlobal lookup interpreted b, _ => by
        rw [tagPtrEqSrc]
        have hclosed := Consts.toExpr_closed _ interpreted
        have hbody := b.toTagged hhead (by simp [hclosed.sourceCallNames_eq])
        rw [hclosed.tagPtrEqSrc_eq] at hbody
        exact .fromGlobal lookup interpreted hbody
    | .fromTuple items, h => by
        rw [tagPtrEqSrc]
        exact .fromTuple (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .fromArray items, h => by
        rw [tagPtrEqSrc]
        exact .fromArray (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .fromRepeat b, h => by rw [tagPtrEqSrc]; exact .fromRepeat (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .fromIndex b, h => by rw [tagPtrEqSrc]; exact .fromIndex (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .fromSlice b, h => by rw [tagPtrEqSrc]; exact .fromSlice (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .fromBuiltin (operation := op) items, h => by
        cases op with
        | ptrEq =>
            simp only [tagPtrEqSrc, Builtin.isPtrEq, ↓reduceIte]
            exact .fromCall (items.toTagged hhead (by simpa [sourceCallNames] using h))
        | ascribe _ | debug _ | assertEq _ =>
            simp only [tagPtrEqSrc, Builtin.isPtrEq, Bool.false_eq_true, ↓reduceIte]
            exact .fromBuiltin (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .fromUpdate items, h => by
        rw [tagPtrEqSrc]
        exact .fromUpdate (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .fromRecord items, h => by
        rw [tagPtrEqSrc]
        exact .fromRecord (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .fromMember b, h => by rw [tagPtrEqSrc]; exact .fromMember (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .fromConstruct items, h => by
        rw [tagPtrEqSrc]
        exact .fromConstruct (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .fromConstructAs items, h => by
        rw [tagPtrEqSrc]
        exact .fromConstructAs (items.toTagged hhead (by simpa [sourceCallNames] using h))
    | .fromProject b, h => by rw [tagPtrEqSrc]; exact .fromProject (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .fromLetValue b, h => by
        rw [tagPtrEqSrc]
        simp only [sourceCallNames, List.mem_append, not_or] at h
        exact .fromLetValue (b.toTagged hhead h.1)
    | .letBody b1 matched b2, h => by
        rw [tagPtrEqSrc]
        simp only [sourceCallNames, List.mem_append, not_or] at h
        exact .letBody (b1.toTagged hhead h.1) matched (b2.toTagged hhead h.2)
    | .fromStore b, h => by rw [tagPtrEqSrc]; exact .fromStore (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .fromLoad b, h => by rw [tagPtrEqSrc]; exact .fromLoad (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .fromHint b, h => by rw [tagPtrEqSrc]; exact .fromHint (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .fromNeg b, h => by rw [tagPtrEqSrc]; exact .fromNeg (b.toTagged hhead (by simpa only [sourceCallNames] using h))
    | .binaryLeft b, h => by
        rw [tagPtrEqSrc]
        simp only [sourceCallNames, List.mem_append, not_or] at h
        exact .binaryLeft (b.toTagged hhead h.1)
    | .binaryRight b1 b2, h => by
        rw [tagPtrEqSrc]
        simp only [sourceCallNames, List.mem_append, not_or] at h
        exact .binaryRight (b1.toTagged hhead h.1) (b2.toTagged hhead h.2)
    | .fromCall items, h => by
        rw [tagPtrEqSrc]
        simp only [sourceCallNames, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at h
        exact .fromCall (items.toTagged hhead h.2)
    | .fromMatchValue b, h => by
        rw [tagPtrEqSrc]
        simp only [sourceCallNames, List.mem_append, not_or] at h
        exact .fromMatchValue (b.toTagged hhead h.1)
    | .matchBody (input := input) (middle := middle) (arms := arms) (bindings := bindings) (body := body) b1 selected b2, h => by
        rw [tagPtrEqSrc]
        simp only [sourceCallNames, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at h
        obtain ⟨pat, hmem⟩ := selected_member selected
        have hsel : SourceSemantics.selectArm world types middle input
            (arms.map fun arm => (arm.1, tagPtrEqSrc ptrTag arm.2)) =
            .ok (some (bindings, tagPtrEqSrc ptrTag body)) := by
          rw [selectArm_map_src, selected]; rfl
        exact .matchBody (b1.toTagged hhead h.1) hsel (b2.toTagged hhead (h.2 (pat, body) hmem))

  private theorem ExactEvalArgsExit.toTagged {ptrTag : String}
      (hhead : ptrTag.toList.head? ≠ some '$')
      {types : SourceSemantics.Types} {locals : Environment F Nat}
      {exprs : List (Expr F)} {before after : Heap F} {target : ExitTarget} {result : SourceValue F} :
      ExactEvalArgsExit world calls types locals exprs before target result after →
      (∀ e ∈ exprs, ptrTag ∉ sourceCallNames e) →
      EvalArgsExit world (exactPtrEqCall ptrTag calls) types locals (exprs.map (tagPtrEqSrc ptrTag)) before target result after
    | .head b, h => .head (b.toTagged hhead (h _ (by simp)))
    | .tail hd tl, h =>
        .tail (hd.toTagged hhead (h _ (by simp)))
          (tl.toTagged hhead (fun e he => h e (by simp [he])))
end

local macro "inv_tag_src" e:ident h:ident : tactic =>
  `(tactic| (cases $e:ident <;> (rw [tagPtrEqSrc] at $h:ident; try split at $h:ident) <;> cases $h:ident))

private theorem EvalExpr.ofTagged {ptrTag : String}
    (hhead : ptrTag.toList.head? ≠ some '$')
    {types : SourceSemantics.Types} {locals : Environment F Nat}
    {expr' : Expr F} {before after : Heap F} {result : SourceValue F}
    (h : EvalExpr world (exactPtrEqCall ptrTag calls) types locals expr' before result after) :
    ∀ expr, expr' = tagPtrEqSrc ptrTag expr → ptrTag ∉ sourceCallNames expr →
      ExactEvalExpr world calls types locals expr before result after := by
  induction h using EvalExpr.rec
    (motive_2 := fun ts ls es' b vs a _ =>
      ∀ es, es' = es.map (tagPtrEqSrc ptrTag) → (∀ e ∈ es, ptrTag ∉ sourceCallNames e) →
        ExactEvalArgs world calls ts ls es b vs a)
    (motive_3 := fun ts ls e' b target v a _ =>
      ∀ e, e' = tagPtrEqSrc ptrTag e → ptrTag ∉ sourceCallNames e →
        ExactEvalExit world calls ts ls e b target v a)
    (motive_4 := fun ts ls es' b target v a _ =>
      ∀ es, es' = es.map (tagPtrEqSrc ptrTag) → (∀ e ∈ es, ptrTag ∉ sourceCallNames e) →
        ExactEvalArgsExit world calls ts ls es b target v a) with
  | block _ ih => intro expr heq hf; inv_tag_src expr heq; exact .block (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | blockExit _ ih => intro expr heq hf; inv_tag_src expr heq; exact .blockExit (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | literal => intro expr heq _; inv_tag_src expr heq; exact .literal
  | var found => intro expr heq _; inv_tag_src expr heq; exact .var found
  | global lookup interpreted _ ih =>
      intro expr heq _; inv_tag_src expr heq
      have hclosed := Consts.toExpr_closed _ interpreted
      exact .global lookup interpreted (ih _ (hclosed.tagPtrEqSrc_eq ptrTag).symm (by simp [hclosed.sourceCallNames_eq]))
  | tuple _ ih => intro expr heq hf; inv_tag_src expr heq; exact .tuple (ih _ rfl (by simpa [sourceCallNames] using hf))
  | array _ ih => intro expr heq hf; inv_tag_src expr heq; exact .array (ih _ rfl (by simpa [sourceCallNames] using hf))
  | «repeat» _ ih => intro expr heq hf; inv_tag_src expr heq; exact .repeat (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | index _ op ih => intro expr heq hf; inv_tag_src expr heq; exact .index (ih _ rfl (by simpa only [sourceCallNames] using hf)) op
  | slice _ op ih => intro expr heq hf; inv_tag_src expr heq; exact .slice (ih _ rfl (by simpa only [sourceCallNames] using hf)) op
  | builtin _ applied ih =>
      intro expr heq hf
      cases expr with
      | builtin op' xs =>
          rw [tagPtrEqSrc] at heq
          cases op' with
          | ptrEq => simp [Builtin.isPtrEq] at heq
          | ascribe _ | debug _ | assertEq _ =>
              simp only [Builtin.isPtrEq, Bool.false_eq_true, ↓reduceIte] at heq; cases heq
              exact .builtin (ih xs rfl (by simpa [sourceCallNames] using hf)) applied
      | _ => rw [tagPtrEqSrc] at heq; cases heq
  | update _ op ih => intro expr heq hf; inv_tag_src expr heq; exact .update (ih _ rfl (by simpa [sourceCallNames] using hf)) op
  | record _ ih => intro expr heq hf; inv_tag_src expr heq; exact .record (ih _ rfl (by simpa [sourceCallNames] using hf))
  | member _ op ih => intro expr heq hf; inv_tag_src expr heq; exact .member (ih _ rfl (by simpa only [sourceCallNames] using hf)) op
  | construct _ ih => intro expr heq hf; inv_tag_src expr heq; exact .construct (ih _ rfl (by simpa [sourceCallNames] using hf))
  | constructAs _ ih => intro expr heq hf; inv_tag_src expr heq; exact .constructAs (ih _ rfl (by simpa [sourceCallNames] using hf))
  | project _ op ih => intro expr heq hf; inv_tag_src expr heq; exact .project (ih _ rfl (by simpa only [sourceCallNames] using hf)) op
  | letValue _ matched _ ih1 ih2 =>
      intro expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .letValue (ih1 _ rfl hf.1) matched (ih2 _ rfl hf.2)
  | store _ ih => intro expr heq hf; inv_tag_src expr heq; exact .store (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | load _ op ih => intro expr heq hf; inv_tag_src expr heq; exact .load (ih _ rfl (by simpa only [sourceCallNames] using hf)) op
  | hint _ typed ih => intro expr heq hf; inv_tag_src expr heq; exact .hint (ih _ rfl (by simpa only [sourceCallNames] using hf)) typed
  | neg _ op ih => intro expr heq hf; inv_tag_src expr heq; exact .neg (ih _ rfl (by simpa only [sourceCallNames] using hf)) op
  | binary _ _ op ih1 ih2 =>
      intro expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .binary (ih1 _ rfl hf.1) (ih2 _ rfl hf.2) op
  | @call ts _ _ _ _ _ name typeArgs _ _ _ callee ih =>
      intro expr heq hf
      cases expr with
      | builtin op' xs =>
          rw [tagPtrEqSrc] at heq
          cases op' with
          | ascribe _ | debug _ | assertEq _ => simp [Builtin.isPtrEq] at heq
          | ptrEq =>
              simp only [Builtin.isPtrEq, ↓reduceIte] at heq; cases heq
              simp only [instanceName_ptrTag, exactPtrEqCall, ↓reduceIte] at callee
              obtain ⟨hptr, rfl⟩ := callee
              exact .builtin (ih xs rfl (by simpa [sourceCallNames] using hf)) hptr
      | call n tas xs =>
          rw [tagPtrEqSrc] at heq; cases heq
          simp only [sourceCallNames, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hf
          have hne := instanceName_ne_of_fresh ts name typeArgs (Ne.symm hf.1) hhead
          simp only [exactPtrEqCall, hne, ↓reduceIte] at callee
          exact .call (ih xs rfl hf.2) callee
      | _ => rw [tagPtrEqSrc] at heq; cases heq
  | @matchValue ts _ _ _ input middle _ _ _ _ _ _ selected _ ih1 ih2 =>
      intro expr heq hf
      cases expr with
      | matchValue scrut arms =>
          rw [tagPtrEqSrc] at heq; cases heq
          simp only [sourceCallNames, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at hf
          rw [selectArm_map_src] at selected
          cases hsel : SourceSemantics.selectArm world ts middle input arms with
          | error e => simp [hsel, Except.map] at selected
          | ok opt =>
              cases opt with
              | none => simp [hsel, Except.map] at selected
              | some pair =>
                  rcases pair with ⟨bs, origBody⟩
                  simp only [hsel, Except.map, Option.map_some, Except.ok.injEq,
                    Option.some.injEq, Prod.mk.injEq] at selected
                  obtain ⟨rfl, rfl⟩ := selected; obtain ⟨pat, hmem⟩ := selected_member hsel
                  exact .matchValue (ih1 scrut rfl hf.1) hsel (ih2 origBody rfl (hf.2 (pat, origBody) hmem))
      | builtin op' _ => rw [tagPtrEqSrc] at heq; cases op' <;> simp [Builtin.isPtrEq] at heq
      | _ => rw [tagPtrEqSrc] at heq; cases heq
  | nil => rename_i exprs heq _; cases exprs with | nil => exact .nil | cons _ _ => simp at heq
  | cons _ _ ih1 ih2 =>
      rename_i exprs heq hf
      cases exprs with
      | nil => simp at heq
      | cons e es =>
          simp only [List.map_cons, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .cons (ih1 e rfl (hf e (by simp))) (ih2 es rfl (fun x hx => hf x (by simp [hx])))
  | exit _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .exit (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | exitPayload _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .exitPayload (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromBlock diff _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromBlock diff (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromGlobal lookup interpreted _ ih =>
      rename_i expr heq _; inv_tag_src expr heq
      have hclosed := Consts.toExpr_closed _ interpreted
      exact .fromGlobal lookup interpreted (ih _ (hclosed.tagPtrEqSrc_eq ptrTag).symm (by simp [hclosed.sourceCallNames_eq]))
  | fromTuple _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromTuple (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromArray _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromArray (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromRepeat _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromRepeat (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromIndex _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromIndex (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromSlice _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromSlice (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromBuiltin _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromBuiltin (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromUpdate _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromUpdate (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromRecord _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromRecord (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromMember _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromMember (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromConstruct _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromConstruct (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromConstructAs _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromConstructAs (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromProject _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromProject (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromLetValue _ ih =>
      rename_i expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .fromLetValue (ih _ rfl hf.1)
  | letBody _ matched _ ih1 ih2 =>
      rename_i expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .letBody (ih1 _ rfl hf.1) matched (ih2 _ rfl hf.2)
  | fromStore _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromStore (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromLoad _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromLoad (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromHint _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromHint (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromNeg _ ih => rename_i expr heq hf; inv_tag_src expr heq; exact .fromNeg (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | binaryLeft _ ih =>
      rename_i expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .binaryLeft (ih _ rfl hf.1)
  | binaryRight _ _ ih1 ih2 =>
      rename_i expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .binaryRight (ih1 _ rfl hf.1) (ih2 _ rfl hf.2)
  | fromCall _ ih =>
      rename_i expr heq hf
      cases expr with
      | builtin op' xs =>
          rw [tagPtrEqSrc] at heq
          cases op' with
          | ascribe _ | debug _ | assertEq _ => simp [Builtin.isPtrEq] at heq
          | ptrEq =>
              simp only [Builtin.isPtrEq, ↓reduceIte] at heq; cases heq
              exact .fromBuiltin (ih xs rfl (by simpa [sourceCallNames] using hf))
      | call n tas xs =>
          rw [tagPtrEqSrc] at heq; cases heq
          simp only [sourceCallNames, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hf
          exact .fromCall (ih xs rfl hf.2)
      | _ => rw [tagPtrEqSrc] at heq; cases heq
  | fromMatchValue _ ih =>
      rename_i expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .fromMatchValue (ih _ rfl hf.1)
  | @matchBody ts _ _ _ input middle _ _ _ _ _ _ _ selected _ ih1 ih2 =>
      rename_i expr heq hf
      cases expr with
      | matchValue scrut arms =>
          rw [tagPtrEqSrc] at heq; cases heq
          simp only [sourceCallNames, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at hf
          rw [selectArm_map_src] at selected
          cases hsel : SourceSemantics.selectArm world ts middle input arms with
          | error e => simp [hsel, Except.map] at selected
          | ok opt =>
              cases opt with
              | none => simp [hsel, Except.map] at selected
              | some pair =>
                  rcases pair with ⟨bs, origBody⟩
                  simp only [hsel, Except.map, Option.map_some, Except.ok.injEq,
                    Option.some.injEq, Prod.mk.injEq] at selected
                  obtain ⟨rfl, rfl⟩ := selected; obtain ⟨pat, hmem⟩ := selected_member hsel
                  exact .matchBody (ih1 scrut rfl hf.1) hsel (ih2 origBody rfl (hf.2 (pat, origBody) hmem))
      | builtin op' _ => rw [tagPtrEqSrc] at heq; cases op' <;> simp [Builtin.isPtrEq] at heq
      | _ => rw [tagPtrEqSrc] at heq; cases heq
  | head _ ih =>
      rename_i exprs heq hf
      cases exprs with
      | nil => simp at heq
      | cons e es =>
          simp only [List.map_cons, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .head (ih e rfl (hf e (by simp)))
  | tail _ _ ih1 ih2 =>
      rename_i exprs heq hf
      cases exprs with
      | nil => simp at heq
      | cons e es =>
          simp only [List.map_cons, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .tail (ih1 e rfl (hf e (by simp))) (ih2 es rfl (fun x hx => hf x (by simp [hx])))

private theorem EvalExit.ofTagged {ptrTag : String}
    (hhead : ptrTag.toList.head? ≠ some '$')
    {types : SourceSemantics.Types} {locals : Environment F Nat}
    {expr' : Expr F} {before after : Heap F} {target : ExitTarget} {result : SourceValue F}
    (h : EvalExit world (exactPtrEqCall ptrTag calls) types locals expr' before target result after) :
    ∀ expr, expr' = tagPtrEqSrc ptrTag expr → ptrTag ∉ sourceCallNames expr →
      ExactEvalExit world calls types locals expr before target result after := by
  induction h using EvalExit.rec
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ => True)
    (motive_4 := fun ts ls es' b target v a _ =>
      ∀ es, es' = es.map (tagPtrEqSrc ptrTag) → (∀ e ∈ es, ptrTag ∉ sourceCallNames e) →
        ExactEvalArgsExit world calls ts ls es b target v a) with
  | exit b _ => intro expr heq hf; inv_tag_src expr heq; exact .exit (b.ofTagged hhead _ rfl (by simpa only [sourceCallNames] using hf))
  | exitPayload _ ih => intro expr heq hf; inv_tag_src expr heq; exact .exitPayload (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromBlock diff _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromBlock diff (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromGlobal lookup interpreted _ ih =>
      intro expr heq _; inv_tag_src expr heq
      have hclosed := Consts.toExpr_closed _ interpreted
      exact .fromGlobal lookup interpreted (ih _ (hclosed.tagPtrEqSrc_eq ptrTag).symm (by simp [hclosed.sourceCallNames_eq]))
  | fromTuple _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromTuple (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromArray _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromArray (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromRepeat _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromRepeat (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromIndex _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromIndex (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromSlice _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromSlice (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromBuiltin _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromBuiltin (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromUpdate _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromUpdate (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromRecord _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromRecord (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromMember _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromMember (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromConstruct _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromConstruct (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromConstructAs _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromConstructAs (ih _ rfl (by simpa [sourceCallNames] using hf))
  | fromProject _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromProject (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromLetValue _ ih =>
      intro expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .fromLetValue (ih _ rfl hf.1)
  | letBody b1 matched _ _ ih2 =>
      intro expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .letBody (b1.ofTagged hhead _ rfl hf.1) matched (ih2 _ rfl hf.2)
  | fromStore _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromStore (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromLoad _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromLoad (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromHint _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromHint (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | fromNeg _ ih => intro expr heq hf; inv_tag_src expr heq; exact .fromNeg (ih _ rfl (by simpa only [sourceCallNames] using hf))
  | binaryLeft _ ih =>
      intro expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .binaryLeft (ih _ rfl hf.1)
  | binaryRight b1 _ _ ih2 =>
      intro expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .binaryRight (b1.ofTagged hhead _ rfl hf.1) (ih2 _ rfl hf.2)
  | fromCall _ ih =>
      intro expr heq hf
      cases expr with
      | builtin op' xs =>
          rw [tagPtrEqSrc] at heq
          cases op' with
          | ascribe _ | debug _ | assertEq _ => simp [Builtin.isPtrEq] at heq
          | ptrEq =>
              simp only [Builtin.isPtrEq, ↓reduceIte] at heq; cases heq
              exact .fromBuiltin (ih xs rfl (by simpa [sourceCallNames] using hf))
      | call n tas xs =>
          rw [tagPtrEqSrc] at heq; cases heq
          simp only [sourceCallNames, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hf
          exact .fromCall (ih xs rfl hf.2)
      | _ => rw [tagPtrEqSrc] at heq; cases heq
  | fromMatchValue _ ih =>
      intro expr heq hf; inv_tag_src expr heq; simp only [sourceCallNames, List.mem_append, not_or] at hf
      exact .fromMatchValue (ih _ rfl hf.1)
  | @matchBody ts _ _ _ input middle _ _ _ _ _ _ b1 selected _ _ ih2 =>
      intro expr heq hf
      cases expr with
      | matchValue scrut arms =>
          rw [tagPtrEqSrc] at heq; cases heq
          simp only [sourceCallNames, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at hf
          rw [selectArm_map_src] at selected
          cases hsel : SourceSemantics.selectArm world ts middle input arms with
          | error e => simp [hsel, Except.map] at selected
          | ok opt =>
              cases opt with
              | none => simp [hsel, Except.map] at selected
              | some pair =>
                  rcases pair with ⟨bs, origBody⟩
                  simp only [hsel, Except.map, Option.map_some, Except.ok.injEq,
                    Option.some.injEq, Prod.mk.injEq] at selected
                  obtain ⟨rfl, rfl⟩ := selected; obtain ⟨pat, hmem⟩ := selected_member hsel
                  exact .matchBody (b1.ofTagged hhead scrut rfl hf.1) hsel (ih2 origBody rfl (hf.2 (pat, origBody) hmem))
      | builtin op' _ => rw [tagPtrEqSrc] at heq; cases op' <;> simp [Builtin.isPtrEq] at heq
      | _ => rw [tagPtrEqSrc] at heq; cases heq
  | head _ ih =>
      rename_i exprs heq hf
      cases exprs with
      | nil => simp at heq
      | cons e es =>
          simp only [List.map_cons, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .head (ih e rfl (hf e (by simp)))
  | tail hd _ _ ih2 =>
      rename_i exprs heq hf
      cases exprs with
      | nil => simp at heq
      | cons e es =>
          simp only [List.map_cons, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          exact .tail (hd.ofTagged hhead e rfl (hf e (by simp))) (ih2 es rfl (fun x hx => hf x (by simp [hx])))
  | _ => trivial

/-- Exact open-source expression evaluation is equivalent to ordinary open-source
evaluation on the `ptrEq`-tagged expression under `exactPtrEqCall`. -/
theorem exact_iff_tagged {ptrTag : String} {expr : Expr F}
    (hfresh : tagFreshSrc ptrTag expr) :
    ExactEvalExpr world calls types locals expr before result after ↔
      EvalExpr world (exactPtrEqCall ptrTag calls) types locals (tagPtrEqSrc ptrTag expr) before result after :=
  ⟨fun h => h.toTagged hfresh.1 hfresh.2, fun h => h.ofTagged hfresh.1 expr rfl hfresh.2⟩

/-- Exact open-source exit evaluation is equivalent to ordinary open-source
exit evaluation on the `ptrEq`-tagged expression under `exactPtrEqCall`. -/
theorem exact_exit_iff_tagged {ptrTag : String} {expr : Expr F}
    (hfresh : tagFreshSrc ptrTag expr) :
    ExactEvalExit world calls types locals expr before target result after ↔
      EvalExit world (exactPtrEqCall ptrTag calls) types locals (tagPtrEqSrc ptrTag expr) before target result after :=
  ⟨fun h => h.toTagged hfresh.1 hfresh.2, fun h => h.ofTagged hfresh.1 expr rfl hfresh.2⟩

end Tagging
end OpenSource

/-! ### Preparation Commutation & Exact Preparation Preservation -/

private theorem mapM_ok_commute {A : Type} {E : Type} {f : A → Except E A} {g : A → A}
    {xs ys : List A} (hm : xs.mapM f = .ok ys)
    (hstep : ∀ x ∈ xs, ∀ y, f x = .ok y → f (g x) = .ok (g y)) :
    (xs.map g).mapM f = .ok (ys.map g) := by
  induction xs generalizing ys with
  | nil =>
      simp only [List.mapM_nil, except_pure_ok] at hm
      subst ys
      rfl
  | cons x xs ih =>
      simp only [List.mapM_cons, except_bind_ok, except_pure_ok] at hm
      obtain ⟨y, hy, rest, hrest, rfl⟩ := hm
      simp only [List.map_cons, List.mapM_cons, except_bind_ok, except_pure_ok]
      exact ⟨g y, hstep x (by simp) y hy, rest.map g,
        ih hrest (fun z hz => hstep z (by simp [hz])), rfl⟩

private theorem mapM_arms_ok_commute {A B E : Type}
    {fp : A → Except E A} {fe : B → Except E B} {g : B → B}
    {arms qarms : List (A × B)}
    (hm : arms.mapM (fun arm => do return (← fp arm.1, ← fe arm.2)) = .ok qarms)
    (hstep : ∀ a ∈ arms, ∀ q, fe a.2 = .ok q → fe (g a.2) = .ok (g q)) :
    (arms.map fun arm => (arm.1, g arm.2)).mapM
      (fun arm => do return (← fp arm.1, ← fe arm.2)) =
    .ok (qarms.map fun arm => (arm.1, g arm.2)) := by
  induction arms generalizing qarms with
  | nil =>
      simp only [List.mapM_nil, except_pure_ok] at hm
      subst qarms; rfl
  | cons a rest ih =>
      rcases a with ⟨pat, body⟩
      simp only [List.mapM_cons, except_bind_ok, except_pure_ok] at hm
      obtain ⟨hd, ⟨qpat, hpat, qb, hqb, rfl⟩, tl, htl, rfl⟩ := hm
      simp only [List.map_cons, List.mapM_cons, except_bind_ok, except_pure_ok]
      exact ⟨(qpat, g qb), ⟨qpat, hpat, g qb, hstep (pat, body) (by simp) qb hqb, rfl⟩,
        tl.map (fun arm => (arm.1, g arm.2)),
        ih htl (fun x hx => hstep x (by simp [hx])), rfl⟩

/-- `Preparation.expression` commutes with `tagPtrEqSrc` on successful outputs. -/
theorem Preparation.expression_tagPtrEqSrc (ptrTag : String) (p : Program F)
    (depth : Nat) (types : SourceSemantics.Types) (expr : Expr F) {prepared : Expr F}
    (expanded : Preparation.expression p depth types expr = .ok prepared) :
    Preparation.expression p depth types (tagPtrEqSrc ptrTag expr) =
      .ok (tagPtrEqSrc ptrTag prepared) := by
  have sub (e : Expr F) (smaller : sizeOf e < sizeOf expr) {q : Expr F}
      (h : Preparation.expression p depth types e = .ok q) :
      Preparation.expression p depth types (tagPtrEqSrc ptrTag e) = .ok (tagPtrEqSrc ptrTag q) :=
    Preparation.expression_tagPtrEqSrc ptrTag p depth types e h
  cases expr with
  | literal _ | var _ =>
      simp only [Preparation.expression, except_pure_ok] at expanded
      subst prepared
      simp [tagPtrEqSrc, Preparation.expression, pure, Except.pure]
  | global n ann =>
      have hclosed := Preparation.expression_closed p depth types (.global n ann) .global expanded
      simpa [tagPtrEqSrc, hclosed.tagPtrEqSrc_eq] using expanded
  | control kind body =>
      simp only [Preparation.expression, except_bind_ok, except_pure_ok] at expanded
      obtain ⟨q, hq, rfl⟩ := expanded
      simp only [tagPtrEqSrc, Preparation.expression, except_bind_ok, except_pure_ok]
      exact ⟨tagPtrEqSrc ptrTag q, sub body (by simp_wf; omega) hq, rfl⟩
  | builtin op xs =>
      simp only [Preparation.expression, except_bind_ok, except_pure_ok] at expanded
      obtain ⟨qs, hqs, rfl⟩ := expanded
      have hmap := mapM_ok_commute hqs (fun e he _ h =>
        sub e (by simp_wf; have := List.sizeOf_lt_of_mem he; omega) h)
      cases op with
      | ptrEq =>
          simp only [tagPtrEqSrc, Builtin.isPtrEq, ↓reduceIte, Builtin.subst, Preparation.expression, except_bind_ok, except_pure_ok]
          exact ⟨qs.map (tagPtrEqSrc ptrTag), hmap, rfl⟩
      | ascribe _ | debug _ | assertEq _ =>
          simp only [tagPtrEqSrc, Builtin.isPtrEq, Bool.false_eq_true, ↓reduceIte, Builtin.subst, Preparation.expression, except_bind_ok, except_pure_ok]
          exact ⟨qs.map (tagPtrEqSrc ptrTag), hmap, rfl⟩
  | update paths xs | record head xs | tuple xs | array xs | construct n ts c xs
  | constructAs ps t c xs | call n ts xs =>
      simp only [Preparation.expression, except_bind_ok, except_pure_ok] at expanded
      obtain ⟨qs, hqs, rfl⟩ := expanded
      have hmap := mapM_ok_commute hqs (fun e he _ h =>
        sub e (by simp_wf; have := List.sizeOf_lt_of_mem he; omega) h)
      simp only [tagPtrEqSrc, Preparation.expression, except_bind_ok, except_pure_ok]
      exact ⟨qs.map (tagPtrEqSrc ptrTag), hmap, rfl⟩
  | member e f | «repeat» e n | index e i | slice e s t | project e i
  | store e | load e | hint t e ch | neg e =>
      simp only [Preparation.expression, except_bind_ok, except_pure_ok] at expanded
      obtain ⟨q, hq, rfl⟩ := expanded
      simp only [tagPtrEqSrc, Preparation.expression, except_bind_ok, except_pure_ok]
      exact ⟨tagPtrEqSrc ptrTag q, sub e (by simp_wf <;> omega) hq, rfl⟩
  | binary op lhs rhs =>
      simp only [Preparation.expression, except_bind_ok, except_pure_ok] at expanded
      obtain ⟨ql, hql, qr, hqr, rfl⟩ := expanded
      simp only [tagPtrEqSrc, Preparation.expression, except_bind_ok, except_pure_ok]
      exact ⟨tagPtrEqSrc ptrTag ql, sub lhs (by simp_wf; omega) hql,
        tagPtrEqSrc ptrTag qr, sub rhs (by simp_wf; omega) hqr, rfl⟩
  | letValue pat operand body =>
      simp only [Preparation.expression, except_bind_ok, except_pure_ok] at expanded
      obtain ⟨qpat, hpat, qv, hqv, qb, hqb, rfl⟩ := expanded
      simp only [tagPtrEqSrc, Preparation.expression, except_bind_ok, except_pure_ok]
      exact ⟨qpat, hpat, tagPtrEqSrc ptrTag qv, sub operand (by simp_wf; omega) hqv,
        tagPtrEqSrc ptrTag qb, sub body (by simp_wf; omega) hqb, rfl⟩
  | matchValue operand arms =>
      simp only [Preparation.expression, except_bind_ok, except_pure_ok] at expanded
      obtain ⟨qv, hqv, qarms, hqarms, rfl⟩ := expanded
      simp only [tagPtrEqSrc, Preparation.expression, except_bind_ok, except_pure_ok]
      refine ⟨tagPtrEqSrc ptrTag qv, sub operand (by simp_wf; omega) hqv,
        qarms.map (fun arm => (arm.1, tagPtrEqSrc ptrTag arm.2)), ?_, rfl⟩
      exact mapM_arms_ok_commute hqarms fun a ha _ hq =>
        sub a.2 (by have h := List.sizeOf_lt_of_mem ha; cases a; simp_all only [Expr.matchValue.sizeOf_spec, Prod.mk.sizeOf_spec]; omega) hq
termination_by sizeOf expr
decreasing_by exact smaller

namespace SourceSemantics

/-- Exact open-source expression evaluation is preserved and reflected by `Preparation.expression`. -/
theorem expression_preparation_open_exact_iff [Field F] [DecidableEq F] {calls : CallRelation F}
    (program : Program F) (world : World F)
    (lookup : ∀ n t, world.constant n t = (elaborateConst program n t).mapError
      (fun _ => EvalError.unboundVariable ("::" ++ n)))
    (constDepth : world.constDepth = program.consts.length + 1)
    (depth : Nat) (types : Types) (expr : Expr F) {prepared : Expr F}
    (expanded : Preparation.expression program depth types expr = .ok prepared)
    (locals before result after) :
    OpenSource.ExactEvalExpr world calls types locals expr before result after ↔
      OpenSource.ExactEvalExpr world calls [] locals prepared before result after := by
  let ptrTag := freshPtrTag (sourceCallNames expr ++ sourceCallNames prepared)
  have hnot := freshPtrTag_not_mem (sourceCallNames expr ++ sourceCallNames prepared)
  have hhead := freshPtrTag_head_ne_dollar (sourceCallNames expr ++ sourceCallNames prepared)
  simp only [List.mem_append, not_or] at hnot
  have hExpr : tagFreshSrc ptrTag expr := ⟨hhead, hnot.1⟩
  have hPrep : tagFreshSrc ptrTag prepared := ⟨hhead, hnot.2⟩
  rw [OpenSource.exact_iff_tagged hExpr, OpenSource.exact_iff_tagged hPrep]
  exact expression_preparation_open_iff (calls := exactPtrEqCall ptrTag calls) program world lookup
    constDepth depth types (tagPtrEqSrc ptrTag expr)
    (Preparation.expression_tagPtrEqSrc ptrTag program depth types expr expanded)
    locals before result after

/-- Exact open-source exit evaluation is preserved and reflected by `Preparation.expression`. -/
theorem exit_preparation_open_exact_iff [Field F] [DecidableEq F] {calls : CallRelation F}
    (program : Program F) (world : World F)
    (lookup : ∀ n t, world.constant n t = (elaborateConst program n t).mapError
      (fun _ => EvalError.unboundVariable ("::" ++ n)))
    (constDepth : world.constDepth = program.consts.length + 1)
    (depth : Nat) (types : Types) (expr : Expr F) {prepared : Expr F}
    (expanded : Preparation.expression program depth types expr = .ok prepared)
    (locals before target result after) :
    OpenSource.ExactEvalExit world calls types locals expr before target result after ↔
      OpenSource.ExactEvalExit world calls [] locals prepared before target result after := by
  let ptrTag := freshPtrTag (sourceCallNames expr ++ sourceCallNames prepared)
  have hnot := freshPtrTag_not_mem (sourceCallNames expr ++ sourceCallNames prepared)
  have hhead := freshPtrTag_head_ne_dollar (sourceCallNames expr ++ sourceCallNames prepared)
  simp only [List.mem_append, not_or] at hnot
  have hExpr : tagFreshSrc ptrTag expr := ⟨hhead, hnot.1⟩
  have hPrep : tagFreshSrc ptrTag prepared := ⟨hhead, hnot.2⟩
  rw [OpenSource.exact_exit_iff_tagged hExpr, OpenSource.exact_exit_iff_tagged hPrep]
  exact exit_preparation_open_iff (calls := exactPtrEqCall ptrTag calls) program world lookup
    constDepth depth types (tagPtrEqSrc ptrTag expr)
    (Preparation.expression_tagPtrEqSrc ptrTag program depth types expr expanded)
    locals before target result after

end SourceSemantics

/-! ### Control-Lowering Commutation & Exact Control Correctness -/

namespace ControlLower

private def tagCont (ptrTag : String) (next : Continuation α) : Continuation α :=
  ⟨next.arg, tagPtrEqSrc ptrTag next.body⟩

private def tagHandlers (ptrTag : String) (handlers : Handlers α) : Handlers α :=
  handlers.map fun (t, k) => (t, tagCont ptrTag k)

theorem hasControl_tagPtrEqSrc (ptrTag : String) (expr : Expr α) :
    hasControl (tagPtrEqSrc ptrTag expr) = hasControl expr := by
  match expr with
  | .control _ _ | .literal _ | .var _ | .global _ _ => simp [tagPtrEqSrc, hasControl]
  | .builtin op xs =>
      have hlist : ((xs.map (tagPtrEqSrc ptrTag)).map hasControl).any id = (xs.map hasControl).any id := by
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro x hx
        have _ := List.sizeOf_lt_of_mem hx
        exact hasControl_tagPtrEqSrc ptrTag x
      cases op <;> simpa [tagPtrEqSrc, Builtin.isPtrEq, hasControl] using hlist
  | .update _ xs | .record _ xs | .tuple xs | .array xs
  | .construct _ _ _ xs | .constructAs _ _ _ xs | .call _ _ xs =>
      simp only [tagPtrEqSrc, hasControl, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x hx
      have _ := List.sizeOf_lt_of_mem hx
      exact hasControl_tagPtrEqSrc ptrTag x
  | .member x _ | .repeat x _ | .index x _ | .slice x _ _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x =>
      simp only [tagPtrEqSrc, hasControl]
      exact hasControl_tagPtrEqSrc ptrTag x
  | .letValue _ x b | .binary _ x b =>
      simp only [tagPtrEqSrc, hasControl]
      rw [hasControl_tagPtrEqSrc ptrTag x, hasControl_tagPtrEqSrc ptrTag b]
  | .matchValue x arms =>
      simp only [tagPtrEqSrc, hasControl, List.map_map]
      rw [hasControl_tagPtrEqSrc ptrTag x]
      congr 2
      apply List.map_congr_left
      intro ⟨p, b⟩ ha
      have _ : sizeOf (p, b) < sizeOf arms := List.sizeOf_lt_of_mem ha
      exact hasControl_tagPtrEqSrc ptrTag b
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals try simp_all only [Prod.mk.sizeOf_spec]
  all_goals omega

theorem names_tagPtrEqSrc (ptrTag : String) (expr : Expr α) :
    names (tagPtrEqSrc ptrTag expr) = names expr := by
  match expr with
  | .literal _ | .var _ | .global _ _ => simp [tagPtrEqSrc, names]
  | .builtin op xs =>
      have hlist : (xs.map (tagPtrEqSrc ptrTag)).flatMap names = xs.flatMap names := by
        rw [List.flatMap_map]
        apply List.flatMap_congr
        intro x hx
        have _ := List.sizeOf_lt_of_mem hx
        exact names_tagPtrEqSrc ptrTag x
      cases op <;> simpa [tagPtrEqSrc, Builtin.isPtrEq, names] using hlist
  | .update _ xs | .record _ xs | .tuple xs | .array xs
  | .construct _ _ _ xs | .constructAs _ _ _ xs | .call _ _ xs =>
      simp only [tagPtrEqSrc, names, List.flatMap_map]
      apply List.flatMap_congr
      intro x hx
      have _ := List.sizeOf_lt_of_mem hx
      exact names_tagPtrEqSrc ptrTag x
  | .control _ x | .member x _ | .repeat x _ | .index x _ | .slice x _ _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x =>
      simp only [tagPtrEqSrc, names]
      exact names_tagPtrEqSrc ptrTag x
  | .letValue _ x b | .binary _ x b =>
      simp only [tagPtrEqSrc, names]
      rw [names_tagPtrEqSrc ptrTag x, names_tagPtrEqSrc ptrTag b]
  | .matchValue x arms =>
      simp only [tagPtrEqSrc, names, List.flatMap_map]
      rw [names_tagPtrEqSrc ptrTag x]
      congr 1
      apply List.flatMap_congr
      intro ⟨p, b⟩ ha
      have _ : sizeOf (p, b) < sizeOf arms := List.sizeOf_lt_of_mem ha
      simp only [names_tagPtrEqSrc ptrTag b]
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals try simp_all only [Prod.mk.sizeOf_spec]
  all_goals omega

private theorem reserved_tagPtrEqSrc (ptrTag : String) (env : Renaming)
    (next : Continuation α) (handlers : Handlers α) :
    reserved env (tagCont ptrTag next) (tagHandlers ptrTag handlers) = reserved env next handlers := by
  simp only [reserved, Continuation.names, tagCont, tagHandlers, names_tagPtrEqSrc, List.flatMap_map]

private theorem lookup_tagHandlers (ptrTag : String) (handlers : Handlers α) (t : ExitTarget) :
    (tagHandlers ptrTag handlers).lookup t = (handlers.lookup t).map (tagCont ptrTag) := by
  induction handlers with
  | nil => rfl
  | cons h hs ih =>
      rcases h with ⟨k, v⟩
      simp only [tagHandlers, List.map_cons, List.lookup_cons]
      cases t == k with
      | true => simp
      | false => simpa [tagHandlers] using ih

private theorem projects_tagPtrEqSrc (ptrTag : String) (name : String) (n : Nat) :
    (projects (α := α) name n).map (tagPtrEqSrc ptrTag) = projects name n := by
  simp [projects, List.map_map, Function.comp_def, tagPtrEqSrc]

mutual
  private theorem expression_tagPtrEqSrc (ptrTag : String) :
      ∀ (fuel : Nat) (env : Renaming) (expr : Expr α) (next : Continuation α)
        (handlers : Handlers α) {code : Expr α},
        expression fuel env expr next handlers = .ok code →
        expression fuel env (tagPtrEqSrc ptrTag expr) (tagCont ptrTag next)
          (tagHandlers ptrTag handlers) = .ok (tagPtrEqSrc ptrTag code)
    | 0, _, _, _, _, _, h => by simp [expression] at h
    | fuel + 1, env, expr, next, handlers, code, h => by
        cases expr with
        | control kind body =>
            cases kind with
            | block label =>
                simp only [expression] at h
                simp only [tagPtrEqSrc, expression]
                exact expression_tagPtrEqSrc ptrTag fuel env body next
                  ((.block label, next) :: handlers) h
            | exit target =>
                simp only [expression] at h
                cases hlu : handlers.lookup target with
                | none => simp [hlu] at h
                | some handler =>
                    simp only [hlu] at h
                    simp only [tagPtrEqSrc, expression, lookup_tagHandlers, hlu, Option.map_some]
                    exact expression_tagPtrEqSrc ptrTag fuel env body handler handlers h
        | literal value =>
            simp only [expression, except_pure_ok] at h
            subst code
            simp [tagPtrEqSrc, expression, Continuation.apply, tagCont, pure, Except.pure]
        | var name =>
            simp only [expression] at h
            cases hlu : env.lookup name with
            | none => simp [hlu] at h
            | some renamed =>
                simp only [hlu, except_pure_ok] at h
                subst code
                simp [tagPtrEqSrc, expression, hlu, Continuation.apply, tagCont, pure, Except.pure]
        | global _ _ => simp [expression] at h
        | tuple xs | array xs =>
            simp only [expression] at h
            simp only [tagPtrEqSrc, expression]
            exact arguments_tagPtrEqSrc ptrTag fuel env xs next handlers h
        | builtin op xs =>
            simp only [expression, except_bind_ok] at h
            obtain ⟨input, hfresh, hargs⟩ := h
            cases op with
            | ptrEq =>
                simp only [tagPtrEqSrc, Builtin.isPtrEq, ↓reduceIte, expression, reserved_tagPtrEqSrc, except_bind_ok]
                refine ⟨input, hfresh, ?_⟩
                have hres := arguments_tagPtrEqSrc ptrTag fuel env xs _ handlers hargs
                simpa only [tagCont, Continuation.apply, tagPtrEqSrc, Builtin.isPtrEq, ↓reduceIte,
                  projects_tagPtrEqSrc, List.length_map] using hres
            | ascribe _ | debug _ | assertEq _ =>
                simp only [tagPtrEqSrc, Builtin.isPtrEq, Bool.false_eq_true, ↓reduceIte, expression, reserved_tagPtrEqSrc, except_bind_ok]
                refine ⟨input, hfresh, ?_⟩
                have hres := arguments_tagPtrEqSrc ptrTag fuel env xs _ handlers hargs
                simpa only [tagCont, Continuation.apply, tagPtrEqSrc, Builtin.isPtrEq, Bool.false_eq_true,
                  ↓reduceIte, projects_tagPtrEqSrc, List.length_map] using hres
        | update _ xs | record _ xs | construct _ _ _ xs | constructAs _ _ _ xs | call _ _ xs =>
            simp only [expression, except_bind_ok] at h
            obtain ⟨input, hfresh, hargs⟩ := h
            simp only [tagPtrEqSrc, expression, reserved_tagPtrEqSrc, except_bind_ok]
            refine ⟨input, hfresh, ?_⟩
            have hres := arguments_tagPtrEqSrc ptrTag fuel env xs _ handlers hargs
            simpa only [tagCont, Continuation.apply, tagPtrEqSrc, projects_tagPtrEqSrc, List.length_map] using hres
        | «repeat» x n | index x i | slice x s t | member x f | project x i
        | store x | load x | hint t x ch | neg x =>
            simp only [expression, except_bind_ok] at h
            obtain ⟨input, hfresh, hbody⟩ := h
            simp only [tagPtrEqSrc, expression, reserved_tagPtrEqSrc, except_bind_ok]
            refine ⟨input, hfresh, ?_⟩
            have hcont := expression_tagPtrEqSrc ptrTag fuel env x _ handlers hbody
            simpa only [tagCont, Continuation.apply, tagPtrEqSrc] using hcont
        | binary op x y =>
            simp only [expression, except_bind_ok] at h
            obtain ⟨left, hleft, right, hright, rest, hrest, hbody⟩ := h
            simp only [tagPtrEqSrc, expression, reserved_tagPtrEqSrc, except_bind_ok]
            refine ⟨left, hleft, right, hright, tagPtrEqSrc ptrTag rest, ?_,
              expression_tagPtrEqSrc ptrTag fuel env x ⟨left, rest⟩ handlers hbody⟩
            have hcont := expression_tagPtrEqSrc ptrTag fuel env y _ handlers hrest
            simpa only [tagCont, Continuation.apply, tagPtrEqSrc] using hcont
        | letValue pat x body =>
            simp only [expression, except_bind_ok] at h
            obtain ⟨bound, hbound, input, hinput, rest, hrest, hx⟩ := h
            simp only [tagPtrEqSrc, expression, reserved_tagPtrEqSrc, except_bind_ok]
            refine ⟨bound, hbound, input, hinput, tagPtrEqSrc ptrTag rest,
              expression_tagPtrEqSrc ptrTag fuel (bound ++ env) body next handlers hrest, ?_⟩
            have hcont := expression_tagPtrEqSrc ptrTag fuel env x
              ⟨input, .letValue (renamePattern bound pat) (.var input) rest⟩ handlers hx
            simpa only [tagCont, tagPtrEqSrc] using hcont
        | matchValue x arms =>
            simp only [expression, except_bind_ok] at h
            obtain ⟨input, hinput, compiledArms, harms, hx⟩ := h
            simp only [tagPtrEqSrc, expression, reserved_tagPtrEqSrc, except_bind_ok]
            refine ⟨input, hinput, compiledArms.map (fun arm => (arm.1, tagPtrEqSrc ptrTag arm.2)),
              ?_, ?_⟩
            · clear hx hinput
              induction arms generalizing compiledArms with
              | nil =>
                  simp only [List.mapM_nil, except_pure_ok] at harms
                  subst compiledArms; rfl
              | cons arm rest ih =>
                  rcases arm with ⟨pat, body⟩
                  simp only [List.mapM_cons, except_bind_ok, except_pure_ok] at harms
                  obtain ⟨hd, ⟨bound, hbound, bodyCode, hbody, rfl⟩, tl, htl, rfl⟩ := harms
                  simp only [List.map_cons, List.mapM_cons, except_bind_ok, except_pure_ok]
                  exact ⟨(renamePattern bound pat, tagPtrEqSrc ptrTag bodyCode),
                    ⟨bound, hbound, tagPtrEqSrc ptrTag bodyCode,
                      expression_tagPtrEqSrc ptrTag fuel (bound ++ env) body next handlers hbody, rfl⟩,
                    tl.map (fun a => (a.1, tagPtrEqSrc ptrTag a.2)), ih tl htl, rfl⟩
            · have hcont := expression_tagPtrEqSrc ptrTag fuel env x
                ⟨input, .matchValue (.var input) compiledArms⟩ handlers hx
              simpa only [tagCont, tagPtrEqSrc] using hcont

  private theorem arguments_tagPtrEqSrc (ptrTag : String) :
      ∀ (fuel : Nat) (env : Renaming) (exprs : List (Expr α)) (next : Continuation α)
        (handlers : Handlers α) {code : Expr α},
        arguments fuel env exprs next handlers = .ok code →
        arguments fuel env (exprs.map (tagPtrEqSrc ptrTag)) (tagCont ptrTag next)
          (tagHandlers ptrTag handlers) = .ok (tagPtrEqSrc ptrTag code)
    | 0, _, _, _, _, _, h => by simp [arguments] at h
    | _ + 1, _, [], next, _, code, h => by
        simp only [arguments, except_pure_ok] at h
        subst code
        simp [arguments, Continuation.apply, tagCont, tagPtrEqSrc, pure, Except.pure]
    | fuel + 1, env, first :: rest, next, handlers, code, h => by
        simp only [arguments, except_bind_ok] at h
        obtain ⟨head, hhead, tail, htail, remaining, hrem, hfirst⟩ := h
        simp only [List.map_cons, arguments, reserved_tagPtrEqSrc, except_bind_ok]
        have hcont :
            (⟨tail, (tagCont ptrTag next).apply
              (.tuple (.var head :: projects tail (rest.map (tagPtrEqSrc ptrTag)).length))⟩ : Continuation α) =
            tagCont ptrTag ⟨tail, next.apply (.tuple (.var head :: projects tail rest.length))⟩ := by
          simp [tagCont, Continuation.apply, tagPtrEqSrc, projects_tagPtrEqSrc]
        refine ⟨head, hhead, tail, htail, tagPtrEqSrc ptrTag remaining, ?_,
          expression_tagPtrEqSrc ptrTag fuel env first ⟨head, remaining⟩ handlers hfirst⟩
        rw [hcont]
        exact arguments_tagPtrEqSrc ptrTag fuel env rest _ handlers hrem
end

/-- `ControlLower.function` commutes with `tagPtrEqSrc` on successful outputs. -/
theorem function_tagPtrEqSrc (ptrTag : String) (expr : Expr α) (parameters : List String)
    {code : Expr α} (built : ControlLower.function expr parameters = .ok code) :
    ControlLower.function (tagPtrEqSrc ptrTag expr) parameters = .ok (tagPtrEqSrc ptrTag code) := by
  unfold ControlLower.function at built ⊢
  rw [hasControl_tagPtrEqSrc]
  cases hc : hasControl expr with
  | false =>
      simp only [hc, Bool.not_false, ↓reduceIte, except_pure_ok] at built ⊢
      exact congrArg (tagPtrEqSrc ptrTag) built
  | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, bind, Except.pure,
        Except.bind] at built ⊢
      cases hfresh : fresh (parameters ++ names expr) with
      | error e => simp [hfresh] at built
      | ok name =>
          simp only [hfresh] at built
          rw [names_tagPtrEqSrc, hfresh]
          have hres := expression_tagPtrEqSrc ptrTag 4096 _ expr ⟨name, .var name⟩ [(.function, ⟨name, .var name⟩)] built
          simpa only [tagCont, tagHandlers, List.map_cons, List.map_nil, tagPtrEqSrc] using hres

/-- Control lowering preserves and reflects exact-address evaluation and function returns. -/
theorem function_correct_exact [Field F] [DecidableEq F]
    {world : SourceSemantics.World F} {calls : CallRelation F}
    {expr code : Expr F} {parameters : List String}
    {locals : Environment F Nat} {before after : Heap F} {result : SourceValue F}
    (built : ControlLower.function expr parameters = .ok code) :
    OpenSource.ExactEvalExpr world calls [] locals code before result after ↔
      OpenSource.ExactEvalExpr world calls [] locals expr before result after ∨
      OpenSource.ExactEvalExit world calls [] locals expr before .function result after := by
  let ptrTag := freshPtrTag (sourceCallNames expr ++ sourceCallNames code)
  have hnot := freshPtrTag_not_mem (sourceCallNames expr ++ sourceCallNames code)
  have hhead := freshPtrTag_head_ne_dollar (sourceCallNames expr ++ sourceCallNames code)
  simp only [List.mem_append, not_or] at hnot
  have hExpr : tagFreshSrc ptrTag expr := ⟨hhead, hnot.1⟩
  have hCode : tagFreshSrc ptrTag code := ⟨hhead, hnot.2⟩
  rw [OpenSource.exact_iff_tagged hCode, OpenSource.exact_iff_tagged hExpr,
    OpenSource.exact_exit_iff_tagged hExpr]
  exact ControlLower.function_correct (calls := exactPtrEqCall ptrTag calls)
    (function_tagPtrEqSrc ptrTag expr parameters built)

end ControlLower

/-! ## 3. Core Tagging (`tagPtrEqCore`) and Exact Lowering Completeness -/

/-- Replace every core `.ptrEq l r` with `.call ptrTag [tagPtrEqCore ptrTag l, tagPtrEqCore ptrTag r]`. -/
def tagPtrEqCore (ptrTag : String) : Aiur.Expr α → Aiur.Expr α
  | .literal x => .literal x
  | .var n => .var n
  | .tuple xs => .tuple (xs.map (tagPtrEqCore ptrTag))
  | .construct n c xs => .construct n c (xs.map (tagPtrEqCore ptrTag))
  | .project x i => .project (tagPtrEqCore ptrTag x) i
  | .letValue p x b => .letValue p (tagPtrEqCore ptrTag x) (tagPtrEqCore ptrTag b)
  | .store x => .store (tagPtrEqCore ptrTag x)
  | .load x => .load (tagPtrEqCore ptrTag x)
  | .hint t x ch => .hint t (tagPtrEqCore ptrTag x) ch
  | .neg x => .neg (tagPtrEqCore ptrTag x)
  | .assertEq op l r => .assertEq op (tagPtrEqCore ptrTag l) (tagPtrEqCore ptrTag r)
  | .ptrEq l r => .call ptrTag [tagPtrEqCore ptrTag l, tagPtrEqCore ptrTag r]
  | .binary op l r => .binary op (tagPtrEqCore ptrTag l) (tagPtrEqCore ptrTag r)
  | .call n xs => .call n (xs.map (tagPtrEqCore ptrTag))
  | .matchValue x arms =>
      .matchValue (tagPtrEqCore ptrTag x) (arms.map fun arm => (arm.1, tagPtrEqCore ptrTag arm.2))
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

private theorem tagPtrEqCore_of_ptrEqFree (ptrTag : String) (e : Aiur.Expr α)
    (hfree : e.ptrEqFree = true) : tagPtrEqCore ptrTag e = e := by
  match e with
  | .ptrEq _ _ => simp [Aiur.Expr.ptrEqFree] at hfree
  | .literal _ | .var _ => simp [tagPtrEqCore]
  | .tuple xs | .construct _ _ xs | .call _ xs =>
      simp only [Aiur.Expr.ptrEqFree, List.all_map, List.all_eq_true, Function.comp_def, id_eq] at hfree
      simp only [tagPtrEqCore]
      congr 1
      apply list_map_id_of_mem
      intro x hx
      have _ := List.sizeOf_lt_of_mem hx
      exact tagPtrEqCore_of_ptrEqFree ptrTag x (hfree x hx)
  | .project x _ | .store x | .load x | .hint _ x _ | .neg x =>
      simp only [Aiur.Expr.ptrEqFree] at hfree
      simp only [tagPtrEqCore, tagPtrEqCore_of_ptrEqFree ptrTag x hfree]
  | .letValue _ x b | .binary _ x b | .assertEq _ x b =>
      simp only [Aiur.Expr.ptrEqFree, Bool.and_eq_true] at hfree
      simp only [tagPtrEqCore, tagPtrEqCore_of_ptrEqFree ptrTag x hfree.1,
        tagPtrEqCore_of_ptrEqFree ptrTag b hfree.2]
  | .matchValue x arms =>
      simp only [Aiur.Expr.ptrEqFree, Bool.and_eq_true, List.all_map, List.all_eq_true,
        Function.comp_def, id_eq] at hfree
      simp only [tagPtrEqCore, tagPtrEqCore_of_ptrEqFree ptrTag x hfree.1]
      congr 1
      apply list_map_id_of_mem
      intro ⟨p, b⟩ ha
      have _ : sizeOf (p, b) < sizeOf arms := List.sizeOf_lt_of_mem ha
      congr 1
      exact tagPtrEqCore_of_ptrEqFree ptrTag b (hfree.2 (p, b) ha)
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals try simp_all only [Prod.mk.sizeOf_spec]
  all_goals omega

private theorem selectArm_core_map {F : Type} [DecidableEq F] (input : SourceValue F)
    (f : Aiur.Expr F → Aiur.Expr F) (arms : List (Aiur.Pattern F × Aiur.Expr F)) :
    Aiur.selectArm input (arms.map fun arm => (arm.1, f arm.2)) =
      (Aiur.selectArm input arms).map (fun selected => (selected.1, f selected.2)) := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
      rcases arm with ⟨pat, body⟩
      simp only [List.map_cons, Aiur.selectArm]
      cases pat.bindings input <;> simp [ih]

private theorem selectArm_core_mem {F : Type} [DecidableEq F] {input : SourceValue F}
    {arms : List (Aiur.Pattern F × Aiur.Expr F)} {bindings : Environment F Nat} {body : Aiur.Expr F}
    (selected : Aiur.selectArm input arms = some (bindings, body)) :
    ∃ pat, (pat, body) ∈ arms := by
  induction arms with
  | nil => simp [Aiur.selectArm] at selected
  | cons arm rest ih =>
      rcases arm with ⟨pat, b⟩
      simp only [Aiur.selectArm] at selected
      cases h : pat.bindings input with
      | none =>
          obtain ⟨p, hp⟩ := ih (by simpa [h] using selected)
          exact ⟨p, by simp [hp]⟩
      | some bs =>
          simp only [h, Option.some.injEq, Prod.mk.injEq] at selected
          obtain ⟨rfl, rfl⟩ := selected
          exact ⟨pat, by simp⟩

namespace OpenCore

section CoreTagging
variable {F : Type} [Field F] [DecidableEq F] {world : Engine.World F} {calls : CallRelation F}

mutual
  private theorem ExactEvalExpr.toTagged {ptrTag : String}
      {locals : Environment F Nat} {expr : Aiur.Expr F}
      {before after : Heap F} {result : SourceValue F} :
      ExactEvalExpr world calls locals expr before result after →
      ptrTag ∉ coreCalls expr →
      EvalExpr world (exactPtrEqCall ptrTag calls) locals (tagPtrEqCore ptrTag expr) before result after
    | .literal, _ => by rw [tagPtrEqCore]; exact .literal
    | .var found, _ => by rw [tagPtrEqCore]; exact .var found
    | .tuple items, h => by rw [tagPtrEqCore]; exact .tuple (items.toTagged (by simpa [coreCalls] using h))
    | .construct items, h => by rw [tagPtrEqCore]; exact .construct (items.toTagged (by simpa [coreCalls] using h))
    | .project b op, h => by rw [tagPtrEqCore]; exact .project (b.toTagged (by simpa only [coreCalls] using h)) op
    | .letValue b1 matched b2, h => by
        rw [tagPtrEqCore]
        simp only [coreCalls, List.mem_append, not_or] at h
        exact .letValue (b1.toTagged h.1) matched (b2.toTagged h.2)
    | .store b, h => by rw [tagPtrEqCore]; exact .store (b.toTagged (by simpa only [coreCalls] using h))
    | .load b op, h => by rw [tagPtrEqCore]; exact .load (b.toTagged (by simpa only [coreCalls] using h)) op
    | .hint b typed, h => by rw [tagPtrEqCore]; exact .hint (b.toTagged (by simpa only [coreCalls] using h)) typed
    | .neg b op, h => by rw [tagPtrEqCore]; exact .neg (b.toTagged (by simpa only [coreCalls] using h)) op
    | .assertEq b1 b2 op, h => by
        rw [tagPtrEqCore]
        simp only [coreCalls, List.mem_append, not_or] at h
        exact .assertEq (b1.toTagged h.1) (b2.toTagged h.2) op
    | .ptrEq b1 b2 h1 h2, h => by
        simp only [coreCalls, List.mem_append, not_or] at h
        rw [tagPtrEqCore]
        exact .call (.cons (b1.toTagged h.1) (.cons (b2.toTagged h.2) .nil))
          (by simp [exactPtrEqCall, Builtin.ptrEqExact, h1, h2])
    | .binary b1 b2 op, h => by
        rw [tagPtrEqCore]
        simp only [coreCalls, List.mem_append, not_or] at h
        exact .binary (b1.toTagged h.1) (b2.toTagged h.2) op
    | .call (name := name) args callee, h => by
        rw [tagPtrEqCore]
        simp only [coreCalls, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at h
        exact .call (args.toTagged h.2) (by simp [exactPtrEqCall, Ne.symm h.1, callee])
    | .matchValue (input := input) (arms := arms) (bindings := bindings) (body := body) b1 selected b2, h => by
        rw [tagPtrEqCore]
        simp only [coreCalls, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at h
        obtain ⟨pat, hmem⟩ := selectArm_core_mem selected
        have hsel : Aiur.selectArm input
            (arms.map fun arm => (arm.1, tagPtrEqCore ptrTag arm.2)) =
            some (bindings, tagPtrEqCore ptrTag body) := by
          rw [selectArm_core_map, selected]; rfl
        exact .matchValue (b1.toTagged h.1) hsel (b2.toTagged (h.2 (pat, body) hmem))

  private theorem ExactEvalArgs.toTagged {ptrTag : String}
      {locals : Environment F Nat} {exprs : List (Aiur.Expr F)}
      {before after : Heap F} {values : List (SourceValue F)} :
      ExactEvalArgs world calls locals exprs before values after →
      (∀ e ∈ exprs, ptrTag ∉ coreCalls e) →
      EvalArgs world (exactPtrEqCall ptrTag calls) locals (exprs.map (tagPtrEqCore ptrTag)) before values after
    | .nil, _ => .nil
    | .cons hd tl, h =>
        .cons (hd.toTagged (h _ (by simp))) (tl.toTagged (fun e he => h e (by simp [he])))
end

local macro "inv_tag_core" e:ident h:ident : tactic =>
  `(tactic| (cases $e:ident <;> simp only [tagPtrEqCore] at $h:ident <;> cases $h:ident))

private theorem EvalExpr.ofTagged {ptrTag : String}
    {locals : Environment F Nat} {expr' : Aiur.Expr F}
    {before after : Heap F} {result : SourceValue F}
    (h : EvalExpr world (exactPtrEqCall ptrTag calls) locals expr' before result after) :
    ∀ expr, expr' = tagPtrEqCore ptrTag expr → ptrTag ∉ coreCalls expr →
      ExactEvalExpr world calls locals expr before result after := by
  induction h using EvalExpr.rec
    (motive_2 := fun ls es' b vs a _ =>
      ∀ es, es' = es.map (tagPtrEqCore ptrTag) → (∀ e ∈ es, ptrTag ∉ coreCalls e) →
        ExactEvalArgs world calls ls es b vs a) with
  | literal => intro expr heq _; inv_tag_core expr heq; exact .literal
  | var found => intro expr heq _; inv_tag_core expr heq; exact .var found
  | tuple _ ih => intro expr heq hf; inv_tag_core expr heq; exact .tuple (ih _ rfl (by simpa [coreCalls] using hf))
  | construct _ ih => intro expr heq hf; inv_tag_core expr heq; exact .construct (ih _ rfl (by simpa [coreCalls] using hf))
  | project _ op ih => intro expr heq hf; inv_tag_core expr heq; exact .project (ih _ rfl (by simpa only [coreCalls] using hf)) op
  | letValue _ matched _ ih1 ih2 =>
      intro expr heq hf; inv_tag_core expr heq; simp only [coreCalls, List.mem_append, not_or] at hf
      exact .letValue (ih1 _ rfl hf.1) matched (ih2 _ rfl hf.2)
  | store _ ih => intro expr heq hf; inv_tag_core expr heq; exact .store (ih _ rfl (by simpa only [coreCalls] using hf))
  | load _ op ih => intro expr heq hf; inv_tag_core expr heq; exact .load (ih _ rfl (by simpa only [coreCalls] using hf)) op
  | hint _ typed ih => intro expr heq hf; inv_tag_core expr heq; exact .hint (ih _ rfl (by simpa only [coreCalls] using hf)) typed
  | neg _ op ih => intro expr heq hf; inv_tag_core expr heq; exact .neg (ih _ rfl (by simpa only [coreCalls] using hf)) op
  | assertEq _ _ op ih1 ih2 =>
      intro expr heq hf; inv_tag_core expr heq; simp only [coreCalls, List.mem_append, not_or] at hf
      exact .assertEq (ih1 _ rfl hf.1) (ih2 _ rfl hf.2) op
  | ptrEq _ _ _ _ _ _ _ => intro expr heq _; inv_tag_core expr heq
  | binary _ _ op ih1 ih2 =>
      intro expr heq hf; inv_tag_core expr heq; simp only [coreCalls, List.mem_append, not_or] at hf
      exact .binary (ih1 _ rfl hf.1) (ih2 _ rfl hf.2) op
  | @call _ _ _ values _ name _ _ _ callee ih =>
      intro expr heq hfresh
      cases expr with
      | ptrEq lhs rhs =>
          rw [tagPtrEqCore] at heq
          cases heq
          simp only [coreCalls, List.mem_append, not_or] at hfresh
          simp only [exactPtrEqCall, ↓reduceIte] at callee
          obtain ⟨hptr, rfl⟩ := callee
          have hargs := ih [lhs, rhs] rfl (by intro e he; rcases List.mem_cons.mp he with rfl | he; exact hfresh.1; rw [List.mem_singleton.mp he]; exact hfresh.2)
          cases values with
          | nil => exact False.elim hptr
          | cons lv rest =>
              cases lv with
              | field _ | tuple _ | construct _ _ _ => exact False.elim hptr
              | ptr target₁ a₁ =>
                  cases rest with
                  | nil => exact False.elim hptr
                  | cons rv rest =>
                      cases rv with
                      | field _ | tuple _ | construct _ _ _ => exact False.elim hptr
                      | ptr target₂ a₂ =>
                          cases rest with
                          | cons _ _ => exact False.elim hptr
                          | nil =>
                              obtain ⟨rfl, h1, h2, rfl⟩ := hptr
                              cases hargs with
                              | cons hl rest =>
                                  cases rest with
                                  | cons hr tail =>
                                      cases tail with
                                      | nil => exact .ptrEq hl hr h1 h2
      | call n xs =>
          rw [tagPtrEqCore] at heq
          cases heq
          simp only [coreCalls, List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hfresh
          have hne : name ≠ ptrTag := Ne.symm hfresh.1
          simp only [exactPtrEqCall, hne, ↓reduceIte] at callee
          exact .call (ih xs rfl hfresh.2) callee
      | _ => rw [tagPtrEqCore] at heq; cases heq
  | @matchValue _ _ _ input _ _ _ _ _ _ _ selected _ ih1 ih2 =>
      intro expr heq hfresh
      cases expr with
      | matchValue scrut arms =>
          rw [tagPtrEqCore] at heq
          cases heq
          simp only [coreCalls, List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at hfresh
          rw [selectArm_core_map] at selected
          cases hsel : Aiur.selectArm input arms with
          | none => simp [hsel] at selected
          | some pair =>
              rcases pair with ⟨bs, origBody⟩
              simp only [hsel, Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
              obtain ⟨rfl, rfl⟩ := selected
              obtain ⟨pat, hmem⟩ := selectArm_core_mem hsel
              exact .matchValue (ih1 scrut rfl hfresh.1) hsel
                (ih2 origBody rfl (hfresh.2 (pat, origBody) hmem))
      | _ => rw [tagPtrEqCore] at heq; cases heq
  | nil =>
      rename_i exprs heq _
      cases exprs with | nil => exact .nil | cons _ _ => simp at heq
  | cons _ _ ih1 ih2 =>
      rename_i exprs heq hfresh
      cases exprs with
      | nil => simp at heq
      | cons e es =>
          simp only [List.map_cons, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact .cons (ih1 e rfl (hfresh e (by simp)))
            (ih2 es rfl (fun x hx => hfresh x (by simp [hx])))

private theorem EvalArgs.ofTagged {ptrTag : String}
    {locals : Environment F Nat} {exprs' : List (Aiur.Expr F)}
    {before after : Heap F} {values : List (SourceValue F)} :
    EvalArgs world (exactPtrEqCall ptrTag calls) locals exprs' before values after →
    ∀ exprs, exprs' = exprs.map (tagPtrEqCore ptrTag) → (∀ e ∈ exprs, ptrTag ∉ coreCalls e) →
      ExactEvalArgs world calls locals exprs before values after
  | .nil, exprs, heq, _ => by cases exprs with | nil => exact .nil | cons _ _ => simp at heq
  | .cons hd tl, exprs, heq, hfresh => by
      cases exprs with
      | nil => simp at heq
      | cons e es =>
          simp only [List.map_cons, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact .cons (hd.ofTagged e rfl (hfresh e (by simp)))
            (tl.ofTagged es rfl (fun x hx => hfresh x (by simp [hx])))

/-- Exact open-core expression evaluation is equivalent to ordinary open-core
evaluation on the `ptrEq`-tagged expression under `exactPtrEqCall`. -/
theorem exact_iff_tagged {ptrTag : String} {expr : Aiur.Expr F}
    (hfresh : ptrTag ∉ coreCalls expr) :
    ExactEvalExpr world calls locals expr before result after ↔
      EvalExpr world (exactPtrEqCall ptrTag calls) locals (tagPtrEqCore ptrTag expr) before result after :=
  ⟨fun h => h.toTagged hfresh, fun h => h.ofTagged expr rfl hfresh⟩

/-- Exact open-core argument-list evaluation is equivalent to ordinary open-core
argument evaluation on the `ptrEq`-tagged list under `exactPtrEqCall`. -/
theorem exactArgs_iff_tagged {ptrTag : String} {exprs : List (Aiur.Expr F)}
    (hfresh : ∀ e ∈ exprs, ptrTag ∉ coreCalls e) :
    ExactEvalArgs world calls locals exprs before values after ↔
      EvalArgs world (exactPtrEqCall ptrTag calls) locals (exprs.map (tagPtrEqCore ptrTag)) before values after :=
  ⟨fun h => h.toTagged hfresh, fun h => h.ofTagged exprs rfl hfresh⟩

end CoreTagging
end OpenCore

/-! ### Core Lowering Commutation with `tagPtrEqCore` -/

private theorem repeatValue_tagPtrEqCore (ptrTag : String) (e : Aiur.Expr α) (n : Nat) :
    tagPtrEqCore ptrTag (ArrayLowering.repeatValue e n) =
      ArrayLowering.repeatValue (tagPtrEqCore ptrTag e) n := by
  simp [ArrayLowering.repeatValue, tagPtrEqCore]

private theorem sliceValue_tagPtrEqCore (ptrTag : String) (e : Aiur.Expr α) (start stop : Nat) :
    tagPtrEqCore ptrTag (ArrayLowering.sliceValue e start stop) =
      ArrayLowering.sliceValue (tagPtrEqCore ptrTag e) start stop := by
  simp [ArrayLowering.sliceValue, tagPtrEqCore, List.map_map, Function.comp_def]

private theorem record_tagPtrEqCore (ptrTag : String) (types : List (String × Ty))
    (head : RecordHead) (items : List (Aiur.Expr α)) :
    tagPtrEqCore ptrTag (StructLowering.record types head items) =
      StructLowering.record types head (items.map (tagPtrEqCore ptrTag)) := by
  simp only [StructLowering.record, tagPtrEqCore, List.length_map]
  congr 2
  apply list_map_id_of_mem
  intro x hx
  unfold RecordHead.order at hx
  obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hx
  cases slot with
  | none => simp [tagPtrEqCore]
  | some i =>
      simp only [Option.bind_some]
      cases hget : ((List.range items.length).map fun i => (Aiur.Expr.project (.var "$record") i : Aiur.Expr α))[i]? with
      | none => simp [tagPtrEqCore]
      | some e =>
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hget)
          simp [tagPtrEqCore]

private theorem member_tagPtrEqCore (ptrTag : String) (types : List (String × Ty))
    (e : Aiur.Expr α) (field : FieldRef) :
    tagPtrEqCore ptrTag (StructLowering.member types e field) =
      StructLowering.member types (tagPtrEqCore ptrTag e) field := by
  simp [StructLowering.member, tagPtrEqCore]

private theorem update_tagPtrEqCore (ptrTag : String) (types : List (String × Ty))
    (paths : List UpdatePath) (operands : List (Aiur.Expr α)) :
    tagPtrEqCore ptrTag (UpdateLowering.expression types paths operands) =
      UpdateLowering.expression types paths (operands.map (tagPtrEqCore ptrTag)) := by
  simp only [UpdateLowering.expression, tagPtrEqCore,
    tagPtrEqCore_of_ptrEqFree ptrTag _ (UpdateLowering.sequence_ptrEqFree types paths 1)]

namespace PatternLowering

theorem exprNames_tagPtrEqCore (ptrTag : String) (e : Aiur.Expr α) :
    exprNames (tagPtrEqCore ptrTag e) = exprNames e := by
  match e with
  | .literal _ | .var _ => simp [tagPtrEqCore]
  | .tuple xs | .construct _ _ xs | .call _ xs =>
      simp only [tagPtrEqCore, exprNames, List.flatMap_map]
      apply List.flatMap_congr
      intro x hx
      have _ := List.sizeOf_lt_of_mem hx
      exact exprNames_tagPtrEqCore ptrTag x
  | .project x _ | .store x | .load x | .hint _ x _ | .neg x =>
      simp only [tagPtrEqCore, exprNames]
      exact exprNames_tagPtrEqCore ptrTag x
  | .letValue _ x b | .binary _ x b | .assertEq _ x b =>
      simp only [tagPtrEqCore, exprNames]
      rw [exprNames_tagPtrEqCore ptrTag x, exprNames_tagPtrEqCore ptrTag b]
  | .ptrEq x b =>
      simp only [tagPtrEqCore, exprNames, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [exprNames_tagPtrEqCore ptrTag x, exprNames_tagPtrEqCore ptrTag b]
  | .matchValue x arms =>
      simp only [tagPtrEqCore, exprNames, List.flatMap_map]
      rw [exprNames_tagPtrEqCore ptrTag x]
      congr 1
      apply List.flatMap_congr
      intro ⟨p, b⟩ ha
      have _ : sizeOf (p, b) < sizeOf arms := List.sizeOf_lt_of_mem ha
      simp only [exprNames_tagPtrEqCore ptrTag b]
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals try simp_all only [Prod.mk.sizeOf_spec]
  all_goals omega

private theorem bindUsers_tagPtrEqCore (ptrTag : String) (bindings : List (String × String))
    (body : Aiur.Expr α) :
    tagPtrEqCore ptrTag (bindUsers bindings body) = bindUsers bindings (tagPtrEqCore ptrTag body) := by
  simp [bindUsers, tagPtrEqCore, List.map_map, Function.comp_def]

private theorem choiceBody_tagPtrEqCore (ptrTag : String)
    (outputs bindings : List (String × String)) (positions : List Nat) (body : Aiur.Expr α) :
    tagPtrEqCore ptrTag (choiceBody outputs bindings positions body) =
      choiceBody outputs bindings positions (tagPtrEqCore ptrTag body) := by
  unfold choiceBody
  cases choiceLinks outputs bindings positions with
  | none => simp [tagPtrEqCore]
  | some links => exact bindUsers_tagPtrEqCore ptrTag links body

private theorem matchSteps_tagPtrEqCore (ptrTag : String) (steps : List (Step α))
    (body : Aiur.Expr α) (failure : Option (Aiur.Expr α)) :
    tagPtrEqCore ptrTag (matchSteps steps body failure) =
      matchSteps steps (tagPtrEqCore ptrTag body) (failure.map (tagPtrEqCore ptrTag)) := by
  match steps with
  | [] => simp [matchSteps]
  | .test p input :: rest =>
      have hrest := matchSteps_tagPtrEqCore ptrTag rest body failure
      cases failure with
      | none => simp [matchSteps, tagPtrEqCore, hrest]
      | some f => simp [matchSteps, tagPtrEqCore, hrest]
  | .load name input :: rest =>
      simp [matchSteps, tagPtrEqCore, matchSteps_tagPtrEqCore ptrTag rest body failure]
  | .choice outputs left lbs right rbs order :: rest =>
      simp only [matchSteps]
      rw [matchSteps_tagPtrEqCore ptrTag left]
      simp only [Option.map_some]
      rw [choiceBody_tagPtrEqCore, matchSteps_tagPtrEqCore ptrTag right,
        choiceBody_tagPtrEqCore, matchSteps_tagPtrEqCore ptrTag rest body failure]
termination_by sizeOf steps

private theorem letSteps_tagPtrEqCore (ptrTag : String) (steps : List (Step α))
    (body : Aiur.Expr α) :
    tagPtrEqCore ptrTag (letSteps steps body) = letSteps steps (tagPtrEqCore ptrTag body) := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      cases step with
      | test p input => simp [letSteps, tagPtrEqCore, ih]
      | load name input => simp [letSteps, tagPtrEqCore, ih]
      | choice outputs left lbs right rbs order =>
          simp only [letSteps]
          rw [matchSteps_tagPtrEqCore ptrTag left]
          simp only [Option.map_some]
          rw [choiceBody_tagPtrEqCore, matchSteps_tagPtrEqCore ptrTag right,
            choiceBody_tagPtrEqCore, ih]
          rfl

theorem lowerLet_tagPtrEqCore (ptrTag : String) (env : List (String × Ty))
    (pat : Pattern α) (value body : Aiur.Expr α) :
    tagPtrEqCore ptrTag (lowerLet env pat value body) =
      lowerLet env pat (tagPtrEqCore ptrTag value) (tagPtrEqCore ptrTag body) := by
  cases pat with
  | load p =>
      simp only [lowerLet]
      rw [lowerLet_tagPtrEqCore ptrTag env p (.load value) body]
      simp only [tagPtrEqCore]
  | _ =>
      unfold lowerLet
      split
      · simp [tagPtrEqCore]
      · simp only [tagPtrEqCore, exprNames_tagPtrEqCore, letSteps_tagPtrEqCore,
          bindUsers_tagPtrEqCore]
termination_by sizeOf pat

private theorem matchArms_tagPtrEqCore (ptrTag : String) (env : List (String × Ty))
    (stem root : String) (arms : List (Pattern α × Aiur.Expr α)) (st : Nat) :
    ((matchArms env stem root (arms.map fun arm => (arm.1, tagPtrEqCore ptrTag arm.2))).run st) =
      let res := (matchArms env stem root arms).run st
      (res.1.map (tagPtrEqCore ptrTag), res.2) := by
  induction arms generalizing st with
  | nil => rfl
  | cons arm rest ih =>
      rcases arm with ⟨pat, body⟩
      simp only [List.map_cons, matchArms, bind, StateT.bind, pure, StateT.pure, StateT.run]
      cases hp : plan env stem pat root st with
      | mk p s =>
          have hnext := ih s
          simp only [StateT.run] at hnext
          cases hm : matchArms env stem root rest s with
          | mk a s' =>
              simp only [hnext, hm, Option.map_some]
              rw [matchSteps_tagPtrEqCore, bindUsers_tagPtrEqCore]

private theorem mapM_arms_tagPtrEqCore (ptrTag : String) (env : List (String × Ty))
    (arms : List (Pattern α × Aiur.Expr α)) :
    (arms.map fun arm => (arm.1, tagPtrEqCore ptrTag arm.2)).mapM (m := Option)
      (fun arm => do return (← arm.1.toCore? env, arm.2)) =
    Option.map (List.map fun (arm : Aiur.Pattern α × Aiur.Expr α) => (arm.1, tagPtrEqCore ptrTag arm.2))
      (arms.mapM (m := Option) (fun arm => do return (← arm.1.toCore? env, arm.2))) := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
      rcases arm with ⟨pat, body⟩
      simp only [List.map_cons, List.mapM_cons]
      rw [ih]
      cases h : pat.toCore? env with
      | none => rfl
      | some cp =>
          cases rest.mapM (m := Option) (fun arm => do return (← arm.1.toCore? env, arm.2)) <;> rfl

theorem lowerMatch_tagPtrEqCore (ptrTag : String) (env : List (String × Ty))
    (value : Aiur.Expr α) (arms : List (Pattern α × Aiur.Expr α)) :
    tagPtrEqCore ptrTag (lowerMatch env value arms) =
      lowerMatch env (tagPtrEqCore ptrTag value)
        (arms.map fun arm => (arm.1, tagPtrEqCore ptrTag arm.2)) := by
  unfold lowerMatch
  rw [mapM_arms_tagPtrEqCore]
  cases h : arms.mapM (fun arm => do return (← arm.1.toCore? env, arm.2)) with
  | some core => simp [tagPtrEqCore]
  | none =>
      have hnames :
          exprNames (tagPtrEqCore ptrTag value) ++
            (arms.map fun arm => (arm.1, tagPtrEqCore ptrTag arm.2)).flatMap
              (fun arm => arm.1.bindingNames ++ exprNames arm.2) =
          exprNames value ++ arms.flatMap (fun arm => arm.1.bindingNames ++ exprNames arm.2) := by
        rw [exprNames_tagPtrEqCore, List.flatMap_map]
        congr 1
        apply List.flatMap_congr
        intro arm _
        simp [exprNames_tagPtrEqCore]
      simp only [hnames, matchArms_tagPtrEqCore, tagPtrEqCore]
      cases ((matchArms env _ _ arms).run 1).1 with
      | none => simp [tagPtrEqCore]
      | some _ => rfl

theorem LetSafe_tagPtrEqCore (ptrTag : String) (types : List (String × Ty))
    (pat : Pattern F) (value body : Aiur.Expr F) :
    LetSafe types pat (tagPtrEqCore ptrTag value) (tagPtrEqCore ptrTag body) ↔
      LetSafe types pat value body := by
  cases pat with
  | load p =>
      simp only [LetSafe]
      simpa only [tagPtrEqCore] using LetSafe_tagPtrEqCore ptrTag types p (.load value) body
  | _ =>
      unfold LetSafe
      split
      · exact Iff.rfl
      · simp only [exprNames_tagPtrEqCore]
termination_by sizeOf pat

private theorem ArmsSafe_tagPtrEqCore (ptrTag : String) (types : List (String × Ty))
    (stem root : String) (arms : List (Pattern F × Aiur.Expr F)) (state : Nat) :
    ArmsSafe types stem root (arms.map fun arm => (arm.1, tagPtrEqCore ptrTag arm.2)) state ↔
      ArmsSafe types stem root arms state := by
  induction arms generalizing state with
  | nil => exact Iff.rfl
  | cons arm rest ih =>
      rcases arm with ⟨pat, body⟩
      simp only [List.map_cons, ArmsSafe, exprNames_tagPtrEqCore]
      have hma := matchArms_tagPtrEqCore ptrTag types stem root rest (planTree types stem pat state).2
      simp only [StateT.run] at hma
      rw [hma, ih]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_left fun _ => ?_
      cases (matchArms types stem root rest (planTree types stem pat state).2).1 with
      | none => simp
      | some f => simp [exprNames_tagPtrEqCore]

theorem MatchSafe_tagPtrEqCore (ptrTag : String) (types : List (String × Ty))
    (value : Aiur.Expr F) (arms : List (Pattern F × Aiur.Expr F)) :
    MatchSafe types (tagPtrEqCore ptrTag value)
        (arms.map fun arm => (arm.1, tagPtrEqCore ptrTag arm.2)) ↔
      MatchSafe types value arms := by
  unfold MatchSafe
  rw [mapM_arms_tagPtrEqCore]
  cases arms.mapM (fun arm => do return (← arm.1.toCore? types, arm.2)) with
  | some core => exact Iff.rfl
  | none =>
      have hnames :
          exprNames (tagPtrEqCore ptrTag value) ++
            (arms.map fun arm => (arm.1, tagPtrEqCore ptrTag arm.2)).flatMap
              (fun arm => arm.1.bindingNames ++ exprNames arm.2) =
          exprNames value ++ arms.flatMap (fun arm => arm.1.bindingNames ++ exprNames arm.2) := by
        rw [exprNames_tagPtrEqCore, List.flatMap_map]
        congr 1
        apply List.flatMap_congr
        intro arm _
        simp [exprNames_tagPtrEqCore]
      simp only [hnames]
      exact ArmsSafe_tagPtrEqCore ptrTag types _ _ arms 1

end PatternLowering

/-! ### Exact Lowering Completeness (`lowering_complete_exact`) -/

open SourceSemantics PatternLowering in
/-- Expression lowering preserves exact-address native evaluation with function
calls left as premises, with zero `ptrEqFree` restriction. -/
theorem lowering_complete_exact [Field F] [DecidableEq F]
    {source : SourceSemantics.World F} {core : Engine.World F} {calls : CallRelation F}
    (typed : core.typed = source.typed)
    (evaluated : OpenSource.ExactEvalExpr source calls types locals expr before result after)
    (safe : expr.lowerSafe types) :
    OpenCore.ExactEvalExpr core calls locals (expr.lower types) before result after := by
  induction evaluated using OpenSource.ExactEvalExpr.rec
    (motive_2 := fun types locals exprs before values after _ =>
      (∀ e ∈ exprs, e.lowerSafe types) →
        OpenCore.ExactEvalArgs core calls locals (exprs.map (Expr.lower types)) before values after)
    (motive_3 := fun _ _ _ _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ _ _ _ => True) with
  | block | blockExit => simp [Expr.lowerSafe] at safe
  | literal => simpa only [Expr.lower] using (OpenCore.ExactEvalExpr.literal (world := core) (calls := calls))
  | var found => rw [Expr.lower]; exact OpenCore.ExactEvalExpr.var found
  | global => simp [Expr.lowerSafe] at safe
  | tuple _ ih | array _ ih =>
      rw [Expr.lower]
      exact OpenCore.ExactEvalExpr.tuple (ih (by simpa only [Expr.lowerSafe] using safe))
  | @«repeat» types locals expr before input after length _ ih =>
      have harg := ih (by simpa only [Expr.lowerSafe] using safe)
      rw [Expr.lower]
      let e := expr.lower types
      let target := ArrayLowering.repeatValue e length
      let ptrTag := freshPtrTag (coreCalls target ++ coreCalls e)
      have hnot := freshPtrTag_not_mem (coreCalls target ++ coreCalls e)
      simp only [List.mem_append, not_or] at hnot
      rw [OpenCore.exact_iff_tagged hnot.1, repeatValue_tagPtrEqCore]
      exact ArrayLowering.repeatValue_iff.mpr
        ⟨input, (OpenCore.exact_iff_tagged hnot.2).mp harg, rfl⟩
  | index _ projected ih | project _ projected ih =>
      rw [Expr.lower]
      exact OpenCore.ExactEvalExpr.project (ih (by simpa only [Expr.lowerSafe] using safe)) projected
  | @slice types locals expr before input after start stop result _ sliced ih =>
      cases stop with
      | none => simp [Expr.lowerSafe] at safe
      | some stop =>
          rw [Expr.lowerSafe] at safe
          obtain ⟨values, projected, rfl⟩ := ArrayLowering.projects_of_source_slice sliced
          have harg := ih safe.2
          rw [Expr.lower]
          let e := expr.lower types
          let target := ArrayLowering.sliceValue e start stop
          let ptrTag := freshPtrTag (coreCalls target ++ coreCalls e)
          have hnot := freshPtrTag_not_mem (coreCalls target ++ coreCalls e)
          simp only [List.mem_append, not_or] at hnot
          rw [OpenCore.exact_iff_tagged hnot.1, sliceValue_tagPtrEqCore]
          exact ArrayLowering.sliceValue_iff.mpr
            ⟨input, values, (OpenCore.exact_iff_tagged hnot.2).mp harg, projected, rfl⟩
  | @builtin types locals exprs before values after op result _ applied ih =>
      have hitems := ih (by simpa only [Expr.lowerSafe] using safe)
      rw [Expr.lower]
      cases op with
      | assertEq message =>
          cases values with
          | nil => simp [Builtin.evalExact, Builtin.apply] at applied
          | cons left rest =>
              cases rest with
              | nil => simp [Builtin.evalExact, Builtin.apply] at applied
              | cons right rest =>
                  cases rest with
                  | cons => simp [Builtin.evalExact, Builtin.apply] at applied
                  | nil =>
                      exact .letValue (bindings := [("$assertLeft", left), ("$assertRight", right)])
                        (.tuple hitems) (by simp [Aiur.Pattern.bindings, Aiur.Pattern.bindingsList])
                        (.assertEq (.var (by simp)) (.var (by simp)) applied)
      | ascribe type =>
          cases values with
          | nil => simp [Builtin.evalExact, Builtin.apply] at applied
          | cons value rest =>
              cases rest with
              | cons => simp [Builtin.evalExact, Builtin.apply] at applied
              | nil =>
                  simp only [Builtin.evalExact, Builtin.apply, Except.ok.injEq] at applied
                  subst result
                  exact .letValue (bindings := [("$annotation", value)]) (.tuple hitems)
                    (by simp [Aiur.Pattern.bindings, Aiur.Pattern.bindingsList]) (.var (by simp))
      | debug message =>
          simp only [Builtin.evalExact, Builtin.apply, Except.ok.injEq] at applied
          subst result
          exact .letValue (bindings := []) (.tuple hitems) (by simp [Aiur.Pattern.bindings]) (.tuple .nil)
      | ptrEq =>
          cases values with
          | nil => exact False.elim applied
          | cons left rest =>
              cases left with
              | field _ | tuple _ | construct _ _ _ => exact False.elim applied
              | ptr target₁ a₁ =>
                  cases rest with
                  | nil => exact False.elim applied
                  | cons right rest =>
                      cases right with
                      | field _ | tuple _ | construct _ _ _ => exact False.elim applied
                      | ptr target₂ a₂ =>
                          cases rest with
                          | cons _ _ => exact False.elim applied
                          | nil =>
                              obtain ⟨rfl, h1, h2, rfl⟩ := applied
                              exact .letValue
                                (bindings := [("$ptrEqLeft", .ptr target₁ a₁), ("$ptrEqRight", .ptr target₁ a₂)])
                                (.tuple hitems) (by simp [Aiur.Pattern.bindings, Aiur.Pattern.bindingsList])
                                (.ptrEq (target := target₁) (.var (by simp)) (.var (by simp)) h1 h2)
  | @update types locals exprs before values after paths result _ updated ih =>
      have hitems := ih (by simpa only [Expr.lowerSafe] using safe)
      rw [Expr.lower]
      let es := exprs.map (Expr.lower types)
      let target := UpdateLowering.expression types paths es
      let ptrTag := freshPtrTag (coreCalls target ++ es.flatMap coreCalls)
      have hnot := freshPtrTag_not_mem (coreCalls target ++ es.flatMap coreCalls)
      simp only [List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at hnot
      rw [OpenCore.exact_iff_tagged hnot.1, update_tagPtrEqCore]
      exact UpdateLowering.expression_iff.mpr
        ⟨values, (OpenCore.exactArgs_iff_tagged hnot.2).mp hitems, updated⟩
  | @record types locals exprs before values after head _ ih =>
      have hitems := ih (by simpa only [Expr.lowerSafe] using safe)
      rw [Expr.lower]
      let es := exprs.map (Expr.lower types)
      let target := StructLowering.record types head es
      let ptrTag := freshPtrTag (coreCalls target ++ es.flatMap coreCalls)
      have hnot := freshPtrTag_not_mem (coreCalls target ++ es.flatMap coreCalls)
      simp only [List.mem_append, List.mem_flatMap, not_or, not_exists, not_and] at hnot
      rw [OpenCore.exact_iff_tagged hnot.1, record_tagPtrEqCore]
      exact StructLowering.record_iff.mpr
        ⟨values, (OpenCore.exactArgs_iff_tagged hnot.2).mp hitems, rfl⟩
  | @member types locals expr before input after field result _ projected ih =>
      rw [Expr.lowerSafe] at safe
      have harg := ih safe.1
      rw [Expr.lower]
      let e := expr.lower types
      let target := StructLowering.member types e field
      let ptrTag := freshPtrTag (coreCalls target ++ coreCalls e)
      have hnot := freshPtrTag_not_mem (coreCalls target ++ coreCalls e)
      simp only [List.mem_append, not_or] at hnot
      rw [OpenCore.exact_iff_tagged hnot.1, member_tagPtrEqCore]
      exact (StructLowering.member_iff safe.2).mpr
        ⟨input, (OpenCore.exact_iff_tagged hnot.2).mp harg, projected⟩
  | construct _ ih =>
      rw [Expr.lower]
      exact OpenCore.ExactEvalExpr.construct (ih (by simpa only [Expr.lowerSafe] using safe))
  | constructAs _ ih =>
      rw [Expr.lower]
      exact OpenCore.ExactEvalExpr.construct (ih (by simpa only [Expr.lowerSafe] using safe))
  | @letValue types locals expr before input middle pattern bindings rest result after _ matched _ valueIH bodyIH =>
      rw [Expr.lowerSafe] at safe
      obtain ⟨valueSafe, bodySafe, patternSafe⟩ := safe
      have hv := valueIH valueSafe
      have hb := bodyIH bodySafe
      rw [Expr.lower]
      let v := expr.lower types
      let b := rest.lower types
      let target := lowerLet types pattern v b
      let ptrTag := freshPtrTag (coreCalls target ++ coreCalls v ++ coreCalls b)
      have hnot := freshPtrTag_not_mem (coreCalls target ++ coreCalls v ++ coreCalls b)
      simp only [List.mem_append, not_or] at hnot
      rw [OpenCore.exact_iff_tagged hnot.1.1, lowerLet_tagPtrEqCore]
      have hsafeTag := (LetSafe_tagPtrEqCore ptrTag types pattern v b).mpr patternSafe
      exact (lowerLet_open_iff types pattern (tagPtrEqCore ptrTag v) (tagPtrEqCore ptrTag b)
        hsafeTag source.constant source.constDepth locals before after result).mpr
        ⟨input, middle, bindings, (OpenCore.exact_iff_tagged hnot.1.2).mp hv, matched,
          (OpenCore.exact_iff_tagged hnot.2).mp hb⟩
  | store _ ih => rw [Expr.lower]; exact OpenCore.ExactEvalExpr.store (ih (by simpa only [Expr.lowerSafe] using safe))
  | load _ loaded ih => rw [Expr.lower]; exact OpenCore.ExactEvalExpr.load (ih (by simpa only [Expr.lowerSafe] using safe)) loaded
  | hint _ formed ih =>
      rw [Expr.lower]
      exact OpenCore.ExactEvalExpr.hint (ih (by simpa only [Expr.lowerSafe] using safe)) (by rw [typed]; exact formed)
  | neg _ operation ih => rw [Expr.lower]; exact OpenCore.ExactEvalExpr.neg (ih (by simpa only [Expr.lowerSafe] using safe)) operation
  | binary _ _ operation leftIH rightIH =>
      rw [Expr.lowerSafe] at safe
      rw [Expr.lower]
      exact OpenCore.ExactEvalExpr.binary (leftIH safe.1) (rightIH safe.2) operation
  | call _ callee argsIH =>
      rw [Expr.lower]
      exact OpenCore.ExactEvalExpr.call (argsIH (by simpa only [Expr.lowerSafe] using safe)) callee
  | @matchValue types locals expr before input middle arms bindings body result after _ selected _ valueIH bodyIH =>
      rw [Expr.lowerSafe] at safe
      obtain ⟨valueSafe, armsSafe, patternSafe⟩ := safe
      have chosen : choose source.constant source.constDepth types middle input arms = .ok (some (bindings, body)) := by
        rw [choose_source]; exact selected
      obtain ⟨pat, member⟩ := choose_member chosen
      have hv := valueIH valueSafe
      have hb := bodyIH (armsSafe _ member)
      rw [Expr.lower]
      let v := expr.lower types
      let loweredArms := arms.map fun arm => (arm.1, arm.2.lower types)
      let b := body.lower types
      let target := lowerMatch types v loweredArms
      let ptrTag := freshPtrTag (coreCalls target ++ coreCalls v ++ coreCalls b)
      have hnot := freshPtrTag_not_mem (coreCalls target ++ coreCalls v ++ coreCalls b)
      simp only [List.mem_append, not_or] at hnot
      rw [OpenCore.exact_iff_tagged hnot.1.1, lowerMatch_tagPtrEqCore]
      have hsafeTag := (MatchSafe_tagPtrEqCore ptrTag types v loweredArms).mpr patternSafe
      apply (lowerMatch_open_iff types (tagPtrEqCore ptrTag v)
        (loweredArms.map fun arm => (arm.1, tagPtrEqCore ptrTag arm.2))
        hsafeTag source.constant source.constDepth locals before after result).mpr
      refine ⟨input, middle, bindings, tagPtrEqCore ptrTag b,
        (OpenCore.exact_iff_tagged hnot.1.2).mp hv, ?_, (OpenCore.exact_iff_tagged hnot.2).mp hb⟩
      rw [choose_map, choose_map, chosen]
      rfl
  | nil => exact .nil
  | cons _ _ headIH tailIH =>
      rename_i safe
      exact .cons (headIH (safe _ (by simp))) (tailIH (fun e he => safe e (by simp [he])))
  | _ => trivial

/-! ## 4. Specialized Native Exact Completeness -/

theorem Specialized.prepare_complete_exact [Field F] [DecidableEq F] {s : Source F}
    (q : Specialized s entries) (reachable : name ∈ callableNames q.program)
    (prepared : s.world.prepare name args = .ok (types, locals, expr))
    (evaluated : OpenSource.ExactEvalExpr s.world (Engine.ExactEvalFn s.coreWorld)
      types locals expr before result after ∨
      OpenSource.ExactEvalExit s.world (Engine.ExactEvalFn s.coreWorld)
        types locals expr before .function result after) :
    Engine.ExactEvalFn s.coreWorld name args before result after := by
  cases compiled : s.compilerFunction? name with
  | none =>
      have sourceAbsent : s.program.sourceFunction? name = none := by
        have ready := q.loweringReady name reachable
        cases found : s.program.sourceFunction? name with
        | none => rfl
        | some _ => simp [found, compiled] at ready
      simp only [Source.world, sourceWorld, sourceAbsent, except_bind_ok, except_pure_ok,
        Prod.mk.injEq] at prepared
      obtain ⟨value, found, rfl, rfl, rfl⟩ := prepared
      have evaluated : OpenSource.ExactEvalExpr s.world (Engine.ExactEvalFn s.coreWorld) [] []
          (constantExpr value) before result after := by
        rcases evaluated with normal | abrupt
        · exact normal
        · exact (abrupt.toEvalExit.hasControl (constantExpr_closed value).noControl).elim
      have lowered := lowering_complete_exact (core := s.coreWorld) rfl evaluated (constantExpr_safe value)
      rw [constantExpr_lower] at lowered
      exact .intro (by simp [Source.coreWorld, compiled, found, bind, Except.bind, pure, Except.pure]) lowered.close
  | some core =>
      obtain ⟨source, preparedBody, body, found, expanded, control, safe, params, bodyEq⟩ :=
        Source.compilerFunction_spec compiled
      have prepared : source.prepare s.program.enum? args = .ok (types, locals, expr) := by
        simpa only [Source.world, sourceWorld, found] using prepared
      obtain ⟨argTypes, formed, rfl, rfl, rfl⟩ := SourceFunction.prepare_iff.mp prepared
      have expandedEval : OpenSource.ExactEvalExpr s.world (Engine.ExactEvalFn s.coreWorld) []
          ((source.params.map Prod.fst).zip args) preparedBody before result after ∨
          OpenSource.ExactEvalExit s.world (Engine.ExactEvalFn s.coreWorld) []
          ((source.params.map Prod.fst).zip args) preparedBody before .function result after := by
        rcases evaluated with normal | abrupt
        · exact .inl ((SourceSemantics.expression_preparation_open_exact_iff s.program s.world
            (fun _ _ => rfl) rfl _ _ _ expanded _ _ _ _).mp normal)
        · exact .inr ((SourceSemantics.exit_preparation_open_exact_iff s.program s.world
            (fun _ _ => rfl) rfl _ _ _ expanded _ _ _ _ _).mp abrupt)
      have controlEval := (ControlLower.function_correct_exact control).mpr expandedEval
      have lowered := lowering_complete_exact (core := s.coreWorld) rfl controlEval safe
      rw [← bodyEq] at lowered
      refine .intro (locals := (source.params.map Prod.fst).zip args) (expr := core.body) ?_ lowered.close
      simp only [Source.coreWorld, compiled, prepareFunction, params, argTypes, formed, and_self, ↓reduceIte]

/-- Every finite exact-address evaluation of the generic source has an exact-address
evaluation in the compiled engine with the identical value and allocation heap,
with zero `ptrEqFree` restriction. -/
theorem Specialized.native_complete_exact [Field F] [DecidableEq F] {s : Source F}
    (q : Specialized s entries) (reachable : name ∈ callableNames q.program)
    (evaluated : SourceSemantics.ExactEvalFn s.world name args before result after) :
    Engine.ExactEvalFn s.coreWorld name args before result after := by
  apply evaluated.openCalls q.sourceAgreement.closed
    (fun n hn args ts ls e b v a prep ev => q.prepare_complete_exact hn prep ev) reachable

/-- Exact-address equivalence between the lowered engine and the concrete core program. -/
theorem Specialized.coreEvalFn_exact_iff [Field F] [DecidableEq F] {s : Source F} {entries : List String}
    (q : Specialized s entries) (reachable : name ∈ callableNames q.program) :
    Engine.ExactEvalFn s.coreWorld name args before result after ↔
      Aiur.ExactEvalFn q.program name args before result after :=
  q.coreExactEvalFn_iff reachable

/-- Every finite exact-address evaluation of the generic source yields an exact-address
core evaluation `Aiur.ExactEvalFn` in the specialized concrete program, with zero
`ptrEqFree` restriction. -/
theorem Specialized.native_core_complete_exact [Field F] [DecidableEq F] {s : Source F}
    (q : Specialized s entries) (reachable : name ∈ callableNames q.program)
    (evaluated : SourceSemantics.ExactEvalFn s.world name args before result after) :
    Aiur.ExactEvalFn q.program name args before result after :=
  (q.coreEvalFn_exact_iff reachable).mp (q.native_complete_exact reachable evaluated)

/-! ## 5. Axiom Pins -/

/-- info: 'Aiur.Generic.lowering_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Generic.lowering_complete_exact

/-- info: 'Aiur.Generic.Specialized.native_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Generic.Specialized.native_complete_exact

/-- info: 'Aiur.Generic.Specialized.coreEvalFn_exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Generic.Specialized.coreEvalFn_exact_iff

/-- info: 'Aiur.Generic.Specialized.native_core_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Generic.Specialized.native_core_complete_exact

end Aiur.Generic
