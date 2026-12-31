import Aiur.Generic.ControlEvalSpec
import Aiur.Generic.SourceCallInduction
import Aiur.Generic.Simulation
import Aiur.Generic.CoreRuntime
import Aiur.Modules.Correctness

/-!
# Exact `ptr_eq` Semantics for Generic Source, Open Source, Open Core, and Engine

The standard relational semantics (`SourceSemantics.EvalExpr`, `OpenSource.EvalExpr`,
`OpenCore.EvalExpr`, `Engine.EvalExpr`) allow nondeterministic `ptr_eq` outcomes
returning `1` only when values are `HeapValueEq` (needed for soundness against
deduplicated ROMs).

This module defines the exact-address counterparts where every `ptr_eq` step returns
`1` iff the two in-bounds heap addresses are literally equal (`a₁ = a₂`), mirroring
core `Aiur.ExactEvalExpr` / `Aiur.ExactEvalFn` and matching the deterministic
reference evaluators (`Source.run`, `Modules.Prepared.run`, `Engine.evalExprWith`).
-/

namespace Aiur.Generic

/-! ## 1. Exact `Builtin` semantics and `genericPtrEqFree` -/

/-- Exact-address relational semantics for `Builtin.ptrEq`: both arguments must be
in-bounds pointers of the same target type, returning `1` iff their heap addresses
are literally equal. -/
abbrev Builtin.ptrEqExact [Field F] [DecidableEq F] (heap : Heap F)
    (values : List (SourceValue F)) (result : SourceValue F) : Prop :=
  match values with
  | [.ptr target₁ a₁, .ptr target₂ a₂] =>
    target₁ = target₂ ∧ a₁ < heap.length ∧ a₂ < heap.length ∧
    result = .field (if a₁ = a₂ then 1 else 0)
  | _ => False

/-- Exact-address relational semantics for generic builtins. Defined via
`Builtin.rec` so concrete non-`ptrEq` builtins iota-reduce directly to
`op.apply values = .ok result`. -/
abbrev Builtin.evalExact [Field F] [DecidableEq F] (heap : Heap F) (op : Builtin)
    (values : List (SourceValue F)) (result : SourceValue F) : Prop :=
  Builtin.rec (motive := fun _ => Prop)
    (fun t => (Builtin.ascribe t).apply values = .ok result)
    (fun l => (Builtin.debug l).apply values = .ok result)
    (fun a => (Builtin.assertEq a).apply values = .ok result)
    (Builtin.ptrEqExact heap values result)
    op

@[simp] theorem Builtin.evalExact_subst [Field F] [DecidableEq F] (heap : Heap F) (op : Builtin)
    (types) (values : List (SourceValue F)) (result : SourceValue F) :
    (op.subst types).evalExact heap values result ↔ op.evalExact heap values result := by
  cases op <;> rfl

theorem Builtin.evalExact_of_applyWithHeap [Field F] [DecidableEq F] {heap : Heap F} {op : Builtin}
    {values : List (SourceValue F)} {result : SourceValue F}
    (h : op.applyWithHeap heap values = .ok result) :
    op.evalExact heap values result := by
  cases op with
  | ascribe _ | debug _ | assertEq _ => exact h
  | ptrEq =>
      cases values with
      | nil => simp [Builtin.applyWithHeap] at h
      | cons lv rest =>
          cases rest with
          | nil => simp [Builtin.applyWithHeap] at h
          | cons rv rest =>
              cases rest with
              | cons _ _ => simp [Builtin.applyWithHeap] at h
              | nil =>
                  simp only [Builtin.applyWithHeap] at h
                  obtain ⟨target, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := evalPtrEq_ok.mp h
                  exact ⟨rfl, h1, h2, rfl⟩

theorem Builtin.evalExact.toEval [Field F] [DecidableEq F] {heap : Heap F} {op : Builtin}
    {values : List (SourceValue F)} {result : SourceValue F}
    (h : op.evalExact heap values result) :
    op.eval heap values result := by
  cases op with
  | ascribe _ | debug _ | assertEq _ => exact h
  | ptrEq =>
      cases values with
      | nil => exact False.elim h
      | cons lv rest =>
          cases lv with
          | field _ | tuple _ | construct _ _ _ => exact False.elim h
          | ptr target₁ a₁ =>
              cases rest with
              | nil => exact False.elim h
              | cons rv rest =>
                  cases rv with
                  | field _ | tuple _ | construct _ _ _ => exact False.elim h
                  | ptr target₂ a₂ =>
                      cases rest with
                      | cons _ _ => exact False.elim h
                      | nil =>
                          obtain ⟨hT, h1, h2, hres⟩ := h
                          refine ⟨hT, h1, h2, decide (a₁ = a₂), ?_, fun heq => ?_⟩
                          · by_cases hEq : a₁ = a₂ <;> simp [hEq, hres]
                          · have hEq := of_decide_eq_true heq
                            subst hEq
                            exact .refl _

/-- Syntactic check that a generic expression contains no `Builtin.ptrEq` occurrence. -/
def Expr.genericPtrEqFree : Generic.Expr α → Bool
  | .literal _ | .var _ | .global _ _ => true
  | .builtin op xs =>
      match op with
      | .ptrEq => false
      | .ascribe _ | .debug _ | .assertEq _ => (xs.map Expr.genericPtrEqFree).all id
  | .update _ xs | .record _ xs | .tuple xs | .array xs
  | .construct _ _ _ xs | .constructAs _ _ _ xs | .call _ _ xs =>
      (xs.map Expr.genericPtrEqFree).all id
  | .member x _ | .control _ x | .project x _ | .index x _ | .slice x _ _
  | .repeat x _ | .store x | .load x | .hint _ x _ | .neg x =>
      x.genericPtrEqFree
  | .letValue _ x b | .binary _ x b =>
      x.genericPtrEqFree && b.genericPtrEqFree
  | .matchValue x arms =>
      x.genericPtrEqFree && (arms.map fun a => a.2.genericPtrEqFree).all id
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

private theorem mapM_forall_exact {xs : List A} {ys : List B} {f : A → Except E B} {P : B → Prop}
    (mapped : xs.mapM f = .ok ys)
    (good : ∀ x ∈ xs, ∀ y, f x = .ok y → P y) : ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil => simp at mapped; subst ys; simp
  | cons x xs ih =>
      simp only [List.mapM_cons, except_bind_ok, except_pure_ok] at mapped
      obtain ⟨y, hy, rest, hr, rfl⟩ := mapped
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact good x (by simp) _ hy
      · exact ih hr (fun x hx => good x (by simp [hx])) z hz

/-- Constant templates converted via `Consts.toExpr` never contain `Builtin.ptrEq`. -/
theorem genericPtrEqFree_toExpr (pattern : Pattern α) {expr : Expr α}
    (interpreted : Consts.toExpr pattern = .ok expr) :
    expr.genericPtrEqFree = true := by
  have sub (p : Pattern α) (hsize : sizeOf p < sizeOf pattern) {e : Expr α}
      (h : Consts.toExpr p = .ok e) : e.genericPtrEqFree = true :=
    genericPtrEqFree_toExpr p h
  have children (ps : List (Pattern α)) (smaller : ∀ p ∈ ps, sizeOf p < sizeOf pattern)
      (es : List (Expr α)) (mapped : ps.mapM Consts.toExpr = .ok es) :
      ∀ e ∈ es, e.genericPtrEqFree = true :=
    mapM_forall_exact mapped (fun p hp _ h => sub p (smaller p hp) h)
  cases pattern with
  | literal | global =>
      simp only [Consts.toExpr, except_pure_ok] at interpreted
      subst expr
      simp only [Expr.genericPtrEqFree]
  | wildcard | bind | orElse => simp [Consts.toExpr] at interpreted
  | load p =>
      simp only [Consts.toExpr, except_bind_ok, except_pure_ok] at interpreted
      obtain ⟨e, he, rfl⟩ := interpreted
      simpa only [Expr.genericPtrEqFree] using sub p (by simp_wf) he
  | «repeat» p n =>
      simp only [Consts.toExpr, except_bind_ok, except_pure_ok] at interpreted
      obtain ⟨e, he, rfl⟩ := interpreted
      simpa only [Expr.genericPtrEqFree] using sub p (by simp_wf; omega) he
  | record _ ps | tuple ps | array ps | constructAs _ _ _ ps =>
      simp only [Consts.toExpr, except_bind_ok, except_pure_ok] at interpreted
      obtain ⟨es, mapped, rfl⟩ := interpreted
      simp only [Expr.genericPtrEqFree, List.all_map, List.all_eq_true, Function.comp_def, id_eq]
      exact children ps (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega) es mapped
  | construct t c ps =>
      cases t <;> simp only [Consts.toExpr] at interpreted
      all_goals try contradiction
      simp only [except_bind_ok, except_pure_ok] at interpreted
      obtain ⟨es, mapped, rfl⟩ := interpreted
      simp only [Expr.genericPtrEqFree, List.all_map, List.all_eq_true, Function.comp_def, id_eq]
      exact children ps (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega) es mapped
termination_by sizeOf pattern
decreasing_by
  exact hsize

/-! ## 2. Closed Source Exact Semantics (`Aiur.Generic.SourceSemantics`) -/

namespace SourceSemantics

mutual
  inductive ExactEvalExpr [Field F] [DecidableEq F] (world : World F) :
      Types → Environment F Nat → Expr F → Heap F → SourceValue F → Heap F → Prop where
    | block (body : ExactEvalExpr world types locals expr before result after) :
        ExactEvalExpr world types locals (.control (.block label) expr) before result after
    | blockExit (body : ExactEvalExit world types locals expr before (.block label) result after) :
        ExactEvalExpr world types locals (.control (.block label) expr) before result after
    | literal : ExactEvalExpr world types locals (.literal value) heap (.field value) heap
    | var (lookup : locals.find? (·.1 == name) = some (name, value)) :
        ExactEvalExpr world types locals (.var name) heap value heap
    | global
        (lookup : world.constant name (type.subst types) = .ok pattern)
        (interpreted : Consts.toExpr pattern = .ok body)
        (value : ExactEvalExpr world [] [] body before result after) :
        ExactEvalExpr world types locals (.global name (some type)) before result after
    | tuple (items : ExactEvalArgs world types locals exprs before values after) :
        ExactEvalExpr world types locals (.tuple exprs) before (.tuple values) after
    | array (items : ExactEvalArgs world types locals exprs before values after) :
        ExactEvalExpr world types locals (.array exprs) before (.tuple values) after
    | «repeat» (value : ExactEvalExpr world types locals expr before input after) :
        ExactEvalExpr world types locals (.repeat expr length) before (.tuple (List.replicate length input)) after
    | index (value : ExactEvalExpr world types locals expr before input after)
        (projected : projectValue input index = .ok result) :
        ExactEvalExpr world types locals (.index expr index) before result after
    | slice (value : ExactEvalExpr world types locals expr before input after)
        (sliced : sliceValue input start stop = .ok result) :
        ExactEvalExpr world types locals (.slice expr start stop) before result after
    | builtin (items : ExactEvalArgs world types locals exprs before values after)
        (applied : Builtin.evalExact after operation values result) :
        ExactEvalExpr world types locals (.builtin operation exprs) before result after
    | update (items : ExactEvalArgs world types locals exprs before values after)
        (updated : Update.value types paths values = .ok result) :
        ExactEvalExpr world types locals (.update paths exprs) before result after
    | record (items : ExactEvalArgs world types locals exprs before values after) :
        ExactEvalExpr world types locals (.record head exprs) before
          (.construct (constructorName types head.type) structConstructor (head.order values (.tuple []))) after
    | member (value : ExactEvalExpr world types locals expr before input after)
        (projected : memberValue types field input = .ok result) :
        ExactEvalExpr world types locals (.member expr field) before result after
    | construct (items : ExactEvalArgs world types locals exprs before values after) :
        ExactEvalExpr world types locals (.construct name args ctor exprs) before
          (.construct (instanceName types name args) ctor values) after
    | constructAs (items : ExactEvalArgs world types locals exprs before values after) :
        ExactEvalExpr world types locals (.constructAs params t ctor exprs) before
          (.construct (constructorName types t) ctor values) after
    | project (value : ExactEvalExpr world types locals expr before input after)
        (projected : projectValue input index = .ok result) :
        ExactEvalExpr world types locals (.project expr index) before result after
    | letValue (value : ExactEvalExpr world types locals expr before input middle)
        (matched : world.matchPattern types middle pattern input = .ok (some bindings))
        (body : ExactEvalExpr world types (bindings ++ locals) rest middle result after) :
        ExactEvalExpr world types locals (.letValue pattern expr rest) before result after
    | store (value : ExactEvalExpr world types locals expr before input middle) :
        ExactEvalExpr world types locals (.store expr) before (.ptr input.type middle.length) (middle ++ [input])
    | load (pointer : ExactEvalExpr world types locals expr before input after)
        (loaded : loadValue after input = .ok result) :
        ExactEvalExpr world types locals (.load expr) before result after
    | hint (key : ExactEvalExpr world types locals expr before input after)
        {value : Constant F} (typed : world.typed (t.subst types).toCore value = true) :
        ExactEvalExpr world types locals (.hint t expr channel) before value.toValue after
    | neg (value : ExactEvalExpr world types locals expr before input after)
        (operation : evalNeg input = .ok result) :
        ExactEvalExpr world types locals (.neg expr) before result after
    | binary (left : ExactEvalExpr world types locals lhs before x middle)
        (right : ExactEvalExpr world types locals rhs middle y after)
        (operation : evalBinOp op x y = .ok result) :
        ExactEvalExpr world types locals (.binary op lhs rhs) before result after
    | call (arguments : ExactEvalArgs world types locals args before values middle)
        (callee : ExactEvalFn world (instanceName types name typeArgs) values middle result after) :
        ExactEvalExpr world types locals (.call name typeArgs args) before result after
    | matchValue (value : ExactEvalExpr world types locals expr before input middle)
        (selected : selectArm world types middle input arms = .ok (some (bindings, body)))
        (branch : ExactEvalExpr world types (bindings ++ locals) body middle result after) :
        ExactEvalExpr world types locals (.matchValue expr arms) before result after

  inductive ExactEvalArgs [Field F] [DecidableEq F] (world : World F) :
      Types → Environment F Nat → List (Expr F) → Heap F → List (SourceValue F) → Heap F → Prop where
    | nil : ExactEvalArgs world types locals [] heap [] heap
    | cons (head : ExactEvalExpr world types locals expr before value middle)
        (tail : ExactEvalArgs world types locals exprs middle values after) :
        ExactEvalArgs world types locals (expr :: exprs) before (value :: values) after

  inductive ExactEvalFn [Field F] [DecidableEq F] (world : World F) :
      String → List (SourceValue F) → Heap F → SourceValue F → Heap F → Prop where
    | intro (prepared : world.prepare name args = .ok (types, locals, expr))
        (body : ExactEvalExpr world types locals expr before result after) :
        ExactEvalFn world name args before result after
    | returned (prepared : world.prepare name args = .ok (types, locals, expr))
        (body : ExactEvalExit world types locals expr before .function result after) :
        ExactEvalFn world name args before result after

  inductive ExactEvalExit [Field F] [DecidableEq F] (world : World F) :
      Types → Environment F Nat → Expr F → Heap F → ExitTarget → SourceValue F → Heap F → Prop where
    | exit (value : ExactEvalExpr world types locals expr before result after) :
        ExactEvalExit world types locals (.control (.exit target) expr) before target result after
    | exitPayload (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.control (.exit outer) expr) before target result after
    | fromBlock (different : target ≠ .block label)
        (body : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.control (.block label) expr) before target result after
    | fromGlobal (lookup : world.constant name (type.subst types) = .ok pattern)
        (interpreted : Consts.toExpr pattern = .ok body)
        (value : ExactEvalExit world [] [] body before target result after) :
        ExactEvalExit world types locals (.global name (some type)) before target result after
    | fromTuple (items : ExactEvalArgsExit world types locals exprs before target result after) :
        ExactEvalExit world types locals (.tuple exprs) before target result after
    | fromArray (items : ExactEvalArgsExit world types locals exprs before target result after) :
        ExactEvalExit world types locals (.array exprs) before target result after
    | fromRepeat (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.repeat expr length) before target result after
    | fromIndex (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.index expr index) before target result after
    | fromSlice (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.slice expr start stop) before target result after
    | fromBuiltin (items : ExactEvalArgsExit world types locals exprs before target result after) :
        ExactEvalExit world types locals (.builtin operation exprs) before target result after
    | fromUpdate (items : ExactEvalArgsExit world types locals exprs before target result after) :
        ExactEvalExit world types locals (.update paths exprs) before target result after
    | fromRecord (items : ExactEvalArgsExit world types locals exprs before target result after) :
        ExactEvalExit world types locals (.record head exprs) before target result after
    | fromMember (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.member expr field) before target result after
    | fromConstruct (items : ExactEvalArgsExit world types locals exprs before target result after) :
        ExactEvalExit world types locals (.construct name args ctor exprs) before target result after
    | fromConstructAs (items : ExactEvalArgsExit world types locals exprs before target result after) :
        ExactEvalExit world types locals (.constructAs params t ctor exprs) before target result after
    | fromProject (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.project expr index) before target result after
    | fromLetValue (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.letValue pattern expr rest) before target result after
    | letBody (value : ExactEvalExpr world types locals expr before input middle)
        (matched : world.matchPattern types middle pattern input = .ok (some bindings))
        (body : ExactEvalExit world types (bindings ++ locals) rest middle target result after) :
        ExactEvalExit world types locals (.letValue pattern expr rest) before target result after
    | fromStore (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.store expr) before target result after
    | fromLoad (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.load expr) before target result after
    | fromHint (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.hint t expr channel) before target result after
    | fromNeg (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.neg expr) before target result after
    | binaryLeft (value : ExactEvalExit world types locals left before target result after) :
        ExactEvalExit world types locals (.binary op left right) before target result after
    | binaryRight (left : ExactEvalExpr world types locals lhs before input middle)
        (right : ExactEvalExit world types locals rhs middle target result after) :
        ExactEvalExit world types locals (.binary op lhs rhs) before target result after
    | fromCall (arguments : ExactEvalArgsExit world types locals args before target result after) :
        ExactEvalExit world types locals (.call name typeArgs args) before target result after
    | fromMatchValue (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalExit world types locals (.matchValue expr arms) before target result after
    | matchBody (value : ExactEvalExpr world types locals expr before input middle)
        (selected : selectArm world types middle input arms = .ok (some (bindings, body)))
        (branch : ExactEvalExit world types (bindings ++ locals) body middle target result after) :
        ExactEvalExit world types locals (.matchValue expr arms) before target result after

  inductive ExactEvalArgsExit [Field F] [DecidableEq F] (world : World F) :
      Types → Environment F Nat → List (Expr F) → Heap F → ExitTarget → SourceValue F → Heap F → Prop where
    | head (value : ExactEvalExit world types locals expr before target result after) :
        ExactEvalArgsExit world types locals (expr :: rest) before target result after
    | tail (head : ExactEvalExpr world types locals expr before value middle)
        (tail : ExactEvalArgsExit world types locals rest middle target result after) :
        ExactEvalArgsExit world types locals (expr :: rest) before target result after
end

variable {F : Type} [Field F] [DecidableEq F] {world : World F}

theorem ExactEvalExpr.toEvalExpr
    (h : ExactEvalExpr world types locals expr before result after) :
    EvalExpr world types locals expr before result after := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun ts ls es b vs a _ => EvalArgs world ts ls es b vs a)
    (motive_3 := fun n xs b v a _ => EvalFn world n xs b v a)
    (motive_4 := fun ts ls e b target v a _ => EvalExit world ts ls e b target v a)
    (motive_5 := fun ts ls es b target v a _ => EvalArgsExit world ts ls es b target v a)
  all_goals first
    | solve | apply EvalExpr.block; assumption
    | solve | apply EvalExpr.blockExit; assumption
    | solve | apply EvalExpr.builtin; assumption; exact Builtin.evalExact.toEval ‹_›
    | solve | apply EvalFn.intro <;> assumption
    | solve | apply EvalFn.returned <;> assumption
    | solve | apply EvalExit.letBody <;> assumption
    | solve | apply EvalExit.binaryRight <;> assumption
    | solve | apply EvalExit.matchBody <;> assumption
    | solve | apply EvalArgsExit.tail <;> assumption
    | solve | constructor! <;> assumption

theorem ExactEvalExit.toEvalExit
    (h : ExactEvalExit world types locals expr before target result after) :
    EvalExit world types locals expr before target result after := by
  induction h using ExactEvalExit.rec
    (motive_1 := fun ts ls e b v a _ => EvalExpr world ts ls e b v a)
    (motive_2 := fun ts ls es b vs a _ => EvalArgs world ts ls es b vs a)
    (motive_3 := fun n xs b v a _ => EvalFn world n xs b v a)
    (motive_5 := fun ts ls es b target v a _ => EvalArgsExit world ts ls es b target v a)
  all_goals first
    | solve | apply EvalExpr.block; assumption
    | solve | apply EvalExpr.blockExit; assumption
    | solve | apply EvalExpr.builtin; assumption; exact Builtin.evalExact.toEval ‹_›
    | solve | apply EvalFn.intro <;> assumption
    | solve | apply EvalFn.returned <;> assumption
    | solve | apply EvalExit.letBody <;> assumption
    | solve | apply EvalExit.binaryRight <;> assumption
    | solve | apply EvalExit.matchBody <;> assumption
    | solve | apply EvalArgsExit.tail <;> assumption
    | solve | constructor! <;> assumption

theorem ExactEvalArgs.toEvalArgs :
    ∀ {types locals exprs before values after},
      ExactEvalArgs world types locals exprs before values after →
      EvalArgs world types locals exprs before values after
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons h t => .cons h.toEvalExpr t.toEvalArgs

theorem ExactEvalArgsExit.toEvalArgsExit :
    ∀ {types locals exprs before target result after},
      ExactEvalArgsExit world types locals exprs before target result after →
      EvalArgsExit world types locals exprs before target result after
  | _, _, _, _, _, _, _, .head h => .head h.toEvalExit
  | _, _, _, _, _, _, _, .tail h t => .tail h.toEvalExpr t.toEvalArgsExit

theorem ExactEvalFn.toEvalFn
    (h : ExactEvalFn world name args before result after) :
    EvalFn world name args before result after := by
  cases h with
  | intro prep body => exact .intro prep body.toEvalExpr
  | returned prep body => exact .returned prep body.toEvalExit

omit [Field F] in
theorem selected_genericPtrEqFree {types : Types} {heap : Heap F}
    {input : SourceValue F} {arms : List (Pattern F × Expr F)}
    {bindings : Environment F Nat} {body : Expr F}
    (selected : selectArm world types heap input arms = .ok (some (bindings, body)))
    (safe : ∀ a ∈ arms, a.2.genericPtrEqFree = true) :
    body.genericPtrEqFree = true := by
  induction arms with
  | nil => simp [selectArm] at selected
  | cons a rest ih =>
      rcases a with ⟨p, e⟩
      cases matched : world.matchPattern types heap p input with
      | error err => simp [selectArm, matched, bind, Except.bind] at selected
      | ok bs =>
          cases bs with
          | none =>
              exact ih (by simpa [selectArm, matched, bind, Except.bind, pure, Except.pure] using selected)
                (fun a h => safe a (by simp [h]))
          | some bs =>
              have eq : bs = bindings ∧ e = body := by
                simpa [selectArm, matched, bind, Except.bind, pure, Except.pure] using selected
              obtain ⟨_, rfl⟩ := eq
              exact safe (p, e) (by simp)

mutual
  /-- Every evaluation in a `ptr_eq`-free world lifts to an exact-address evaluation. -/
  theorem ExactEvalExpr.of_evalExpr_ptrEqFree
      (worldFree : ∀ name args ts ls e, world.prepare name args = .ok (ts, ls, e) → e.genericPtrEqFree = true)
      {types : Types} {locals : Environment F Nat} {expr : Expr F}
      {before after : Heap F} {result : SourceValue F} :
      EvalExpr world types locals expr before result after →
      expr.genericPtrEqFree = true →
      ExactEvalExpr world types locals expr before result after
    | .block b, h => .block (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .blockExit b, h => .blockExit (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .literal, _ => .literal
    | .var found, _ => .var found
    | .global lookup interpreted b, _ =>
        .global lookup interpreted (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (genericPtrEqFree_toExpr _ interpreted))
    | .tuple items, h => .tuple (ExactEvalArgs.of_evalArgs_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .array items, h => .array (ExactEvalArgs.of_evalArgs_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .repeat b, h => .repeat (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .index b op, h => .index (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h)) op
    | .slice b op, h => .slice (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h)) op
    | .builtin (operation := op) items applied, h => by
        cases op with
        | ptrEq => simp [Expr.genericPtrEqFree] at h
        | ascribe _ | debug _ | assertEq _ =>
            exact .builtin (ExactEvalArgs.of_evalArgs_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h)) applied
    | .update items op, h => .update (ExactEvalArgs.of_evalArgs_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h)) op
    | .record items, h => .record (ExactEvalArgs.of_evalArgs_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .member b op, h => .member (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h)) op
    | .construct items, h => .construct (ExactEvalArgs.of_evalArgs_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .constructAs items, h => .constructAs (ExactEvalArgs.of_evalArgs_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .project b op, h => .project (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h)) op
    | .letValue b1 matched b2, h => by
        simp only [Expr.genericPtrEqFree, Bool.and_eq_true] at h
        exact .letValue (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b1 h.1) matched (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b2 h.2)
    | .store b, h => .store (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .load b op, h => .load (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h)) op
    | .hint b typed, h => .hint (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h)) typed
    | .neg b op, h => .neg (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h)) op
    | .binary b1 b2 op, h => by
        simp only [Expr.genericPtrEqFree, Bool.and_eq_true] at h
        exact .binary (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b1 h.1) (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b2 h.2) op
    | .call args callee, h =>
        .call (ExactEvalArgs.of_evalArgs_ptrEqFree worldFree args (by simpa [Expr.genericPtrEqFree] using h))
          (ExactEvalFn.of_evalFn_ptrEqFree worldFree callee)
    | .matchValue b1 selected b2, h => by
        simp only [Expr.genericPtrEqFree, Bool.and_eq_true, List.all_map, List.all_eq_true,
          Function.comp_def, id_eq] at h
        exact .matchValue (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b1 h.1) selected
          (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b2 (selected_genericPtrEqFree selected h.2))

  theorem ExactEvalArgs.of_evalArgs_ptrEqFree
      (worldFree : ∀ name args ts ls e, world.prepare name args = .ok (ts, ls, e) → e.genericPtrEqFree = true)
      {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
      {before after : Heap F} {values : List (SourceValue F)} :
      EvalArgs world types locals exprs before values after →
      (∀ e ∈ exprs, e.genericPtrEqFree = true) →
      ExactEvalArgs world types locals exprs before values after
    | .nil, _ => .nil
    | .cons hd tl, h =>
        .cons (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree hd (h _ (by simp)))
          (ExactEvalArgs.of_evalArgs_ptrEqFree worldFree tl (fun e he => h e (by simp [he])))

  theorem ExactEvalFn.of_evalFn_ptrEqFree
      (worldFree : ∀ name args ts ls e, world.prepare name args = .ok (ts, ls, e) → e.genericPtrEqFree = true)
      {name : String} {args : List (SourceValue F)}
      {before after : Heap F} {result : SourceValue F} :
      EvalFn world name args before result after →
      ExactEvalFn world name args before result after
    | .intro prepared body =>
        .intro prepared (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree body (worldFree _ _ _ _ _ prepared))
    | .returned prepared body =>
        .returned prepared (ExactEvalExit.of_evalExit_ptrEqFree worldFree body (worldFree _ _ _ _ _ prepared))

  theorem ExactEvalExit.of_evalExit_ptrEqFree
      (worldFree : ∀ name args ts ls e, world.prepare name args = .ok (ts, ls, e) → e.genericPtrEqFree = true)
      {types : Types} {locals : Environment F Nat} {expr : Expr F}
      {before after : Heap F} {target : ExitTarget} {result : SourceValue F} :
      EvalExit world types locals expr before target result after →
      expr.genericPtrEqFree = true →
      ExactEvalExit world types locals expr before target result after
    | .exit b, h => .exit (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .exitPayload b, h => .exitPayload (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .fromBlock diff b, h => .fromBlock diff (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .fromGlobal lookup interpreted b, _ =>
        .fromGlobal lookup interpreted (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (genericPtrEqFree_toExpr _ interpreted))
    | .fromTuple items, h => .fromTuple (ExactEvalArgsExit.of_evalArgsExit_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .fromArray items, h => .fromArray (ExactEvalArgsExit.of_evalArgsExit_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .fromRepeat b, h => .fromRepeat (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .fromIndex b, h => .fromIndex (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .fromSlice b, h => .fromSlice (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .fromBuiltin (operation := op) items, h => by
        cases op with
        | ptrEq => simp [Expr.genericPtrEqFree] at h
        | ascribe _ | debug _ | assertEq _ =>
            exact .fromBuiltin (ExactEvalArgsExit.of_evalArgsExit_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .fromUpdate items, h => .fromUpdate (ExactEvalArgsExit.of_evalArgsExit_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .fromRecord items, h => .fromRecord (ExactEvalArgsExit.of_evalArgsExit_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .fromMember b, h => .fromMember (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .fromConstruct items, h => .fromConstruct (ExactEvalArgsExit.of_evalArgsExit_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .fromConstructAs items, h => .fromConstructAs (ExactEvalArgsExit.of_evalArgsExit_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .fromProject b, h => .fromProject (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .fromLetValue b, h => by
        simp only [Expr.genericPtrEqFree, Bool.and_eq_true] at h
        exact .fromLetValue (ExactEvalExit.of_evalExit_ptrEqFree worldFree b h.1)
    | .letBody b1 matched b2, h => by
        simp only [Expr.genericPtrEqFree, Bool.and_eq_true] at h
        exact .letBody (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b1 h.1) matched (ExactEvalExit.of_evalExit_ptrEqFree worldFree b2 h.2)
    | .fromStore b, h => .fromStore (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .fromLoad b, h => .fromLoad (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .fromHint b, h => .fromHint (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .fromNeg b, h => .fromNeg (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (by simpa only [Expr.genericPtrEqFree] using h))
    | .binaryLeft b, h => by
        simp only [Expr.genericPtrEqFree, Bool.and_eq_true] at h
        exact .binaryLeft (ExactEvalExit.of_evalExit_ptrEqFree worldFree b h.1)
    | .binaryRight b1 b2, h => by
        simp only [Expr.genericPtrEqFree, Bool.and_eq_true] at h
        exact .binaryRight (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b1 h.1) (ExactEvalExit.of_evalExit_ptrEqFree worldFree b2 h.2)
    | .fromCall items, h => .fromCall (ExactEvalArgsExit.of_evalArgsExit_ptrEqFree worldFree items (by simpa [Expr.genericPtrEqFree] using h))
    | .fromMatchValue b, h => by
        simp only [Expr.genericPtrEqFree, Bool.and_eq_true] at h
        exact .fromMatchValue (ExactEvalExit.of_evalExit_ptrEqFree worldFree b h.1)
    | .matchBody b1 selected b2, h => by
        simp only [Expr.genericPtrEqFree, Bool.and_eq_true, List.all_map, List.all_eq_true,
          Function.comp_def, id_eq] at h
        exact .matchBody (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree b1 h.1) selected
          (ExactEvalExit.of_evalExit_ptrEqFree worldFree b2 (selected_genericPtrEqFree selected h.2))

  theorem ExactEvalArgsExit.of_evalArgsExit_ptrEqFree
      (worldFree : ∀ name args ts ls e, world.prepare name args = .ok (ts, ls, e) → e.genericPtrEqFree = true)
      {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
      {before after : Heap F} {target : ExitTarget} {result : SourceValue F} :
      EvalArgsExit world types locals exprs before target result after →
      (∀ e ∈ exprs, e.genericPtrEqFree = true) →
      ExactEvalArgsExit world types locals exprs before target result after
    | .head b, h => .head (ExactEvalExit.of_evalExit_ptrEqFree worldFree b (h _ (by simp)))
    | .tail hd tl, h =>
        .tail (ExactEvalExpr.of_evalExpr_ptrEqFree worldFree hd (h _ (by simp)))
          (ExactEvalArgsExit.of_evalArgsExit_ptrEqFree worldFree tl (fun e he => h e (by simp [he])))
end

/-! ### Exact control-flow interpreter specification -/

def ExactOutcome.Evaluates (world : World F) (types : Types)
    (locals : Environment F Nat) (expr : Expr F) (before : Heap F) : Outcome F → Heap F → Prop
  | .ok value, after => ExactEvalExpr world types locals expr before value after
  | .error (target, value), after => ExactEvalExit world types locals expr before target value after

def ExactArgsOutcome (world : World F) (types : Types)
    (locals : Environment F Nat) (exprs : List (Expr F)) (before : Heap F) :
    Except (ExitTarget × SourceValue F) (List (SourceValue F)) → Heap F → Prop
  | .ok values, after => ExactEvalArgs world types locals exprs before values after
  | .error (target, value), after => ExactEvalArgsExit world types locals exprs before target value after

private theorem exact_args_spec {types : Types} {hints : HintProvider world}
    {locals : Environment F Nat} {fuel : Nat}
    (sound : ∀ expr before result after,
      (evalOutcomeWith world hints types locals fuel expr).run before = .ok (result, after) →
        ExactOutcome.Evaluates world types locals expr before result after)
    {args : List (Expr F)} {before after : Heap F}
    {outcome : Except (ExitTarget × SourceValue F) (List (SourceValue F))}
    (executed : (args.mapM (evalOutcomeWith world hints types locals fuel)).run before = .ok (outcome, after)) :
    ExactArgsOutcome world types locals args before outcome after := by
  induction args generalizing before outcome with
  | nil =>
      obtain ⟨rfl, rfl⟩ := FlowEvaluation.pure_ok.mp executed
      exact .nil
  | cons head tail ih =>
      rw [List.mapM_cons] at executed
      rcases FlowEvaluation.bind_ok.mp executed with ⟨value, middle, run, rest⟩ | ⟨⟨target, value⟩, run, rfl⟩
      · rcases FlowEvaluation.bind_ok.mp rest with ⟨values, last, tailRun, finished⟩ | ⟨⟨target, result⟩, tailRun, rfl⟩
        · obtain ⟨rfl, rfl⟩ := FlowEvaluation.pure_ok.mp finished
          exact .cons (sound _ _ _ _ run) (ih tailRun)
        · exact .tail (sound _ _ _ _ run) (ih tailRun)
      · exact .head (sound _ _ _ _ run)

/-- Successful source execution yields an exact-address evaluation or exit derivation. -/
theorem evalOutcome_spec_exact {types : Types} {hints : HintProvider world}
    {locals : Environment F Nat} {fuel : Nat} {expr : Expr F}
    {before after : Heap F} {outcome : Outcome F}
    (executed : (evalOutcomeWith world hints types locals fuel expr).run before = .ok (outcome, after)) :
    ExactOutcome.Evaluates world types locals expr before outcome after := by
  induction fuel generalizing types locals expr before outcome after with
  | zero => simp [evalOutcomeWith] at executed
  | succ fuel ih =>
      cases expr with
      | control kind body =>
          cases kind with
          | block label =>
              obtain ⟨inner, run, caught⟩ := catchExit_ok.mp executed
              cases inner with
              | ok value =>
                  simp only [Outcome.catch] at caught
                  subst outcome
                  exact .block (ih run)
              | error exit =>
                  rcases exit with ⟨target, value⟩
                  by_cases same : target = .block label
                  · subst target
                    simp only [Outcome.catch, ↓reduceIte] at caught
                    subst outcome
                    exact .blockExit (ih run)
                  · simp only [Outcome.catch, same, ↓reduceIte] at caught
                    subst outcome
                    exact .fromBlock same (ih run)
          | exit target =>
              rcases FlowEvaluation.bind_ok.mp executed with ⟨value, middle, run, rest⟩ | ⟨⟨other, value⟩, run, rfl⟩
              · obtain ⟨rfl, rfl⟩ := FlowEvaluation.throw_ok.mp rest
                exact .exit (ih run)
              · exact .exitPayload (ih run)
      | literal value =>
          obtain ⟨rfl, rfl⟩ := FlowEvaluation.pure_ok.mp executed
          exact .literal
      | var name =>
          cases found : locals.find? (·.1 == name) with
          | none => simp [evalOutcomeWith, found] at executed
          | some binding =>
              rcases binding with ⟨key, value⟩
              have same : key = name := by simpa using List.find?_some found
              subst key
              simp only [evalOutcomeWith, found] at executed
              obtain ⟨rfl, rfl⟩ := FlowEvaluation.pure_ok.mp executed
              exact .var found
      | builtin paths items =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨values, middle, run, operation⟩ | ⟨⟨target, value⟩, run, rfl⟩
          · change (liftM (paths.applyWithHeap middle values) : FlowEvaluation F _).run middle = .ok (outcome, after) at operation
            obtain ⟨result, op, rfl, rfl⟩ := FlowEvaluation.lift_ok.mp operation
            exact .builtin (exact_args_spec (fun _ _ _ _ h => ih h) run) (Builtin.evalExact_of_applyWithHeap op)
          · exact .fromBuiltin (exact_args_spec (fun _ _ _ _ h => ih h) run)
      | update paths items =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨values, middle, run, operation⟩ | ⟨⟨target, value⟩, run, rfl⟩
          · obtain ⟨result, op, rfl, rfl⟩ := FlowEvaluation.lift_ok.mp operation
            exact .update (exact_args_spec (fun _ _ _ _ h => ih h) run) op
          · exact .fromUpdate (exact_args_spec (fun _ _ _ _ h => ih h) run)
      | record head items | tuple items | array items | construct name args ctor items | constructAs params t ctor items =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨values, middle, run, finished⟩ | ⟨⟨target, value⟩, run, rfl⟩
          · obtain ⟨rfl, rfl⟩ := FlowEvaluation.pure_ok.mp finished
            have args := exact_args_spec (fun _ _ _ _ h => ih h) run
            first | exact .record args | exact .tuple args | exact .array args | exact .construct args | exact .constructAs args
          · have args := exact_args_spec (fun _ _ _ _ h => ih h) run
            first | exact .fromRecord args | exact .fromTuple args | exact .fromArray args | exact .fromConstruct args | exact .fromConstructAs args
      | member value field | project value index | index value index | slice value start stop | neg value =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨input, middle, run, operation⟩ | ⟨⟨target, value⟩, run, rfl⟩
          · obtain ⟨result, op, rfl, rfl⟩ := FlowEvaluation.lift_ok.mp operation
            first | exact .member (ih run) op | exact .project (ih run) op | exact .index (ih run) op
                  | exact .slice (ih run) op | exact .neg (ih run) op
          · first | exact .fromMember (ih run) | exact .fromProject (ih run) | exact .fromIndex (ih run)
                  | exact .fromSlice (ih run) | exact .fromNeg (ih run)
      | «repeat» value length =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨input, middle, run, finished⟩ | ⟨⟨target, result⟩, run, rfl⟩
          · obtain ⟨rfl, rfl⟩ := FlowEvaluation.pure_ok.mp finished
            exact .repeat (ih run)
          · exact .fromRepeat (ih run)
      | global name ann =>
          cases ann with
          | none => simp [evalOutcomeWith] at executed
          | some type =>
              simp only [evalOutcomeWith] at executed
              rcases FlowEvaluation.bind_ok.mp executed with ⟨pattern, middle, lookup, rest⟩ | ⟨exit, lookup, _⟩
              · obtain ⟨_, lookupOK, same, rfl⟩ := FlowEvaluation.lift_ok.mp lookup
                cases same
                rcases FlowEvaluation.bind_ok.mp rest with ⟨body, last, interpreted, run⟩ | ⟨exit, interpreted, _⟩
                · obtain ⟨_, interpretOK, same, rfl⟩ := FlowEvaluation.lift_ok.mp interpreted
                  cases same
                  have interpreted : Consts.toExpr pattern = .ok body := by
                    cases h : Consts.toExpr pattern <;> simp_all [Except.mapError]
                  cases outcome with
                  | ok => exact .global lookupOK interpreted (ih run)
                  | error exit => cases exit; exact .fromGlobal lookupOK interpreted (ih run)
                · obtain ⟨_, _, impossible, _⟩ := FlowEvaluation.lift_ok.mp interpreted
                  cases impossible
              · obtain ⟨_, _, impossible, _⟩ := FlowEvaluation.lift_ok.mp lookup
                cases impossible
      | hint type key channel =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨input, middle, run, rest⟩ | ⟨⟨target, value⟩, run, rfl⟩
          · rcases FlowEvaluation.bind_ok.mp rest with ⟨value, last, supplied, finished⟩ | ⟨exit, supplied, _⟩
            · obtain ⟨_, _, same, rfl⟩ := FlowEvaluation.lift_ok.mp supplied
              cases same
              obtain ⟨rfl, rfl⟩ := FlowEvaluation.pure_ok.mp finished
              exact .hint (ih run) value.property
            · obtain ⟨_, _, impossible, _⟩ := FlowEvaluation.lift_ok.mp supplied
              cases impossible
          · exact .fromHint (ih run)
      | store value =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨input, middle, run, stored⟩ | ⟨⟨target, result⟩, run, rfl⟩
          · change Except.ok (.ok (.ptr input.type middle.length), middle ++ [input]) = .ok (outcome, after) at stored
            cases Except.ok.inj stored
            exact .store (ih run)
          · exact .fromStore (ih run)
      | load value =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨input, middle, run, loaded⟩ | ⟨⟨target, result⟩, run, rfl⟩
          · change (liftM (loadValue middle input) : FlowEvaluation F _).run middle = .ok (outcome, after) at loaded
            obtain ⟨result, loadOK, rfl, rfl⟩ := FlowEvaluation.lift_ok.mp loaded
            exact .load (ih run) loadOK
          · exact .fromLoad (ih run)
      | binary op left right =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨leftValue, middle, leftRun, rest⟩ | ⟨⟨target, result⟩, run, rfl⟩
          · rcases FlowEvaluation.bind_ok.mp rest with ⟨rightValue, last, rightRun, operation⟩ | ⟨⟨target, result⟩, rightRun, rfl⟩
            · obtain ⟨result, operationOK, rfl, rfl⟩ := FlowEvaluation.lift_ok.mp operation
              exact .binary (ih leftRun) (ih rightRun) operationOK
            · exact .binaryRight (ih leftRun) (ih rightRun)
          · exact .binaryLeft (ih run)
      | letValue pattern value body =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨input, middle, run, rest⟩ | ⟨⟨target, result⟩, run, rfl⟩
          · have rest' : (do
                let some bindings ← liftM (world.matchPattern types middle pattern input) | flowError EvalError.patternMismatch
                evalOutcomeWith world hints types (bindings ++ locals) fuel body : FlowEvaluation F _).run middle = .ok (outcome, after) := rest
            rcases FlowEvaluation.bind_ok.mp rest' with ⟨bindings, last, matched, bodyRun⟩ | ⟨exit, matched, _⟩
            · obtain ⟨_, matchOK, same, rfl⟩ := FlowEvaluation.lift_ok.mp matched
              cases same
              cases bindings with
              | none => simp at bodyRun
              | some bindings =>
                  cases outcome with
                  | ok => exact .letValue (ih run) matchOK (ih bodyRun)
                  | error exit => cases exit; exact .letBody (ih run) matchOK (ih bodyRun)
            · obtain ⟨_, _, impossible, _⟩ := FlowEvaluation.lift_ok.mp matched
              cases impossible
          · exact .fromLetValue (ih run)
      | matchValue scrutinee arms =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨input, middle, run, rest⟩ | ⟨⟨target, result⟩, run, rfl⟩
          · have rest' : (do
                let some (bindings, body) ← liftM (selectArm world types middle input arms) | flowError EvalError.noMatchingArm
                evalOutcomeWith world hints types (bindings ++ locals) fuel body : FlowEvaluation F _).run middle = .ok (outcome, after) := rest
            rcases FlowEvaluation.bind_ok.mp rest' with ⟨selection, last, selected, bodyRun⟩ | ⟨exit, selected, _⟩
            · obtain ⟨_, selectionOK, same, rfl⟩ := FlowEvaluation.lift_ok.mp selected
              cases same
              cases selection with
              | none => simp at bodyRun
              | some pair =>
                  rcases pair with ⟨bindings, body⟩
                  cases outcome with
                  | ok => exact .matchValue (ih run) selectionOK (ih bodyRun)
                  | error exit => cases exit; exact .matchBody (ih run) selectionOK (ih bodyRun)
            · obtain ⟨_, _, impossible, _⟩ := FlowEvaluation.lift_ok.mp selected
              cases impossible
          · exact .fromMatchValue (ih run)
      | call name typeArgs args =>
          simp only [evalOutcomeWith] at executed
          rcases FlowEvaluation.bind_ok.mp executed with ⟨values, middle, arguments, rest⟩ | ⟨⟨target, result⟩, arguments, rfl⟩
          · rcases FlowEvaluation.bind_ok.mp rest with ⟨⟨calleeTypes, bindings, body⟩, last, prepared, called⟩ | ⟨exit, prepared, _⟩
            · obtain ⟨_, prepareOK, same, rfl⟩ := FlowEvaluation.lift_ok.mp prepared
              cases same
              obtain ⟨result, functionRun, rfl⟩ := FlowEvaluation.liftEvaluation_ok
                (action := finishFunction (evalOutcomeWith world hints calleeTypes bindings fuel body)) |>.mp called
              apply ExactEvalExpr.call (exact_args_spec (fun _ _ _ _ h => ih h) arguments)
              rcases finishFunction_ok.mp functionRun with normal | returned
              · exact .intro prepareOK (ih normal)
              · exact .returned prepareOK (ih returned)
            · obtain ⟨_, _, impossible, _⟩ := FlowEvaluation.lift_ok.mp prepared
              cases impossible
          · exact .fromCall (exact_args_spec (fun _ _ _ _ h => ih h) arguments)

theorem evalFunction_spec_exact {types : Types} {hints : HintProvider world}
    {name : String} {args : List (SourceValue F)}
    {locals : Environment F Nat} {fuel : Nat} {expr : Expr F}
    {before after : Heap F} {result : SourceValue F}
    (prepared : world.prepare name args = .ok (types, locals, expr))
    (executed : evalFunctionWith world hints types locals fuel expr before = .ok (result, after)) :
    ExactEvalFn world name args before result after := by
  rcases finishFunction_ok.mp executed with normal | returned
  · exact .intro prepared (evalOutcome_spec_exact normal)
  · exact .returned prepared (evalOutcome_spec_exact returned)

end SourceSemantics

/-- Successful execution of `Source.run` implies an exact-address source evaluation. -/
theorem Source.run_spec_exact [Field F] [DecidableEq F] {s : Source F}
    {hints : s.HintProvider} {name args fuel result heap}
    (run : s.run name args fuel hints = .ok (result, heap)) :
    s.checkEntry name = .ok () ∧ SourceSemantics.ExactEvalFn s.world name args [] result heap := by
  cases entry : s.checkEntry name with
  | error e => simp [Source.run, entry, bind, Except.bind] at run
  | ok u =>
      cases u
      cases prepared : s.world.prepare name args with
      | error e => simp [Source.run, entry, prepared, Except.mapError, bind, Except.bind] at run
      | ok triple =>
          rcases triple with ⟨types, locals, body⟩
          have executed : SourceSemantics.evalFunctionWith s.world hints types locals fuel body [] = .ok (result, heap) := by
            cases h : SourceSemantics.evalFunctionWith s.world hints types locals fuel body [] with
            | error _ => simp [Source.run, entry, prepared, h, Except.mapError, bind, Except.bind] at run
            | ok _ => simpa [Source.run, entry, prepared, h, Except.mapError, bind, Except.bind] using run
          exact ⟨rfl, SourceSemantics.evalFunction_spec_exact prepared executed⟩

/-! ## 3. Open Source Exact Semantics (`Aiur.Generic.OpenSource`) -/

namespace OpenSource
open SourceSemantics

mutual
  inductive ExactEvalExpr [Field F] [DecidableEq F] (world : SourceSemantics.World F) (calls : CallRelation F) :
      Types → Environment F Nat → Expr F → Heap F → SourceValue F → Heap F → Prop where
    | block (body : ExactEvalExpr world calls types locals expr before result after) :
        ExactEvalExpr world calls types locals (.control (.block label) expr) before result after
    | blockExit (body : ExactEvalExit world calls types locals expr before (.block label) result after) :
        ExactEvalExpr world calls types locals (.control (.block label) expr) before result after
    | literal : ExactEvalExpr world calls types locals (.literal value) heap (.field value) heap
    | var (lookup : locals.find? (·.1 == name) = some (name, value)) :
        ExactEvalExpr world calls types locals (.var name) heap value heap
    | global
        (lookup : world.constant name (type.subst types) = .ok pattern)
        (interpreted : Consts.toExpr pattern = .ok body)
        (value : ExactEvalExpr world calls [] [] body before result after) :
        ExactEvalExpr world calls types locals (.global name (some type)) before result after
    | tuple (items : ExactEvalArgs world calls types locals exprs before values after) :
        ExactEvalExpr world calls types locals (.tuple exprs) before (.tuple values) after
    | array (items : ExactEvalArgs world calls types locals exprs before values after) :
        ExactEvalExpr world calls types locals (.array exprs) before (.tuple values) after
    | «repeat» (value : ExactEvalExpr world calls types locals expr before input after) :
        ExactEvalExpr world calls types locals (.repeat expr length) before (.tuple (List.replicate length input)) after
    | index (value : ExactEvalExpr world calls types locals expr before input after)
        (projected : projectValue input index = .ok result) :
        ExactEvalExpr world calls types locals (.index expr index) before result after
    | slice (value : ExactEvalExpr world calls types locals expr before input after)
        (sliced : sliceValue input start stop = .ok result) :
        ExactEvalExpr world calls types locals (.slice expr start stop) before result after
    | builtin (items : ExactEvalArgs world calls types locals exprs before values after)
        (applied : Builtin.evalExact after operation values result) :
        ExactEvalExpr world calls types locals (.builtin operation exprs) before result after
    | update (items : ExactEvalArgs world calls types locals exprs before values after)
        (updated : Update.value types paths values = .ok result) :
        ExactEvalExpr world calls types locals (.update paths exprs) before result after
    | record (items : ExactEvalArgs world calls types locals exprs before values after) :
        ExactEvalExpr world calls types locals (.record head exprs) before
          (.construct (constructorName types head.type) structConstructor (head.order values (.tuple []))) after
    | member (value : ExactEvalExpr world calls types locals expr before input after)
        (projected : memberValue types field input = .ok result) :
        ExactEvalExpr world calls types locals (.member expr field) before result after
    | construct (items : ExactEvalArgs world calls types locals exprs before values after) :
        ExactEvalExpr world calls types locals (.construct name args ctor exprs) before
          (.construct (instanceName types name args) ctor values) after
    | constructAs (items : ExactEvalArgs world calls types locals exprs before values after) :
        ExactEvalExpr world calls types locals (.constructAs params t ctor exprs) before
          (.construct (constructorName types t) ctor values) after
    | project (value : ExactEvalExpr world calls types locals expr before input after)
        (projected : projectValue input index = .ok result) :
        ExactEvalExpr world calls types locals (.project expr index) before result after
    | letValue (value : ExactEvalExpr world calls types locals expr before input middle)
        (matched : world.matchPattern types middle pattern input = .ok (some bindings))
        (body : ExactEvalExpr world calls types (bindings ++ locals) rest middle result after) :
        ExactEvalExpr world calls types locals (.letValue pattern expr rest) before result after
    | store (value : ExactEvalExpr world calls types locals expr before input middle) :
        ExactEvalExpr world calls types locals (.store expr) before (.ptr input.type middle.length) (middle ++ [input])
    | load (pointer : ExactEvalExpr world calls types locals expr before input after)
        (loaded : loadValue after input = .ok result) :
        ExactEvalExpr world calls types locals (.load expr) before result after
    | hint (key : ExactEvalExpr world calls types locals expr before input after)
        {value : Constant F} (typed : world.typed (t.subst types).toCore value = true) :
        ExactEvalExpr world calls types locals (.hint t expr channel) before value.toValue after
    | neg (value : ExactEvalExpr world calls types locals expr before input after)
        (operation : evalNeg input = .ok result) :
        ExactEvalExpr world calls types locals (.neg expr) before result after
    | binary (left : ExactEvalExpr world calls types locals lhs before x middle)
        (right : ExactEvalExpr world calls types locals rhs middle y after)
        (operation : evalBinOp op x y = .ok result) :
        ExactEvalExpr world calls types locals (.binary op lhs rhs) before result after
    | call (arguments : ExactEvalArgs world calls types locals args before values middle)
        (callee : calls (instanceName types name typeArgs) values middle result after) :
        ExactEvalExpr world calls types locals (.call name typeArgs args) before result after
    | matchValue (value : ExactEvalExpr world calls types locals expr before input middle)
        (selected : SourceSemantics.selectArm world types middle input arms = .ok (some (bindings, body)))
        (branch : ExactEvalExpr world calls types (bindings ++ locals) body middle result after) :
        ExactEvalExpr world calls types locals (.matchValue expr arms) before result after

  inductive ExactEvalArgs [Field F] [DecidableEq F] (world : SourceSemantics.World F) (calls : CallRelation F) :
      Types → Environment F Nat → List (Expr F) → Heap F → List (SourceValue F) → Heap F → Prop where
    | nil : ExactEvalArgs world calls types locals [] heap [] heap
    | cons (head : ExactEvalExpr world calls types locals expr before value middle)
        (tail : ExactEvalArgs world calls types locals exprs middle values after) :
        ExactEvalArgs world calls types locals (expr :: exprs) before (value :: values) after

  inductive ExactEvalExit [Field F] [DecidableEq F] (world : SourceSemantics.World F) (calls : CallRelation F) :
      Types → Environment F Nat → Expr F → Heap F → ExitTarget → SourceValue F → Heap F → Prop where
    | exit (value : ExactEvalExpr world calls types locals expr before result after) :
        ExactEvalExit world calls types locals (.control (.exit target) expr) before target result after
    | exitPayload (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.control (.exit outer) expr) before target result after
    | fromBlock (different : target ≠ .block label)
        (body : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.control (.block label) expr) before target result after
    | fromGlobal (lookup : world.constant name (type.subst types) = .ok pattern)
        (interpreted : Consts.toExpr pattern = .ok body)
        (value : ExactEvalExit world calls [] [] body before target result after) :
        ExactEvalExit world calls types locals (.global name (some type)) before target result after
    | fromTuple (items : ExactEvalArgsExit world calls types locals exprs before target result after) :
        ExactEvalExit world calls types locals (.tuple exprs) before target result after
    | fromArray (items : ExactEvalArgsExit world calls types locals exprs before target result after) :
        ExactEvalExit world calls types locals (.array exprs) before target result after
    | fromRepeat (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.repeat expr length) before target result after
    | fromIndex (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.index expr index) before target result after
    | fromSlice (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.slice expr start stop) before target result after
    | fromBuiltin (items : ExactEvalArgsExit world calls types locals exprs before target result after) :
        ExactEvalExit world calls types locals (.builtin operation exprs) before target result after
    | fromUpdate (items : ExactEvalArgsExit world calls types locals exprs before target result after) :
        ExactEvalExit world calls types locals (.update paths exprs) before target result after
    | fromRecord (items : ExactEvalArgsExit world calls types locals exprs before target result after) :
        ExactEvalExit world calls types locals (.record head exprs) before target result after
    | fromMember (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.member expr field) before target result after
    | fromConstruct (items : ExactEvalArgsExit world calls types locals exprs before target result after) :
        ExactEvalExit world calls types locals (.construct name args ctor exprs) before target result after
    | fromConstructAs (items : ExactEvalArgsExit world calls types locals exprs before target result after) :
        ExactEvalExit world calls types locals (.constructAs params t ctor exprs) before target result after
    | fromProject (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.project expr index) before target result after
    | fromLetValue (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.letValue pattern expr rest) before target result after
    | letBody (value : ExactEvalExpr world calls types locals expr before input middle)
        (matched : world.matchPattern types middle pattern input = .ok (some bindings))
        (body : ExactEvalExit world calls types (bindings ++ locals) rest middle target result after) :
        ExactEvalExit world calls types locals (.letValue pattern expr rest) before target result after
    | fromStore (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.store expr) before target result after
    | fromLoad (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.load expr) before target result after
    | fromHint (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.hint t expr channel) before target result after
    | fromNeg (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.neg expr) before target result after
    | binaryLeft (value : ExactEvalExit world calls types locals left before target result after) :
        ExactEvalExit world calls types locals (.binary op left right) before target result after
    | binaryRight (left : ExactEvalExpr world calls types locals lhs before input middle)
        (right : ExactEvalExit world calls types locals rhs middle target result after) :
        ExactEvalExit world calls types locals (.binary op lhs rhs) before target result after
    | fromCall (arguments : ExactEvalArgsExit world calls types locals args before target result after) :
        ExactEvalExit world calls types locals (.call name typeArgs args) before target result after
    | fromMatchValue (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalExit world calls types locals (.matchValue expr arms) before target result after
    | matchBody (value : ExactEvalExpr world calls types locals expr before input middle)
        (selected : SourceSemantics.selectArm world types middle input arms = .ok (some (bindings, body)))
        (branch : ExactEvalExit world calls types (bindings ++ locals) body middle target result after) :
        ExactEvalExit world calls types locals (.matchValue expr arms) before target result after

  inductive ExactEvalArgsExit [Field F] [DecidableEq F] (world : SourceSemantics.World F) (calls : CallRelation F) :
      Types → Environment F Nat → List (Expr F) → Heap F → ExitTarget → SourceValue F → Heap F → Prop where
    | head (value : ExactEvalExit world calls types locals expr before target result after) :
        ExactEvalArgsExit world calls types locals (expr :: rest) before target result after
    | tail (head : ExactEvalExpr world calls types locals expr before value middle)
        (tail : ExactEvalArgsExit world calls types locals rest middle target result after) :
        ExactEvalArgsExit world calls types locals (expr :: rest) before target result after
end

variable {F : Type} [Field F] [DecidableEq F] {world : SourceSemantics.World F} {calls other : CallRelation F}

theorem ExactEvalExpr.toEvalExpr
    (h : ExactEvalExpr world calls types locals expr before result after) :
    EvalExpr world calls types locals expr before result after := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun ts ls es b vs a _ => EvalArgs world calls ts ls es b vs a)
    (motive_3 := fun ts ls e b target v a _ => EvalExit world calls ts ls e b target v a)
    (motive_4 := fun ts ls es b target v a _ => EvalArgsExit world calls ts ls es b target v a)
  all_goals first
    | solve | apply EvalExpr.block; assumption
    | solve | apply EvalExpr.blockExit; assumption
    | solve | apply EvalExpr.builtin; assumption; exact Builtin.evalExact.toEval ‹_›
    | solve | apply EvalExit.letBody <;> assumption
    | solve | apply EvalExit.binaryRight <;> assumption
    | solve | apply EvalExit.matchBody <;> assumption
    | solve | apply EvalArgsExit.tail <;> assumption
    | solve | constructor! <;> assumption

theorem ExactEvalExit.toEvalExit
    (h : ExactEvalExit world calls types locals expr before target result after) :
    EvalExit world calls types locals expr before target result after := by
  induction h using ExactEvalExit.rec
    (motive_1 := fun ts ls e b v a _ => EvalExpr world calls ts ls e b v a)
    (motive_2 := fun ts ls es b vs a _ => EvalArgs world calls ts ls es b vs a)
    (motive_4 := fun ts ls es b target v a _ => EvalArgsExit world calls ts ls es b target v a)
  all_goals first
    | solve | apply EvalExpr.block; assumption
    | solve | apply EvalExpr.blockExit; assumption
    | solve | apply EvalExpr.builtin; assumption; exact Builtin.evalExact.toEval ‹_›
    | solve | apply EvalExit.letBody <;> assumption
    | solve | apply EvalExit.binaryRight <;> assumption
    | solve | apply EvalExit.matchBody <;> assumption
    | solve | apply EvalArgsExit.tail <;> assumption
    | solve | constructor! <;> assumption

theorem ExactEvalExpr.mapCalls
    (h : ExactEvalExpr world calls types locals expr before result after)
    (transfer : ∀ n args b v a, calls n args b v a → other n args b v a) :
    ExactEvalExpr world other types locals expr before result after := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun ts ls es b vs a _ => ExactEvalArgs world other ts ls es b vs a)
    (motive_3 := fun ts ls e b target v a _ => ExactEvalExit world other ts ls e b target v a)
    (motive_4 := fun ts ls es b target v a _ => ExactEvalArgsExit world other ts ls es b target v a)
  all_goals first
    | solve | apply ExactEvalExpr.block; assumption
    | solve | apply ExactEvalExpr.blockExit; assumption
    | solve | apply ExactEvalExpr.call; assumption; apply transfer; assumption
    | solve | apply ExactEvalExit.letBody <;> assumption
    | solve | apply ExactEvalExit.binaryRight <;> assumption
    | solve | apply ExactEvalExit.matchBody <;> assumption
    | solve | apply ExactEvalArgsExit.tail <;> assumption
    | solve | constructor! <;> assumption

theorem ExactEvalExit.mapCalls
    (h : ExactEvalExit world calls types locals expr before target result after)
    (transfer : ∀ n args b v a, calls n args b v a → other n args b v a) :
    ExactEvalExit world other types locals expr before target result after := by
  induction h using ExactEvalExit.rec
    (motive_1 := fun ts ls e b v a _ => ExactEvalExpr world other ts ls e b v a)
    (motive_2 := fun ts ls es b vs a _ => ExactEvalArgs world other ts ls es b vs a)
    (motive_4 := fun ts ls es b target v a _ => ExactEvalArgsExit world other ts ls es b target v a)
  all_goals first
    | solve | apply ExactEvalExpr.block; assumption
    | solve | apply ExactEvalExpr.blockExit; assumption
    | solve | apply ExactEvalExpr.call; assumption; apply transfer; assumption
    | solve | apply ExactEvalExit.letBody <;> assumption
    | solve | apply ExactEvalExit.binaryRight <;> assumption
    | solve | apply ExactEvalExit.matchBody <;> assumption
    | solve | apply ExactEvalArgsExit.tail <;> assumption
    | solve | constructor! <;> assumption

theorem ExactEvalExpr.close
    (h : ExactEvalExpr world (SourceSemantics.ExactEvalFn world) types locals expr before result after) :
    SourceSemantics.ExactEvalExpr world types locals expr before result after := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun ts ls es b vs a _ => SourceSemantics.ExactEvalArgs world ts ls es b vs a)
    (motive_3 := fun ts ls e b target v a _ => SourceSemantics.ExactEvalExit world ts ls e b target v a)
    (motive_4 := fun ts ls es b target v a _ => SourceSemantics.ExactEvalArgsExit world ts ls es b target v a)
  all_goals first
    | solve | apply SourceSemantics.ExactEvalExpr.block; assumption
    | solve | apply SourceSemantics.ExactEvalExpr.blockExit; assumption
    | solve | apply SourceSemantics.ExactEvalExit.letBody <;> assumption
    | solve | apply SourceSemantics.ExactEvalExit.binaryRight <;> assumption
    | solve | apply SourceSemantics.ExactEvalExit.matchBody <;> assumption
    | solve | apply SourceSemantics.ExactEvalArgsExit.tail <;> assumption
    | solve | constructor! <;> assumption

theorem ExactEvalExit.close
    (h : ExactEvalExit world (SourceSemantics.ExactEvalFn world) types locals expr before target result after) :
    SourceSemantics.ExactEvalExit world types locals expr before target result after := by
  induction h using ExactEvalExit.rec
    (motive_1 := fun ts ls e b v a _ => SourceSemantics.ExactEvalExpr world ts ls e b v a)
    (motive_2 := fun ts ls es b vs a _ => SourceSemantics.ExactEvalArgs world ts ls es b vs a)
    (motive_4 := fun ts ls es b target v a _ => SourceSemantics.ExactEvalArgsExit world ts ls es b target v a)
  all_goals first
    | solve | apply SourceSemantics.ExactEvalExpr.block; assumption
    | solve | apply SourceSemantics.ExactEvalExpr.blockExit; assumption
    | solve | apply SourceSemantics.ExactEvalExit.letBody <;> assumption
    | solve | apply SourceSemantics.ExactEvalExit.binaryRight <;> assumption
    | solve | apply SourceSemantics.ExactEvalExit.matchBody <;> assumption
    | solve | apply SourceSemantics.ExactEvalArgsExit.tail <;> assumption
    | solve | constructor! <;> assumption

theorem exact_of_closed
    (h : SourceSemantics.ExactEvalExpr world types locals expr before result after) :
    ExactEvalExpr world (SourceSemantics.ExactEvalFn world) types locals expr before result after := by
  induction h using SourceSemantics.ExactEvalExpr.rec
    (motive_2 := fun ts ls es b vs a _ => ExactEvalArgs world (SourceSemantics.ExactEvalFn world) ts ls es b vs a)
    (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_4 := fun ts ls e b target v a _ => ExactEvalExit world (SourceSemantics.ExactEvalFn world) ts ls e b target v a)
    (motive_5 := fun ts ls es b target v a _ => ExactEvalArgsExit world (SourceSemantics.ExactEvalFn world) ts ls es b target v a)
  all_goals first
    | solve | apply ExactEvalExpr.block; assumption
    | solve | apply ExactEvalExpr.blockExit; assumption
    | solve | apply ExactEvalExit.letBody <;> assumption
    | solve | apply ExactEvalExit.binaryRight <;> assumption
    | solve | apply ExactEvalExit.matchBody <;> assumption
    | solve | apply ExactEvalArgsExit.tail <;> assumption
    | solve | constructor! <;> assumption

theorem exact_exit_of_closed
    (h : SourceSemantics.ExactEvalExit world types locals expr before target result after) :
    ExactEvalExit world (SourceSemantics.ExactEvalFn world) types locals expr before target result after := by
  induction h using SourceSemantics.ExactEvalExit.rec
    (motive_1 := fun ts ls e b v a _ => ExactEvalExpr world (SourceSemantics.ExactEvalFn world) ts ls e b v a)
    (motive_2 := fun ts ls es b vs a _ => ExactEvalArgs world (SourceSemantics.ExactEvalFn world) ts ls es b vs a)
    (motive_3 := fun _ _ _ _ _ _ => True)
    (motive_5 := fun ts ls es b target v a _ => ExactEvalArgsExit world (SourceSemantics.ExactEvalFn world) ts ls es b target v a)
  all_goals first
    | solve | apply ExactEvalExpr.block; assumption
    | solve | apply ExactEvalExpr.blockExit; assumption
    | solve | apply ExactEvalExit.letBody <;> assumption
    | solve | apply ExactEvalExit.binaryRight <;> assumption
    | solve | apply ExactEvalExit.matchBody <;> assumption
    | solve | apply ExactEvalArgsExit.tail <;> assumption
    | solve | constructor! <;> assumption

theorem exact_closed_iff :
    ExactEvalExpr world (SourceSemantics.ExactEvalFn world) types locals expr before result after ↔
      SourceSemantics.ExactEvalExpr world types locals expr before result after :=
  ⟨ExactEvalExpr.close, exact_of_closed⟩

theorem exact_exit_closed_iff :
    ExactEvalExit world (SourceSemantics.ExactEvalFn world) types locals expr before target result after ↔
      SourceSemantics.ExactEvalExit world types locals expr before target result after :=
  ⟨ExactEvalExit.close, exact_exit_of_closed⟩

end OpenSource

/-! ### Open-call induction on closed exact source derivations -/

namespace SourceSemantics

mutual
  theorem ExactEvalExpr.openCalls [Field F] [DecidableEq F]
      {world : World F} {calls : CallRelation F} {names : List String}
      (closed : ∀ n ∈ names, ∀ args ts ls e, world.prepare n args = .ok (ts, ls, e) →
        inScope names (fun _ => true) ts e = true)
      (step : ∀ n ∈ names, ∀ args ts ls e b v a,
        world.prepare n args = .ok (ts, ls, e) →
        (OpenSource.ExactEvalExpr world calls ts ls e b v a ∨
          OpenSource.ExactEvalExit world calls ts ls e b .function v a) → calls n args b v a)
      {types : Types} {locals : Environment F Nat} {expr : Expr F}
      {before after : Heap F} {result : SourceValue F} :
      ExactEvalExpr world types locals expr before result after →
      inScope names (fun _ => true) types expr = true →
      OpenSource.ExactEvalExpr world calls types locals expr before result after
    | .block b, h => .block (b.openCalls closed step (by simpa only [inScope] using h))
    | .blockExit b, h => .blockExit (b.openCalls closed step (by simpa only [inScope] using h))
    | .literal, _ => .literal
    | .var found, _ => .var found
    | .global lookup interpreted b, _ =>
        .global lookup interpreted (b.openCalls closed step (const_inScope _ interpreted))
    | .tuple items, h => .tuple (items.openCalls closed step (by simpa [inScope] using h))
    | .array items, h => .array (items.openCalls closed step (by simpa [inScope] using h))
    | .repeat b, h => .repeat (b.openCalls closed step (by simpa only [inScope] using h))
    | .index b op, h => .index (b.openCalls closed step (by simpa only [inScope] using h)) op
    | .slice b op, h => .slice (b.openCalls closed step (by simpa only [inScope] using h)) op
    | .constructAs items, h => .constructAs (items.openCalls closed step (by simpa [inScope] using h))
    | .builtin items op, h => .builtin (items.openCalls closed step (by simpa [inScope] using h)) op
    | .update items op, h => .update (items.openCalls closed step (by simpa [inScope] using h)) op
    | .record items, h => .record (items.openCalls closed step (by simpa [inScope] using h))
    | .construct items, h => .construct (items.openCalls closed step (by simpa [inScope] using h))
    | .project b op, h => .project (b.openCalls closed step (by simpa only [inScope] using h)) op
    | .member b op, h => .member (b.openCalls closed step (by simpa only [inScope] using h)) op
    | .letValue b1 matched b2, h => by
        simp only [inScope, Bool.and_eq_true] at h
        exact .letValue (b1.openCalls closed step h.1) matched (b2.openCalls closed step h.2)
    | .store b, h => .store (b.openCalls closed step (by simpa only [inScope] using h))
    | .load b op, h => .load (b.openCalls closed step (by simpa only [inScope] using h)) op
    | .hint b typed, h => by
        simp only [inScope, Bool.and_eq_true] at h
        exact .hint (b.openCalls closed step h.2) typed
    | .neg b op, h => .neg (b.openCalls closed step (by simpa only [inScope] using h)) op
    | .binary b1 b2 op, h => by
        simp only [inScope, Bool.and_eq_true] at h
        exact .binary (b1.openCalls closed step h.1) (b2.openCalls closed step h.2) op
    | .call args callee, h => by
        simp only [inScope, Bool.and_eq_true, List.contains_iff_mem, List.all_map, List.all_eq_true,
          Function.comp_def, id_eq] at h
        exact .call (args.openCalls closed step h.2) (callee.openCalls closed step h.1)
    | .matchValue b1 selected b2, h => by
        simp only [inScope, Bool.and_eq_true, List.all_map, List.all_eq_true,
          Function.comp_def, id_eq] at h
        exact .matchValue (b1.openCalls closed step h.1) selected
          (b2.openCalls closed step (selected_inScope selected h.2))

  theorem ExactEvalArgs.openCalls [Field F] [DecidableEq F]
      {world : World F} {calls : CallRelation F} {names : List String}
      (closed : ∀ n ∈ names, ∀ args ts ls e, world.prepare n args = .ok (ts, ls, e) →
        inScope names (fun _ => true) ts e = true)
      (step : ∀ n ∈ names, ∀ args ts ls e b v a,
        world.prepare n args = .ok (ts, ls, e) →
        (OpenSource.ExactEvalExpr world calls ts ls e b v a ∨
          OpenSource.ExactEvalExit world calls ts ls e b .function v a) → calls n args b v a)
      {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
      {before after : Heap F} {values : List (SourceValue F)} :
      ExactEvalArgs world types locals exprs before values after →
      (∀ e ∈ exprs, inScope names (fun _ => true) types e = true) →
      OpenSource.ExactEvalArgs world calls types locals exprs before values after
    | .nil, _ => .nil
    | .cons hd tl, h =>
        .cons (hd.openCalls closed step (h _ (by simp)))
          (tl.openCalls closed step (fun e he => h e (by simp [he])))

  theorem ExactEvalFn.openCalls [Field F] [DecidableEq F]
      {world : World F} {calls : CallRelation F} {names : List String}
      (closed : ∀ n ∈ names, ∀ args ts ls e, world.prepare n args = .ok (ts, ls, e) →
        inScope names (fun _ => true) ts e = true)
      (step : ∀ n ∈ names, ∀ args ts ls e b v a,
        world.prepare n args = .ok (ts, ls, e) →
        (OpenSource.ExactEvalExpr world calls ts ls e b v a ∨
          OpenSource.ExactEvalExit world calls ts ls e b .function v a) → calls n args b v a)
      {name : String} {args : List (SourceValue F)}
      {before after : Heap F} {result : SourceValue F} :
      ExactEvalFn world name args before result after →
      name ∈ names →
      calls name args before result after
    | .intro prepared body, member =>
        step _ member _ _ _ _ _ _ _ prepared
          (.inl (body.openCalls closed step (closed _ member _ _ _ _ prepared)))
    | .returned prepared body, member =>
        step _ member _ _ _ _ _ _ _ prepared
          (.inr (body.openCalls closed step (closed _ member _ _ _ _ prepared)))

  theorem ExactEvalExit.openCalls [Field F] [DecidableEq F]
      {world : World F} {calls : CallRelation F} {names : List String}
      (closed : ∀ n ∈ names, ∀ args ts ls e, world.prepare n args = .ok (ts, ls, e) →
        inScope names (fun _ => true) ts e = true)
      (step : ∀ n ∈ names, ∀ args ts ls e b v a,
        world.prepare n args = .ok (ts, ls, e) →
        (OpenSource.ExactEvalExpr world calls ts ls e b v a ∨
          OpenSource.ExactEvalExit world calls ts ls e b .function v a) → calls n args b v a)
      {types : Types} {locals : Environment F Nat} {expr : Expr F}
      {before after : Heap F} {target : ExitTarget} {result : SourceValue F} :
      ExactEvalExit world types locals expr before target result after →
      inScope names (fun _ => true) types expr = true →
      OpenSource.ExactEvalExit world calls types locals expr before target result after
    | .exit b, h => .exit (b.openCalls closed step (by simpa only [inScope] using h))
    | .exitPayload b, h => .exitPayload (b.openCalls closed step (by simpa only [inScope] using h))
    | .fromBlock diff b, h => .fromBlock diff (b.openCalls closed step (by simpa only [inScope] using h))
    | .fromGlobal lookup interpreted b, _ =>
        .fromGlobal lookup interpreted (b.openCalls closed step (const_inScope _ interpreted))
    | .fromTuple items, h => .fromTuple (items.openCalls closed step (by simpa [inScope] using h))
    | .fromArray items, h => .fromArray (items.openCalls closed step (by simpa [inScope] using h))
    | .fromRepeat b, h => .fromRepeat (b.openCalls closed step (by simpa only [inScope] using h))
    | .fromIndex b, h => .fromIndex (b.openCalls closed step (by simpa only [inScope] using h))
    | .fromSlice b, h => .fromSlice (b.openCalls closed step (by simpa only [inScope] using h))
    | .fromConstructAs items, h => .fromConstructAs (items.openCalls closed step (by simpa [inScope] using h))
    | .fromBuiltin items, h => .fromBuiltin (items.openCalls closed step (by simpa [inScope] using h))
    | .fromUpdate items, h => .fromUpdate (items.openCalls closed step (by simpa [inScope] using h))
    | .fromRecord items, h => .fromRecord (items.openCalls closed step (by simpa [inScope] using h))
    | .fromConstruct items, h => .fromConstruct (items.openCalls closed step (by simpa [inScope] using h))
    | .fromProject b, h => .fromProject (b.openCalls closed step (by simpa only [inScope] using h))
    | .fromMember b, h => .fromMember (b.openCalls closed step (by simpa only [inScope] using h))
    | .fromStore b, h => .fromStore (b.openCalls closed step (by simpa only [inScope] using h))
    | .fromLoad b, h => .fromLoad (b.openCalls closed step (by simpa only [inScope] using h))
    | .fromNeg b, h => .fromNeg (b.openCalls closed step (by simpa only [inScope] using h))
    | .fromLetValue b, h => by
        simp only [inScope, Bool.and_eq_true] at h
        exact .fromLetValue (b.openCalls closed step h.1)
    | .fromHint b, h => by
        simp only [inScope, Bool.and_eq_true] at h
        exact .fromHint (b.openCalls closed step h.2)
    | .binaryLeft b, h => by
        simp only [inScope, Bool.and_eq_true] at h
        exact .binaryLeft (b.openCalls closed step h.1)
    | .fromCall items, h => by
        simp only [inScope, Bool.and_eq_true, List.all_map, List.all_eq_true,
          Function.comp_def, id_eq] at h
        exact .fromCall (items.openCalls closed step h.2)
    | .fromMatchValue b, h => by
        simp only [inScope, Bool.and_eq_true] at h
        exact .fromMatchValue (b.openCalls closed step h.1)
    | .letBody b1 matched b2, h => by
        simp only [inScope, Bool.and_eq_true] at h
        exact .letBody (b1.openCalls closed step h.1) matched (b2.openCalls closed step h.2)
    | .binaryRight b1 b2, h => by
        simp only [inScope, Bool.and_eq_true] at h
        exact .binaryRight (b1.openCalls closed step h.1) (b2.openCalls closed step h.2)
    | .matchBody b1 selected b2, h => by
        simp only [inScope, Bool.and_eq_true, List.all_map, List.all_eq_true,
          Function.comp_def, id_eq] at h
        exact .matchBody (b1.openCalls closed step h.1) selected
          (b2.openCalls closed step (selected_inScope selected h.2))

  theorem ExactEvalArgsExit.openCalls [Field F] [DecidableEq F]
      {world : World F} {calls : CallRelation F} {names : List String}
      (closed : ∀ n ∈ names, ∀ args ts ls e, world.prepare n args = .ok (ts, ls, e) →
        inScope names (fun _ => true) ts e = true)
      (step : ∀ n ∈ names, ∀ args ts ls e b v a,
        world.prepare n args = .ok (ts, ls, e) →
        (OpenSource.ExactEvalExpr world calls ts ls e b v a ∨
          OpenSource.ExactEvalExit world calls ts ls e b .function v a) → calls n args b v a)
      {types : Types} {locals : Environment F Nat} {exprs : List (Expr F)}
      {before after : Heap F} {target : ExitTarget} {result : SourceValue F} :
      ExactEvalArgsExit world types locals exprs before target result after →
      (∀ e ∈ exprs, inScope names (fun _ => true) types e = true) →
      OpenSource.ExactEvalArgsExit world calls types locals exprs before target result after
    | .head b, h => .head (b.openCalls closed step (h _ (by simp)))
    | .tail hd tl, h =>
        .tail (hd.openCalls closed step (h _ (by simp)))
          (tl.openCalls closed step (fun e he => h e (by simp [he])))
end

end SourceSemantics

/-! ## 4. Engine Exact Semantics (`Aiur.Generic.Engine`) -/

namespace Engine

mutual
  /-- Exact-address big-step evaluation for the open core engine: mirrors
  `Engine.EvalExpr` and `Aiur.ExactEvalExpr`, returning `1` on `ptrEq` iff
  the two in-bounds heap addresses are literally equal. -/
  inductive ExactEvalExpr [Field F] [DecidableEq F] (world : World F) :
      Environment F Nat → Aiur.Expr F → Heap F → SourceValue F → Heap F → Prop where
    | literal : ExactEvalExpr world locals (.literal value) heap (.field value) heap
    | var (lookup : locals.find? (·.1 == name) = some (name, value)) :
        ExactEvalExpr world locals (.var name) heap value heap
    | tuple (items : ExactEvalArgs world locals exprs before values after) :
        ExactEvalExpr world locals (.tuple exprs) before (.tuple values) after
    | construct (items : ExactEvalArgs world locals exprs before values after) :
        ExactEvalExpr world locals (.construct name ctor exprs) before (.construct name ctor values) after
    | project (value : ExactEvalExpr world locals expr before input after)
        (projected : projectValue input index = .ok result) :
        ExactEvalExpr world locals (.project expr index) before result after
    | letValue (value : ExactEvalExpr world locals expr before input middle)
        (matched : pattern.bindings input = some bindings)
        (body : ExactEvalExpr world (bindings ++ locals) rest middle result after) :
        ExactEvalExpr world locals (.letValue pattern expr rest) before result after
    | store (value : ExactEvalExpr world locals expr before input middle) :
        ExactEvalExpr world locals (.store expr) before (.ptr input.type middle.length) (middle ++ [input])
    | load (pointer : ExactEvalExpr world locals expr before input after)
        (loaded : loadValue after input = .ok result) :
        ExactEvalExpr world locals (.load expr) before result after
    | hint (key : ExactEvalExpr world locals expr before input after)
        {value : Constant F} (typed : world.typed type value = true) :
        ExactEvalExpr world locals (.hint type expr channel) before value.toValue after
    | neg (value : ExactEvalExpr world locals expr before input after)
        (operation : evalNeg input = .ok result) :
        ExactEvalExpr world locals (.neg expr) before result after
    | assertEq (left : ExactEvalExpr world locals lhs before x middle)
        (right : ExactEvalExpr world locals rhs middle y after)
        (operation : evalAssertEq op x y = .ok result) :
        ExactEvalExpr world locals (.assertEq op lhs rhs) before result after
    | ptrEq {target : Aiur.Ty} {a₁ a₂ : Nat}
        (left : ExactEvalExpr world locals lhs before (.ptr target a₁) middle)
        (right : ExactEvalExpr world locals rhs middle (.ptr target a₂) after)
        (inBounds₁ : a₁ < after.length)
        (inBounds₂ : a₂ < after.length) :
        ExactEvalExpr world locals (.ptrEq lhs rhs) before (.field (if a₁ = a₂ then 1 else 0)) after
    | binary (left : ExactEvalExpr world locals lhs before x middle)
        (right : ExactEvalExpr world locals rhs middle y after)
        (operation : evalBinOp op x y = .ok result) :
        ExactEvalExpr world locals (.binary op lhs rhs) before result after
    | call (arguments : ExactEvalArgs world locals args before values middle)
        (callee : ExactEvalFn world name values middle result after) :
        ExactEvalExpr world locals (.call name args) before result after
    | matchValue (value : ExactEvalExpr world locals expr before input middle)
        (selected : selectArm input arms = some (bindings, body))
        (branch : ExactEvalExpr world (bindings ++ locals) body middle result after) :
        ExactEvalExpr world locals (.matchValue expr arms) before result after

  inductive ExactEvalArgs [Field F] [DecidableEq F] (world : World F) :
      Environment F Nat → List (Aiur.Expr F) → Heap F → List (SourceValue F) → Heap F → Prop where
    | nil : ExactEvalArgs world locals [] heap [] heap
    | cons (head : ExactEvalExpr world locals expr before value middle)
        (tail : ExactEvalArgs world locals exprs middle values after) :
        ExactEvalArgs world locals (expr :: exprs) before (value :: values) after

  inductive ExactEvalFn [Field F] [DecidableEq F] (world : World F) :
      String → List (SourceValue F) → Heap F → SourceValue F → Heap F → Prop where
    | intro (prepared : world.prepare name args = .ok (locals, expr))
        (body : ExactEvalExpr world locals expr before result after) :
        ExactEvalFn world name args before result after
end

variable {F : Type} [Field F] [DecidableEq F]

theorem ExactEvalExpr.toEvalExpr {world : World F}
    (h : ExactEvalExpr world locals expr before result after) :
    EvalExpr world locals expr before result after := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun ls es b vs a _ => EvalArgs world ls es b vs a)
    (motive_3 := fun n xs b v a _ => EvalFn world n xs b v a) with
  | literal => exact .literal
  | var found => exact .var found
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ p ih => exact .project ih p
  | letValue _ m _ ih1 ih2 => exact .letValue ih1 m ih2
  | store _ ih => exact .store ih
  | load _ l ih => exact .load ih l
  | hint _ t ih => exact .hint ih t
  | neg _ op ih => exact .neg ih op
  | assertEq _ _ op ih1 ih2 => exact .assertEq ih1 ih2 op
  | ptrEq _ _ h1 h2 ih1 ih2 =>
      split_ifs with heq
      · subst heq
        exact EvalExpr.ptrEq (equal := true) ih1 ih2 h1 h2 (fun _ => .refl _)
      · exact EvalExpr.ptrEq (equal := false) ih1 ih2 h1 h2 (fun h => by cases h)
  | binary _ _ op ih1 ih2 => exact .binary ih1 ih2 op
  | call _ _ ih1 ih2 => exact .call ih1 ih2
  | matchValue _ sel _ ih1 ih2 => exact .matchValue ih1 sel ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | intro prep _ ih => exact .intro prep ih

theorem ExactEvalArgs.toEvalArgs {world : World F} :
    ∀ {locals exprs before values after},
      ExactEvalArgs world locals exprs before values after →
      EvalArgs world locals exprs before values after
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons h t => .cons h.toEvalExpr t.toEvalArgs

theorem ExactEvalFn.toEvalFn {world : World F}
    (h : ExactEvalFn world name args before result after) :
    EvalFn world name args before result after := by
  cases h with
  | intro prep body => exact .intro prep body.toEvalExpr

theorem ExactEvalExpr.transfer {left right : World F} {names : List String} {hintType : Aiur.Ty → Bool}
    (a : Agreement left right names hintType)
    (ev : ExactEvalExpr left locals expr before result after) :
    inScope names hintType expr = true → ExactEvalExpr right locals expr before result after := by
  induction ev using ExactEvalExpr.rec
    (motive_2 := fun ls es b vs h _ =>
      (∀ e ∈ es, inScope names hintType e = true) → ExactEvalArgs right ls es b vs h)
    (motive_3 := fun n xs b v h _ => n ∈ names → ExactEvalFn right n xs b v h) with
  | literal => intro _; exact .literal
  | var h => intro _; exact .var h
  | tuple _ ih => intro h; exact .tuple (ih (by simpa [inScope] using h))
  | construct _ ih => intro h; exact .construct (ih (by simpa [inScope] using h))
  | project _ op ih => intro h; exact .project (ih (by simpa only [inScope] using h)) op
  | letValue _ matched _ ih1 ih2 =>
      intro h
      simp only [inScope, Bool.and_eq_true] at h
      exact .letValue (ih1 h.1) matched (ih2 h.2)
  | store _ ih => intro h; exact .store (ih (by simpa only [inScope] using h))
  | load _ op ih => intro h; exact .load (ih (by simpa only [inScope] using h)) op
  | hint _ typed ih =>
      intro h
      simp only [inScope, Bool.and_eq_true] at h
      exact .hint (ih h.2) ((a.hint _ h.1 _).mp typed)
  | neg _ op ih => intro h; exact .neg (ih (by simpa only [inScope] using h)) op
  | assertEq _ _ op ih1 ih2 =>
      intro h
      simp only [inScope, Bool.and_eq_true] at h
      exact .assertEq (ih1 h.1) (ih2 h.2) op
  | ptrEq _ _ h1 h2 ih1 ih2 =>
      intro h
      simp only [inScope, Bool.and_eq_true] at h
      exact .ptrEq (ih1 h.1) (ih2 h.2) h1 h2
  | binary _ _ op ih1 ih2 =>
      intro h
      simp only [inScope, Bool.and_eq_true] at h
      exact .binary (ih1 h.1) (ih2 h.2) op
  | call _ _ ih1 ih2 =>
      intro h
      simp only [inScope, Bool.and_eq_true, List.contains_iff_mem, List.all_map, List.all_eq_true,
        Function.comp_def, id_eq] at h
      exact .call (ih1 h.2) (ih2 h.1)
  | matchValue _ selected _ ih1 ih2 =>
      intro h
      simp only [inScope, Bool.and_eq_true, List.all_map, List.all_eq_true,
        Function.comp_def, id_eq] at h
      exact .matchValue (ih1 h.1) selected (ih2 (selected_inScope selected h.2))
  | nil => exact .nil
  | cons _ _ ih1 ih2 =>
      rename_i h
      exact .cons (ih1 (h _ (by simp))) (ih2 (fun e he => h e (by simp [he])))
  | intro prepared _ ih =>
      rename_i hn
      exact .intro ((a.prepare _ hn _ _ _).mp prepared) (ih (a.closed _ hn _ _ _ prepared))

theorem ExactEvalFn.transfer {left right : World F} {names : List String} {hintType : Aiur.Ty → Bool}
    (a : Agreement left right names hintType) (hn : n ∈ names)
    (ev : ExactEvalFn left n args before result after) :
    ExactEvalFn right n args before result after := by
  cases ev with
  | intro prepared body =>
      exact .intro ((a.prepare _ hn _ _ _).mp prepared)
        (body.transfer a (a.closed _ hn _ _ _ prepared))

theorem exactEvalFn_iff {left right : World F} {names : List String} {hintType : Aiur.Ty → Bool}
    (a : Agreement left right names hintType) (hn : n ∈ names) :
    ExactEvalFn left n args before result after ↔ ExactEvalFn right n args before result after :=
  ⟨ExactEvalFn.transfer a hn, ExactEvalFn.transfer a.symm hn⟩

private theorem exactEvalArgs_of_mapM {world : World F} {hints : HintProvider world}
    {locals : Environment F Nat} {fuel : Nat}
    (sound : ∀ expr before result after,
      evalExprWith world hints locals fuel expr before = .ok (result, after) →
        ExactEvalExpr world locals expr before result after)
    {args : List (Aiur.Expr F)} {values : List (SourceValue F)} {before after : Heap F}
    (executed : args.mapM (evalExprWith world hints locals fuel) before = .ok (values, after)) :
    ExactEvalArgs world locals args before values after := by
  induction args generalizing before values with
  | nil =>
      obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp executed
      exact .nil
  | cons head tail ih =>
      rw [List.mapM_cons] at executed
      obtain ⟨value, middle, headRun, rest⟩ := Evaluation.bind_ok.mp executed
      obtain ⟨results, last, tailRun, finished⟩ := Evaluation.bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp finished
      exact .cons (sound head before value middle headRun) (ih tailRun)

/-- Every successful engine execution yields an exact-address fuel-free derivation. -/
theorem evalExpr_spec_exact {world : World F} {hints : HintProvider world}
    {locals : Environment F Nat} {fuel : Nat} {expr : Aiur.Expr F}
    {before after : Heap F} {result : SourceValue F}
    (executed : evalExprWith world hints locals fuel expr before = .ok (result, after)) :
    ExactEvalExpr world locals expr before result after := by
  induction fuel generalizing locals expr before result after with
  | zero => simp [evalExprWith] at executed
  | succ fuel ih =>
      cases expr with
      | literal value =>
          obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp executed
          exact .literal
      | var name =>
          cases found : locals.find? (·.1 == name) with
          | none => simp [evalExprWith, found, Evaluation.throw_apply] at executed
          | some binding =>
              rcases binding with ⟨key, value⟩
              have same : key = name := by simpa using List.find?_some found
              subst key
              simp only [evalExprWith, found] at executed
              obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp executed
              exact .var found
      | tuple items =>
          simp only [evalExprWith] at executed
          obtain ⟨values, middle, itemsRun, finished⟩ := Evaluation.bind_ok.mp executed
          obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp finished
          exact .tuple (exactEvalArgs_of_mapM (fun _ _ _ _ h => ih h) itemsRun)
      | construct name ctor items =>
          simp only [evalExprWith] at executed
          obtain ⟨values, middle, itemsRun, finished⟩ := Evaluation.bind_ok.mp executed
          obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp finished
          exact .construct (exactEvalArgs_of_mapM (fun _ _ _ _ h => ih h) itemsRun)
      | project value index =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, operation⟩ := Evaluation.bind_ok.mp executed
          obtain ⟨projected, rfl⟩ := Evaluation.lift_ok.mp operation
          exact .project (ih operand) projected
      | hint type key channel =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, keyRun, rest⟩ := Evaluation.bind_ok.mp executed
          obtain ⟨value, last, supplied, finished⟩ := Evaluation.bind_ok.mp rest
          obtain ⟨_, rfl⟩ := Evaluation.lift_ok.mp supplied
          obtain ⟨rfl, rfl⟩ := Evaluation.pure_ok.mp finished
          exact .hint (ih keyRun) value.property
      | neg value =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, operation⟩ := Evaluation.bind_ok.mp executed
          obtain ⟨negated, rfl⟩ := Evaluation.lift_ok.mp operation
          exact .neg (ih operand) negated
      | store value =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, stored⟩ := Evaluation.bind_ok.mp executed
          have same : (.ptr input.type middle.length, middle ++ [input]) = (result, after) := by
            simpa [bind, StateT.bind, Evaluation.get_apply, set, StateT.set,
              pure, StateT.pure, Except.pure, Except.bind] using stored
          cases same
          exact .store (ih operand)
      | load value =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, loaded⟩ := Evaluation.bind_ok.mp executed
          have lifted : (liftM (loadValue middle input) : Evaluation F _) middle = .ok (result, after) := by
            simpa [bind, StateT.bind, Evaluation.get_apply, Except.bind] using loaded
          obtain ⟨loadOK, rfl⟩ := Evaluation.lift_ok.mp lifted
          exact .load (ih operand) loadOK
      | assertEq op left right =>
          simp only [evalExprWith] at executed
          obtain ⟨leftValue, middle, leftRun, rest⟩ := Evaluation.bind_ok.mp executed
          obtain ⟨rightValue, last, rightRun, operation⟩ := Evaluation.bind_ok.mp rest
          obtain ⟨operationOK, rfl⟩ := Evaluation.lift_ok.mp operation
          exact .assertEq (ih leftRun) (ih rightRun) operationOK
      | ptrEq left right =>
          simp only [evalExprWith] at executed
          obtain ⟨leftValue, middle, leftRun, rest⟩ := Evaluation.bind_ok.mp executed
          obtain ⟨rightValue, last, rightRun, operation⟩ := Evaluation.bind_ok.mp rest
          have lifted : (liftM (evalPtrEq last leftValue rightValue) : Evaluation F _) last = .ok (result, after) := by
            simpa [bind, StateT.bind, Evaluation.get_apply, Except.bind] using operation
          obtain ⟨opOK, rfl⟩ := Evaluation.lift_ok.mp lifted
          obtain ⟨target, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := evalPtrEq_ok.mp opOK
          exact .ptrEq (ih leftRun) (ih rightRun) h1 h2
      | binary op left right =>
          simp only [evalExprWith] at executed
          obtain ⟨leftValue, middle, leftRun, rest⟩ := Evaluation.bind_ok.mp executed
          obtain ⟨rightValue, last, rightRun, operation⟩ := Evaluation.bind_ok.mp rest
          obtain ⟨operationOK, rfl⟩ := Evaluation.lift_ok.mp operation
          exact .binary (ih leftRun) (ih rightRun) operationOK
      | letValue pattern value body =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, rest⟩ := Evaluation.bind_ok.mp executed
          cases matched : pattern.bindings input with
          | none => simp [matched] at rest
          | some bindings =>
              exact .letValue (ih operand) matched (ih (by simpa only [matched] using rest))
      | matchValue scrutinee arms =>
          simp only [evalExprWith] at executed
          obtain ⟨input, middle, operand, rest⟩ := Evaluation.bind_ok.mp executed
          cases selected : selectArm input arms with
          | none => simp [selected] at rest
          | some binding =>
              rcases binding with ⟨bindings, body⟩
              exact .matchValue (ih operand) selected (ih (by simpa only [selected] using rest))
      | call name args =>
          simp only [evalExprWith] at executed
          obtain ⟨values, middle, arguments, rest⟩ := Evaluation.bind_ok.mp executed
          obtain ⟨⟨bindings, body⟩, last, prepared, called⟩ := Evaluation.bind_ok.mp rest
          obtain ⟨prepareOK, rfl⟩ := Evaluation.lift_ok.mp prepared
          exact .call (exactEvalArgs_of_mapM (fun _ _ _ _ h => ih h) arguments) (.intro prepareOK (ih called))

theorem ExactEvalExpr.toCore {p : Aiur.Program F}
    (ev : ExactEvalExpr (.ofProgram p) locals expr before result after) :
    Aiur.ExactEvalExpr p locals expr before result after := by
  induction ev using ExactEvalExpr.rec
    (motive_2 := fun ls es b vs h _ => Aiur.ExactEvalArgs p ls es b vs h)
    (motive_3 := fun n xs b v h _ => Aiur.ExactEvalFn p n xs b v h) with
  | literal => exact .literal
  | var h => exact .var h
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ op ih => exact .project ih op
  | letValue _ h _ ih1 ih2 => exact .letValue ih1 h ih2
  | store _ ih => exact .store ih
  | load _ op ih => exact .load ih op
  | hint _ typed ih => exact .hint ih typed
  | neg _ op ih => exact .neg ih op
  | assertEq _ _ op ih1 ih2 => exact .assertEq ih1 ih2 op
  | ptrEq _ _ h1 h2 ih1 ih2 => exact .ptrEq ih1 ih2 h1 h2
  | binary _ _ op ih1 ih2 => exact .binary ih1 ih2 op
  | call _ _ ih1 ih2 => exact .call ih1 ih2
  | matchValue _ h _ ih1 ih2 => exact .matchValue ih1 h ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | intro h _ ih => exact .intro h ih

theorem exactOfCore {p : Aiur.Program F}
    (ev : Aiur.ExactEvalExpr p locals expr before result after) :
    ExactEvalExpr (.ofProgram p) locals expr before result after := by
  induction ev using Aiur.ExactEvalExpr.rec
    (motive_2 := fun ls es b vs h _ => ExactEvalArgs (.ofProgram p) ls es b vs h)
    (motive_3 := fun n xs b v h _ => ExactEvalFn (.ofProgram p) n xs b v h) with
  | literal => exact .literal
  | var h => exact .var h
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ op ih => exact .project ih op
  | letValue _ h _ ih1 ih2 => exact .letValue ih1 h ih2
  | store _ ih => exact .store ih
  | load _ op ih => exact .load ih op
  | hint _ typed ih => exact .hint ih typed
  | neg _ op ih => exact .neg ih op
  | assertEq _ _ op ih1 ih2 => exact .assertEq ih1 ih2 op
  | ptrEq _ _ h1 h2 ih1 ih2 => exact .ptrEq ih1 ih2 h1 h2
  | binary _ _ op ih1 ih2 => exact .binary ih1 ih2 op
  | call _ _ ih1 ih2 => exact .call ih1 ih2
  | matchValue _ h _ ih1 ih2 => exact .matchValue ih1 h ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | intro h _ ih => exact .intro h ih

/-- Exact-address engine evaluation on `World.ofProgram p` is equivalent to core `Aiur.ExactEvalFn p`. -/
theorem ExactEvalFn.iff_core {p : Aiur.Program F}
    {name : String} {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F} :
    ExactEvalFn (.ofProgram p) name args before result after ↔
      Aiur.ExactEvalFn p name args before result after := by
  constructor
  · rintro ⟨prepared, body⟩; exact .intro prepared body.toCore
  · rintro ⟨prepared, body⟩; exact .intro prepared (exactOfCore body)

end Engine

/-! ## 5. Open Core Exact Semantics (`Aiur.Generic.OpenCore`) -/

namespace OpenCore

mutual
  /-- Open core expression evaluation with exact-address `ptrEq` semantics. -/
  inductive ExactEvalExpr [Field F] [DecidableEq F] (world : Engine.World F) (calls : CallRelation F) :
      Environment F Nat → Aiur.Expr F → Heap F → SourceValue F → Heap F → Prop where
    | literal : ExactEvalExpr world calls locals (.literal value) heap (.field value) heap
    | var (lookup : locals.find? (·.1 == name) = some (name, value)) :
        ExactEvalExpr world calls locals (.var name) heap value heap
    | tuple (items : ExactEvalArgs world calls locals exprs before values after) :
        ExactEvalExpr world calls locals (.tuple exprs) before (.tuple values) after
    | construct (items : ExactEvalArgs world calls locals exprs before values after) :
        ExactEvalExpr world calls locals (.construct name ctor exprs) before (.construct name ctor values) after
    | project (value : ExactEvalExpr world calls locals expr before input after)
        (projected : projectValue input index = .ok result) :
        ExactEvalExpr world calls locals (.project expr index) before result after
    | letValue (value : ExactEvalExpr world calls locals expr before input middle)
        (matched : pattern.bindings input = some bindings)
        (body : ExactEvalExpr world calls (bindings ++ locals) rest middle result after) :
        ExactEvalExpr world calls locals (.letValue pattern expr rest) before result after
    | store (value : ExactEvalExpr world calls locals expr before input middle) :
        ExactEvalExpr world calls locals (.store expr) before (.ptr input.type middle.length) (middle ++ [input])
    | load (pointer : ExactEvalExpr world calls locals expr before input after)
        (loaded : loadValue after input = .ok result) :
        ExactEvalExpr world calls locals (.load expr) before result after
    | hint (key : ExactEvalExpr world calls locals expr before input after)
        {value : Constant F} (typed : world.typed type value = true) :
        ExactEvalExpr world calls locals (.hint type expr channel) before value.toValue after
    | neg (value : ExactEvalExpr world calls locals expr before input after)
        (operation : evalNeg input = .ok result) :
        ExactEvalExpr world calls locals (.neg expr) before result after
    | assertEq (left : ExactEvalExpr world calls locals lhs before x middle)
        (right : ExactEvalExpr world calls locals rhs middle y after)
        (operation : evalAssertEq op x y = .ok result) :
        ExactEvalExpr world calls locals (.assertEq op lhs rhs) before result after
    | ptrEq {target : Aiur.Ty} {a₁ a₂ : Nat}
        (left : ExactEvalExpr world calls locals lhs before (.ptr target a₁) middle)
        (right : ExactEvalExpr world calls locals rhs middle (.ptr target a₂) after)
        (inBounds₁ : a₁ < after.length)
        (inBounds₂ : a₂ < after.length) :
        ExactEvalExpr world calls locals (.ptrEq lhs rhs) before (.field (if a₁ = a₂ then 1 else 0)) after
    | binary (left : ExactEvalExpr world calls locals lhs before x middle)
        (right : ExactEvalExpr world calls locals rhs middle y after)
        (operation : evalBinOp op x y = .ok result) :
        ExactEvalExpr world calls locals (.binary op lhs rhs) before result after
    | call (arguments : ExactEvalArgs world calls locals args before values middle)
        (callee : calls name values middle result after) :
        ExactEvalExpr world calls locals (.call name args) before result after
    | matchValue (value : ExactEvalExpr world calls locals expr before input middle)
        (selected : selectArm input arms = some (bindings, body))
        (branch : ExactEvalExpr world calls (bindings ++ locals) body middle result after) :
        ExactEvalExpr world calls locals (.matchValue expr arms) before result after

  inductive ExactEvalArgs [Field F] [DecidableEq F] (world : Engine.World F) (calls : CallRelation F) :
      Environment F Nat → List (Aiur.Expr F) → Heap F → List (SourceValue F) → Heap F → Prop where
    | nil : ExactEvalArgs world calls locals [] heap [] heap
    | cons (head : ExactEvalExpr world calls locals expr before value middle)
        (tail : ExactEvalArgs world calls locals exprs middle values after) :
        ExactEvalArgs world calls locals (expr :: exprs) before (value :: values) after
end

variable {F : Type} [Field F] [DecidableEq F] {world : Engine.World F} {calls other : CallRelation F}

theorem ExactEvalExpr.mapCalls
    (h : ExactEvalExpr world calls locals expr before result after)
    (transfer : ∀ n args b v a, calls n args b v a → other n args b v a) :
    ExactEvalExpr world other locals expr before result after := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun ls es b vs a _ => ExactEvalArgs world other ls es b vs a) with
  | literal => exact .literal
  | var h => exact .var h
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ h ih => exact .project ih h
  | letValue _ h _ ih1 ih2 => exact .letValue ih1 h ih2
  | store _ ih => exact .store ih
  | load _ h ih => exact .load ih h
  | hint _ h ih => exact .hint ih h
  | neg _ h ih => exact .neg ih h
  | assertEq _ _ h ih1 ih2 => exact .assertEq ih1 ih2 h
  | ptrEq _ _ h1 h2 ih1 ih2 => exact .ptrEq ih1 ih2 h1 h2
  | binary _ _ h ih1 ih2 => exact .binary ih1 ih2 h
  | matchValue _ h _ ih1 ih2 => exact .matchValue ih1 h ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | call _ callee ih => exact .call ih (transfer _ _ _ _ _ callee)

theorem ExactEvalExpr.close
    (h : ExactEvalExpr world (Engine.ExactEvalFn world) locals expr before result after) :
    Engine.ExactEvalExpr world locals expr before result after := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun ls es b vs a _ => Engine.ExactEvalArgs world ls es b vs a) with
  | literal => exact .literal
  | var h => exact .var h
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ h ih => exact .project ih h
  | letValue _ h _ ih1 ih2 => exact .letValue ih1 h ih2
  | store _ ih => exact .store ih
  | load _ h ih => exact .load ih h
  | hint _ h ih => exact .hint ih h
  | neg _ h ih => exact .neg ih h
  | assertEq _ _ h ih1 ih2 => exact .assertEq ih1 ih2 h
  | ptrEq _ _ h1 h2 ih1 ih2 => exact .ptrEq ih1 ih2 h1 h2
  | binary _ _ h ih1 ih2 => exact .binary ih1 ih2 h
  | matchValue _ h _ ih1 ih2 => exact .matchValue ih1 h ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | call _ callee ih => exact .call ih callee

theorem exact_of_closed
    (h : Engine.ExactEvalExpr world locals expr before result after) :
    ExactEvalExpr world (Engine.ExactEvalFn world) locals expr before result after := by
  induction h using Engine.ExactEvalExpr.rec
    (motive_2 := fun ls es b vs a _ => ExactEvalArgs world (Engine.ExactEvalFn world) ls es b vs a)
    (motive_3 := fun _ _ _ _ _ _ => True) with
  | literal => exact .literal
  | var h => exact .var h
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ h ih => exact .project ih h
  | letValue _ h _ ih1 ih2 => exact .letValue ih1 h ih2
  | store _ ih => exact .store ih
  | load _ h ih => exact .load ih h
  | hint _ h ih => exact .hint ih h
  | neg _ h ih => exact .neg ih h
  | assertEq _ _ h ih1 ih2 => exact .assertEq ih1 ih2 h
  | ptrEq _ _ h1 h2 ih1 ih2 => exact .ptrEq ih1 ih2 h1 h2
  | binary _ _ h ih1 ih2 => exact .binary ih1 ih2 h
  | matchValue _ h _ ih1 ih2 => exact .matchValue ih1 h ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | call _ callee ih _ => exact .call ih callee
  | intro => trivial

theorem exact_closed_iff :
    ExactEvalExpr world (Engine.ExactEvalFn world) locals expr before result after ↔
      Engine.ExactEvalExpr world locals expr before result after :=
  ⟨ExactEvalExpr.close, exact_of_closed⟩

theorem ExactEvalExpr.toEvalExpr
    (h : ExactEvalExpr world calls locals expr before result after) :
    EvalExpr world calls locals expr before result after := by
  induction h using ExactEvalExpr.rec
    (motive_2 := fun ls es b vs a _ => EvalArgs world calls ls es b vs a) with
  | literal => exact .literal
  | var h => exact .var h
  | tuple _ ih => exact .tuple ih
  | construct _ ih => exact .construct ih
  | project _ h ih => exact .project ih h
  | letValue _ h _ ih1 ih2 => exact .letValue ih1 h ih2
  | store _ ih => exact .store ih
  | load _ h ih => exact .load ih h
  | hint _ h ih => exact .hint ih h
  | neg _ h ih => exact .neg ih h
  | assertEq _ _ h ih1 ih2 => exact .assertEq ih1 ih2 h
  | ptrEq _ _ h1 h2 ih1 ih2 =>
      split_ifs with heq
      · subst heq
        exact EvalExpr.ptrEq (equal := true) ih1 ih2 h1 h2 (fun _ => .refl _)
      · exact EvalExpr.ptrEq (equal := false) ih1 ih2 h1 h2 (fun h => by cases h)
  | binary _ _ h ih1 ih2 => exact .binary ih1 ih2 h
  | call _ callee ih => exact .call ih callee
  | matchValue _ h _ ih1 ih2 => exact .matchValue ih1 h ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

theorem ExactEvalArgs.toEvalArgs :
    ∀ {locals exprs before values after},
      ExactEvalArgs world calls locals exprs before values after →
      EvalArgs world calls locals exprs before values after
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons h t => .cons h.toEvalExpr t.toEvalArgs

theorem exact_constant_evaluates {locals : Environment F Nat} {heap : Heap F} (constant : Constant F) :
    ExactEvalExpr world calls locals constant.toExpr heap constant.toValue heap := by
  have children (items : List (Constant F))
      (smaller : ∀ item ∈ items, sizeOf item < sizeOf constant) :
      ExactEvalArgs world calls locals (items.map Constant.toExpr) heap
        (items.map (Value.mapAddress Empty.elim)) heap := by
    induction items with
    | nil => exact .nil
    | cons item items ih =>
        exact .cons (exact_constant_evaluates item) (ih (fun x hx => smaller x (by simp [hx])))
  cases constant with
  | field =>
      simpa [Constant.toExpr, Constant.toValue, Value.mapAddress] using
        (@ExactEvalExpr.literal F _ _ world calls locals _ heap)
  | ptr _ address => exact Empty.elim address
  | tuple items =>
      simpa only [Constant.toExpr, Constant.toValue, Value.mapAddress] using
        ExactEvalExpr.tuple (children items (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega))
  | construct _ _ items =>
      simpa only [Constant.toExpr, Constant.toValue, Value.mapAddress] using
        ExactEvalExpr.construct (children items (by intros; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega))
termination_by sizeOf constant
decreasing_by exact smaller _ (by simp)

end OpenCore

/-! ### Core runtime & specialization convenience bridges -/

theorem Source.coreRun_spec_exact [Field F] [DecidableEq F] {s : Source F}
    {hints : s.CoreHintProvider} {name args fuel result heap}
    (run : s.coreRun name args fuel hints = .ok (result, heap)) :
    s.checkEntry name = .ok () ∧ Engine.ExactEvalFn s.coreWorld name args [] result heap := by
  cases entry : s.checkEntry name with
  | error e => simp [Source.coreRun, entry, bind, Except.bind] at run
  | ok u =>
      cases u
      cases prepared : s.coreWorld.prepare name args with
      | error e => simp [Source.coreRun, entry, prepared, Except.mapError, bind, Except.bind] at run
      | ok pair =>
          rcases pair with ⟨locals, body⟩
          have executed : Engine.evalExprWith s.coreWorld hints locals fuel body [] = .ok (result, heap) := by
            cases h : Engine.evalExprWith s.coreWorld hints locals fuel body [] with
            | error _ => simp [Source.coreRun, entry, prepared, h, Except.mapError, bind, Except.bind] at run
            | ok _ => simpa [Source.coreRun, entry, prepared, h, Except.mapError, bind, Except.bind] using run
          exact ⟨rfl, .intro prepared (Engine.evalExpr_spec_exact executed)⟩

theorem Specialized.coreExactEvalFn_iff [Field F] [DecidableEq F] {s : Source F} {entries : List String}
    (q : Specialized s entries) (reachable : name ∈ callableNames q.program) :
    Engine.ExactEvalFn s.coreWorld name args before result after ↔
      Aiur.ExactEvalFn q.program name args before result after :=
  (Engine.exactEvalFn_iff q.coreAgreement reachable).trans Engine.ExactEvalFn.iff_core

end Aiur.Generic

/-! ## 6. Module-level Exact Evaluation (`Aiur.Modules`) -/

namespace Aiur.Modules

variable {F : Type} [Field F] [DecidableEq F] {program : Program F}

/-- Exact-address big-step evaluation for a prepared module entrypoint. -/
def Prepared.ExactEvalFn (p : Prepared program) (name : String) (args : List (SourceValue F))
    (value : SourceValue F) (heap : Heap F) : Prop :=
  ∃ entry, p.find? name = some entry ∧
    Generic.SourceSemantics.ExactEvalFn p.environment.source.world entry.resolved.name args [] value heap

theorem Prepared.ExactEvalFn.toEvalFn {p : Prepared program}
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (h : p.ExactEvalFn name args value heap) : p.EvalFn name args value heap := by
  obtain ⟨entry, selected, evaluated⟩ := h
  exact ⟨entry, selected, evaluated.toEvalFn⟩

/-- Successful execution of `Prepared.run` yields an exact-address source derivation. -/
theorem Prepared.run_exact_spec {p : Prepared program} {hints : p.environment.source.HintProvider}
    {name : String} {args : List (SourceValue F)} {fuel : Nat}
    {value : SourceValue F} {heap : Heap F}
    (executed : p.run name args fuel hints = .ok (value, heap)) :
    p.ExactEvalFn name args value heap := by
  cases selected : p.find? name with
  | none => simp [Prepared.run, selected] at executed
  | some entry =>
      simp only [Prepared.run, selected] at executed
      exact ⟨entry, selected, (Generic.Source.run_spec_exact executed).2⟩

end Aiur.Modules

/-! ## 7. Axiom Pins -/

/-- info: 'Aiur.Generic.Source.run_spec_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Generic.Source.run_spec_exact

/-- info: 'Aiur.Modules.Prepared.run_exact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Modules.Prepared.run_exact_spec

/-- info: 'Aiur.Generic.SourceSemantics.ExactEvalFn.openCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Generic.SourceSemantics.ExactEvalFn.openCalls

/-- info: 'Aiur.Generic.Engine.ExactEvalFn.iff_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Aiur.Generic.Engine.ExactEvalFn.iff_core
