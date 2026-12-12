import Aiur.Generic.Observe
import Aiur.Generic.OpenCore
import Mathlib.Data.List.Dedup

set_option autoImplicit false

/-!
# Calls claimed by a bounded table

An observed derivation (`ObsFn`) records every call with its callee, arguments and the heap at
entry. `CallsClaimed names claimed calls` says that every recorded call of a callee in `names`
has arguments represented in a ROM by an argument list `claimed` lists for that callee.
`ClaimTable claimed N` says `claimed` lists at most `N` argument lists per callee.

Together they bound the distinct field arguments at every position:
`CallsClaimed.fieldArgsBoundedOn` gives `FieldArgsBoundedOn names calls N`, at most `N`
distinct field elements at every argument position of every callee in `names`.

The core semantics with every call constrained (`Engine.EvalFnOk`) is the least call relation
closed under a function step whose call satisfies a predicate. It is the invariant the
refinement steps carry from the circuit's claims to the source calls.
-/

namespace Aiur.Generic.SourceSemantics

variable {F : Type}

/-- The argument lists a table claims, at most `N` for each callee in `names`. -/
def ClaimTable (names : String → Prop) (claimed : String → List (Value F) → Prop) (N : Nat) :
    Prop :=
  ∀ name, names name →
    ∃ table : List (List (Value F)), table.length ≤ N ∧ ∀ args, claimed name args → args ∈ table

/-- **The calls are claimed**: every recorded call of a callee in `names` has arguments that a
ROM represents, relative to the heap at the call, by an argument list `claimed` lists. -/
def CallsClaimed (names : String → Prop) (rom : ROM F) (claimed : String → List (Value F) → Prop)
    (calls : List (Call F)) : Prop :=
  ∀ c ∈ calls, names c.name → ∃ targets, claimed c.name targets ∧ RepresentsArgs rom c.heap c.args targets

/-- The field elements the calls `cs` of `name` pass at argument position `j`. -/
def fieldArgsAt (name : String) (j : Nat) (cs : List (Call F)) : List F :=
  cs.filterMap fun c =>
    if c.name = name then
      match (c.args[j]? : Option (SourceValue F)) with
      | some (.field x) => some x
      | _ => none
    else none

/-- At most `N` distinct field elements at every argument position of every callee in
`names`. -/
def FieldArgsBoundedOn [DecidableEq F] (names : String → Prop) (cs : List (Call F)) (N : Nat) :
    Prop :=
  ∀ name, names name → ∀ j, (fieldArgsAt name j cs).dedup.length ≤ N

/-- The field element at position `j` of a target argument list, if there is one. -/
def targetField (j : Nat) (targets : List (Value F)) : Option F :=
  match targets[j]? with
  | some (.field x) => some x
  | _ => none

theorem represents_field {rom : ROM F} {heap : Heap F} {x : F} {target : Value F}
    (related : Represents rom heap (.field x) target) : target = .field x := by
  cases related
  rfl

theorem targetField_of_represents {rom : ROM F} {heap : Heap F} {args : List (SourceValue F)}
    {targets : List (Value F)} (related : RepresentsArgs rom heap args targets) {j : Nat} {x : F}
    (found : args[j]? = some (.field x)) : targetField j targets = some x := by
  induction related generalizing j with
  | nil => simp at found
  | cons head _ ih =>
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          rw [targetField, List.getElem?_cons_zero, represents_field head]
      | succ j =>
          simp only [List.getElem?_cons_succ] at found
          have := ih found
          simpa [targetField] using this

/-- **Distinct field arguments are bounded by the claim table.** -/
theorem CallsClaimed.fieldArgsBoundedOn [DecidableEq F] {names : String → Prop} {rom : ROM F}
    {claimed : String → List (Value F) → Prop} {calls : List (Call F)} {N : Nat}
    (table : ClaimTable names claimed N) (holds : CallsClaimed names rom claimed calls) :
    FieldArgsBoundedOn names calls N := by
  intro name member j
  obtain ⟨rows, length, listed⟩ := table name member
  refine le_trans (List.Subperm.length_le ?_)
    (le_trans (List.length_filterMap_le (targetField j) rows) length)
  refine (List.nodup_dedup _).subperm fun x present => ?_
  rw [List.mem_dedup] at present
  simp only [fieldArgsAt, List.mem_filterMap] at present
  obtain ⟨c, inside, picked⟩ := present
  split at picked
  · rename_i named
    split at picked
    · rename_i y found
      cases picked
      obtain ⟨targets, claim, related⟩ := holds c inside (named ▸ member)
      exact List.mem_filterMap.mpr ⟨targets, listed targets (named ▸ claim),
        targetField_of_represents related found⟩
    · cases picked
  · cases picked

theorem CallsClaimed.mono {names : String → Prop} {rom : ROM F}
    {claimed : String → List (Value F) → Prop} {calls calls' : List (Call F)}
    (sub : calls ⊆ calls') (holds : CallsClaimed names rom claimed calls') :
    CallsClaimed names rom claimed calls :=
  fun c member => holds c (sub member)

end Aiur.Generic.SourceSemantics

namespace Aiur.Generic.Engine

variable {F : Type} [Field F] [DecidableEq F]

/-- **Core evaluation with every call constrained**: the least call relation closed under a
function step whose call, the root included, satisfies `ok`. -/
def EvalFnOk (world : World F) (ok : CallRelation F) : CallRelation F :=
  fun name args before result after => ∀ R : CallRelation F,
    (∀ n xs ls e b v a, ok n xs b v a → world.prepare n xs = .ok (ls, e) →
      OpenCore.EvalExpr world R ls e b v a → R n xs b v a) →
    R name args before result after

variable {world : World F} {ok : CallRelation F}

theorem EvalFnOk.intro {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {locals : Environment F Nat} {expr : Aiur.Expr F}
    (holds : ok name args before result after)
    (prepared : world.prepare name args = .ok (locals, expr))
    (body : OpenCore.EvalExpr world (EvalFnOk world ok) locals expr before result after) :
    EvalFnOk world ok name args before result after :=
  fun R step => step _ _ _ _ _ _ _ holds prepared (body.mapCalls fun _ _ _ _ _ h => h R step)

theorem EvalFnOk.ok_of {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} (evaluated : EvalFnOk world ok name args before result after) :
    ok name args before result after :=
  evaluated ok (fun _ _ _ _ _ _ _ holds _ _ => holds)

/-- Forgetting the constraint gives a core evaluation. -/
theorem EvalFnOk.toEvalFn {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} (evaluated : EvalFnOk world ok name args before result after) :
    EvalFn world name args before result after :=
  evaluated (EvalFn world) (fun _ _ _ _ _ _ _ _ prepared body => .intro prepared body.close)

theorem EvalFnOk.mono {other : CallRelation F} (weaker : ∀ n xs b v a, ok n xs b v a → other n xs b v a)
    {name : String} {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    (evaluated : EvalFnOk world ok name args before result after) :
    EvalFnOk world other name args before result after :=
  evaluated (EvalFnOk world other)
    (fun _ _ _ _ _ _ _ holds prepared body => .intro (weaker _ _ _ _ _ holds) prepared body)

/-- An open evaluation of an expression in scope calls only names in scope. -/
theorem _root_.Aiur.Generic.OpenCore.EvalExpr.scoped {calls : CallRelation F} {names : List String}
    {hintType : Aiur.Ty → Bool} {locals : Environment F Nat} {expr : Aiur.Expr F}
    {before after : Heap F} {result : SourceValue F}
    (ev : OpenCore.EvalExpr world calls locals expr before result after) :
    inScope names hintType expr = true →
      OpenCore.EvalExpr world (fun n xs b v a => n ∈ names ∧ calls n xs b v a)
        locals expr before result after := by
  induction ev using OpenCore.EvalExpr.rec
    (motive_2 := fun ls es b vs h _ => (∀ e ∈ es, inScope names hintType e = true) →
      OpenCore.EvalArgs world (fun n xs b v a => n ∈ names ∧ calls n xs b v a) ls es b vs h) with
  | literal => intro _; exact .literal
  | var h => intro _; exact .var h
  | tuple _ ih => intro h; exact .tuple (ih (by simpa [inScope] using h))
  | construct _ ih => intro h; exact .construct (ih (by simpa [inScope] using h))
  | project _ op ih => intro h; exact .project (ih (by simpa [inScope] using h)) op
  | letValue _ matched _ ih1 ih2 =>
      intro h
      simp only [inScope, Bool.and_eq_true] at h
      exact .letValue (ih1 h.1) matched (ih2 h.2)
  | store _ ih => intro h; exact .store (ih (by simpa [inScope] using h))
  | load _ op ih => intro h; exact .load (ih (by simpa [inScope] using h)) op
  | hint _ typed ih =>
      intro h
      simp only [inScope, Bool.and_eq_true] at h
      exact .hint (ih h.2) typed
  | neg _ op ih => intro h; exact .neg (ih (by simpa [inScope] using h)) op
  | assertEq _ _ op ih1 ih2 =>
      intro h
      simp only [inScope, Bool.and_eq_true] at h
      exact .assertEq (ih1 h.1) (ih2 h.2) op
  | ptrEq _ _ h1 h2 s ih1 ih2 =>
      intro h
      simp only [inScope, Bool.and_eq_true] at h
      exact .ptrEq (ih1 h.1) (ih2 h.2) h1 h2 s
  | binary _ _ op ih1 ih2 =>
      intro h
      simp only [inScope, Bool.and_eq_true] at h
      exact .binary (ih1 h.1) (ih2 h.2) op
  | call _ callee ih =>
      intro h
      simp only [inScope, Bool.and_eq_true, List.contains_iff_mem, List.all_map, List.all_eq_true,
        Function.comp_def, id_eq] at h
      exact .call (ih h.2) ⟨h.1, callee⟩
  | matchValue _ selected _ ih1 ih2 =>
      intro h
      simp only [inScope, Bool.and_eq_true, List.all_map, List.all_eq_true, Function.comp_def,
        id_eq] at h
      exact .matchValue (ih1 h.1) selected (ih2 (selected_inScope selected h.2))
  | nil => exact .nil
  | cons _ _ ih1 ih2 =>
      rename_i h
      exact .cons (ih1 (h _ (by simp))) (ih2 (fun e he => h e (by simp [he])))

/-- In a world whose prepared bodies are in scope, a constrained evaluation of a name in scope
calls only names in scope. -/
theorem EvalFnOk.scoped {names : List String} {hintType : Aiur.Ty → Bool}
    (closed : ∀ n ∈ names, ∀ args ls e, world.prepare n args = .ok (ls, e) →
      inScope names hintType e = true)
    {name : String} {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    (evaluated : EvalFnOk world ok name args before result after) (member : name ∈ names) :
    EvalFnOk world (fun n xs b v a => n ∈ names ∧ ok n xs b v a) name args before result after :=
  evaluated (fun n xs b v a => n ∈ names →
      EvalFnOk world (fun n xs b v a => n ∈ names ∧ ok n xs b v a) n xs b v a)
    (fun n _ _ _ _ _ _ holds prepared body inside =>
      .intro ⟨inside, holds⟩ prepared
        ((body.scoped (closed n inside _ _ _ prepared)).mapCalls
          fun _ _ _ _ _ h => h.2 h.1))
    member

end Aiur.Generic.Engine
