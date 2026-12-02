import Aiur.Generic.Observe
import Aiur.Generic.LookupFacts
import Aiur.Generic.LawfulBEq

set_option autoImplicit false

/-! # Moving derivations between source worlds

Two source worlds (`Aiur.Generic.SourceSemantics.World`) may run the same functions: a
library both programs include. A derivation in the first world of such a function is then a
derivation in the second, provided everything the derivation reads from the world agrees:

* the preparation of every function it calls (`World.prepare`: parameter binding and body);
* every pattern it matches (`World.matchPattern`, which reads the world's constants);
* every global it evaluates (`World.constant`);
* the type check of every hint it takes (`World.typed`).

`Closed w₁ w₂ S types e` says this of an expression: its calls name functions of `S` and
its patterns, globals and hints agree in the two worlds. `Agree w₁ w₂ S` says that the
functions of `S` are prepared alike and their prepared bodies are `Closed`. Under it
`EvalFn.transfer` and `ObsFn.transfer` move a derivation of a function of `S`, by mutual
induction over the five relations. Nothing here depends on a particular program. -/

namespace MultiStarkSource.Transfer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

variable {F : Type} [DecidableEq F]

/-- A pattern matches alike in two worlds. -/
def PatAgree (w₁ w₂ : World F) (types : Types) (p : Generic.Pattern F) : Prop :=
  ∀ heap v, w₁.matchPattern types heap p v = w₂.matchPattern types heap p v

/-- **An expression closed over `S`**: every call names a function of `S`, and every pattern,
global and hint agrees in the two worlds. -/
inductive Closed (w₁ w₂ : World F) (S : String → Prop) : Types → Generic.Expr F → Prop where
  | literal {types : Types} {x : F} : Closed w₁ w₂ S types (.literal x)
  | var {types : Types} {name : String} : Closed w₁ w₂ S types (.var name)
  | global {types : Types} {name : String} {type : Generic.Ty}
      (agree : w₁.constant name (type.subst types) = w₂.constant name (type.subst types))
      (body : ∀ pattern body, w₁.constant name (type.subst types) = .ok pattern →
        Consts.toExpr pattern = .ok body → Closed w₁ w₂ S [] body) :
      Closed w₁ w₂ S types (.global name (some type))
  | globalNone {types : Types} {name : String} : Closed w₁ w₂ S types (.global name none)
  | tuple {types : Types} {es : List (Generic.Expr F)} (items : ∀ e ∈ es, Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.tuple es)
  | array {types : Types} {es : List (Generic.Expr F)} (items : ∀ e ∈ es, Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.array es)
  | «repeat» {types : Types} {e : Generic.Expr F} {n : Nat} (value : Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.repeat e n)
  | index {types : Types} {e : Generic.Expr F} {i : Nat} (value : Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.index e i)
  | slice {types : Types} {e : Generic.Expr F} {i : Nat} {j : Option Nat}
      (value : Closed w₁ w₂ S types e) : Closed w₁ w₂ S types (.slice e i j)
  | construct {types : Types} {name : String} {args : Option (List Generic.Ty)} {ctor : String}
      {es : List (Generic.Expr F)} (items : ∀ e ∈ es, Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.construct name args ctor es)
  | constructAs {types : Types} {params : List String} {t : Generic.Ty} {ctor : String}
      {es : List (Generic.Expr F)} (items : ∀ e ∈ es, Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.constructAs params t ctor es)
  | record {types : Types} {head} {es : List (Generic.Expr F)}
      (items : ∀ e ∈ es, Closed w₁ w₂ S types e) : Closed w₁ w₂ S types (.record head es)
  | member {types : Types} {e : Generic.Expr F} {field} (value : Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.member e field)
  | update {types : Types} {paths} {es : List (Generic.Expr F)}
      (items : ∀ e ∈ es, Closed w₁ w₂ S types e) : Closed w₁ w₂ S types (.update paths es)
  | builtin {types : Types} {op} {es : List (Generic.Expr F)}
      (items : ∀ e ∈ es, Closed w₁ w₂ S types e) : Closed w₁ w₂ S types (.builtin op es)
  | project {types : Types} {e : Generic.Expr F} {i : Nat} (value : Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.project e i)
  | letValue {types : Types} {p : Generic.Pattern F} {e b : Generic.Expr F} (pat : PatAgree w₁ w₂ types p)
      (value : Closed w₁ w₂ S types e) (body : Closed w₁ w₂ S types b) :
      Closed w₁ w₂ S types (.letValue p e b)
  | store {types : Types} {e : Generic.Expr F} (value : Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.store e)
  | load {types : Types} {e : Generic.Expr F} (value : Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.load e)
  | hint {types : Types} {t : Generic.Ty} {e : Generic.Expr F} {channel : String}
      (typed : ∀ c, w₁.typed (t.subst types).toCore c = w₂.typed (t.subst types).toCore c)
      (key : Closed w₁ w₂ S types e) : Closed w₁ w₂ S types (.hint t e channel)
  | neg {types : Types} {e : Generic.Expr F} (value : Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.neg e)
  | binary {types : Types} {op} {l r : Generic.Expr F} (left : Closed w₁ w₂ S types l)
      (right : Closed w₁ w₂ S types r) : Closed w₁ w₂ S types (.binary op l r)
  | call {types : Types} {name : String} {typeArgs : Option (List Generic.Ty)} {es : List (Generic.Expr F)}
      (callee : S (instanceName types name typeArgs))
      (items : ∀ e ∈ es, Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.call name typeArgs es)
  | matchValue {types : Types} {e : Generic.Expr F} {arms : List (Generic.Pattern F × Generic.Expr F)}
      (value : Closed w₁ w₂ S types e)
      (pats : ∀ a ∈ arms, PatAgree w₁ w₂ types a.1)
      (bodies : ∀ a ∈ arms, Closed w₁ w₂ S types a.2) :
      Closed w₁ w₂ S types (.matchValue e arms)
  | control {types : Types} {k} {e : Generic.Expr F} (body : Closed w₁ w₂ S types e) :
      Closed w₁ w₂ S types (.control k e)

/-- **Two worlds agree on the functions `S`**: they prepare them alike, and the prepared
bodies are closed over `S`. -/
structure Agree (w₁ w₂ : World F) (S : String → Prop) : Prop where
  prepare : ∀ name, S name → ∀ args, w₁.prepare name args = w₂.prepare name args
  closed : ∀ name, S name → ∀ args types locals expr,
    w₁.prepare name args = .ok (types, locals, expr) → Closed w₁ w₂ S types expr

section Transfer

variable {w₁ w₂ : World F} {S : String → Prop}

/-- Arm selection reads only the arms' patterns. -/
theorem selectArm_agree {types : Types} {heap : Heap F} {v : SourceValue F} :
    ∀ {arms : List (Generic.Pattern F × Generic.Expr F)}, (∀ a ∈ arms, PatAgree w₁ w₂ types a.1) →
      SourceSemantics.selectArm w₁ types heap v arms = SourceSemantics.selectArm w₂ types heap v arms
  | [], _ => rfl
  | (p, b) :: arms, h => by
    have hp : w₁.matchPattern types heap p v = w₂.matchPattern types heap p v :=
      h (p, b) List.mem_cons_self heap v
    have ih : SourceSemantics.selectArm w₁ types heap v arms = SourceSemantics.selectArm w₂ types heap v arms :=
      selectArm_agree fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [SourceSemantics.selectArm, hp, ih]

/-- The selected arm is one of the arms. -/
theorem selectArm_mem {w : World F} {types : Types} {heap : Heap F} {v : SourceValue F}
    {bindings : Environment F Nat} {body : Generic.Expr F} :
    ∀ {arms : List (Generic.Pattern F × Generic.Expr F)},
      SourceSemantics.selectArm w types heap v arms = .ok (some (bindings, body)) → ∃ p, (p, body) ∈ arms
  | [], h => by simp [SourceSemantics.selectArm, pure, Except.pure] at h
  | (p, b) :: arms, h => by
    cases hm : w.matchPattern types heap p v with
    | error e => simp [SourceSemantics.selectArm, hm, bind, Except.bind] at h
    | ok r =>
      cases r with
      | none =>
        simp only [SourceSemantics.selectArm, hm, bind, Except.bind] at h
        obtain ⟨q, hq⟩ := selectArm_mem h
        exact ⟨q, List.mem_cons_of_mem _ hq⟩
      | some bs =>
        simp [SourceSemantics.selectArm, hm, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨p, List.mem_cons_self⟩

private theorem closed_head {types : Types} {e : Generic.Expr F} {es : List (Generic.Expr F)}
    (h : ∀ x ∈ e :: es, Closed w₁ w₂ S types x) : Closed w₁ w₂ S types e :=
  h e List.mem_cons_self

private theorem closed_tail {types : Types} {e : Generic.Expr F} {es : List (Generic.Expr F)}
    (h : ∀ x ∈ e :: es, Closed w₁ w₂ S types x) : ∀ x ∈ es, Closed w₁ w₂ S types x :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem arm_closed {types : Types} {arms : List (Generic.Pattern F × Generic.Expr F)} {body : Generic.Expr F}
    {w : World F} {heap : Heap F} {v : SourceValue F} {bindings : Environment F Nat}
    (h : ∀ a ∈ arms, Closed w₁ w₂ S types a.2)
    (sel : SourceSemantics.selectArm w types heap v arms = .ok (some (bindings, body))) :
    Closed w₁ w₂ S types body := by
  obtain ⟨p, hp⟩ := selectArm_mem sel
  exact h _ hp

/-- **A derivation of a function of `S` in `w₁` is one in `w₂`** when the worlds agree on
`S`. -/
theorem EvalFn.transfer [Field F] (ag : Agree w₁ w₂ S) {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F}
    (ev : EvalFn w₁ name args before result after) (hS : S name) :
    EvalFn w₂ name args before result after := by
  revert hS
  induction ev using EvalFn.rec
    (motive_1 := fun types locals expr before result after _ =>
      Closed w₁ w₂ S types expr → EvalExpr w₂ types locals expr before result after)
    (motive_2 := fun types locals exprs before values after _ =>
      (∀ e ∈ exprs, Closed w₁ w₂ S types e) → EvalArgs w₂ types locals exprs before values after)
    (motive_4 := fun types locals expr before target result after _ =>
      Closed w₁ w₂ S types expr → EvalExit w₂ types locals expr before target result after)
    (motive_5 := fun types locals exprs before target result after _ =>
      (∀ e ∈ exprs, Closed w₁ w₂ S types e) →
        EvalArgsExit w₂ types locals exprs before target result after) with
  | block _ ih => rename_i hc; cases hc with | control h => exact .block (ih h)
  | blockExit _ ih => rename_i hc; cases hc with | control h => exact .blockExit (ih h)
  | literal => exact .literal
  | var lookup => exact .var lookup
  | global lookup interpreted _ ih =>
    rename_i hc
    cases hc with
    | global agree body =>
      exact .global (agree.symm.trans lookup) interpreted (ih (body _ _ lookup interpreted))
  | tuple _ ih => rename_i hc; cases hc with | tuple h => exact .tuple (ih h)
  | array _ ih => rename_i hc; cases hc with | array h => exact .array (ih h)
  | «repeat» _ ih => rename_i hc; cases hc with | «repeat» h => exact .«repeat» (ih h)
  | index _ projected ih => rename_i hc; cases hc with | index h => exact .index (ih h) projected
  | slice _ sliced ih => rename_i hc; cases hc with | slice h => exact .slice (ih h) sliced
  | builtin _ applied ih => rename_i hc; cases hc with | builtin h => exact .builtin (ih h) applied
  | update _ updated ih => rename_i hc; cases hc with | update h => exact .update (ih h) updated
  | record _ ih => rename_i hc; cases hc with | record h => exact .record (ih h)
  | member _ projected ih =>
    rename_i hc; cases hc with | member h => exact .member (ih h) projected
  | construct _ ih => rename_i hc; cases hc with | construct h => exact .construct (ih h)
  | constructAs _ ih => rename_i hc; cases hc with | constructAs h => exact .constructAs (ih h)
  | project _ projected ih =>
    rename_i hc; cases hc with | project h => exact .project (ih h) projected
  | letValue _ matched _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | letValue pat value body =>
      exact .letValue (ih₁ value) ((pat _ _).symm.trans matched) (ih₂ body)
  | store _ ih => rename_i hc; cases hc with | store h => exact .store (ih h)
  | load _ loaded ih => rename_i hc; cases hc with | load h => exact .load (ih h) loaded
  | hint _ typed ih =>
    rename_i hc; cases hc with | hint ty key => exact .hint (ih key) ((ty _).symm.trans typed)
  | neg _ operation ih => rename_i hc; cases hc with | neg h => exact .neg (ih h) operation
  | binary _ _ operation ih₁ ih₂ =>
    rename_i hc; cases hc with | binary l r => exact .binary (ih₁ l) (ih₂ r) operation
  | call _ _ ih₁ ih₂ =>
    rename_i hc; cases hc with | call callee items => exact .call (ih₁ items) (ih₂ callee)
  | matchValue _ selected _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | matchValue value pats bodies =>
      exact .matchValue (ih₁ value)
        ((selectArm_agree pats).symm.trans selected)
        (ih₂ (arm_closed bodies selected))
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => rename_i hc; exact .cons (ih₁ (closed_head hc)) (ih₂ (closed_tail hc))
  | intro prepared _ ih =>
    intro hS
    exact .intro ((ag.prepare _ hS _).symm.trans prepared)
      (ih (ag.closed _ hS _ _ _ _ prepared))
  | returned prepared _ ih =>
    intro hS
    exact .returned ((ag.prepare _ hS _).symm.trans prepared)
      (ih (ag.closed _ hS _ _ _ _ prepared))
  | exit _ ih => rename_i hc; cases hc with | control h => exact .exit (ih h)
  | exitPayload _ ih => rename_i hc; cases hc with | control h => exact .exitPayload (ih h)
  | fromBlock different _ ih =>
    rename_i hc; cases hc with | control h => exact .fromBlock different (ih h)
  | fromGlobal lookup interpreted _ ih =>
    rename_i hc
    cases hc with
    | global agree body =>
      exact .fromGlobal (agree.symm.trans lookup) interpreted (ih (body _ _ lookup interpreted))
  | fromTuple _ ih => rename_i hc; cases hc with | tuple h => exact .fromTuple (ih h)
  | fromArray _ ih => rename_i hc; cases hc with | array h => exact .fromArray (ih h)
  | fromRepeat _ ih => rename_i hc; cases hc with | «repeat» h => exact .fromRepeat (ih h)
  | fromIndex _ ih => rename_i hc; cases hc with | index h => exact .fromIndex (ih h)
  | fromSlice _ ih => rename_i hc; cases hc with | slice h => exact .fromSlice (ih h)
  | fromBuiltin _ ih => rename_i hc; cases hc with | builtin h => exact .fromBuiltin (ih h)
  | fromUpdate _ ih => rename_i hc; cases hc with | update h => exact .fromUpdate (ih h)
  | fromRecord _ ih => rename_i hc; cases hc with | record h => exact .fromRecord (ih h)
  | fromMember _ ih => rename_i hc; cases hc with | member h => exact .fromMember (ih h)
  | fromConstruct _ ih => rename_i hc; cases hc with | construct h => exact .fromConstruct (ih h)
  | fromConstructAs _ ih =>
    rename_i hc; cases hc with | constructAs h => exact .fromConstructAs (ih h)
  | fromProject _ ih => rename_i hc; cases hc with | project h => exact .fromProject (ih h)
  | fromLetValue _ ih => rename_i hc; cases hc with | letValue _ h _ => exact .fromLetValue (ih h)
  | letBody _ matched _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | letValue pat value body =>
      exact .letBody (ih₁ value) ((pat _ _).symm.trans matched) (ih₂ body)
  | fromStore _ ih => rename_i hc; cases hc with | store h => exact .fromStore (ih h)
  | fromLoad _ ih => rename_i hc; cases hc with | load h => exact .fromLoad (ih h)
  | fromHint _ ih => rename_i hc; cases hc with | hint _ h => exact .fromHint (ih h)
  | fromNeg _ ih => rename_i hc; cases hc with | neg h => exact .fromNeg (ih h)
  | binaryLeft _ ih => rename_i hc; cases hc with | binary l _ => exact .binaryLeft (ih l)
  | binaryRight _ _ ih₁ ih₂ =>
    rename_i hc; cases hc with | binary l r => exact .binaryRight (ih₁ l) (ih₂ r)
  | fromCall _ ih => rename_i hc; cases hc with | call _ items => exact .fromCall (ih items)
  | fromMatchValue _ ih =>
    rename_i hc; cases hc with | matchValue value _ _ => exact .fromMatchValue (ih value)
  | matchBody _ selected _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | matchValue value pats bodies =>
      exact .matchBody (ih₁ value)
        ((selectArm_agree pats).symm.trans selected)
        (ih₂ (arm_closed bodies selected))
  | head _ ih => rename_i hc; exact .head (ih (closed_head hc))
  | tail _ _ ih₁ ih₂ => rename_i hc; exact .tail (ih₁ (closed_head hc)) (ih₂ (closed_tail hc))

/-- **An observed derivation of a function of `S` in `w₁` is one in `w₂`**, with the same
calls, when the worlds agree on `S`. -/
theorem ObsFn.transfer [Field F] (ag : Agree w₁ w₂ S) {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn w₁ name args before result after calls) (hS : S name) :
    ObsFn w₂ name args before result after calls := by
  revert hS
  induction ev using ObsFn.rec
    (motive_1 := fun types locals expr before result after calls _ =>
      Closed w₁ w₂ S types expr → ObsExpr w₂ types locals expr before result after calls)
    (motive_2 := fun types locals exprs before values after calls _ =>
      (∀ e ∈ exprs, Closed w₁ w₂ S types e) →
        ObsArgs w₂ types locals exprs before values after calls)
    (motive_4 := fun types locals expr before target result after calls _ =>
      Closed w₁ w₂ S types expr → ObsExit w₂ types locals expr before target result after calls)
    (motive_5 := fun types locals exprs before target result after calls _ =>
      (∀ e ∈ exprs, Closed w₁ w₂ S types e) →
        ObsArgsExit w₂ types locals exprs before target result after calls) with
  | block _ ih => rename_i hc; cases hc with | control h => exact .block (ih h)
  | blockExit _ ih => rename_i hc; cases hc with | control h => exact .blockExit (ih h)
  | literal => exact .literal
  | var lookup => exact .var lookup
  | global lookup interpreted _ ih =>
    rename_i hc
    cases hc with
    | global agree body =>
      exact .global (agree.symm.trans lookup) interpreted (ih (body _ _ lookup interpreted))
  | tuple _ ih => rename_i hc; cases hc with | tuple h => exact .tuple (ih h)
  | array _ ih => rename_i hc; cases hc with | array h => exact .array (ih h)
  | «repeat» _ ih => rename_i hc; cases hc with | «repeat» h => exact .«repeat» (ih h)
  | index _ projected ih => rename_i hc; cases hc with | index h => exact .index (ih h) projected
  | slice _ sliced ih => rename_i hc; cases hc with | slice h => exact .slice (ih h) sliced
  | builtin _ applied ih => rename_i hc; cases hc with | builtin h => exact .builtin (ih h) applied
  | update _ updated ih => rename_i hc; cases hc with | update h => exact .update (ih h) updated
  | record _ ih => rename_i hc; cases hc with | record h => exact .record (ih h)
  | member _ projected ih =>
    rename_i hc; cases hc with | member h => exact .member (ih h) projected
  | construct _ ih => rename_i hc; cases hc with | construct h => exact .construct (ih h)
  | constructAs _ ih => rename_i hc; cases hc with | constructAs h => exact .constructAs (ih h)
  | project _ projected ih =>
    rename_i hc; cases hc with | project h => exact .project (ih h) projected
  | letValue _ matched _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | letValue pat value body =>
      exact .letValue (ih₁ value) ((pat _ _).symm.trans matched) (ih₂ body)
  | store _ ih => rename_i hc; cases hc with | store h => exact .store (ih h)
  | load _ loaded ih => rename_i hc; cases hc with | load h => exact .load (ih h) loaded
  | hint _ typed ih =>
    rename_i hc; cases hc with | hint ty key => exact .hint (ih key) ((ty _).symm.trans typed)
  | neg _ operation ih => rename_i hc; cases hc with | neg h => exact .neg (ih h) operation
  | binary _ _ operation ih₁ ih₂ =>
    rename_i hc; cases hc with | binary l r => exact .binary (ih₁ l) (ih₂ r) operation
  | call _ _ ih₁ ih₂ =>
    rename_i hc; cases hc with | call callee items => exact .call (ih₁ items) (ih₂ callee)
  | matchValue _ selected _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | matchValue value pats bodies =>
      exact .matchValue (ih₁ value)
        ((selectArm_agree pats).symm.trans selected)
        (ih₂ (arm_closed bodies selected))
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => rename_i hc; exact .cons (ih₁ (closed_head hc)) (ih₂ (closed_tail hc))
  | intro prepared _ ih =>
    intro hS
    exact .intro ((ag.prepare _ hS _).symm.trans prepared)
      (ih (ag.closed _ hS _ _ _ _ prepared))
  | returned prepared _ ih =>
    intro hS
    exact .returned ((ag.prepare _ hS _).symm.trans prepared)
      (ih (ag.closed _ hS _ _ _ _ prepared))
  | exit _ ih => rename_i hc; cases hc with | control h => exact .exit (ih h)
  | exitPayload _ ih => rename_i hc; cases hc with | control h => exact .exitPayload (ih h)
  | fromBlock different _ ih =>
    rename_i hc; cases hc with | control h => exact .fromBlock different (ih h)
  | fromGlobal lookup interpreted _ ih =>
    rename_i hc
    cases hc with
    | global agree body =>
      exact .fromGlobal (agree.symm.trans lookup) interpreted (ih (body _ _ lookup interpreted))
  | fromTuple _ ih => rename_i hc; cases hc with | tuple h => exact .fromTuple (ih h)
  | fromArray _ ih => rename_i hc; cases hc with | array h => exact .fromArray (ih h)
  | fromRepeat _ ih => rename_i hc; cases hc with | «repeat» h => exact .fromRepeat (ih h)
  | fromIndex _ ih => rename_i hc; cases hc with | index h => exact .fromIndex (ih h)
  | fromSlice _ ih => rename_i hc; cases hc with | slice h => exact .fromSlice (ih h)
  | fromBuiltin _ ih => rename_i hc; cases hc with | builtin h => exact .fromBuiltin (ih h)
  | fromUpdate _ ih => rename_i hc; cases hc with | update h => exact .fromUpdate (ih h)
  | fromRecord _ ih => rename_i hc; cases hc with | record h => exact .fromRecord (ih h)
  | fromMember _ ih => rename_i hc; cases hc with | member h => exact .fromMember (ih h)
  | fromConstruct _ ih => rename_i hc; cases hc with | construct h => exact .fromConstruct (ih h)
  | fromConstructAs _ ih =>
    rename_i hc; cases hc with | constructAs h => exact .fromConstructAs (ih h)
  | fromProject _ ih => rename_i hc; cases hc with | project h => exact .fromProject (ih h)
  | fromLetValue _ ih => rename_i hc; cases hc with | letValue _ h _ => exact .fromLetValue (ih h)
  | letBody _ matched _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | letValue pat value body =>
      exact .letBody (ih₁ value) ((pat _ _).symm.trans matched) (ih₂ body)
  | fromStore _ ih => rename_i hc; cases hc with | store h => exact .fromStore (ih h)
  | fromLoad _ ih => rename_i hc; cases hc with | load h => exact .fromLoad (ih h)
  | fromHint _ ih => rename_i hc; cases hc with | hint _ h => exact .fromHint (ih h)
  | fromNeg _ ih => rename_i hc; cases hc with | neg h => exact .fromNeg (ih h)
  | binaryLeft _ ih => rename_i hc; cases hc with | binary l _ => exact .binaryLeft (ih l)
  | binaryRight _ _ ih₁ ih₂ =>
    rename_i hc; cases hc with | binary l r => exact .binaryRight (ih₁ l) (ih₂ r)
  | fromCall _ ih => rename_i hc; cases hc with | call _ items => exact .fromCall (ih items)
  | fromMatchValue _ ih =>
    rename_i hc; cases hc with | matchValue value _ _ => exact .fromMatchValue (ih value)
  | matchBody _ selected _ ih₁ ih₂ =>
    rename_i hc
    cases hc with
    | matchValue value pats bodies =>
      exact .matchBody (ih₁ value)
        ((selectArm_agree pats).symm.trans selected)
        (ih₂ (arm_closed bodies selected))
  | head _ ih => rename_i hc; exact .head (ih (closed_head hc))
  | tail _ _ ih₁ ih₂ => rename_i hc; exact .tail (ih₁ (closed_head hc)) (ih₂ (closed_tail hc))

end Transfer

/-! ## Checking agreement

`chk w₁ w₂ S ty fuel types e` decides a sufficient condition for
`Closed w₁ w₂ (· ∈ S) types e` (`chk_sound`): calls name functions of `S` (`instanceName`
computed), globals elaborate alike in the two worlds and their values, followed through at most
`fuel` further globals, are closed, patterns are `patOk`, and every hint's type passes `ty`, a
test under which the two worlds type hinted values alike. `patOk` admits the pattern forms
without alternatives or records, with globals whose values are literals agreeing in both worlds;
such a pattern matches alike whenever both worlds' constant depths are positive
(`patOk_match`). For two checked sources, `sourceAgree` takes for `ty` the types with no enum
outside a pointer (`coreFree`), and adds that the functions of `S` are the same in both
programs and take only arguments of such types: the type check of a hint and the
well-formedness check of the arguments, which read the programs' enums, then pass alike in both
(`typed_agree`, `agree_of_sourceAgree`). -/

section Check

variable (w₁ w₂ : World F) (S : List String) (ty : Aiur.Ty → Bool)

/-- The literal an elaborated constant is, if it is one. -/
def literalOf : Except EvalError (Generic.Pattern F) → Option F
  | .ok (.literal x) => some x
  | _ => none

omit [DecidableEq F] in
theorem literalOf_eq {r : Except EvalError (Generic.Pattern F)} {x : F} (h : literalOf r = some x) :
    r = .ok (.literal x) := by
  rcases r with _ | p
  · simp [literalOf] at h
  · cases p <;> simp_all [literalOf]

mutual
/-- Patterns without alternatives or records whose globals are agreeing literals. -/
def patOk (types : Types) : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global name (some type) =>
    match literalOf (w₁.constant name (type.subst types)),
      literalOf (w₂.constant name (type.subst types)) with
    | some x, some y => decide (x = y)
    | _, _ => false
  | .global _ none => false
  | .load p => patOk types p
  | .repeat p _ => patOk types p
  | .tuple ps => patOkList types ps
  | .array ps => patOkList types ps
  | .construct _ _ ps => patOkList types ps
  | .orElse .. | .record .. | .constructAs .. => false

/-- `patOk` on each pattern of a list. -/
def patOkList (types : Types) : List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => patOk types p && patOkList types ps
end

mutual
/-- `chk` with the check of a global's value given (`k`). -/
def chkAux (k : Generic.Pattern F → Bool) (types : Types) : Generic.Expr F → Bool
  | .literal _ | .var _ => true
  | .global name (some type) =>
    match w₁.constant name (type.subst types), w₂.constant name (type.subst types) with
    | .ok p, .ok q => p == q && k p
    | _, _ => false
  | .global _ none => true
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es | .record _ es
  | .update _ es | .builtin _ es => chkAuxList k types es
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _ | .store e | .load e
  | .neg e | .control _ e => chkAux k types e
  | .hint t e _ => ty ((t.subst types).toCore) && chkAux k types e
  | .letValue p e b => patOk w₁ w₂ types p && chkAux k types e && chkAux k types b
  | .binary _ l r => chkAux k types l && chkAux k types r
  | .call name typeArgs es =>
    S.contains (instanceName types name typeArgs) && chkAuxList k types es
  | .matchValue e arms => chkAux k types e && chkAuxArms k types arms

/-- `chkAux` on each expression of a list. -/
def chkAuxList (k : Generic.Pattern F → Bool) (types : Types) : List (Generic.Expr F) → Bool
  | [] => true
  | e :: es => chkAux k types e && chkAuxList k types es

/-- `chkAux` on each arm: its pattern `patOk`, its body checked. -/
def chkAuxArms (k : Generic.Pattern F → Bool) (types : Types) : List (Generic.Pattern F × Generic.Expr F) → Bool
  | [] => true
  | (p, b) :: arms => patOk w₁ w₂ types p && chkAux k types b && chkAuxArms k types arms
end

/-- A constant's value whose expression (`Consts.toExpr`) passes `g` at its globals: a
literal, a global, or a repeat or pointer of such a value. -/
def constOk (g : Generic.Expr F → Bool) : Generic.Pattern F → Bool
  | .literal _ => true
  | .global n t => g (.global n t)
  | .repeat p _ => constOk g p
  | .load p => constOk g p
  | _ => false

/-- **The closedness check**, following globals' values `fuel` deep. -/
def chk : Nat → Types → Generic.Expr F → Bool
  | 0 => chkAux w₁ w₂ S ty (fun _ => false)
  | fuel + 1 => chkAux w₁ w₂ S ty (constOk (chk fuel []))

variable {w₁ w₂ S ty}

mutual
theorem patOk_match (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth) (types : Types) :
    ∀ p : Generic.Pattern F, patOk w₁ w₂ types p = true → ∀ heap v,
      matchPatternWith w₁.constant w₁.constDepth types heap p v =
        matchPatternWith w₂.constant w₂.constDepth types heap p v
  | .literal _, _, _, _ => by simp only [matchPatternWith]
  | .wildcard, _, _, _ => by simp only [matchPatternWith]
  | .bind _, _, _, _ => by simp only [matchPatternWith]
  | .global name (some type), h, heap, v => by
    cases h₁ : literalOf (w₁.constant name (type.subst types)) with
    | none => simp [patOk, h₁] at h
    | some x =>
      cases h₂ : literalOf (w₂.constant name (type.subst types)) with
      | none => simp [patOk, h₁, h₂] at h
      | some y =>
        simp only [patOk, h₁, h₂, decide_eq_true_eq] at h
        subst h
        obtain ⟨d₁, e₁⟩ := Nat.exists_eq_succ_of_ne_zero hd₁.ne'
        obtain ⟨d₂, e₂⟩ := Nat.exists_eq_succ_of_ne_zero hd₂.ne'
        rw [e₁, e₂]
        simp only [matchPatternWith, literalOf_eq h₁, literalOf_eq h₂, bind, Except.bind]
  | .global _ none, h, _, _ => by simp [patOk] at h
  | .load p, h, heap, v => by
    simp only [patOk] at h
    have ih := patOk_match hd₁ hd₂ types p h
    simp only [matchPatternWith, ih]
  | .repeat p _, h, heap, v => by
    simp only [patOk] at h
    have ih := patOk_match hd₁ hd₂ types p h heap
    cases v <;> simp only [matchPatternWith, ih]
  | .tuple ps, h, heap, v => by
    simp only [patOk] at h
    have ih := patOkList_match hd₁ hd₂ types ps h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith w₁.constant w₁.constDepth types heap q.1 u =
          matchPatternWith w₂.constant w₂.constDepth types heap q.1 u :=
      fun q u => ih q.1 q.2 heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .array ps, h, heap, v => by
    simp only [patOk] at h
    have ih := patOkList_match hd₁ hd₂ types ps h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith w₁.constant w₁.constDepth types heap q.1 u =
          matchPatternWith w₂.constant w₂.constDepth types heap q.1 u :=
      fun q u => ih q.1 q.2 heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .construct _ _ ps, h, heap, v => by
    simp only [patOk] at h
    have ih := patOkList_match hd₁ hd₂ types ps h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith w₁.constant w₁.constDepth types heap q.1 u =
          matchPatternWith w₂.constant w₂.constDepth types heap q.1 u :=
      fun q u => ih q.1 q.2 heap u
    cases v <;> simp only [matchPatternWith, hf]
  | .orElse .., h, _, _ => by simp [patOk] at h
  | .record .., h, _, _ => by simp [patOk] at h
  | .constructAs .., h, _, _ => by simp [patOk] at h

theorem patOkList_match (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth) (types : Types) :
    ∀ ps : List (Generic.Pattern F), patOkList w₁ w₂ types ps = true → ∀ p ∈ ps, ∀ heap v,
      matchPatternWith w₁.constant w₁.constDepth types heap p v =
        matchPatternWith w₂.constant w₂.constDepth types heap p v
  | [], _ => by simp
  | p :: ps, h => by
    simp only [patOkList, Bool.and_eq_true] at h
    intro q hq
    rcases List.mem_cons.mp hq with hqp | hq
    · rw [hqp]; exact patOk_match hd₁ hd₂ types p h.1
    · exact patOkList_match hd₁ hd₂ types ps h.2 q hq
end

theorem patOk_sound (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth) {types : Types}
    {p : Generic.Pattern F} (h : patOk w₁ w₂ types p = true) : PatAgree w₁ w₂ types p :=
  fun heap v => patOk_match hd₁ hd₂ types p h heap v

mutual
theorem chkAux_sound {k : Generic.Pattern F → Bool}
    (hk : ∀ p b, k p = true → Consts.toExpr p = .ok b → Closed w₁ w₂ (· ∈ S) [] b)
    (hty : ∀ T, ty T = true → ∀ c, w₁.typed T c = w₂.typed T c)
    (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth) (types : Types) :
    ∀ e : Generic.Expr F, chkAux w₁ w₂ S ty k types e = true → Closed w₁ w₂ (· ∈ S) types e
  | .literal _, _ => .literal
  | .var _, _ => .var
  | .global name (some type), h => by
    cases h₁ : w₁.constant name (type.subst types) with
    | error _ => simp [chkAux, h₁] at h
    | ok p =>
      cases h₂ : w₂.constant name (type.subst types) with
      | error _ => simp [chkAux, h₁, h₂] at h
      | ok q =>
        simp only [chkAux, h₁, h₂, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hpq, hb⟩ := h
        subst hpq
        refine .global (h₁.trans h₂.symm) fun pat body hp hb' => ?_
        have e : p = pat := by simpa [h₁] using hp
        subst e
        exact hk _ body hb hb'
  | .global _ none, _ => .globalNone
  | .tuple es, h => .tuple (chkAuxList_sound hk hty hd₁ hd₂ types es (by simpa only [chkAux] using h))
  | .array es, h => .array (chkAuxList_sound hk hty hd₁ hd₂ types es (by simpa only [chkAux] using h))
  | .construct _ _ _ es, h =>
    .construct (chkAuxList_sound hk hty hd₁ hd₂ types es (by simpa only [chkAux] using h))
  | .constructAs _ _ _ es, h =>
    .constructAs (chkAuxList_sound hk hty hd₁ hd₂ types es (by simpa only [chkAux] using h))
  | .record _ es, h =>
    .record (chkAuxList_sound hk hty hd₁ hd₂ types es (by simpa only [chkAux] using h))
  | .update _ es, h =>
    .update (chkAuxList_sound hk hty hd₁ hd₂ types es (by simpa only [chkAux] using h))
  | .builtin _ es, h =>
    .builtin (chkAuxList_sound hk hty hd₁ hd₂ types es (by simpa only [chkAux] using h))
  | .repeat e _, h => .«repeat» (chkAux_sound hk hty hd₁ hd₂ types e (by simpa only [chkAux] using h))
  | .index e _, h => .index (chkAux_sound hk hty hd₁ hd₂ types e (by simpa only [chkAux] using h))
  | .slice e _ _, h => .slice (chkAux_sound hk hty hd₁ hd₂ types e (by simpa only [chkAux] using h))
  | .member e _, h => .member (chkAux_sound hk hty hd₁ hd₂ types e (by simpa only [chkAux] using h))
  | .project e _, h => .project (chkAux_sound hk hty hd₁ hd₂ types e (by simpa only [chkAux] using h))
  | .store e, h => .store (chkAux_sound hk hty hd₁ hd₂ types e (by simpa only [chkAux] using h))
  | .load e, h => .load (chkAux_sound hk hty hd₁ hd₂ types e (by simpa only [chkAux] using h))
  | .neg e, h => .neg (chkAux_sound hk hty hd₁ hd₂ types e (by simpa only [chkAux] using h))
  | .control _ e, h => .control (chkAux_sound hk hty hd₁ hd₂ types e (by simpa only [chkAux] using h))
  | .hint _ e _, h => by
    simp only [chkAux, Bool.and_eq_true] at h
    exact .hint (hty _ h.1) (chkAux_sound hk hty hd₁ hd₂ types e h.2)
  | .letValue p e b, h => by
    simp only [chkAux, Bool.and_eq_true] at h
    exact .letValue (patOk_sound hd₁ hd₂ h.1.1) (chkAux_sound hk hty hd₁ hd₂ types e h.1.2)
      (chkAux_sound hk hty hd₁ hd₂ types b h.2)
  | .binary _ l r, h => by
    simp only [chkAux, Bool.and_eq_true] at h
    exact .binary (chkAux_sound hk hty hd₁ hd₂ types l h.1) (chkAux_sound hk hty hd₁ hd₂ types r h.2)
  | .call name typeArgs es, h => by
    simp only [chkAux, Bool.and_eq_true] at h
    exact .call (by simpa using h.1) (chkAuxList_sound hk hty hd₁ hd₂ types es h.2)
  | .matchValue e arms, h => by
    simp only [chkAux, Bool.and_eq_true] at h
    exact .matchValue (chkAux_sound hk hty hd₁ hd₂ types e h.1)
      (fun a ha => (chkAuxArms_sound hk hty hd₁ hd₂ types arms h.2 a ha).1)
      (fun a ha => (chkAuxArms_sound hk hty hd₁ hd₂ types arms h.2 a ha).2)

theorem chkAuxList_sound {k : Generic.Pattern F → Bool}
    (hk : ∀ p b, k p = true → Consts.toExpr p = .ok b → Closed w₁ w₂ (· ∈ S) [] b)
    (hty : ∀ T, ty T = true → ∀ c, w₁.typed T c = w₂.typed T c)
    (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth) (types : Types) :
    ∀ es : List (Generic.Expr F), chkAuxList w₁ w₂ S ty k types es = true →
      ∀ e ∈ es, Closed w₁ w₂ (· ∈ S) types e
  | [], _ => by simp
  | e :: es, h => by
    simp only [chkAuxList, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with hxe | hx
    · rw [hxe]; exact chkAux_sound hk hty hd₁ hd₂ types e h.1
    · exact chkAuxList_sound hk hty hd₁ hd₂ types es h.2 x hx

theorem chkAuxArms_sound {k : Generic.Pattern F → Bool}
    (hk : ∀ p b, k p = true → Consts.toExpr p = .ok b → Closed w₁ w₂ (· ∈ S) [] b)
    (hty : ∀ T, ty T = true → ∀ c, w₁.typed T c = w₂.typed T c)
    (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth) (types : Types) :
    ∀ arms : List (Generic.Pattern F × Generic.Expr F), chkAuxArms w₁ w₂ S ty k types arms = true →
      ∀ a ∈ arms, PatAgree w₁ w₂ types a.1 ∧ Closed w₁ w₂ (· ∈ S) types a.2
  | [], _ => by simp
  | (p, b) :: arms, h => by
    simp only [chkAuxArms, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with hxe | hx
    · rw [hxe]; exact ⟨patOk_sound hd₁ hd₂ h.1.1, chkAux_sound hk hty hd₁ hd₂ types b h.1.2⟩
    · exact chkAuxArms_sound hk hty hd₁ hd₂ types arms h.2 x hx
end

theorem constOk_sound {g : Generic.Expr F → Bool}
    (hg : ∀ e, g e = true → Closed w₁ w₂ (· ∈ S) [] e) :
    ∀ (p : Generic.Pattern F) (b : Generic.Expr F), constOk g p = true →
      Consts.toExpr p = .ok b → Closed w₁ w₂ (· ∈ S) [] b
  | .literal _, b, _, hb => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hb
    subst hb
    exact .literal
  | .global n t, b, h, hb => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at hb
    subst hb
    exact hg _ h
  | .repeat p n, b, h, hb => by
    simp only [constOk] at h
    cases he : Consts.toExpr p with
    | error _ => simp [Consts.toExpr, he, bind, Except.bind] at hb
    | ok e =>
      simp [Consts.toExpr, he, bind, Except.bind, pure, Except.pure] at hb
      subst hb
      exact .«repeat» (constOk_sound hg p e h he)
  | .load p, b, h, hb => by
    simp only [constOk] at h
    cases he : Consts.toExpr p with
    | error _ => simp [Consts.toExpr, he, bind, Except.bind] at hb
    | ok e =>
      simp [Consts.toExpr, he, bind, Except.bind, pure, Except.pure] at hb
      subst hb
      exact .store (constOk_sound hg p e h he)
  | .wildcard, _, h, _ | .bind _, _, h, _ | .orElse .., _, h, _ | .tuple _, _, h, _
  | .array _, _, h, _ | .record .., _, h, _ | .construct .., _, h, _
  | .constructAs .., _, h, _ => by simp [constOk] at h

/-- **The closedness check is sound.** -/
theorem chk_sound (hty : ∀ T, ty T = true → ∀ c, w₁.typed T c = w₂.typed T c)
    (hd₁ : 0 < w₁.constDepth) (hd₂ : 0 < w₂.constDepth) :
    ∀ (fuel : Nat) (types : Types) (e : Generic.Expr F), chk w₁ w₂ S ty fuel types e = true →
      Closed w₁ w₂ (· ∈ S) types e
  | 0, types, e, h =>
    chkAux_sound (k := fun _ => false) (fun _ _ hp _ => by simp at hp) hty hd₁ hd₂ types e
      (by simpa only [chk] using h)
  | fuel + 1, types, e, h =>
    chkAux_sound (fun p b hp hb => constOk_sound (fun e he => chk_sound hty hd₁ hd₂ fuel [] e he)
      p b hp hb) hty hd₁ hd₂ types e (by simpa only [chk] using h)

end Check

/-! ## Two checked sources -/

section Sources

mutual
/-- A core type with no enum outside a pointer. -/
def coreFree : Aiur.Ty → Bool
  | .field | .ptr _ => true
  | .enum _ => false
  | .tuple ts => coreFreeList ts

/-- `coreFree` on each type of a list. -/
def coreFreeList : List Aiur.Ty → Bool
  | [] => true
  | t :: ts => coreFree t && coreFreeList ts
end

theorem coreFreeList_iff :
    ∀ {ts : List Aiur.Ty}, coreFreeList ts = true ↔ ∀ t ∈ ts, coreFree t = true
  | [] => by simp [coreFreeList]
  | t :: ts => by simp [coreFreeList, coreFreeList_iff (ts := ts)]

omit [DecidableEq F] in
/-- A value of a type with no enum outside a pointer is well formed, whatever the enums. -/
theorem wellFormed_of_coreFree {A : Type} (enums : String → Option Aiur.EnumDecl) :
    ∀ v : Value F A, coreFree v.type = true → wellFormed enums v = true
  | .field _, _ => by rw [wellFormed]
  | .ptr _ _, _ => by rw [wellFormed]
  | .construct _ _ _, h => by simp [Value.type, coreFree] at h
  | .tuple xs, h => by
    rw [Value.type] at h
    simp only [coreFree, coreFreeList_iff] at h
    rw [wellFormed, List.all_eq_true]
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact wellFormed_of_coreFree enums x (h _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
termination_by v => sizeOf v
decreasing_by
  simp_wf
  have := List.sizeOf_lt_of_mem hx
  omega

omit [DecidableEq F] in
theorem wellFormed_args (enums : String → Option Aiur.EnumDecl)
    {params : List (String × Aiur.Ty)} {args : List (SourceValue F)}
    (hp : params.map Prod.snd = args.map Value.type)
    (hfree : params.all (fun p => coreFree p.2) = true) :
    (args.map (wellFormed enums)).all id = true := by
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  have hm : a.type ∈ params.map Prod.snd := by
    rw [hp]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  obtain ⟨p, hp', hpa⟩ := List.mem_map.mp hm
  have hf := List.all_eq_true.mp hfree p hp'
  rw [hpa] at hf
  exact wellFormed_of_coreFree enums a hf

omit [DecidableEq F] in
/-- A function whose parameter types hold no enum outside a pointer is prepared alike under
any enums. -/
theorem prepare_enums (e₁ e₂ : String → Option Aiur.EnumDecl) (f : SourceFunction F)
    (hfree : f.params.all (fun p => coreFree p.2) = true) (args : List (SourceValue F)) :
    f.prepare e₁ args = f.prepare e₂ args := by
  unfold SourceFunction.prepare
  by_cases hp : f.params.map Prod.snd = args.map Value.type
  · simp [hp, wellFormed_args e₁ hp hfree, wellFormed_args e₂ hp hfree]
  · simp [hp]

theorem closed_constantExpr {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    (c : Constant F) : Closed w₁ w₂ S types (constantExpr c) := by
  cases c with
  | field => simpa only [constantExpr] using (Closed.literal (w₁ := w₁) (w₂ := w₂) (S := S))
  | ptr _ address => exact Empty.elim address
  | tuple values =>
    simp only [constantExpr]
    refine .tuple fun e he => ?_
    obtain ⟨value, hv, rfl⟩ := List.mem_map.mp he
    exact closed_constantExpr value
  | construct name ctor values =>
    simp only [constantExpr]
    refine .construct fun e he => ?_
    obtain ⟨value, hv, rfl⟩ := List.mem_map.mp he
    exact closed_constantExpr value
termination_by sizeOf c

/-- Hinted values of a type with no enum outside a pointer are typed alike under any two
sources: the type check is the shape check, and well-formedness holds outright. -/
theorem typed_agree {s₁ s₂ : Source F} (T : Aiur.Ty) (hT : coreFree T = true) (c : Constant F) :
    s₁.world.typed T c = s₂.world.typed T c := by
  show hasType s₁.program.enum? T c = hasType s₂.program.enum? T c
  unfold hasType
  by_cases hc : c.type = T
  · have hf : coreFree c.type = true := by rw [hc]; exact hT
    rw [wellFormed_of_coreFree _ c hf, wellFormed_of_coreFree _ c hf]
  · simp [hc]

/-- **The agreement check of two sources on `S`**: each name of `S` is a function of both
programs, the same in both, with no enum outside a pointer among its parameter types and a
body passing `chk`, or a map of neither. -/
def sourceAgree (s₁ s₂ : Source F) (S : List String) (fuel : Nat) : Bool :=
  S.all fun name =>
    match s₁.program.sourceFunction? name, s₂.program.sourceFunction? name with
    | some f, some g =>
      decide (f.types = g.types) && decide (f.params = g.params) && f.body == g.body &&
        f.params.all (fun p => coreFree p.2) && chk s₁.world s₂.world S coreFree fuel f.types f.body
    | none, none => true
    | _, _ => false

theorem source_constDepth (s : Source F) : 0 < s.world.constDepth := by
  show 0 < s.program.consts.length + 1
  omega

/-- **Two sources with the same tables passing `sourceAgree` agree on `S`.** -/
theorem agree_of_sourceAgree {s₁ s₂ : Source F} {S : List String} {fuel : Nat}
    (hc : sourceAgree s₁ s₂ S fuel = true) (ht : s₁.tables = s₂.tables) :
    Agree s₁.world s₂.world (· ∈ S) where
  prepare name hn args := by
    have h := List.all_eq_true.mp hc name hn
    simp only [Source.world, sourceWorld]
    cases h₁ : s₁.program.sourceFunction? name with
    | none =>
      cases h₂ : s₂.program.sourceFunction? name with
      | none => rw [ht]
      | some g => simp [h₁, h₂] at h
    | some f =>
      cases h₂ : s₂.program.sourceFunction? name with
      | none => simp [h₁, h₂] at h
      | some g =>
        simp only [h₁, h₂, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨htypes, hparams⟩, hbody⟩, hfree⟩, -⟩ := h
        have hfg : f = g := by
          cases f; cases g
          simp only at htypes hparams hbody
          subst htypes hparams hbody
          rfl
        subst hfg
        exact prepare_enums _ _ f hfree args
  closed name hn args types locals expr hprep := by
    have h := List.all_eq_true.mp hc name hn
    cases h₁ : s₁.program.sourceFunction? name with
    | some f =>
      obtain ⟨rfl, -, rfl⟩ := Source.world_prepare_of_sourceFunction h₁ hprep
      cases h₂ : s₂.program.sourceFunction? name with
      | none => simp [h₁, h₂] at h
      | some g =>
        simp only [h₁, h₂, Bool.and_eq_true] at h
        exact chk_sound (fun T hT c => typed_agree T hT c) (source_constDepth s₁) (source_constDepth s₂) fuel _ _ h.2
    | none =>
      simp only [Source.world, sourceWorld, h₁] at hprep
      cases hl : lookupMap s₁.tables name args with
      | error e => simp [hl, bind, Except.bind] at hprep
      | ok row =>
        simp [hl, bind, Except.bind, pure, Except.pure] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        exact closed_constantExpr row

end Sources

end MultiStarkSource.Transfer
