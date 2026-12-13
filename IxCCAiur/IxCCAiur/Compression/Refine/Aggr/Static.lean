import Aiur.Generic.Observe
import Aiur.Generic.Elaborate
import Aiur.Generic.Refinement.Obs
import Aiur.Generic.Runtime
import Aiur.Generic.LookupFacts

/-! # Recorded calls stay inside a statically closed set of functions (`Refine.Aggr.Static`)

`Aiur.Generic.sourceCalls types e` lists the call sites of an expression (every branch, with the
type arguments instantiated). A set `S` of function names is *closed* in a world when the body
that `prepare` returns for a name in `S` only has call sites whose instance names are in `S`.
Then every call an observed derivation of a function in `S` records is a call of a function in
`S` (`obs_calls_mem_of_closed`). Constant bodies have no call sites (`Consts.toExpr` builds
values only, `sourceCalls_toExpr`), so a reference to a global records nothing.

This is how a statement excludes calls: a derivation of `f` records no call of `g` when some
closed set contains `f` and not `g`. -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics

variable {F : Type}

/-- Every call site in `L` names an instance whose symbol is in `S`. -/
def AllIn (S : String → Prop) (L : List Instance) : Prop := ∀ i ∈ L, S i.symbol

theorem AllIn.left {S : String → Prop} {a b : List Instance} (h : AllIn S (a ++ b)) :
    AllIn S a := fun i hi => h i (List.mem_append_left _ hi)

theorem AllIn.right {S : String → Prop} {a b : List Instance} (h : AllIn S (a ++ b)) :
    AllIn S b := fun i hi => h i (List.mem_append_right _ hi)

theorem AllIn.tail {S : String → Prop} {a : Instance} {b : List Instance}
    (h : AllIn S (a :: b)) : AllIn S b := fun i hi => h i (List.mem_cons_of_mem _ hi)

theorem AllIn.nil (S : String → Prop) : AllIn S [] := fun _ hi => nomatch hi

theorem AllIn.flatMap_mem {S : String → Prop} {α : Type} {f : α → List Instance} {xs : List α}
    (h : AllIn S (xs.flatMap f)) {x : α} (hx : x ∈ xs) : AllIn S (f x) :=
  fun i hi => h i (List.mem_flatMap.2 ⟨x, hx, hi⟩)

/-- A constant body has no call sites. -/
theorem sourceCalls_toExpr {α : Type} (types : List (String × Aiur.Generic.Ty)) :
    ∀ (n : Nat) (p : Aiur.Generic.Pattern α), sizeOf p ≤ n → ∀ e, Consts.toExpr p = .ok e →
      sourceCalls types e = [] := by
  intro n
  induction n with
  | zero =>
    intro p hp
    cases p <;> simp at hp
  | succ n ih =>
    intro p hp e he
    have list : ∀ (ps : List (Aiur.Generic.Pattern α)), (∀ q ∈ ps, sizeOf q ≤ n) →
        ∀ es, ps.mapM Consts.toExpr = .ok es → es.flatMap (sourceCalls types) = [] := by
      intro ps
      induction ps with
      | nil =>
        intro _ es hes
        simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hes
        subst hes; rfl
      | cons q qs ihq =>
        intro hq es hes
        simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at hes
        cases h1 : Consts.toExpr q with
        | error _ => simp [h1] at hes
        | ok e1 =>
          cases h2 : qs.mapM Consts.toExpr with
          | error _ => simp [h1, h2] at hes
          | ok es1 =>
            simp only [h1, h2, Except.ok.injEq] at hes
            subst hes
            rw [List.flatMap_cons, ih q (hq q (by simp)) e1 h1,
              ihq (fun r hr => hq r (List.mem_cons_of_mem _ hr)) es1 h2]
            rfl
    have mem : ∀ (ps : List (Aiur.Generic.Pattern α)), sizeOf ps < sizeOf p → ∀ q ∈ ps, sizeOf q ≤ n :=
      fun ps hps q hq => by
        have := List.sizeOf_lt_of_mem hq
        omega
    cases p with
    | literal x =>
      simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at he
      subst he; simp [sourceCalls]
    | global n t =>
      simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at he
      subst he; simp [sourceCalls]
    | load q =>
      rw [Consts.toExpr] at he
      simp only [bind, Except.bind, pure, Except.pure] at he
      cases h1 : Consts.toExpr q with
      | error _ => simp [h1] at he
      | ok e1 =>
        simp only [h1, Except.ok.injEq] at he
        subst he
        simp only [sourceCalls]
        exact ih q (by simp at hp; omega) e1 h1
    | «repeat» q k =>
      rw [Consts.toExpr] at he
      simp only [bind, Except.bind, pure, Except.pure] at he
      cases h1 : Consts.toExpr q with
      | error _ => simp [h1] at he
      | ok e1 =>
        simp only [h1, Except.ok.injEq] at he
        subst he
        simp only [sourceCalls]
        exact ih q (by simp at hp; omega) e1 h1
    | record head ps =>
      rw [Consts.toExpr] at he
      simp only [bind, Except.bind, pure, Except.pure] at he
      cases h1 : ps.mapM Consts.toExpr with
      | error _ => simp [h1] at he
      | ok es =>
        simp only [h1, Except.ok.injEq] at he
        subst he
        simp only [sourceCalls]
        exact list ps (mem ps (by simp; omega)) es h1
    | tuple ps =>
      rw [Consts.toExpr] at he
      simp only [bind, Except.bind, pure, Except.pure] at he
      cases h1 : ps.mapM Consts.toExpr with
      | error _ => simp [h1] at he
      | ok es =>
        simp only [h1, Except.ok.injEq] at he
        subst he
        simp only [sourceCalls]
        exact list ps (mem ps (by simp)) es h1
    | array ps =>
      rw [Consts.toExpr] at he
      simp only [bind, Except.bind, pure, Except.pure] at he
      cases h1 : ps.mapM Consts.toExpr with
      | error _ => simp [h1] at he
      | ok es =>
        simp only [h1, Except.ok.injEq] at he
        subst he
        simp only [sourceCalls]
        exact list ps (mem ps (by simp)) es h1
    | constructAs params t c ps =>
      rw [Consts.toExpr] at he
      simp only [bind, Except.bind, pure, Except.pure] at he
      cases h1 : ps.mapM Consts.toExpr with
      | error _ => simp [h1] at he
      | ok es =>
        simp only [h1, Except.ok.injEq] at he
        subst he
        simp only [sourceCalls]
        exact list ps (mem ps (by simp; omega)) es h1
    | construct t c ps =>
      cases t with
      | named n ts =>
        rw [Consts.toExpr] at he
        simp only [bind, Except.bind, pure, Except.pure] at he
        cases h1 : ps.mapM Consts.toExpr with
        | error _ => simp [h1] at he
        | ok es =>
          simp only [h1, Except.ok.injEq] at he
          subst he
          simp only [sourceCalls]
          exact list ps (mem ps (by simp; omega)) es h1
      | _ => simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at he
    | _ => simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at he

/-- **A closed set of function names** in a world: the body prepared for a name in `S` has only
call sites in `S`. -/
def Closed [Field F] [DecidableEq F] (world : World F) (S : String → Prop) : Prop :=
  ∀ name args types locals expr, S name →
    world.prepare name args = .ok (types, locals, expr) → AllIn S (sourceCalls types expr)

variable [Field F] [DecidableEq F] {world : World F} {S : String → Prop}

/-- **The calls of a derivation are calls of functions in a closed set** when the body of the
function has only call sites in the set (the function itself need not be in it). -/
theorem obs_calls_mem_of_body (hS : Closed world S) {name : String}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)} (observed : ObsFn world name args before result after calls)
    (hn : ∀ types locals expr, world.prepare name args = .ok (types, locals, expr) →
      AllIn S (sourceCalls types expr)) : ∀ c ∈ calls, S c.name := by
  revert hn
  induction observed using ObsFn.rec
    (motive_1 := fun types _ e _ _ _ cs _ => AllIn S (sourceCalls types e) → ∀ c ∈ cs, S c.name)
    (motive_2 := fun types _ es _ _ _ cs _ =>
      AllIn S (es.flatMap (sourceCalls types)) → ∀ c ∈ cs, S c.name)
    (motive_4 := fun types _ e _ _ _ _ cs _ => AllIn S (sourceCalls types e) → ∀ c ∈ cs, S c.name)
    (motive_5 := fun types _ es _ _ _ _ cs _ =>
      AllIn S (es.flatMap (sourceCalls types)) → ∀ c ∈ cs, S c.name) with
  | literal _ c hc | var _ _ c hc | nil _ c hc => cases hc
  | block _ ih h c hc | blockExit _ ih h c hc | «repeat» _ ih h c hc | index _ _ ih h c hc
  | slice _ _ ih h c hc | member _ _ ih h c hc
  | project _ _ ih h c hc | load _ _ ih h c hc | hint _ _ ih h c hc | neg _ _ ih h c hc
  | store _ ih h c hc
  | exit _ ih h c hc | exitPayload _ ih h c hc | fromBlock _ _ ih h c hc | fromRepeat _ ih h c hc
  | fromIndex _ ih h c hc
  | fromSlice _ ih h c hc | fromMember _ ih h c hc | fromProject _ ih h c hc
  | fromStore _ ih h c hc | fromLoad _ ih h c hc
  | fromHint _ ih h c hc | fromNeg _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h c hc
  | tuple _ ih h c hc | array _ ih h c hc | builtin _ _ ih h c hc | update _ _ ih h c hc
  | record _ ih h c hc | construct _ ih h c hc
  | constructAs _ ih h c hc | fromTuple _ ih h c hc | fromArray _ ih h c hc
  | fromBuiltin _ ih h c hc | fromUpdate _ ih h c hc
  | fromRecord _ ih h c hc | fromConstruct _ ih h c hc | fromConstructAs _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h c hc
  | global _ interpreted _ ih _ c hc | fromGlobal _ interpreted _ ih _ c hc =>
    exact ih (by rw [sourceCalls_toExpr [] _ _ le_rfl _ interpreted]; exact AllIn.nil S) c hc
  | letValue _ _ _ ih₁ ih₂ h c hc | binary _ _ _ ih₁ ih₂ h c hc | letBody _ _ _ ih₁ ih₂ h c hc
  | binaryRight _ _ ih₁ ih₂ h c hc =>
    simp only [sourceCalls] at h
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.left c hc
    · exact ih₂ h.right c hc
  | fromLetValue _ ih h c hc | binaryLeft _ ih h c hc | fromMatchValue _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h.left c hc
  | matchValue _ selected _ ih₁ ih₂ h c hc | matchBody _ selected _ ih₁ ih₂ h c hc =>
    simp only [sourceCalls] at h
    obtain ⟨pat, hmem, -⟩ := selectArm_mem selected
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.left c hc
    · exact ih₂ (h.right.flatMap_mem (f := fun a => sourceCalls _ a.2) hmem) c hc
  | cons _ _ ih₁ ih₂ h c hc | tail _ _ ih₁ ih₂ h c hc =>
    rw [List.flatMap_cons] at h
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.left c hc
    · exact ih₂ h.right c hc
  | head _ ih h c hc =>
    rw [List.flatMap_cons] at h
    exact ih h.left c hc
  | fromCall _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h.tail c hc
  | call _ _ ih₁ ih₂ h c hc =>
    simp only [sourceCalls] at h
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.tail c hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h _ (List.mem_cons_self ..)
      · exact ih₂ (fun _ _ _ hp => hS _ _ _ _ _ (h _ (List.mem_cons_self ..)) hp) c hc
  | intro prepared _ ih | returned prepared _ ih =>
    intro hn c hc
    exact ih (hn _ _ _ prepared) c hc

/-- **The calls of a derivation of a function in a closed set are calls of functions in the
set.** -/
theorem obs_calls_mem_of_closed (hS : Closed world S) {name : String}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)} (observed : ObsFn world name args before result after calls)
    (hn : S name) : ∀ c ∈ calls, S c.name :=
  obs_calls_mem_of_body hS observed fun _ _ _ hp => hS _ _ _ _ _ hn hp


omit [Field F] [DecidableEq F] in
/-- A table value has no call sites. -/
theorem sourceCalls_constantExpr (types : List (String × Aiur.Generic.Ty)) :
    ∀ (n : Nat) (c : Constant F), sizeOf c ≤ n → sourceCalls types (constantExpr c) = [] := by
  intro n
  induction n with
  | zero => intro c hc; cases c <;> simp at hc
  | succ n ih =>
    intro c hc
    have list : ∀ (xs : List (Constant F)), (∀ x ∈ xs, sizeOf x ≤ n) →
        (xs.map constantExpr).flatMap (sourceCalls types) = [] := by
      intro xs hx
      induction xs with
      | nil => rfl
      | cons x xs ihx =>
        rw [List.map_cons, List.flatMap_cons, ih x (hx x (by simp)),
          ihx (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
        rfl
    cases c with
    | field x => rw [constantExpr]; simp [sourceCalls]
    | tuple xs =>
      rw [constantExpr]; simp only [sourceCalls]
      exact list xs fun x hx => by have := List.sizeOf_lt_of_mem hx; simp at hc; omega
    | construct e k xs =>
      rw [constantExpr]; simp only [sourceCalls]
      exact list xs fun x hx => by have := List.sizeOf_lt_of_mem hx; simp at hc; omega
    | ptr _ a => exact a.elim

/-- The closure check of one name: its body has only call sites in `L`. -/
def closedOne (s : Source F) (L : List String) (n : String) : Bool :=
  match s.program.sourceFunction? n with
  | some fn => (sourceCalls fn.types fn.body).all fun i => L.contains i.symbol
  | none => true

/-- **The closure check** of a list of names in a source: every name's body has only call sites
in the list. -/
def closedCheck (s : Source F) (L : List String) : Bool :=
  L.all (closedOne s L)

/-- A list that passes `closedCheck` is closed in the source's world. -/
theorem closed_of_check {s : Source F} {L : List String} (h : closedCheck s L = true) :
    Closed s.world (· ∈ L) := by
  intro name args types locals expr hn prepared
  simp only [Source.world, sourceWorld] at prepared
  cases found : s.program.sourceFunction? name with
  | none =>
    simp only [found] at prepared
    obtain ⟨constant, _, finished⟩ := except_bind_ok.mp prepared
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at finished
    obtain ⟨rfl, -, rfl⟩ := finished
    rw [sourceCalls_constantExpr _ _ constant le_rfl]
    exact AllIn.nil _
  | some fn =>
    simp only [found, SourceFunction.prepare] at prepared
    split at prepared
    · simp only [Except.ok.injEq, Prod.mk.injEq] at prepared
      obtain ⟨rfl, -, rfl⟩ := prepared
      have := List.all_eq_true.1 h name hn
      simp only [closedOne, found, List.all_eq_true, List.contains_iff_mem] at this
      intro i hi
      simpa using this i hi
    · cases prepared


omit [Field F] in
/-- The body of a function whose closure the program resolves has only call sites in `L` when
the check on its body passes. -/
theorem body_of_check {s : Source F} {name : String} {fn : SourceFunction F} {L : List String}
    (hfn : s.program.sourceFunction? name = some fn)
    (h : (sourceCalls fn.types fn.body).all (fun i => L.contains i.symbol) = true)
    (args : List (SourceValue F)) :
    ∀ types locals expr, s.world.prepare name args = .ok (types, locals, expr) →
      AllIn (· ∈ L) (sourceCalls types expr) := by
  intro types locals expr hp
  obtain ⟨rfl, -, rfl⟩ := Source.world_prepare_of_sourceFunction hfn hp
  intro i hi
  simpa using List.all_eq_true.1 h i hi

end Refine.Aggr
