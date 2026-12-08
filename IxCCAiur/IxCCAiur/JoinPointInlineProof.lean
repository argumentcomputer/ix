import IxCCAiur.InlineFuse
import IxCCAiur.InlineFuseProof
import IxCCAiur.InlineFuseCheck
import IxCCAiur.InlineFuseDriverBridge

/-! # Type-Free Certified Join-Point Inlining (`IxCCAiur.JoinPointInlineProof`)

Type-free certified Aiur-source pass collapsing single-call / small join-point functions
(`Prog::j*` and `Prog::f*`) via 3 rounds of `InlineFuse.inlineCallsM` +
`InlineFuse.flattenLets` followed by `InlineFuse.pruneUnreachable`.

Unlike full `InlineFuse.optimizeFns` (which performs `UInt32` peephole fusion and therefore
requires static `HasTy` + `U32WorldSpec` + `checkHelpersSelfContained`), pure beta-inlining,
let-flattening, and dead-function pruning are **completely type-free** and preserve
depth-bounded `SourceSemantics.EvalFnN` backward for arbitrary programs calling any external
library functions (`IxVMIO::*`, `Blake3::*`, `BytesPrim::*`, `KernelPrim::*`, `CodecPrim::*`,
`UInt64::*`, etc.).

## Headline Theorems

* `joinPointInline_backward_N`: lifts any `EvalFnN wPruned d` into
  `EvalFnN wOrig (joinPointInlineDepthBound d)` where `joinPointInlineDepthBound d = 8 * d + 7`.
* `joinPointInline_driver_backward_except_N`: single computable boolean gate
  `checkJoinPointInlineDriverExcept skip sPruned roots lpOrig = true` (zero `HasTy`, zero
  `U32WorldSpec`, zero `checkHelpersSelfContained`) lifts `EvalFnN sPruned.world d` directly into
  `EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions) (8 * d + 7)`.
* Non-vacuity `#guard` witnesses over `U32.Goldilocks.F` exercising `IxVMIO::read_tag`,
  `Blake3::hash_words`, an outer `"IxVM::verify_claim"` wrapper, and a 2-hop inlined
  `Prog::j0_1` → `Prog::j0_2` join-point chain (rejected by static `checkInlineFuseSideCond`).

Zero `sorry`, zero `admit`, zero custom axioms, zero `unsafe`, zero `partial`,
zero `native_decide`, zero `bv_decide`. Strictly standard axioms
`[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.JoinPointInlineProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn qualified qualifyName qualifyPat qualifyPatF qualifyExpr qualifyExprF
   isPlainExpr isPlainExpr_qualifyExprF)
open IxCC.AiurBackend.Gadgets (no_evalExit_of_plain worldHasFn_of_findFunction?)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.Backward (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN)
open IxCC.AiurBackend.InlineFuse
open IxCC.AiurBackend.InlineFuseProof
open IxCC.AiurBackend.InlineFuseDriverBridge

/-! ## Section 1: Pure Join-Point Inlining Pass & Syntactic Side Condition -/

/-- Recursive helper applying one round of `inlineCallsM` + `flattenLets` across a function list. -/
def inlineJoinPointsGo (imap : List (String × Fn)) : List Fn → Nat → List Fn × Nat
  | [], c => ([], c)
  | f :: rest, c =>
    let imapHere := imap.filter fun p => p.1 != f.name
    let (inlined, c1) := (inlineCallsM imapHere f.body).run c
    let flat := flattenLets 4096 inlined
    let (rest', c2) := inlineJoinPointsGo imap rest c1
    ({ f with body := flat } :: rest', c2)

/-- One round of type-free join-point inlining (`inlineCallsM` + `flattenLets`) across `fns`. -/
def inlineJoinPointsOnce (fns : List Fn) (counter : Nat) : List Fn × Nat :=
  let imap := buildInlineMap fns
  if imap.isEmpty then (fns, counter)
  else inlineJoinPointsGo imap fns counter

/-- Three rounds of type-free join-point inlining + ANF let-flattening. -/
def inlineJoinPointsFns (fns : List Fn) : List Fn :=
  let (f1, c1) := inlineJoinPointsOnce fns 0
  let (f2, c2) := inlineJoinPointsOnce f1 c1
  let (f3, _) := inlineJoinPointsOnce f2 c2
  f3

/-- Full join-point inlining pass: 3 rounds of `inlineJoinPointsOnce` followed by
`pruneUnreachable`. -/
def inlineJoinPoints (roots : List String) (fns : List Fn) : List Fn :=
  pruneUnreachable roots (inlineJoinPointsFns fns)

/-- Exact call-depth bound for 3 rounds of `inlineJoinPointsOnce` (`d ↦ 2 * d + 1` per round). -/
def joinPointInlineDepthBound (d : Nat) : Nat :=
  8 * d + 7

mutual

/-- Boolean check that every free variable in `e` belongs to `bound`. -/
def freeVarsInB (bound : List String) : Expr → Bool
  | .literal _ | .global _ _ => true
  | .var x => bound.contains x
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs | .call _ _ xs => freeVarsInListB bound xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => freeVarsInB bound x
  | .binary _ l r => freeVarsInB bound l && freeVarsInB bound r
  | .letValue p x b => freeVarsInB bound x && freeVarsInB (patBoundVars p ++ bound) b
  | .matchValue s arms => freeVarsInB bound s && freeVarsInArmsB bound arms

def freeVarsInListB (bound : List String) : List Expr → Bool
  | [] => true
  | x :: xs => freeVarsInB bound x && freeVarsInListB bound xs

def freeVarsInArmsB (bound : List String) : List (Pat × Expr) → Bool
  | [] => true
  | (p, b) :: rest => freeVarsInB (patBoundVars p ++ bound) b && freeVarsInArmsB bound rest

end

mutual

theorem freeVarsInB_sound :
    ∀ {bound : List String} (e : Expr),
      freeVarsInB bound e = true → ∀ v, hasFreeVar v e = true → v ∈ bound
  | _, .literal _, _, _, hv => by simp [hasFreeVar] at hv
  | _, .global _ _, _, _, hv => by simp [hasFreeVar] at hv
  | _, .control _ _, _, _, hv => by simp [hasFreeVar] at hv
  | _, .var x, h, v, hv => by
    simp only [hasFreeVar, beq_iff_eq] at hv
    subst hv
    simpa [freeVarsInB] using h
  | _, .tuple xs, h, v, hv | _, .array xs, h, v, hv | _, .construct _ _ _ xs, h, v, hv
  | _, .constructAs _ _ _ xs, h, v, hv | _, .record _ xs, h, v, hv | _, .update _ xs, h, v, hv
  | _, .builtin _ xs, h, v, hv | _, .call _ _ xs, h, v, hv =>
    freeVarsInListB_sound xs h v hv
  | _, .repeat x _, h, v, hv | _, .index x _, h, v, hv | _, .slice x _ _, h, v, hv
  | _, .member x _, h, v, hv | _, .project x _, h, v, hv | _, .store x, h, v, hv
  | _, .load x, h, v, hv | _, .hint _ x _, h, v, hv | _, .neg x, h, v, hv =>
    freeVarsInB_sound x h v hv
  | _, .binary _ l r, h, v, hv => by
    simp only [freeVarsInB, Bool.and_eq_true] at h
    simp only [hasFreeVar, Bool.or_eq_true] at hv
    rcases hv with hl | hr
    · exact freeVarsInB_sound l h.1 v hl
    · exact freeVarsInB_sound r h.2 v hr
  | _, .letValue p x b, h, v, hv => by
    simp only [freeVarsInB, Bool.and_eq_true] at h
    simp only [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases hv with hx | ⟨hnb, hb⟩
    · exact freeVarsInB_sound x h.1 v hx
    · have hmem := freeVarsInB_sound b h.2 v hb
      rcases List.mem_append.mp hmem with hp | hbd
      · have hc : (patBoundVars p).contains v = true := List.contains_iff_mem.mpr hp
        rw [hnb] at hc; cases hc
      · exact hbd
  | _, .matchValue s arms, h, v, hv => by
    simp only [freeVarsInB, Bool.and_eq_true] at h
    simp only [hasFreeVar, Bool.or_eq_true] at hv
    rcases hv with hs | ha
    · exact freeVarsInB_sound s h.1 v hs
    · exact freeVarsInArmsB_sound arms h.2 v ha
termination_by _ e _ _ _ => sizeOf e

theorem freeVarsInListB_sound :
    ∀ {bound : List String} (xs : List Expr),
      freeVarsInListB bound xs = true → ∀ v, hasFreeVarList v xs = true → v ∈ bound
  | _, [], _, _, hv => by simp [hasFreeVarList] at hv
  | _, x :: xs, h, v, hv => by
    simp only [freeVarsInListB, Bool.and_eq_true] at h
    simp only [hasFreeVarList, Bool.or_eq_true] at hv
    rcases hv with hx | hxs
    · exact freeVarsInB_sound x h.1 v hx
    · exact freeVarsInListB_sound xs h.2 v hxs
termination_by _ xs _ _ _ => sizeOf xs

theorem freeVarsInArmsB_sound :
    ∀ {bound : List String} (arms : List (Pat × Expr)),
      freeVarsInArmsB bound arms = true → ∀ v, hasFreeVarArms v arms = true → v ∈ bound
  | _, [], _, _, hv => by simp [hasFreeVarArms] at hv
  | _, (p, b) :: rest, h, v, hv => by
    simp only [freeVarsInArmsB, Bool.and_eq_true] at h
    simp only [hasFreeVarArms, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hv
    rcases hv with ⟨hnb, hb⟩ | hr
    · have hmem := freeVarsInB_sound b h.1 v hb
      rcases List.mem_append.mp hmem with hp | hbd
      · have hc : (patBoundVars p).contains v = true := List.contains_iff_mem.mpr hp
        rw [hnb] at hc; cases hc
      · exact hbd
    · exact freeVarsInArmsB_sound rest h.2 v hr
termination_by _ arms _ _ _ => sizeOf arms

end

/-- Type-free program invariant preserved across rounds of `inlineJoinPointsOnce`:
distinct function names, clean bodies (no `.control`/`.global`, simple patterns only),
closed bodies (every free variable is a parameter), and no variable using fresh inline
prefix `_i<k>_` for `k ≥ c`. -/
structure ProgJoinPointInlineOk (fns : List Fn) (c : Nat) : Prop where
  nodup : (fns.map (·.name)).Nodup
  clean : ∀ f ∈ fns, isCleanExpr f.body = true
  closed : ∀ f ∈ fns, ∀ v, hasFreeVar v f.body = true → v ∈ f.params.map Prod.fst
  noPrefix : ∀ f ∈ fns,
    (∀ p ∈ f.params.map Prod.fst, NoPrefixGe c p) ∧ ExprNoPrefixGe c f.body

/-- Computable type-free side-condition check for `ProgJoinPointInlineOk fns 0`. -/
def checkJoinPointInlineSideCond (fns : List Fn) : Bool :=
  decide ((fns.map (·.name)).Nodup) &&
  fns.all fun f =>
    isCleanExpr f.body &&
    freeVarsInB (f.params.map Prod.fst) f.body &&
    decide (∀ p ∈ f.params.map Prod.fst, startsInl p = false) &&
    decide (∀ v ∈ varOccs f.body ++ boundVarsOf f.body, startsInl v = false)

theorem checkJoinPointInlineSideCond_sound {fns : List Fn}
    (h : checkJoinPointInlineSideCond fns = true) :
    ProgJoinPointInlineOk fns 0 := by
  simp only [checkJoinPointInlineSideCond, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hnd, hall⟩ := h
  refine ⟨hnd, ?_, ?_, ?_⟩
  · intro f hf
    have h1 := List.all_eq_true.mp hall f hf
    simp only [Bool.and_eq_true] at h1
    exact h1.1.1.1
  · intro f hf v hv
    have h1 := List.all_eq_true.mp hall f hf
    simp only [Bool.and_eq_true] at h1
    exact freeVarsInB_sound f.body h1.1.1.2 v hv
  · intro f hf
    have h1 := List.all_eq_true.mp hall f hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨fun p hp => noPrefixGe_of_startsInl (h1.1.2 p hp) 0, ?_, ?_⟩
    · intro v hv
      exact noPrefixGe_of_startsInl (h1.2 v (List.mem_append_left _ (mem_varOccs hv))) 0
    · intro v hv
      exact noPrefixGe_of_startsInl (h1.2 v (List.mem_append_right _ (mem_boundVarsOf hv))) 0

/-! ## Section 2: `inlineCallsM` StateM Reductions & Syntactic Preservation -/

section SyntaxPreservation

private theorem stateM_bind_eq' {σ α β : Type} (m : StateM σ α) (f : α → StateM σ β) (s : σ) :
    (m >>= f).run s = (f (m.run s).1).run (m.run s).2 := by
  change (match m.run s with | (a, s') => (f a).run s') = _
  cases m.run s; rfl

private theorem inlineCallsM_run_tuple' (imap : List (String × Fn)) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.tuple xs)).run c =
      (.tuple ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_array' (imap : List (String × Fn)) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.array xs)).run c =
      (.array ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_construct' (imap : List (String × Fn)) (ty : String)
    (targs : Option (List Lower.Ty)) (nm : String) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.construct ty targs nm xs)).run c =
      (.construct ty targs nm ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_constructAs' (imap : List (String × Fn)) (ps : List String)
    (ty : Lower.Ty) (nm : String) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.constructAs ps ty nm xs)).run c =
      (.constructAs ps ty nm ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_record' (imap : List (String × Fn))
    (hd : Aiur.Generic.RecordHead) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.record hd xs)).run c =
      (.record hd ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_update' (imap : List (String × Fn))
    (ps : List Aiur.Generic.UpdatePath) (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.update ps xs)).run c =
      (.update ps ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_builtin' (imap : List (String × Fn)) (op : Builtin)
    (xs : List Expr) (c : Nat) :
    (inlineCallsM imap (.builtin op xs)).run c =
      (.builtin op ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_repeat' (imap : List (String × Fn)) (x : Expr) (n c : Nat) :
    (inlineCallsM imap (.repeat x n)).run c =
      (.repeat ((inlineCallsM imap x).run c).1 n, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_index' (imap : List (String × Fn)) (x : Expr) (i c : Nat) :
    (inlineCallsM imap (.index x i)).run c =
      (.index ((inlineCallsM imap x).run c).1 i, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_slice' (imap : List (String × Fn)) (x : Expr)
    (a : Nat) (b : Option Nat) (c : Nat) :
    (inlineCallsM imap (.slice x a b)).run c =
      (.slice ((inlineCallsM imap x).run c).1 a b, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_member' (imap : List (String × Fn)) (x : Expr)
    (f : Aiur.Generic.FieldRef) (c : Nat) :
    (inlineCallsM imap (.member x f)).run c =
      (.member ((inlineCallsM imap x).run c).1 f, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_project' (imap : List (String × Fn)) (x : Expr) (i c : Nat) :
    (inlineCallsM imap (.project x i)).run c =
      (.project ((inlineCallsM imap x).run c).1 i, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_store' (imap : List (String × Fn)) (x : Expr) (c : Nat) :
    (inlineCallsM imap (.store x)).run c =
      (.store ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_load' (imap : List (String × Fn)) (x : Expr) (c : Nat) :
    (inlineCallsM imap (.load x)).run c =
      (.load ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_hint' (imap : List (String × Fn)) (ty : Lower.Ty)
    (x : Expr) (ch : String) (c : Nat) :
    (inlineCallsM imap (.hint ty x ch)).run c =
      (.hint ty ((inlineCallsM imap x).run c).1 ch, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_neg' (imap : List (String × Fn)) (x : Expr) (c : Nat) :
    (inlineCallsM imap (.neg x)).run c =
      (.neg ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_binary' (imap : List (String × Fn)) (op : BinOp)
    (l r : Expr) (c : Nat) :
    (inlineCallsM imap (.binary op l r)).run c =
      (.binary op ((inlineCallsM imap l).run c).1
        ((inlineCallsM imap r).run ((inlineCallsM imap l).run c).2).1,
       ((inlineCallsM imap r).run ((inlineCallsM imap l).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsM_run_letValue' (imap : List (String × Fn)) (p : Pat)
    (v b : Expr) (c : Nat) :
    (inlineCallsM imap (.letValue p v b)).run c =
      (.letValue p ((inlineCallsM imap v).run c).1
        ((inlineCallsM imap b).run ((inlineCallsM imap v).run c).2).1,
       ((inlineCallsM imap b).run ((inlineCallsM imap v).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsM_run_matchValue' (imap : List (String × Fn)) (s : Expr)
    (arms : List (Pat × Expr)) (c : Nat) :
    (inlineCallsM imap (.matchValue s arms)).run c =
      (.matchValue ((inlineCallsM imap s).run c).1
        ((inlineCallsArmsM imap arms).run ((inlineCallsM imap s).run c).2).1,
       ((inlineCallsArmsM imap arms).run ((inlineCallsM imap s).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsListM_run_cons' (imap : List (String × Fn)) (x : Expr)
    (xs : List Expr) (c : Nat) :
    (inlineCallsListM imap (x :: xs)).run c =
      (((inlineCallsM imap x).run c).1 ::
        ((inlineCallsListM imap xs).run ((inlineCallsM imap x).run c).2).1,
       ((inlineCallsListM imap xs).run ((inlineCallsM imap x).run c).2).2) := by
  rw [inlineCallsListM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsArmsM_run_cons' (imap : List (String × Fn)) (p : Pat) (b : Expr)
    (rest : List (Pat × Expr)) (c : Nat) :
    (inlineCallsArmsM imap ((p, b) :: rest)).run c =
      ((p, ((inlineCallsM imap b).run c).1) ::
        ((inlineCallsArmsM imap rest).run ((inlineCallsM imap b).run c).2).1,
       ((inlineCallsArmsM imap rest).run ((inlineCallsM imap b).run c).2).2) := by
  rw [inlineCallsArmsM, stateM_bind_eq', stateM_bind_eq']; rfl

private theorem mem_of_lookup_eq_some {α : Type} {xs : List (String × α)} {k : String} {v : α}
    (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [List.lookup] at h
    by_cases heq : k = k0
    · subst heq; simp at h; subst h; exact List.mem_cons_self
    · have hne : (k == k0) = false := beq_false_of_ne heq
      rw [hne] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem inlineCallsM_run_call_cases' (imap : List (String × Fn)) (nm : String)
    (targs : Option (List Lower.Ty)) (xs : List Expr) (c : Nat) :
    ((inlineCallsM imap (.call nm targs xs)).run c).1 =
      .call nm targs ((inlineCallsListM imap xs).run c).1 ∨
    ∃ callee, targs = some [] ∧
      (nm, callee) ∈ imap ∧
      ((inlineCallsListM imap xs).run c).1.length = callee.params.length ∧
      ((inlineCallsM imap (.call nm targs xs)).run c).1 =
        bindParams (inlinePfx ((inlineCallsListM imap xs).run c).2)
          ((callee.params.map Prod.fst).zip ((inlineCallsListM imap xs).run c).1)
          (prefixExpr (inlinePfx ((inlineCallsListM imap xs).run c).2)
            (callee.params.map Prod.fst) callee.body) := by
  rw [inlineCallsM, stateM_bind_eq']
  cases targs with
  | none => exact Or.inl rfl
  | some ts =>
    cases ts with
    | cons _ _ => exact Or.inl rfl
    | nil =>
      cases hlk : imap.lookup nm with
      | none => exact Or.inl rfl
      | some callee =>
        dsimp only
        by_cases hlen : callee.params.length = ((inlineCallsListM imap xs).run c).1.length
        · have hb : (callee.params.length == ((inlineCallsListM imap xs).run c).1.length) = true := by
            simp [hlen]
          simp only [hb, ite_true]
          exact Or.inr ⟨callee, trivial, mem_of_lookup_eq_some hlk, hlen.symm, rfl⟩
        · have hb : (callee.params.length == ((inlineCallsListM imap xs).run c).1.length) = false :=
            beq_false_of_ne hlen
          simp only [hb, Bool.false_eq_true, ite_false]
          exact Or.inl rfl

mutual

private theorem isSimplePat_prefixPat (pfx : String) :
    ∀ {p : Pat}, isSimplePat p = true → isSimplePat (prefixPat pfx p) = true
  | .wildcard, _ => rfl
  | .literal _, _ => rfl
  | .bind _, _ => rfl
  | .tuple ps, hs => isSimplePatList_prefixPatList pfx hs
  | .array ps, hs => isSimplePatList_prefixPatList pfx hs
  | .construct _ _ ps, hs => isSimplePatList_prefixPatList pfx hs
  | .constructAs _ _ _ _, hs => by simp [isSimplePat] at hs
  | .record _ _, hs => by simp [isSimplePat] at hs
termination_by p _ => sizeOf p

private theorem isSimplePatList_prefixPatList (pfx : String) :
    ∀ {ps : List Pat}, isSimplePatList ps = true → isSimplePatList (prefixPatList pfx ps) = true
  | [], _ => rfl
  | p :: ps, hs => by
    simp only [isSimplePatList, Bool.and_eq_true] at hs
    simp only [prefixPatList, isSimplePatList, Bool.and_eq_true]
    exact ⟨isSimplePat_prefixPat pfx hs.1, isSimplePatList_prefixPatList pfx hs.2⟩
termination_by ps _ => sizeOf ps

end

mutual

private theorem isCleanExpr_prefixExpr (pfx : String) :
    ∀ (scope : List String) (e : Expr),
      isCleanExpr e = true → isCleanExpr (prefixExpr pfx scope e) = true
  | _, .literal _, _ => rfl
  | _, .var x, _ => by simp only [prefixExpr]; split <;> rfl
  | _, .global _ _, hc => by simp [isCleanExpr] at hc
  | _, .control _ _, hc => by simp [isCleanExpr] at hc
  | sc, .tuple xs, hc => isCleanList_prefixExprList pfx sc xs hc
  | sc, .array xs, hc => isCleanList_prefixExprList pfx sc xs hc
  | sc, .construct _ _ _ xs, hc => isCleanList_prefixExprList pfx sc xs hc
  | sc, .constructAs _ _ _ xs, hc => isCleanList_prefixExprList pfx sc xs hc
  | sc, .record _ xs, hc => isCleanList_prefixExprList pfx sc xs hc
  | sc, .update _ xs, hc => isCleanList_prefixExprList pfx sc xs hc
  | sc, .builtin _ xs, hc => isCleanList_prefixExprList pfx sc xs hc
  | sc, .call _ _ xs, hc => isCleanList_prefixExprList pfx sc xs hc
  | sc, .repeat x _, hc => isCleanExpr_prefixExpr pfx sc x hc
  | sc, .index x _, hc => isCleanExpr_prefixExpr pfx sc x hc
  | sc, .slice x _ _, hc => isCleanExpr_prefixExpr pfx sc x hc
  | sc, .member x _, hc => isCleanExpr_prefixExpr pfx sc x hc
  | sc, .project x _, hc => isCleanExpr_prefixExpr pfx sc x hc
  | sc, .store x, hc => isCleanExpr_prefixExpr pfx sc x hc
  | sc, .load x, hc => isCleanExpr_prefixExpr pfx sc x hc
  | sc, .hint _ x _, hc => isCleanExpr_prefixExpr pfx sc x hc
  | sc, .neg x, hc => isCleanExpr_prefixExpr pfx sc x hc
  | sc, .binary _ l r, hc => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, isCleanExpr, Bool.and_eq_true]
    exact ⟨isCleanExpr_prefixExpr pfx sc l hc.1, isCleanExpr_prefixExpr pfx sc r hc.2⟩
  | sc, .letValue p x b, hc => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, isCleanExpr, Bool.and_eq_true]
    exact ⟨⟨isSimplePat_prefixPat pfx hc.1.1, isCleanExpr_prefixExpr pfx sc x hc.1.2⟩,
      isCleanExpr_prefixExpr pfx (patBoundVars p ++ sc) b hc.2⟩
  | sc, .matchValue s arms, hc => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, isCleanExpr, Bool.and_eq_true]
    exact ⟨isCleanExpr_prefixExpr pfx sc s hc.1, isCleanArms_prefixArms pfx sc arms hc.2⟩
termination_by _ e _ => sizeOf e

private theorem isCleanList_prefixExprList (pfx : String) (sc : List String) :
    ∀ (xs : List Expr), isCleanList xs = true → isCleanList (prefixExprList pfx sc xs) = true
  | [], _ => rfl
  | x :: xs, hc => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    simp only [prefixExprList, isCleanList, Bool.and_eq_true]
    exact ⟨isCleanExpr_prefixExpr pfx sc x hc.1, isCleanList_prefixExprList pfx sc xs hc.2⟩
termination_by xs _ => sizeOf xs

private theorem isCleanArms_prefixArms (pfx : String) (sc : List String) :
    ∀ (arms : List (Pat × Expr)),
      isCleanArms arms = true → isCleanArms (prefixArms pfx sc arms) = true
  | [], _ => rfl
  | (p, b) :: rest, hc => by
    simp only [isCleanArms, Bool.and_eq_true] at hc
    simp only [prefixArms, isCleanArms, Bool.and_eq_true]
    exact ⟨⟨isSimplePat_prefixPat pfx hc.1.1,
      isCleanExpr_prefixExpr pfx (patBoundVars p ++ sc) b hc.1.2⟩,
      isCleanArms_prefixArms pfx sc rest hc.2⟩
termination_by arms _ => sizeOf arms

end

private theorem isCleanExpr_bindParams (pfx : String) :
    ∀ (ps : List (String × Expr)) {body : Expr},
      isCleanList (ps.map Prod.snd) = true →
      isCleanExpr body = true →
      isCleanExpr (bindParams pfx ps body) = true
  | [], _, _, hb => hb
  | (_, a) :: rest, body, ha, hb => by
    simp only [List.map_cons, isCleanList, Bool.and_eq_true] at ha
    simp only [bindParams, isCleanExpr, isSimplePat, Bool.true_and, Bool.and_eq_true]
    exact ⟨ha.1, isCleanExpr_bindParams pfx rest ha.2 hb⟩

private theorem isCleanList_map_snd_zip {ps : List String} {xs : List Expr}
    (hx : isCleanList xs = true) :
    isCleanList ((ps.zip xs).map Prod.snd) = true := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [List.zip_cons_cons, List.map_cons, isCleanList, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, ih hx.2⟩

mutual

private theorem isCleanExpr_inlineCallsM {imap : List (String × Fn)}
    (hcl : ∀ p ∈ imap, isCleanExpr p.2.body = true) :
    ∀ (e : Expr) (c : Nat),
      isCleanExpr e = true → isCleanExpr ((inlineCallsM imap e).run c).1 = true
  | .literal _, _, _ => rfl
  | .var _, _, _ => rfl
  | .global _ _, _, hc => by simp [isCleanExpr] at hc
  | .control _ _, _, hc => by simp [isCleanExpr] at hc
  | .tuple xs, c, hc => by
    rw [inlineCallsM_run_tuple']; exact isCleanList_inlineCallsListM hcl xs c hc
  | .array xs, c, hc => by
    rw [inlineCallsM_run_array']; exact isCleanList_inlineCallsListM hcl xs c hc
  | .construct _ _ _ xs, c, hc => by
    rw [inlineCallsM_run_construct']; exact isCleanList_inlineCallsListM hcl xs c hc
  | .constructAs _ _ _ xs, c, hc => by
    rw [inlineCallsM_run_constructAs']; exact isCleanList_inlineCallsListM hcl xs c hc
  | .record _ xs, c, hc => by
    rw [inlineCallsM_run_record']; exact isCleanList_inlineCallsListM hcl xs c hc
  | .update _ xs, c, hc => by
    rw [inlineCallsM_run_update']; exact isCleanList_inlineCallsListM hcl xs c hc
  | .builtin _ xs, c, hc => by
    rw [inlineCallsM_run_builtin']; exact isCleanList_inlineCallsListM hcl xs c hc
  | .repeat x _, c, hc => by
    rw [inlineCallsM_run_repeat']; exact isCleanExpr_inlineCallsM hcl x c hc
  | .index x _, c, hc => by
    rw [inlineCallsM_run_index']; exact isCleanExpr_inlineCallsM hcl x c hc
  | .slice x _ _, c, hc => by
    rw [inlineCallsM_run_slice']; exact isCleanExpr_inlineCallsM hcl x c hc
  | .member x _, c, hc => by
    rw [inlineCallsM_run_member']; exact isCleanExpr_inlineCallsM hcl x c hc
  | .project x _, c, hc => by
    rw [inlineCallsM_run_project']; exact isCleanExpr_inlineCallsM hcl x c hc
  | .store x, c, hc => by
    rw [inlineCallsM_run_store']; exact isCleanExpr_inlineCallsM hcl x c hc
  | .load x, c, hc => by
    rw [inlineCallsM_run_load']; exact isCleanExpr_inlineCallsM hcl x c hc
  | .hint _ x _, c, hc => by
    rw [inlineCallsM_run_hint']; exact isCleanExpr_inlineCallsM hcl x c hc
  | .neg x, c, hc => by
    rw [inlineCallsM_run_neg']; exact isCleanExpr_inlineCallsM hcl x c hc
  | .binary _ l r, c, hc => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    rw [inlineCallsM_run_binary']
    simp only [isCleanExpr, Bool.and_eq_true]
    exact ⟨isCleanExpr_inlineCallsM hcl l c hc.1,
      isCleanExpr_inlineCallsM hcl r ((inlineCallsM imap l).run c).2 hc.2⟩
  | .letValue _ x b, c, hc => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    rw [inlineCallsM_run_letValue']
    simp only [isCleanExpr, Bool.and_eq_true]
    exact ⟨⟨hc.1.1, isCleanExpr_inlineCallsM hcl x c hc.1.2⟩,
      isCleanExpr_inlineCallsM hcl b ((inlineCallsM imap x).run c).2 hc.2⟩
  | .matchValue s arms, c, hc => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    rw [inlineCallsM_run_matchValue']
    simp only [isCleanExpr, Bool.and_eq_true]
    exact ⟨isCleanExpr_inlineCallsM hcl s c hc.1,
      isCleanArms_inlineCallsArmsM hcl arms ((inlineCallsM imap s).run c).2 hc.2⟩
  | .call nm targs xs, c, hc => by
    have hxs := isCleanList_inlineCallsListM hcl xs c hc
    rcases inlineCallsM_run_call_cases' imap nm targs xs c with hno | ⟨callee, _, hmem, _, hres⟩
    · rw [hno]; exact hxs
    · rw [hres]
      exact isCleanExpr_bindParams _ _ (isCleanList_map_snd_zip hxs)
        (isCleanExpr_prefixExpr _ _ callee.body (hcl _ hmem))
termination_by e _ _ => sizeOf e

private theorem isCleanList_inlineCallsListM {imap : List (String × Fn)}
    (hcl : ∀ p ∈ imap, isCleanExpr p.2.body = true) :
    ∀ (xs : List Expr) (c : Nat),
      isCleanList xs = true → isCleanList ((inlineCallsListM imap xs).run c).1 = true
  | [], _, _ => rfl
  | x :: xs, c, hc => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    rw [inlineCallsListM_run_cons']
    simp only [isCleanList, Bool.and_eq_true]
    exact ⟨isCleanExpr_inlineCallsM hcl x c hc.1,
      isCleanList_inlineCallsListM hcl xs ((inlineCallsM imap x).run c).2 hc.2⟩
termination_by xs _ _ => sizeOf xs

private theorem isCleanArms_inlineCallsArmsM {imap : List (String × Fn)}
    (hcl : ∀ p ∈ imap, isCleanExpr p.2.body = true) :
    ∀ (arms : List (Pat × Expr)) (c : Nat),
      isCleanArms arms = true → isCleanArms ((inlineCallsArmsM imap arms).run c).1 = true
  | [], _, _ => rfl
  | (_, b) :: rest, c, hc => by
    simp only [isCleanArms, Bool.and_eq_true] at hc
    rw [inlineCallsArmsM_run_cons']
    simp only [isCleanArms, Bool.and_eq_true]
    exact ⟨⟨hc.1.1, isCleanExpr_inlineCallsM hcl b c hc.1.2⟩,
      isCleanArms_inlineCallsArmsM hcl rest ((inlineCallsM imap b).run c).2 hc.2⟩
termination_by arms _ _ => sizeOf arms

end

private theorem flattenLets_letValue_other (fuel : Nat) (p : Pat) (x b : Expr)
    (hnot : ∀ p1 r1 b1, x ≠ .letValue p1 r1 b1) :
    flattenLets fuel (.letValue p x b) = .letValue p (flattenLets fuel x) (flattenLets fuel b) := by
  cases x with
  | letValue p1 r1 b1 => exact False.elim (hnot p1 r1 b1 rfl)
  | _ => simp only [flattenLets]

mutual

private theorem isCleanExpr_flattenLets :
    ∀ (fuel : Nat) (e : Expr), isCleanExpr e = true → isCleanExpr (flattenLets fuel e) = true
  | _, .literal _, _ => by simp only [flattenLets]; rfl
  | _, .var _, _ => by simp only [flattenLets]; rfl
  | _, .global _ _, hc => by simp [isCleanExpr] at hc
  | _, .control _ _, hc => by simp [isCleanExpr] at hc
  | fuel, .tuple xs, hc => by rw [flattenLets]; exact isCleanList_flattenLetsList fuel xs hc
  | fuel, .array xs, hc => by rw [flattenLets]; exact isCleanList_flattenLetsList fuel xs hc
  | fuel, .construct _ _ _ xs, hc => by rw [flattenLets]; exact isCleanList_flattenLetsList fuel xs hc
  | fuel, .constructAs _ _ _ xs, hc => by rw [flattenLets]; exact isCleanList_flattenLetsList fuel xs hc
  | fuel, .record _ xs, hc => by rw [flattenLets]; exact isCleanList_flattenLetsList fuel xs hc
  | fuel, .update _ xs, hc => by rw [flattenLets]; exact isCleanList_flattenLetsList fuel xs hc
  | fuel, .builtin _ xs, hc => by rw [flattenLets]; exact isCleanList_flattenLetsList fuel xs hc
  | fuel, .call _ _ xs, hc => by rw [flattenLets]; exact isCleanList_flattenLetsList fuel xs hc
  | fuel, .repeat x _, hc => by rw [flattenLets]; exact isCleanExpr_flattenLets fuel x hc
  | fuel, .index x _, hc => by rw [flattenLets]; exact isCleanExpr_flattenLets fuel x hc
  | fuel, .slice x _ _, hc => by rw [flattenLets]; exact isCleanExpr_flattenLets fuel x hc
  | fuel, .member x _, hc => by rw [flattenLets]; exact isCleanExpr_flattenLets fuel x hc
  | fuel, .project x _, hc => by rw [flattenLets]; exact isCleanExpr_flattenLets fuel x hc
  | fuel, .store x, hc => by rw [flattenLets]; exact isCleanExpr_flattenLets fuel x hc
  | fuel, .load x, hc => by rw [flattenLets]; exact isCleanExpr_flattenLets fuel x hc
  | fuel, .hint _ x _, hc => by rw [flattenLets]; exact isCleanExpr_flattenLets fuel x hc
  | fuel, .neg x, hc => by rw [flattenLets]; exact isCleanExpr_flattenLets fuel x hc
  | fuel, .binary _ l r, hc => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    rw [flattenLets]
    simp only [isCleanExpr, Bool.and_eq_true]
    exact ⟨isCleanExpr_flattenLets fuel l hc.1, isCleanExpr_flattenLets fuel r hc.2⟩
  | fuel, .matchValue s arms, hc => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    rw [flattenLets]
    simp only [isCleanExpr, Bool.and_eq_true]
    exact ⟨isCleanExpr_flattenLets fuel s hc.1, isCleanArms_flattenLetsArms fuel arms hc.2⟩
  | fuel, .letValue p x b, hc => by
    have hcx : isSimplePat p = true ∧ isCleanExpr x = true ∧ isCleanExpr b = true := by
      simp only [isCleanExpr, Bool.and_eq_true] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    by_cases hx : ∃ p1 r1 b1, x = .letValue p1 r1 b1
    · obtain ⟨p1, rhs1, body1, hxEq⟩ := hx
      have hcInner : isCleanExpr (.letValue p1 rhs1 body1) = true := hxEq ▸ hcx.2.1
      have hcSub : isSimplePat p1 = true ∧ isCleanExpr rhs1 = true ∧ isCleanExpr body1 = true := by
        simp only [isCleanExpr, Bool.and_eq_true] at hcInner
        exact ⟨hcInner.1.1, hcInner.1.2, hcInner.2⟩
      cases hfuel : fuel with
      | zero =>
        rw [hxEq, flattenLets]
        simp only [isCleanExpr, Bool.and_eq_true]
        exact ⟨⟨hcx.1, isCleanExpr_flattenLets 0 (.letValue p1 rhs1 body1) hcInner⟩,
          isCleanExpr_flattenLets 0 b hcx.2.2⟩
      | succ f =>
        rw [hxEq, flattenLets]
        split
        · exact isCleanExpr_flattenLets f (.letValue p1 rhs1 (.letValue p body1 b)) (by
            simp [isCleanExpr, hcx.1, hcSub.1, hcSub.2.1, hcSub.2.2, hcx.2.2])
        · simp only [isCleanExpr, Bool.and_eq_true]
          exact ⟨⟨hcx.1, isCleanExpr_flattenLets (f + 1) (.letValue p1 rhs1 body1) hcInner⟩,
            isCleanExpr_flattenLets (f + 1) b hcx.2.2⟩
    · have hnot : ∀ p1 r1 b1, x ≠ .letValue p1 r1 b1 := fun p1 r1 b1 h => hx ⟨p1, r1, b1, h⟩
      rw [flattenLets_letValue_other fuel p x b hnot]
      simp only [isCleanExpr, Bool.and_eq_true]
      exact ⟨⟨hcx.1, isCleanExpr_flattenLets fuel x hcx.2.1⟩, isCleanExpr_flattenLets fuel b hcx.2.2⟩
termination_by fuel e _ => (fuel, sizeOf e)
decreasing_by all_goals (try subst_vars); all_goals (simp_wf; omega)

private theorem isCleanList_flattenLetsList :
    ∀ (fuel : Nat) (xs : List Expr),
      isCleanList xs = true → isCleanList (flattenLetsList fuel xs) = true
  | _, [], _ => by rw [flattenLetsList]; rfl
  | fuel, x :: xs, hc => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    rw [flattenLetsList]
    simp only [isCleanList, Bool.and_eq_true]
    exact ⟨isCleanExpr_flattenLets fuel x hc.1, isCleanList_flattenLetsList fuel xs hc.2⟩
termination_by fuel xs _ => (fuel, sizeOf xs)

private theorem isCleanArms_flattenLetsArms :
    ∀ (fuel : Nat) (arms : List (Pat × Expr)),
      isCleanArms arms = true → isCleanArms (flattenLetsArms fuel arms) = true
  | _, [], _ => by rw [flattenLetsArms]; rfl
  | fuel, (_, b) :: rest, hc => by
    simp only [isCleanArms, Bool.and_eq_true] at hc
    rw [flattenLetsArms]
    simp only [isCleanArms, Bool.and_eq_true]
    exact ⟨⟨hc.1.1, isCleanExpr_flattenLets fuel b hc.1.2⟩, isCleanArms_flattenLetsArms fuel rest hc.2⟩
termination_by fuel arms _ => (fuel, sizeOf arms)

end

mutual

private theorem hasFreeVar_flattenLets :
    ∀ (fuel : Nat) (e : Expr) (v : String),
      hasFreeVar v (flattenLets fuel e) = true → hasFreeVar v e = true
  | _, .literal _, _, hv => by simp only [flattenLets] at hv; exact hv
  | _, .var _, _, hv => by simp only [flattenLets] at hv; exact hv
  | _, .global _ _, _, hv => by simp only [flattenLets] at hv; exact hv
  | _, .control _ _, _, hv => by simp only [flattenLets] at hv; exact hv
  | fuel, .tuple xs, v, hv | fuel, .array xs, v, hv | fuel, .construct _ _ _ xs, v, hv
  | fuel, .constructAs _ _ _ xs, v, hv | fuel, .record _ xs, v, hv | fuel, .update _ xs, v, hv
  | fuel, .builtin _ xs, v, hv | fuel, .call _ _ xs, v, hv => by
    rw [flattenLets] at hv
    exact hasFreeVarList_flattenLetsList fuel xs v hv
  | fuel, .repeat x _, v, hv | fuel, .index x _, v, hv | fuel, .slice x _ _, v, hv
  | fuel, .member x _, v, hv | fuel, .project x _, v, hv | fuel, .store x, v, hv
  | fuel, .load x, v, hv | fuel, .hint _ x _, v, hv | fuel, .neg x, v, hv => by
    rw [flattenLets] at hv
    exact hasFreeVar_flattenLets fuel x v hv
  | fuel, .binary _ l r, v, hv => by
    rw [flattenLets] at hv
    simp only [hasFreeVar, Bool.or_eq_true] at hv ⊢
    rcases hv with hl | hr
    · exact Or.inl (hasFreeVar_flattenLets fuel l v hl)
    · exact Or.inr (hasFreeVar_flattenLets fuel r v hr)
  | fuel, .matchValue s arms, v, hv => by
    rw [flattenLets] at hv
    simp only [hasFreeVar, Bool.or_eq_true] at hv ⊢
    rcases hv with hs | ha
    · exact Or.inl (hasFreeVar_flattenLets fuel s v hs)
    · exact Or.inr (hasFreeVarArms_flattenLetsArms fuel arms v ha)
  | fuel, .letValue p x b, v, hv => by
    by_cases hx : ∃ p1 r1 b1, x = .letValue p1 r1 b1
    · obtain ⟨p1, rhs1, body1, hxEq⟩ := hx
      cases hfuel : fuel with
      | zero =>
        rw [hfuel, hxEq, flattenLets] at hv
        simp only [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] at hv
        have : hasFreeVar v (.letValue p1 rhs1 body1) = true ∨
            ((!(patBoundVars p).contains v) = true ∧ hasFreeVar v b = true) := by
          rcases hv with hx' | ⟨hnp, hb⟩
          · exact Or.inl (hasFreeVar_flattenLets 0 (.letValue p1 rhs1 body1) v hx')
          · exact Or.inr ⟨hnp, hasFreeVar_flattenLets 0 b v hb⟩
        rw [hxEq]
        simpa [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] using this
      | succ f =>
        rw [hfuel, hxEq, flattenLets] at hv
        split at hv
        · have hv' := hasFreeVar_flattenLets f (.letValue p1 rhs1 (.letValue p body1 b)) v hv
          rw [hxEq]
          simp only [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] at hv' ⊢
          rcases hv' with hrhs | ⟨hnp1, hinner⟩
          · exact Or.inl (Or.inl hrhs)
          · rcases hinner with hbody1 | ⟨hnp, hb⟩
            · exact Or.inl (Or.inr ⟨hnp1, hbody1⟩)
            · exact Or.inr ⟨hnp, hb⟩
        · simp only [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] at hv
          have : hasFreeVar v (.letValue p1 rhs1 body1) = true ∨
              ((!(patBoundVars p).contains v) = true ∧ hasFreeVar v b = true) := by
            rcases hv with hx' | ⟨hnp, hb⟩
            · exact Or.inl (hasFreeVar_flattenLets (f + 1) (.letValue p1 rhs1 body1) v hx')
            · exact Or.inr ⟨hnp, hasFreeVar_flattenLets (f + 1) b v hb⟩
          rw [hxEq]
          simpa [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] using this
    · have hnot : ∀ p1 r1 b1, x ≠ .letValue p1 r1 b1 := fun p1 r1 b1 h => hx ⟨p1, r1, b1, h⟩
      rw [flattenLets_letValue_other fuel p x b hnot] at hv
      have hv' : hasFreeVar v (flattenLets fuel x) = true ∨
          ((!(patBoundVars p).contains v) = true ∧ hasFreeVar v (flattenLets fuel b) = true) := by
        simpa [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] using hv
      have hres : hasFreeVar v x = true ∨
          ((!(patBoundVars p).contains v) = true ∧ hasFreeVar v b = true) := by
        rcases hv' with hx' | ⟨hnp, hb⟩
        · exact Or.inl (hasFreeVar_flattenLets fuel x v hx')
        · exact Or.inr ⟨hnp, hasFreeVar_flattenLets fuel b v hb⟩
      simpa [hasFreeVar, Bool.or_eq_true, Bool.and_eq_true] using hres
termination_by fuel e _ _ => (fuel, sizeOf e)
decreasing_by all_goals (try subst_vars); all_goals (simp_wf; omega)

private theorem hasFreeVarList_flattenLetsList :
    ∀ (fuel : Nat) (xs : List Expr) (v : String),
      hasFreeVarList v (flattenLetsList fuel xs) = true → hasFreeVarList v xs = true
  | _, [], _, hv => by rw [flattenLetsList] at hv; exact hv
  | fuel, x :: xs, v, hv => by
    rw [flattenLetsList] at hv
    simp only [hasFreeVarList, Bool.or_eq_true] at hv ⊢
    rcases hv with hx | hxs
    · exact Or.inl (hasFreeVar_flattenLets fuel x v hx)
    · exact Or.inr (hasFreeVarList_flattenLetsList fuel xs v hxs)
termination_by fuel xs _ _ => (fuel, sizeOf xs)

private theorem hasFreeVarArms_flattenLetsArms :
    ∀ (fuel : Nat) (arms : List (Pat × Expr)) (v : String),
      hasFreeVarArms v (flattenLetsArms fuel arms) = true → hasFreeVarArms v arms = true
  | _, [], _, hv => by rw [flattenLetsArms] at hv; exact hv
  | fuel, (p, b) :: rest, v, hv => by
    rw [flattenLetsArms] at hv
    simp only [hasFreeVarArms, Bool.or_eq_true, Bool.and_eq_true] at hv ⊢
    rcases hv with ⟨hnp, hb⟩ | hr
    · exact Or.inl ⟨hnp, hasFreeVar_flattenLets fuel b v hb⟩
    · exact Or.inr (hasFreeVarArms_flattenLetsArms fuel rest v hr)
termination_by fuel arms _ _ => (fuel, sizeOf arms)

end

mutual

private theorem hasBoundVar_flattenLets :
    ∀ (fuel : Nat) (e : Expr) (v : String),
      hasBoundVar v (flattenLets fuel e) = true → hasBoundVar v e = true
  | _, .literal _, _, hv => by simp only [flattenLets] at hv; exact hv
  | _, .var _, _, hv => by simp only [flattenLets] at hv; exact hv
  | _, .global _ _, _, hv => by simp only [flattenLets] at hv; exact hv
  | _, .control _ _, _, hv => by simp only [flattenLets] at hv; exact hv
  | fuel, .tuple xs, v, hv | fuel, .array xs, v, hv | fuel, .construct _ _ _ xs, v, hv
  | fuel, .constructAs _ _ _ xs, v, hv | fuel, .record _ xs, v, hv | fuel, .update _ xs, v, hv
  | fuel, .builtin _ xs, v, hv | fuel, .call _ _ xs, v, hv => by
    rw [flattenLets] at hv
    exact hasBoundVarList_flattenLetsList fuel xs v hv
  | fuel, .repeat x _, v, hv | fuel, .index x _, v, hv | fuel, .slice x _ _, v, hv
  | fuel, .member x _, v, hv | fuel, .project x _, v, hv | fuel, .store x, v, hv
  | fuel, .load x, v, hv | fuel, .hint _ x _, v, hv | fuel, .neg x, v, hv => by
    rw [flattenLets] at hv
    exact hasBoundVar_flattenLets fuel x v hv
  | fuel, .binary _ l r, v, hv => by
    rw [flattenLets] at hv
    simp only [hasBoundVar, Bool.or_eq_true] at hv ⊢
    rcases hv with hl | hr
    · exact Or.inl (hasBoundVar_flattenLets fuel l v hl)
    · exact Or.inr (hasBoundVar_flattenLets fuel r v hr)
  | fuel, .matchValue s arms, v, hv => by
    rw [flattenLets] at hv
    simp only [hasBoundVar, Bool.or_eq_true] at hv ⊢
    rcases hv with hs | ha
    · exact Or.inl (hasBoundVar_flattenLets fuel s v hs)
    · exact Or.inr (hasBoundVarArms_flattenLetsArms fuel arms v ha)
  | fuel, .letValue p x b, v, hv => by
    by_cases hx : ∃ p1 r1 b1, x = .letValue p1 r1 b1
    · obtain ⟨p1, rhs1, body1, hxEq⟩ := hx
      cases hfuel : fuel with
      | zero =>
        rw [hfuel, hxEq, flattenLets] at hv
        simp only [hasBoundVar, Bool.or_eq_true] at hv
        have hres : ((patBoundVars p).contains v = true ∨
            hasBoundVar v (.letValue p1 rhs1 body1) = true) ∨ hasBoundVar v b = true := by
          rcases hv with (hp | hx') | hb
          · exact Or.inl (Or.inl hp)
          · exact Or.inl (Or.inr (hasBoundVar_flattenLets 0 (.letValue p1 rhs1 body1) v hx'))
          · exact Or.inr (hasBoundVar_flattenLets 0 b v hb)
        rw [hxEq]
        simpa [hasBoundVar, Bool.or_eq_true] using hres
      | succ f =>
        rw [hfuel, hxEq, flattenLets] at hv
        split at hv
        · have hv' := hasBoundVar_flattenLets f (.letValue p1 rhs1 (.letValue p body1 b)) v hv
          rw [hxEq]
          simp only [hasBoundVar, Bool.or_eq_true] at hv' ⊢
          rcases hv' with (hp1 | hrhs) | ((hp | hbody1) | hb)
          · exact Or.inl (Or.inr (Or.inl (Or.inl hp1)))
          · exact Or.inl (Or.inr (Or.inl (Or.inr hrhs)))
          · exact Or.inl (Or.inl hp)
          · exact Or.inl (Or.inr (Or.inr hbody1))
          · exact Or.inr hb
        · simp only [hasBoundVar, Bool.or_eq_true] at hv
          have hres : ((patBoundVars p).contains v = true ∨
              hasBoundVar v (.letValue p1 rhs1 body1) = true) ∨ hasBoundVar v b = true := by
            rcases hv with (hp | hx') | hb
            · exact Or.inl (Or.inl hp)
            · exact Or.inl (Or.inr (hasBoundVar_flattenLets (f + 1) (.letValue p1 rhs1 body1) v hx'))
            · exact Or.inr (hasBoundVar_flattenLets (f + 1) b v hb)
          rw [hxEq]
          simpa [hasBoundVar, Bool.or_eq_true] using hres
    · have hnot : ∀ p1 r1 b1, x ≠ .letValue p1 r1 b1 := fun p1 r1 b1 h => hx ⟨p1, r1, b1, h⟩
      rw [flattenLets_letValue_other fuel p x b hnot] at hv
      have hv' : ((patBoundVars p).contains v = true ∨ hasBoundVar v (flattenLets fuel x) = true) ∨
          hasBoundVar v (flattenLets fuel b) = true := by
        simpa [hasBoundVar, Bool.or_eq_true] using hv
      have hres : ((patBoundVars p).contains v = true ∨ hasBoundVar v x = true) ∨
          hasBoundVar v b = true := by
        rcases hv' with (hp | hx') | hb
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr (hasBoundVar_flattenLets fuel x v hx'))
        · exact Or.inr (hasBoundVar_flattenLets fuel b v hb)
      simpa [hasBoundVar, Bool.or_eq_true] using hres
termination_by fuel e _ _ => (fuel, sizeOf e)
decreasing_by all_goals (try subst_vars); all_goals (simp_wf; omega)

private theorem hasBoundVarList_flattenLetsList :
    ∀ (fuel : Nat) (xs : List Expr) (v : String),
      hasBoundVarList v (flattenLetsList fuel xs) = true → hasBoundVarList v xs = true
  | _, [], _, hv => by rw [flattenLetsList] at hv; exact hv
  | fuel, x :: xs, v, hv => by
    rw [flattenLetsList] at hv
    simp only [hasBoundVarList, Bool.or_eq_true] at hv ⊢
    rcases hv with hx | hxs
    · exact Or.inl (hasBoundVar_flattenLets fuel x v hx)
    · exact Or.inr (hasBoundVarList_flattenLetsList fuel xs v hxs)
termination_by fuel xs _ _ => (fuel, sizeOf xs)

private theorem hasBoundVarArms_flattenLetsArms :
    ∀ (fuel : Nat) (arms : List (Pat × Expr)) (v : String),
      hasBoundVarArms v (flattenLetsArms fuel arms) = true → hasBoundVarArms v arms = true
  | _, [], _, hv => by rw [flattenLetsArms] at hv; exact hv
  | fuel, (p, b) :: rest, v, hv => by
    rw [flattenLetsArms] at hv
    simp only [hasBoundVarArms, Bool.or_eq_true] at hv ⊢
    rcases hv with (hp | hb) | hr
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr (hasBoundVar_flattenLets fuel b v hb))
    · exact Or.inr (hasBoundVarArms_flattenLetsArms fuel rest v hr)
termination_by fuel arms _ _ => (fuel, sizeOf arms)

end

private theorem exprNoPrefixGe_flattenLets {c : Nat} (fuel : Nat) {e : Expr}
    (hnp : ExprNoPrefixGe c e) : ExprNoPrefixGe c (flattenLets fuel e) :=
  ⟨fun v hv => hnp.1 v (hasFreeVar_flattenLets fuel e v hv),
   fun v hv => hnp.2 v (hasBoundVar_flattenLets fuel e v hv)⟩

end SyntaxPreservation

/-! ## Section 3: Untyped Depth-Bounded Backward Lemmas (`flattenLets`, `prefixExpr`, `inlineCallsM`) -/

section UntypedEvalN

variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
private theorem map_qualifyExprF (xs : List Expr) :
    (xs.map qualifyExpr).map (Aiur.Generic.Expr.map (Nat.cast : Nat → F)) =
      xs.map (qualifyExprF F) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [qualifyExprF, ih]

omit [DecidableEq F] in
private theorem map_qualifyArmsF (arms : List (Pat × Expr)) :
    (arms.map fun (p, b) => (qualifyPat p, qualifyExpr b)).map
        (fun (p, b) => (Aiur.Generic.Pattern.map (Nat.cast : Nat → F) p,
          Aiur.Generic.Expr.map (Nat.cast : Nat → F) b)) =
      arms.map fun (p, b) => (qualifyPatF F p, qualifyExprF F b) := by
  induction arms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, b⟩
    simp [qualifyPatF, qualifyExprF, ih]

omit [DecidableEq F] in
private theorem qualifyExprF_letValue (p : Pat) (x b : Expr) :
    qualifyExprF F (.letValue p x b) =
      .letValue (qualifyPatF F p) (qualifyExprF F x) (qualifyExprF F b) := by
  simp [qualifyExprF, qualifyExpr, qualifyPatF, Aiur.Generic.Expr.map]

omit [DecidableEq F] in
private theorem qualifyExprF_call (nm : String) (targs : Option (List Lower.Ty)) (xs : List Expr) :
    qualifyExprF F (.call nm targs xs) =
      .call (qualifyName nm) (targs.map (List.map Lower.qualifyTy)) (xs.map (qualifyExprF F)) := by
  simp [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]

private theorem find?_append_left_of_mem {α : Type} {xs ys : List (String × α)} {v : String}
    (hmem : v ∈ xs.map Prod.fst) :
    (xs ++ ys).find? (·.1 == v) = xs.find? (·.1 == v) := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.cons_append, List.find?_cons]
    by_cases heq : hd.1 = v
    · simp [heq]
    · simp only [beq_false_of_ne heq]
      rcases List.mem_cons.mp hmem with h1 | htl
      · exact absurd h1.symm heq
      · exact ih htl

private theorem find?_append_right_of_not_mem {α : Type} {xs ys : List (String × α)} {v : String}
    (hnm : v ∉ xs.map Prod.fst) :
    (xs ++ ys).find? (·.1 == v) = ys.find? (·.1 == v) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnm
    simp only [List.cons_append, List.find?_cons, beq_false_of_ne (Ne.symm hnm.1)]
    exact ih hnm.2

private theorem selectArm_qualify_inv {world : World F} {h : Heap F} {v : SourceValue F} :
    ∀ {arms : List (Pat × Expr)} {bs : Environment F Nat} {body : Aiur.Generic.Expr F},
      SourceSemantics.selectArm world [] h v
        (arms.map fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) = .ok (some (bs, body)) →
      ∃ p b, (p, b) ∈ arms ∧
        world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) ∧
        body = qualifyExprF F b
  | [], _, _, hsel => by simp [SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, _, _, hsel => by
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error _ => simp [hm] at hsel
    | ok o =>
      cases o with
      | some bs' =>
        simp [hm, pure, Except.pure] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, List.mem_cons_self, hm, rfl⟩
      | none =>
        simp [hm] at hsel
        obtain ⟨p', b', hmem, hm', rfl⟩ := selectArm_qualify_inv hsel
        exact ⟨p', b', List.mem_cons_of_mem _ hmem, hm', rfl⟩

private theorem hasFreeVarArms_of_mem {v : String} :
    ∀ {arms : List (Pat × Expr)} {p : Pat} {b : Expr},
      (p, b) ∈ arms → (!(patBoundVars p).contains v && hasFreeVar v b) = true →
      hasFreeVarArms v arms = true
  | [], _, _, hmem, _ => by cases hmem
  | (_, _) :: rest, p, b, hmem, hv => by
    simp only [hasFreeVarArms, Bool.or_eq_true]
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; exact Or.inl hv
    · exact Or.inr (hasFreeVarArms_of_mem htl hv)

private theorem isCleanArms_mem {arms : List (Pat × Expr)} {p : Pat} {b : Expr}
    (hc : isCleanArms arms = true) (hmem : (p, b) ∈ arms) :
    isSimplePat p = true ∧ isCleanExpr b = true := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    simp only [isCleanArms, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; exact hc.1
    · exact ih hc.2 htl

mutual

private theorem evalExprN_env_agree {world : World F} {D : Nat} :
    ∀ {locals1 locals2 : Environment F Nat} {e : Expr} {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      (∀ x, hasFreeVar x e = true →
        (locals1.find? (·.1 == x)).map Prod.snd = (locals2.find? (·.1 == x)).map Prod.snd) →
      EvalExprN world D [] locals1 (qualifyExprF F e) h r h' →
      EvalExprN world D [] locals2 (qualifyExprF F e) h r h'
  | _, _, .global _ _, _, _, _, hc, _, _ | _, _, .control _ _, _, _, _, hc, _, _ => by
    simp [isCleanExpr] at hc
  | _, _, .literal _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact .literal
  | _, locals2, .var x, _, _, _, _, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | var hf =>
      have h1 := hagree x (by simp [hasFreeVar])
      rw [hf] at h1
      cases h2 : locals2.find? (·.1 == x) with
      | none => simp [h2] at h1
      | some pair =>
        rcases pair with ⟨k, v⟩
        simp only [h2, Option.map_some, Option.some.injEq] at h1
        have hkx : k = x := by simpa [beq_iff_eq] using List.find?_some h2
        subst hkx h1
        exact .var h2
  | _, _, .tuple xs, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_env_agree hc hagree items)
  | _, _, .array xs, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_env_agree hc hagree items)
  | _, _, .repeat x _, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_env_agree hc hagree item)
  | _, _, .index x _, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_env_agree hc hagree item) hp
  | _, _, .slice x _ _, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_env_agree hc hagree item) hs
  | _, _, .builtin _ xs, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgsN_env_agree hc hagree items) ha
  | _, _, .update _ xs, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | update items hu => exact .update (evalArgsN_env_agree hc hagree items) hu
  | _, _, .record _ xs, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgsN_env_agree hc hagree items)
  | _, _, .member x _, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_env_agree hc hagree item) hp
  | _, _, .construct _ _ _ xs, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsN_env_agree hc hagree items)
  | _, _, .constructAs _ _ _ xs, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsN_env_agree hc hagree items)
  | _, _, .project x _, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExprN_env_agree hc hagree item) hp
  | _, _, .store x, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_env_agree hc hagree item)
  | _, _, .load x, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_env_agree hc hagree item) hl
  | _, _, .hint _ x _, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_env_agree hc hagree item) ht
  | _, _, .neg x, _, _, _, hc, hagree, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item ho => exact .neg (evalExprN_env_agree hc hagree item) ho
  | _, _, .binary _ l r, _, _, _, hc, hagree, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR ha =>
      exact .binary
        (evalExprN_env_agree hc.1 (fun x hx => hagree x (by simp [hasFreeVar, hx])) evL)
        (evalExprN_env_agree hc.2 (fun x hx => hagree x (by simp [hasFreeVar, hx])) evR) ha
  | _, _, .call _ _ xs, _, _, _, hc, hagree, ev => by
    rw [qualifyExprF_call] at ev ⊢
    cases ev with | call hlt items hfn =>
      exact .call hlt (evalArgsN_env_agree hc hagree items) hfn
  | _, _, .letValue p x b, _, _, _, hc, hagree, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    rw [qualifyExprF_letValue] at ev ⊢
    cases ev with | letValue evX hm evB =>
      have hdom := matchPattern_names_of_simple hc.1.1 hm
      refine .letValue
        (evalExprN_env_agree hc.1.2 (fun v hv => hagree v (by simp [hasFreeVar, hv])) evX) hm ?_
      refine evalExprN_env_agree hc.2 (fun v hv => ?_) evB
      by_cases hmem : v ∈ patBoundVars p
      · rw [find?_append_left_of_mem (hdom ▸ hmem), find?_append_left_of_mem (hdom ▸ hmem)]
      · have hnb : (patBoundVars p).contains v = false := by
          cases hc' : (patBoundVars p).contains v with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc') hmem
        rw [find?_append_right_of_not_mem (hdom ▸ hmem), find?_append_right_of_not_mem (hdom ▸ hmem)]
        exact hagree v (by simp only [hasFreeVar, hnb, hv, Bool.not_false, Bool.and_self, Bool.or_true])
  | _, _, .matchValue s arms, _, _, _, hc, hagree, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyArmsF] at ev ⊢
    cases ev with | matchValue evS hsel evB =>
      refine .matchValue
        (evalExprN_env_agree hc.1 (fun v hv => hagree v (by simp [hasFreeVar, hv])) evS) hsel ?_
      obtain ⟨p, b, hmem, hm, rfl⟩ := selectArm_qualify_inv hsel
      obtain ⟨hsp, hcB⟩ := isCleanArms_mem hc.2 hmem
      have hdom := matchPattern_names_of_simple hsp hm
      refine evalExprN_env_agree hcB (fun v hv => ?_) evB
      by_cases hmemP : v ∈ patBoundVars p
      · rw [find?_append_left_of_mem (hdom ▸ hmemP), find?_append_left_of_mem (hdom ▸ hmemP)]
      · have hnb : (patBoundVars p).contains v = false := by
          cases hc' : (patBoundVars p).contains v with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc') hmemP
        have hfvArms : hasFreeVarArms v arms = true :=
          hasFreeVarArms_of_mem hmem (by simp only [hnb, hv, Bool.not_false, Bool.and_self])
        rw [find?_append_right_of_not_mem (hdom ▸ hmemP),
            find?_append_right_of_not_mem (hdom ▸ hmemP)]
        exact hagree v (by simp [hasFreeVar, hfvArms])
termination_by _ _ e _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals try simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_env_agree {world : World F} {D : Nat} :
    ∀ {locals1 locals2 : Environment F Nat} {xs : List Expr}
      {h h' : Heap F} {vs : List (SourceValue F)},
      isCleanList xs = true →
      (∀ x, hasFreeVarList x xs = true →
        (locals1.find? (·.1 == x)).map Prod.snd = (locals2.find? (·.1 == x)).map Prod.snd) →
      EvalArgsN world D [] locals1 (xs.map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locals2 (xs.map (qualifyExprF F)) h vs h'
  | _, _, [], _, _, _, _, _, .nil => .nil
  | _, _, x :: xs, _, _, _, hc, hagree, .cons hd tl => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    exact .cons
      (evalExprN_env_agree hc.1 (fun v hv => hagree v (by simp [hasFreeVarList, hv])) hd)
      (evalArgsN_env_agree hc.2 (fun v hv => hagree v (by simp [hasFreeVarList, hv])) tl)
termination_by _ _ xs _ _ _ _ _ _ => sizeOf xs

end

private theorem selectArm_flattenLetsArms {world : World F} {h : Heap F} {v : SourceValue F}
    {fuel : Nat} :
    ∀ {arms : List (Pat × Expr)} {bs : Environment F Nat} {body : Aiur.Generic.Expr F},
      SourceSemantics.selectArm world [] h v
        ((flattenLetsArms fuel arms).map fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) =
          .ok (some (bs, body)) →
      ∃ p b, (p, b) ∈ arms ∧ body = qualifyExprF F (flattenLets fuel b) ∧
        SourceSemantics.selectArm world [] h v
          (arms.map fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) =
            .ok (some (bs, qualifyExprF F b))
  | [], _, _, hsel => by simp [flattenLetsArms, SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, _, _, hsel => by
    rw [flattenLetsArms] at hsel
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error _ => simp [hm] at hsel
    | ok o =>
      cases o with
      | some bs' =>
        simp [hm, pure, Except.pure] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, List.mem_cons_self, rfl, by
          simp [SourceSemantics.selectArm, bind, Except.bind, hm, pure, Except.pure]⟩
      | none =>
        simp [hm] at hsel
        obtain ⟨p', b', hmem, rfl, hsel'⟩ := selectArm_flattenLetsArms hsel
        exact ⟨p', b', List.mem_cons_of_mem _ hmem, rfl, by
          simp [SourceSemantics.selectArm, bind, Except.bind, hm, hsel']⟩

mutual

/-- Exact-depth untyped backward soundness of `flattenLets`. -/
private theorem evalExprN_flattenLets_untyped_backward {world : World F} {D : Nat} :
    ∀ (fuel : Nat) {e : Expr} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      EvalExprN world D [] locals (qualifyExprF F (flattenLets fuel e)) h r h' →
      EvalExprN world D [] locals (qualifyExprF F e) h r h'
  | _, .global _ _, _, _, _, _, hc, _ | _, .control _ _, _, _, _, _, hc, _ => by
    simp [isCleanExpr] at hc
  | _, .literal _, _, _, _, _, _, ev | _, .var _, _, _, _, _, _, ev => by
    simpa [flattenLets] using ev
  | fuel, .tuple xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_flattenLets_untyped_backward fuel hc items)
  | fuel, .array xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_flattenLets_untyped_backward fuel hc items)
  | fuel, .repeat x _, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_flattenLets_untyped_backward fuel hc item)
  | fuel, .index x _, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_flattenLets_untyped_backward fuel hc item) hp
  | fuel, .slice x _ _, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_flattenLets_untyped_backward fuel hc item) hs
  | fuel, .builtin _ xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha =>
      exact .builtin (evalArgsN_flattenLets_untyped_backward fuel hc items) ha
  | fuel, .update _ xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | update items hu =>
      exact .update (evalArgsN_flattenLets_untyped_backward fuel hc items) hu
  | fuel, .record _ xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | record items =>
      exact .record (evalArgsN_flattenLets_untyped_backward fuel hc items)
  | fuel, .member x _, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_flattenLets_untyped_backward fuel hc item) hp
  | fuel, .construct _ _ _ xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | construct items =>
      exact .construct (evalArgsN_flattenLets_untyped_backward fuel hc items)
  | fuel, .constructAs _ _ _ xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items =>
      exact .constructAs (evalArgsN_flattenLets_untyped_backward fuel hc items)
  | fuel, .project x _, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_flattenLets_untyped_backward fuel hc item) hp
  | fuel, .store x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_flattenLets_untyped_backward fuel hc item)
  | fuel, .load x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_flattenLets_untyped_backward fuel hc item) hl
  | fuel, .hint _ x _, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_flattenLets_untyped_backward fuel hc item) ht
  | fuel, .neg x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item ho => exact .neg (evalExprN_flattenLets_untyped_backward fuel hc item) ho
  | fuel, .binary _ l r, _, _, _, _, hc, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR ha =>
      exact .binary (evalExprN_flattenLets_untyped_backward fuel hc.1 evL)
        (evalExprN_flattenLets_untyped_backward fuel hc.2 evR) ha
  | fuel, .call _ _ xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF_call] at ev ⊢
    cases ev with | call hlt items hfn =>
      exact .call hlt (evalArgsN_flattenLets_untyped_backward fuel hc items) hfn
  | fuel, .matchValue s arms, _, _, _, _, hc, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyArmsF] at ev ⊢
    cases ev with | matchValue evS hsel evB =>
      obtain ⟨p, b, hmem, rfl, hselOrig⟩ := selectArm_flattenLetsArms hsel
      have hcB := (isCleanArms_mem hc.2 hmem).2
      exact .matchValue (evalExprN_flattenLets_untyped_backward fuel hc.1 evS) hselOrig
        (evalExprN_flattenLets_untyped_backward fuel hcB evB)
  | fuel, .letValue p x b, locals, _, h', r, hc, ev => by
    have hcx : isSimplePat p = true ∧ isCleanExpr x = true ∧ isCleanExpr b = true := by
      simp only [isCleanExpr, Bool.and_eq_true] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    by_cases hx : ∃ p1 r1 b1, x = .letValue p1 r1 b1
    · obtain ⟨p1, rhs1, body1, hxEq⟩ := hx
      have hcInner : isCleanExpr (.letValue p1 rhs1 body1) = true := hxEq ▸ hcx.2.1
      have hcSub : isSimplePat p1 = true ∧ isCleanExpr rhs1 = true ∧ isCleanExpr body1 = true := by
        simp only [isCleanExpr, Bool.and_eq_true] at hcInner
        exact ⟨hcInner.1.1, hcInner.1.2, hcInner.2⟩
      cases hfuel : fuel with
      | zero =>
        rw [hfuel, hxEq, flattenLets] at ev
        rw [qualifyExprF_letValue] at ev
        rw [hxEq, qualifyExprF_letValue]
        cases ev with | letValue evX hm evB =>
          exact .letValue (evalExprN_flattenLets_untyped_backward 0 hcInner evX)
            hm (evalExprN_flattenLets_untyped_backward 0 hcx.2.2 evB)
      | succ f =>
        rw [hfuel, hxEq, flattenLets] at ev
        split at ev
        · rename_i hfresh
          have hcHoist : isCleanExpr (.letValue p1 rhs1 (.letValue p body1 b)) = true := by
            simp [isCleanExpr, hcx.1, hcSub.1, hcSub.2.1, hcSub.2.2, hcx.2.2]
          have evHoist := evalExprN_flattenLets_untyped_backward f hcHoist ev
          rw [qualifyExprF_letValue, qualifyExprF_letValue] at evHoist
          cases evHoist with | letValue evRhs1 hm1 evInner =>
            rename_i v1 hMid1 bs1
            cases evInner with | letValue evBody1 hm evB =>
              rename_i v2 hMid2 bs
              have hdom1 := matchPattern_names_of_simple hcSub.1 hm1
              have hdom := matchPattern_names_of_simple hcx.1 hm
              have evB' : EvalExprN world D [] (bs ++ locals) (qualifyExprF F b) hMid2 r h' := by
                refine evalExprN_env_agree hcx.2.2 (fun v hv => ?_) evB
                by_cases hmemP : v ∈ patBoundVars p
                · rw [find?_append_left_of_mem (hdom ▸ hmemP),
                      find?_append_left_of_mem (hdom ▸ hmemP)]
                · rw [find?_append_right_of_not_mem (hdom ▸ hmemP)]
                  have hnot1 : v ∉ patBoundVars p1 := by
                    intro hmem1
                    have h1 := List.all_eq_true.mp hfresh v hmem1
                    simp [hv] at h1
                  rw [find?_append_right_of_not_mem (hdom1 ▸ hnot1),
                      find?_append_right_of_not_mem (hdom ▸ hmemP)]
              rw [hxEq, qualifyExprF_letValue, qualifyExprF_letValue]
              exact .letValue (.letValue evRhs1 hm1 evBody1) hm evB'
        · rw [qualifyExprF_letValue] at ev
          rw [hxEq, qualifyExprF_letValue]
          cases ev with | letValue evX hm evB =>
            exact .letValue (evalExprN_flattenLets_untyped_backward (f + 1) hcInner evX)
              hm (evalExprN_flattenLets_untyped_backward (f + 1) hcx.2.2 evB)
    · have hnot : ∀ p1 r1 b1, x ≠ .letValue p1 r1 b1 := fun p1 r1 b1 h => hx ⟨p1, r1, b1, h⟩
      rw [flattenLets_letValue_other fuel p x b hnot] at ev
      rw [qualifyExprF_letValue] at ev ⊢
      cases ev with | letValue evX hm evB =>
        exact .letValue (evalExprN_flattenLets_untyped_backward fuel hcx.2.1 evX) hm
          (evalExprN_flattenLets_untyped_backward fuel hcx.2.2 evB)
termination_by fuel e _ _ _ _ _ _ => (fuel, sizeOf e)
decreasing_by
  all_goals try subst_vars
  all_goals simp_wf
  all_goals first
    | omega
    | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_flattenLets_untyped_backward {world : World F} {D : Nat} :
    ∀ (fuel : Nat) {xs : List Expr} {locals : Environment F Nat}
      {h h' : Heap F} {vs : List (SourceValue F)},
      isCleanList xs = true →
      EvalArgsN world D [] locals ((flattenLetsList fuel xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs h'
  | fuel, [], _, _, _, _, _, ev => by
    rw [flattenLetsList] at ev
    exact ev
  | fuel, x :: xs, _, _, _, _, hc, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    rw [flattenLetsList] at ev
    simp only [List.map_cons] at ev ⊢
    cases ev with | cons hd tl =>
      exact .cons (evalExprN_flattenLets_untyped_backward fuel hc.1 hd)
        (evalArgsN_flattenLets_untyped_backward fuel hc.2 tl)
termination_by fuel xs _ _ _ _ _ _ => (fuel, sizeOf xs)
decreasing_by
  all_goals (simp_wf; omega)

end

private theorem string_append_left_inj' {pfx a b : String} (h : pfx ++ a = pfx ++ b) : a = b := by
  have hL : (pfx ++ a).toList = (pfx ++ b).toList := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hL
  have hEq := List.append_cancel_left hL
  simpa using congrArg String.ofList hEq

private theorem find?_prefix_map {α : Type} (pfx : String) (bs : List (String × α)) (x : String) :
    ((bs.map fun q => (pfx ++ q.1, q.2)).find? (·.1 == pfx ++ x)).map Prod.snd =
      (bs.find? (·.1 == x)).map Prod.snd := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.find?_cons]
    by_cases hkx : k = x
    · subst hkx; simp
    · have hne : pfx ++ k ≠ pfx ++ x := fun h => hkx (string_append_left_inj' h)
      simp only [beq_false_of_ne hkx, beq_false_of_ne hne]
      exact ih

private theorem selectArm_prefixArms_inv {world : World F} {h : Heap F} {v : SourceValue F}
    (pfx : String) (scope : List String) :
    ∀ {arms : List (Pat × Expr)} {bsP : Environment F Nat} {bodyP : Aiur.Generic.Expr F},
      isCleanArms arms = true →
      SourceSemantics.selectArm world [] h v
        ((prefixArms pfx scope arms).map fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) =
          .ok (some (bsP, bodyP)) →
      ∃ p b bs, (p, b) ∈ arms ∧
        isSimplePat p = true ∧ isCleanExpr b = true ∧
        bsP = bs.map (fun q => (pfx ++ q.1, q.2)) ∧
        bodyP = qualifyExprF F (prefixExpr pfx (patBoundVars p ++ scope) b) ∧
        world.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) ∧
        SourceSemantics.selectArm world [] h v
          (arms.map fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) =
            .ok (some (bs, qualifyExprF F b))
  | [], _, _, _, hsel => by simp [prefixArms, SourceSemantics.selectArm, pure, Except.pure] at hsel
  | (p, b) :: rest, _, _, hc, hsel => by
    simp only [isCleanArms, Bool.and_eq_true] at hc
    simp only [prefixArms, List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel
    rw [matchPattern_prefixPat pfx v hc.1.1] at hsel
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error _ => simp [hm, Except.map] at hsel
    | ok o =>
      cases o with
      | some bs =>
        simp [hm, Except.map, pure, Except.pure] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, bs, List.mem_cons_self, hc.1.1, hc.1.2, rfl, rfl, hm, by
          simp [SourceSemantics.selectArm, bind, Except.bind, hm, pure, Except.pure]⟩
      | none =>
        simp [hm, Except.map] at hsel
        obtain ⟨p', b', bs', hmem, hsp, hcB, rfl, rfl, hm', hsel'⟩ :=
          selectArm_prefixArms_inv pfx scope hc.2 hsel
        exact ⟨p', b', bs', List.mem_cons_of_mem _ hmem, hsp, hcB, rfl, rfl, hm', by
          simp [SourceSemantics.selectArm, bind, Except.bind, hm, hsel']⟩

mutual

/-- Exact-depth untyped backward soundness of alpha-renaming `prefixExpr`. -/
private theorem evalExprN_prefixExpr_untyped_backward {world : World F} {D : Nat} (pfx : String) :
    ∀ (scope : List String) {e : Expr} {localsPref localsOrig : Environment F Nat}
      {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      (∀ x, hasFreeVar x e = true →
        x ∈ scope ∧
        (localsPref.find? (·.1 == pfx ++ x)).map Prod.snd =
          (localsOrig.find? (·.1 == x)).map Prod.snd) →
      EvalExprN world D [] localsPref (qualifyExprF F (prefixExpr pfx scope e)) h r h' →
      EvalExprN world D [] localsOrig (qualifyExprF F e) h r h'
  | _, .global _ _, _, _, _, _, _, hc, _, _ | _, .control _ _, _, _, _, _, _, hc, _, _ => by
    simp [isCleanExpr] at hc
  | _, .literal _, _, _, _, _, _, _, _, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact .literal
  | scope, .var x, _, localsOrig, _, _, _, _, hagree, ev => by
    have ⟨hmem, hEq⟩ := hagree x (by simp [hasFreeVar])
    have hcont : scope.contains x = true := List.contains_iff_mem.mpr hmem
    simp only [prefixExpr, hcont, ↓reduceIte, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | var hf =>
      rw [hf] at hEq
      cases h2 : localsOrig.find? (·.1 == x) with
      | none => simp [h2] at hEq
      | some pair =>
        rcases pair with ⟨k, v⟩
        simp only [h2, Option.map_some, Option.some.injEq] at hEq
        have hkx : k = x := by simpa [beq_iff_eq] using List.find?_some h2
        subst hkx hEq
        exact .var h2
  | sc, .tuple xs, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | tuple items =>
      exact .tuple (evalArgsN_prefixExprList_untyped_backward pfx sc hc hagree items)
  | sc, .array xs, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | array items =>
      exact .array (evalArgsN_prefixExprList_untyped_backward pfx sc hc hagree items)
  | sc, .repeat x _, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_prefixExpr_untyped_backward pfx sc hc hagree item)
  | sc, .index x _, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_prefixExpr_untyped_backward pfx sc hc hagree item) hp
  | sc, .slice x _ _, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_prefixExpr_untyped_backward pfx sc hc hagree item) hs
  | sc, .builtin _ xs, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha =>
      exact .builtin (evalArgsN_prefixExprList_untyped_backward pfx sc hc hagree items) ha
  | sc, .update _ xs, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | update items hu =>
      exact .update (evalArgsN_prefixExprList_untyped_backward pfx sc hc hagree items) hu
  | sc, .record _ xs, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | record items =>
      exact .record (evalArgsN_prefixExprList_untyped_backward pfx sc hc hagree items)
  | sc, .member x _, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp =>
      exact .member (evalExprN_prefixExpr_untyped_backward pfx sc hc hagree item) hp
  | sc, .construct _ _ _ xs, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | construct items =>
      exact .construct (evalArgsN_prefixExprList_untyped_backward pfx sc hc hagree items)
  | sc, .constructAs _ _ _ xs, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items =>
      exact .constructAs (evalArgsN_prefixExprList_untyped_backward pfx sc hc hagree items)
  | sc, .project x _, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_prefixExpr_untyped_backward pfx sc hc hagree item) hp
  | sc, .store x, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_prefixExpr_untyped_backward pfx sc hc hagree item)
  | sc, .load x, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_prefixExpr_untyped_backward pfx sc hc hagree item) hl
  | sc, .hint _ x _, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_prefixExpr_untyped_backward pfx sc hc hagree item) ht
  | sc, .neg x, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item ho =>
      exact .neg (evalExprN_prefixExpr_untyped_backward pfx sc hc hagree item) ho
  | sc, .binary _ l r, _, _, _, _, _, hc, hagree, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR ha =>
      exact .binary
        (evalExprN_prefixExpr_untyped_backward pfx sc hc.1
          (fun x hx => hagree x (by simp [hasFreeVar, hx])) evL)
        (evalExprN_prefixExpr_untyped_backward pfx sc hc.2
          (fun x hx => hagree x (by simp [hasFreeVar, hx])) evR) ha
  | sc, .call _ _ xs, _, _, _, _, _, hc, hagree, ev => by
    simp only [prefixExpr, qualifyExprF_call] at ev ⊢
    cases ev with | call hlt items hfn =>
      exact .call hlt (evalArgsN_prefixExprList_untyped_backward pfx sc hc hagree items) hfn
  | sc, .letValue p x b, _, _, _, _, _, hc, hagree, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, qualifyExprF_letValue] at ev ⊢
    cases ev with | letValue evX hmP evB =>
      rename_i vVal hMid bsP
      rw [matchPattern_prefixPat pfx vVal hc.1.1] at hmP
      cases hm : world.matchPattern [] hMid (qualifyPatF F p) vVal with
      | error _ => rw [hm] at hmP; simp [Except.map] at hmP
      | ok o =>
        cases o with
        | none => rw [hm] at hmP; simp [Except.map] at hmP
        | some bs =>
          rw [hm] at hmP
          simp only [Except.map, Option.map_some, Except.ok.injEq, Option.some.injEq] at hmP
          subst hmP
          have hdom := matchPattern_names_of_simple hc.1.1 hm
          refine .letValue
            (evalExprN_prefixExpr_untyped_backward pfx sc hc.1.2
              (fun v hv => hagree v (by simp [hasFreeVar, hv])) evX) hm ?_
          refine evalExprN_prefixExpr_untyped_backward pfx (patBoundVars p ++ sc) hc.2
            (fun v hv => ?_) evB
          by_cases hmemP : v ∈ patBoundVars p
          · refine ⟨List.mem_append_left _ hmemP, ?_⟩
            have hmemM : pfx ++ v ∈ (bs.map fun q => (pfx ++ q.1, q.2)).map Prod.fst := by
              have hvb : v ∈ bs.map Prod.fst := hdom ▸ hmemP
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hvb
              rw [List.map_map]
              exact List.mem_map.mpr ⟨q, hq, rfl⟩
            rw [find?_append_left_of_mem hmemM, find?_append_left_of_mem (hdom ▸ hmemP)]
            exact find?_prefix_map pfx bs v
          · have hnb : (patBoundVars p).contains v = false := by
              cases hc' : (patBoundVars p).contains v with
              | false => rfl
              | true => exact absurd (List.contains_iff_mem.mp hc') hmemP
            have ⟨hmemSc, hEq⟩ := hagree v (by simp only [hasFreeVar, hnb, hv, Bool.not_false, Bool.and_self, Bool.or_true])
            refine ⟨List.mem_append_right _ hmemSc, ?_⟩
            have hnotM : pfx ++ v ∉ (bs.map fun q => (pfx ++ q.1, q.2)).map Prod.fst := by
              intro hm'
              rw [List.map_map] at hm'
              obtain ⟨q, hq, hEqQ⟩ := List.mem_map.mp hm'
              have hqEq : q.1 = v := string_append_left_inj' hEqQ
              exact hmemP (hdom ▸ (hqEq ▸ List.mem_map_of_mem hq))
            rw [find?_append_right_of_not_mem hnotM, find?_append_right_of_not_mem (hdom ▸ hmemP)]
            exact hEq
  | sc, .matchValue s arms, _, _, _, _, _, hc, hagree, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyArmsF] at ev ⊢
    cases ev with | matchValue evS hsel evB =>
      obtain ⟨p, b, bs, hmem, hsp, hcB, rfl, rfl, hm, hselOrig⟩ :=
        selectArm_prefixArms_inv pfx sc hc.2 hsel
      have hdom := matchPattern_names_of_simple hsp hm
      refine .matchValue
        (evalExprN_prefixExpr_untyped_backward pfx sc hc.1
          (fun v hv => hagree v (by simp [hasFreeVar, hv])) evS) hselOrig ?_
      refine evalExprN_prefixExpr_untyped_backward pfx (patBoundVars p ++ sc) hcB
        (fun v hv => ?_) evB
      by_cases hmemP : v ∈ patBoundVars p
      · refine ⟨List.mem_append_left _ hmemP, ?_⟩
        have hmemM : pfx ++ v ∈ (bs.map fun q => (pfx ++ q.1, q.2)).map Prod.fst := by
          have hvb : v ∈ bs.map Prod.fst := hdom ▸ hmemP
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hvb
          rw [List.map_map]
          exact List.mem_map.mpr ⟨q, hq, rfl⟩
        rw [find?_append_left_of_mem hmemM, find?_append_left_of_mem (hdom ▸ hmemP)]
        exact find?_prefix_map pfx bs v
      · have hnb : (patBoundVars p).contains v = false := by
          cases hc' : (patBoundVars p).contains v with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc') hmemP
        have hfvArms : hasFreeVarArms v arms = true :=
          hasFreeVarArms_of_mem hmem (by simp only [hnb, hv, Bool.not_false, Bool.and_self])
        have ⟨hmemSc, hEq⟩ := hagree v (by simp [hasFreeVar, hfvArms])
        refine ⟨List.mem_append_right _ hmemSc, ?_⟩
        have hnotM : pfx ++ v ∉ (bs.map fun q => (pfx ++ q.1, q.2)).map Prod.fst := by
          intro hm'
          rw [List.map_map] at hm'
          obtain ⟨q, hq, hEqQ⟩ := List.mem_map.mp hm'
          have hqEq : q.1 = v := string_append_left_inj' hEqQ
          exact hmemP (hdom ▸ (hqEq ▸ List.mem_map_of_mem hq))
        rw [find?_append_right_of_not_mem hnotM, find?_append_right_of_not_mem (hdom ▸ hmemP)]
        exact hEq
termination_by _ e _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals try simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_prefixExprList_untyped_backward {world : World F} {D : Nat} (pfx : String)
    (sc : List String) :
    ∀ {xs : List Expr} {localsPref localsOrig : Environment F Nat}
      {h h' : Heap F} {vs : List (SourceValue F)},
      isCleanList xs = true →
      (∀ x, hasFreeVarList x xs = true →
        x ∈ sc ∧
        (localsPref.find? (·.1 == pfx ++ x)).map Prod.snd =
          (localsOrig.find? (·.1 == x)).map Prod.snd) →
      EvalArgsN world D [] localsPref ((prefixExprList pfx sc xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] localsOrig (xs.map (qualifyExprF F)) h vs h'
  | [], _, _, _, _, _, _, _, .nil => .nil
  | x :: xs, _, _, _, _, _, hc, hagree, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    simp only [prefixExprList, List.map_cons] at ev
    cases ev with | cons hd tl =>
      exact .cons
        (evalExprN_prefixExpr_untyped_backward pfx sc hc.1
          (fun v hv => hagree v (by simp [hasFreeVarList, hv])) hd)
        (evalArgsN_prefixExprList_untyped_backward pfx sc hc.2
          (fun v hv => hagree v (by simp [hasFreeVarList, hv])) tl)
termination_by xs _ _ _ _ _ _ _ _ => sizeOf xs

end

private theorem evalExprN_bindParams_untyped_inv {world : World F} {D : Nat} (pfx : String) :
    ∀ (pNames : List String) (xs : List Expr) (body : Expr) {locals : Environment F Nat}
      {h h' : Heap F} {r : SourceValue F},
      pNames.length = xs.length →
      isCleanList xs = true →
      (∀ p ∈ pNames, hasFreeVarList (pfx ++ p) xs = false) →
      EvalExprN world D [] locals (qualifyExprF F (bindParams pfx (pNames.zip xs) body)) h r h' →
      ∃ vs hm, vs.length = xs.length ∧
        EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs hm ∧
        EvalExprN world D [] (((pNames.map (pfx ++ ·)).zip vs).reverse ++ locals)
          (qualifyExprF F body) hm r h'
  | [], [], _, _, _, _, _, _, _, _, ev => ⟨[], _, rfl, .nil, ev⟩
  | p :: ps, x :: xs, body, locals, h, h', r, hlen, hc, hnf, ev => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [isCleanList, Bool.and_eq_true] at hc
    simp only [List.zip_cons_cons, bindParams, qualifyExprF_letValue] at ev
    cases ev with | letValue evX hm evRest =>
      rename_i vVal hm1 bsX
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
      subst hm
      have hnfRest : ∀ q ∈ ps, hasFreeVarList (pfx ++ q) xs = false := fun q hq => by
        have h1 := hnf q (List.mem_cons_of_mem _ hq)
        simp only [hasFreeVarList, Bool.or_eq_false_iff] at h1
        exact h1.2
      obtain ⟨vs, hm2, hlenVs, evArgsRest, evBody⟩ :=
        evalExprN_bindParams_untyped_inv pfx ps xs body hlen hc.2 hnfRest evRest
      have evArgsRest' : EvalArgsN world D [] locals (xs.map (qualifyExprF F)) hm1 vs hm2 := by
        refine evalArgsN_env_agree hc.2 (fun v hv => ?_) evArgsRest
        have hne : pfx ++ p ≠ v := by
          intro hEq
          subst hEq
          have h1 := hnf p List.mem_cons_self
          simp [hasFreeVarList, hv] at h1
        simp [beq_false_of_ne hne]
      refine ⟨vVal :: vs, hm2, by simp [hlenVs], .cons evX evArgsRest', ?_⟩
      simpa [List.append_assoc] using evBody
  | [], _ :: _, _, _, _, _, _, hlen, _, _, _ | _ :: _, [], _, _, _, _, _, hlen, _, _, _ => by
    cases hlen

/-- Untyped validity of an inline map `imap` against `world`: every entry `(nm, callee)`
is a clean, closed, distinct-parameter `Prog::` function provided by `world`. -/
structure UntypedInlineMapValid (world : World F) (imap : List (String × Fn)) : Prop where
  mem : ∀ nm callee, (nm, callee) ∈ imap →
    callee.name = nm ∧
    callee.typeParams = [] ∧
    Lower.hasDoubleColon nm.toList = false ∧
    Lower.allDistinct (callee.params.map Prod.fst) = true ∧
    isCleanExpr callee.body = true ∧
    (∀ v, hasFreeVar v callee.body = true → v ∈ callee.params.map Prod.fst) ∧
    (∀ args, args.length = callee.params.length →
      world.prepare (qualified nm) args =
        .ok ([], (callee.params.map Prod.fst).zip args, qualifyExprF F callee.body))

omit [DecidableEq F] in
private theorem untypedInlineMapValid_closed {world : World F} {imap : List (String × Fn)}
    (hvalid : UntypedInlineMapValid world imap) :
    ∀ nm callee, imap.lookup nm = some callee →
      ∀ v, hasFreeVar v callee.body = true → v ∈ callee.params.map Prod.fst :=
  fun nm callee hlk => (hvalid.mem nm callee (mem_of_lookup_eq_some hlk)).2.2.2.2.2.1

omit [DecidableEq F] in
private theorem untypedInlineMapValid_clean {world : World F} {imap : List (String × Fn)}
    (hvalid : UntypedInlineMapValid world imap) :
    ∀ p ∈ imap, isCleanExpr p.2.body = true :=
  fun _ hp => (hvalid.mem _ _ hp).2.2.2.2.1

private theorem nodup_of_allDistinct' :
    ∀ {xs : List String}, Lower.allDistinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [Lower.allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_allDistinct' h.2⟩
    intro hmem
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at hc; cases hc

private theorem find?_reverse_of_nodup' {α : Type} {xs : List (String × α)}
    (hnd : (xs.map Prod.fst).Nodup) (k : String) :
    xs.reverse.find? (·.1 == k) = xs.find? (·.1 == k) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.reverse_cons, List.find?_cons]
    by_cases hkeq : hd.1 = k
    · subst hkeq
      simp only [beq_self_eq_true]
      have hnotRev : hd.1 ∉ tl.reverse.map Prod.fst := by
        rw [List.map_reverse]; simpa using hnd.1
      rw [find?_append_right_of_not_mem hnotRev]
      simp
    · simp only [beq_false_of_ne hkeq]
      by_cases hmem : k ∈ tl.map Prod.fst
      · have hmemRev : k ∈ tl.reverse.map Prod.fst := by
          rw [List.map_reverse]; exact List.mem_reverse.mpr hmem
        rw [find?_append_left_of_mem hmemRev, ih hnd.2]
      · have hnotRev : k ∉ tl.reverse.map Prod.fst := by
          rw [List.map_reverse]; simpa using hmem
        rw [find?_append_right_of_not_mem hnotRev]
        have htlNone : tl.find? (·.1 == k) = none := by
          rw [List.find?_eq_none]
          intro pair hp hEq
          have h1 : pair.1 = k := by simpa [beq_iff_eq] using hEq
          exact hmem (h1 ▸ List.mem_map_of_mem hp)
        rw [htlNone]
        simp [beq_false_of_ne hkeq]

mutual

private theorem inlineCallsM_counter_mono (imap : List (String × Fn)) :
    ∀ (e : Expr) (c : Nat), c ≤ ((inlineCallsM imap e).run c).2
  | .literal _, c | .var _, c | .global _ _, c | .control _ _, c => Nat.le_refl c
  | .tuple xs, c => by rw [inlineCallsM_run_tuple']; exact inlineCallsListM_counter_mono imap xs c
  | .array xs, c => by rw [inlineCallsM_run_array']; exact inlineCallsListM_counter_mono imap xs c
  | .construct _ _ _ xs, c => by
    rw [inlineCallsM_run_construct']; exact inlineCallsListM_counter_mono imap xs c
  | .constructAs _ _ _ xs, c => by
    rw [inlineCallsM_run_constructAs']; exact inlineCallsListM_counter_mono imap xs c
  | .record _ xs, c => by
    rw [inlineCallsM_run_record']; exact inlineCallsListM_counter_mono imap xs c
  | .update _ xs, c => by
    rw [inlineCallsM_run_update']; exact inlineCallsListM_counter_mono imap xs c
  | .builtin _ xs, c => by
    rw [inlineCallsM_run_builtin']; exact inlineCallsListM_counter_mono imap xs c
  | .repeat x _, c => by rw [inlineCallsM_run_repeat']; exact inlineCallsM_counter_mono imap x c
  | .index x _, c => by rw [inlineCallsM_run_index']; exact inlineCallsM_counter_mono imap x c
  | .slice x _ _, c => by rw [inlineCallsM_run_slice']; exact inlineCallsM_counter_mono imap x c
  | .member x _, c => by rw [inlineCallsM_run_member']; exact inlineCallsM_counter_mono imap x c
  | .project x _, c => by rw [inlineCallsM_run_project']; exact inlineCallsM_counter_mono imap x c
  | .store x, c => by rw [inlineCallsM_run_store']; exact inlineCallsM_counter_mono imap x c
  | .load x, c => by rw [inlineCallsM_run_load']; exact inlineCallsM_counter_mono imap x c
  | .hint _ x _, c => by rw [inlineCallsM_run_hint']; exact inlineCallsM_counter_mono imap x c
  | .neg x, c => by rw [inlineCallsM_run_neg']; exact inlineCallsM_counter_mono imap x c
  | .binary _ l r, c => by
    rw [inlineCallsM_run_binary']
    exact Nat.le_trans (inlineCallsM_counter_mono imap l c)
      (inlineCallsM_counter_mono imap r ((inlineCallsM imap l).run c).2)
  | .letValue _ x b, c => by
    rw [inlineCallsM_run_letValue']
    exact Nat.le_trans (inlineCallsM_counter_mono imap x c)
      (inlineCallsM_counter_mono imap b ((inlineCallsM imap x).run c).2)
  | .matchValue s arms, c => by
    rw [inlineCallsM_run_matchValue']
    exact Nat.le_trans (inlineCallsM_counter_mono imap s c)
      (inlineCallsArmsM_counter_mono imap arms ((inlineCallsM imap s).run c).2)
  | .call nm targs xs, c => by
    have h1 := inlineCallsListM_counter_mono imap xs c
    rw [inlineCallsM, stateM_bind_eq']
    cases targs with
    | none => exact h1
    | some ts =>
      cases ts with
      | cons _ _ => exact h1
      | nil =>
        cases hlk : imap.lookup nm with
        | none => exact h1
        | some callee =>
          dsimp only
          split
          · exact Nat.le_trans h1 (Nat.le_succ _)
          · exact h1
termination_by e _ => sizeOf e

private theorem inlineCallsListM_counter_mono (imap : List (String × Fn)) :
    ∀ (xs : List Expr) (c : Nat), c ≤ ((inlineCallsListM imap xs).run c).2
  | [], c => Nat.le_refl c
  | x :: xs, c => by
    rw [inlineCallsListM_run_cons']
    exact Nat.le_trans (inlineCallsM_counter_mono imap x c)
      (inlineCallsListM_counter_mono imap xs ((inlineCallsM imap x).run c).2)
termination_by xs _ => sizeOf xs

private theorem inlineCallsArmsM_counter_mono (imap : List (String × Fn)) :
    ∀ (arms : List (Pat × Expr)) (c : Nat), c ≤ ((inlineCallsArmsM imap arms).run c).2
  | [], c => Nat.le_refl c
  | (_, b) :: rest, c => by
    rw [inlineCallsArmsM_run_cons']
    exact Nat.le_trans (inlineCallsM_counter_mono imap b c)
      (inlineCallsArmsM_counter_mono imap rest ((inlineCallsM imap b).run c).2)
termination_by arms _ => sizeOf arms

end

private theorem selectArm_inlineCallsArmsM' {world : World F} {h : Heap F} {v : SourceValue F}
    {imap : List (String × Fn)} :
    ∀ {arms : List (Pat × Expr)} {c : Nat} {bs : Environment F Nat} {body : Aiur.Generic.Expr F},
      SourceSemantics.selectArm world [] h v
        (((inlineCallsArmsM imap arms).run c).1.map fun (p, b) =>
          (qualifyPatF F p, qualifyExprF F b)) = .ok (some (bs, body)) →
      ∃ p b cb, (p, b) ∈ arms ∧ c ≤ cb ∧
        body = qualifyExprF F ((inlineCallsM imap b).run cb).1 ∧
        SourceSemantics.selectArm world [] h v
          (arms.map fun (p, b) => (qualifyPatF F p, qualifyExprF F b)) =
            .ok (some (bs, qualifyExprF F b))
  | [], _, _, _, hsel => by
    simp [inlineCallsArmsM, StateT.run, pure, StateT.pure, SourceSemantics.selectArm,
      Except.pure] at hsel
  | (p, b) :: rest, c, _, _, hsel => by
    rw [inlineCallsArmsM_run_cons'] at hsel
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error _ => simp [hm] at hsel
    | ok o =>
      cases o with
      | some bs' =>
        simp [hm, pure, Except.pure] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, c, List.mem_cons_self, Nat.le_refl c, rfl, by
          simp [SourceSemantics.selectArm, bind, Except.bind, hm, pure, Except.pure]⟩
      | none =>
        simp [hm] at hsel
        obtain ⟨p', b', cb, hmem, hleCb, rfl, hsel'⟩ := selectArm_inlineCallsArmsM' hsel
        exact ⟨p', b', cb, List.mem_cons_of_mem _ hmem,
          Nat.le_trans (inlineCallsM_counter_mono imap b c) hleCb, rfl, by
          simp [SourceSemantics.selectArm, bind, Except.bind, hm, hsel']⟩

private theorem ne_inlinePfx_of_noPrefixGe' {c c1 : Nat} {v : String}
    (hnp : NoPrefixGe c v) (hle : c ≤ c1) (p : String) : v ≠ inlinePfx c1 ++ p := by
  intro heq
  exact hnp c1 hle p heq

private theorem armsNoPrefixGe_mem' {c : Nat} {arms : List (Pat × Expr)} {p : Pat} {b : Expr}
    (h : ArmsNoPrefixGe c arms) (hmem : (p, b) ∈ arms) : ExprNoPrefixGe c b := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; exact exprNoPrefixGe_arm_body h
    · exact ih (armsNoPrefixGe_tail h) htl

mutual

/-- **Type-Free Depth-Bounded `inlineCallsM` Backward Soundness (`D → D + 1`):**
requires zero `HasTy`, zero `U32WorldSpec`, and zero signature constraints on non-inlined
library calls. -/
theorem evalExprN_inlineCallsM_untyped_backward {world : World F} {imap : List (String × Fn)}
    {D : Nat} (hvalid : UntypedInlineMapValid world imap) :
    ∀ {locals : Environment F Nat} {e : Expr} (c : Nat) {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      ExprNoPrefixGe c e →
      EvalExprN world D [] locals (qualifyExprF F ((inlineCallsM imap e).run c).1) h r h' →
      EvalExprN world (D + 1) [] locals (qualifyExprF F e) h r h'
  | _, .global _ _, _, _, _, _, hc, _, _ | _, .control _ _, _, _, _, _, hc, _, _ => by
    simp [isCleanExpr] at hc
  | _, .literal _, _, _, _, _, _, _, ev => ev.mono (Nat.le_succ D)
  | _, .var _, _, _, _, _, _, _, ev => ev.mono (Nat.le_succ D)
  | _, .tuple xs, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_tuple'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgsN_inlineCallsListM_untyped_backward hvalid c hc hnp evs)
  | _, .array xs, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_array'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_inlineCallsListM_untyped_backward hvalid c hc hnp evs)
  | _, .repeat x _, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_repeat'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_inlineCallsM_untyped_backward hvalid c hc hnp item)
  | _, .index x _, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_index'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_inlineCallsM_untyped_backward hvalid c hc hnp item) hp
  | _, .slice x _ _, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_slice'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_inlineCallsM_untyped_backward hvalid c hc hnp item) hs
  | _, .construct _ _ _ xs, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_construct'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_inlineCallsListM_untyped_backward hvalid c hc hnp evs)
  | _, .constructAs _ _ _ xs, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_constructAs'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | constructAs evs =>
      exact .constructAs (evalArgsN_inlineCallsListM_untyped_backward hvalid c hc hnp evs)
  | _, .record _ xs, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_record'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | record evs =>
      exact .record (evalArgsN_inlineCallsListM_untyped_backward hvalid c hc hnp evs)
  | _, .update _ xs, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_update'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | update evs hu =>
      exact .update (evalArgsN_inlineCallsListM_untyped_backward hvalid c hc hnp evs) hu
  | _, .builtin _ xs, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_builtin'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_inlineCallsListM_untyped_backward hvalid c hc hnp evs) ha
  | _, .member x _, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_member'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp =>
      exact .member (evalExprN_inlineCallsM_untyped_backward hvalid c hc hnp item) hp
  | _, .project x _, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_project'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_inlineCallsM_untyped_backward hvalid c hc hnp item) hp
  | _, .store x, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_store'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_inlineCallsM_untyped_backward hvalid c hc hnp item)
  | _, .load x, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_load'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_inlineCallsM_untyped_backward hvalid c hc hnp item) hl
  | _, .hint _ x _, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_hint'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_inlineCallsM_untyped_backward hvalid c hc hnp item) ht
  | _, .neg x, c, _, _, _, hc, hnp, ev => by
    rw [inlineCallsM_run_neg'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item ho =>
      exact .neg (evalExprN_inlineCallsM_untyped_backward hvalid c hc hnp item) ho
  | _, .binary _ l r, c, _, _, _, hc, hnp, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    have hcl := untypedInlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl l c).1
    have hnpL : ExprNoPrefixGe c l :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    have hnpR : ExprNoPrefixGe ((inlineCallsM imap l).run c).2 r :=
      ExprNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    rw [inlineCallsM_run_binary'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR ha =>
      exact .binary
        (evalExprN_inlineCallsM_untyped_backward hvalid c hc.1 hnpL evL)
        (evalExprN_inlineCallsM_untyped_backward hvalid _ hc.2 hnpR evR) ha
  | _, .letValue _ v _, c, _, _, _, hc, hnp, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    have hcl := untypedInlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl v c).1
    rw [inlineCallsM_run_letValue'] at ev
    rw [qualifyExprF_letValue] at ev ⊢
    cases ev with | letValue evX hm evB =>
      exact .letValue
        (evalExprN_inlineCallsM_untyped_backward hvalid c hc.1.2 (exprNoPrefixGe_letValue_rhs hnp) evX)
        hm
        (evalExprN_inlineCallsM_untyped_backward hvalid _ hc.2
          ((exprNoPrefixGe_letValue_body hnp).mono hle) evB)
  | _, .matchValue s _, c, _, _, _, hc, hnp, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    have hcl := untypedInlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl s c).1
    rw [inlineCallsM_run_matchValue'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyArmsF] at ev ⊢
    cases ev with | matchValue evS hsel evB =>
      have evSOrig := evalExprN_inlineCallsM_untyped_backward hvalid c hc.1
        (exprNoPrefixGe_matchValue_scrut hnp) evS
      obtain ⟨p, b, cb, hmem, hleCb, rfl, hselOrig⟩ :=
        selectArm_inlineCallsArmsM' (c := ((inlineCallsM imap s).run c).2) hsel
      have hcB := (isCleanArms_mem hc.2 hmem).2
      have hnpB := (armsNoPrefixGe_mem' (armsNoPrefixGe_matchValue hnp) hmem).mono
        (Nat.le_trans hle hleCb)
      exact .matchValue evSOrig hselOrig
        (evalExprN_inlineCallsM_untyped_backward hvalid cb hcB hnpB evB)
  | _, .call nm targs xs, c, _, h', r, hc, hnp, ev => by
    have hcl := untypedInlineMapValid_closed hvalid
    have hxsV := inlineCallsListM_vars hcl xs c
    have hxsClean : isCleanList ((inlineCallsListM imap xs).run c).1 = true :=
      isCleanList_inlineCallsListM (untypedInlineMapValid_clean hvalid) xs c hc
    rcases inlineCallsM_run_call_cases' imap nm targs xs c with hno | ⟨callee, rfl, hl, hlen, hres⟩
    · rw [hno] at ev
      rw [qualifyExprF_call] at ev ⊢
      cases ev with | call hlt evs hfn =>
        exact .call (Nat.lt_trans hlt (Nat.lt_succ_self D))
          (evalArgsN_inlineCallsListM_untyped_backward hvalid c hc hnp evs) hfn
    · rw [hres] at ev
      obtain ⟨_, _, hnoCol, hdist, hcCal, hclosedCal, hprovCal⟩ := hvalid.mem nm callee hl
      let c1 := ((inlineCallsListM imap xs).run c).2
      let xs' := ((inlineCallsListM imap xs).run c).1
      let pNames := callee.params.map Prod.fst
      have hlen' : pNames.length = xs'.length := by simp [pNames, xs', hlen]
      have hnf : ∀ p ∈ pNames, hasFreeVarList (inlinePfx c1 ++ p) xs' = false := by
        intro p _
        cases hf : hasFreeVarList (inlinePfx c1 ++ p) xs' with
        | false => rfl
        | true =>
          exact absurd rfl (ne_inlinePfx_of_noPrefixGe' (hnp.1 _ (hxsV.2.1 _ hf)) hxsV.1 p)
      obtain ⟨vs, hm, hlenVs, evArgs', evBodyPref⟩ :=
        evalExprN_bindParams_untyped_inv (inlinePfx c1) pNames xs'
          (prefixExpr (inlinePfx c1) pNames callee.body) hlen' hxsClean hnf ev
      have evArgsOrig := evalArgsN_inlineCallsListM_untyped_backward hvalid c hc hnp evArgs'
      have hnd : pNames.Nodup := nodup_of_allDistinct' hdist
      have hndPref : ((pNames.map (inlinePfx c1 ++ ·)).zip vs |>.map Prod.fst).Nodup := by
        have hmapEq : ((pNames.map (inlinePfx c1 ++ ·)).zip vs).map Prod.fst =
            pNames.map (inlinePfx c1 ++ ·) :=
          List.map_fst_zip (by simp [hlen', hlenVs])
        rw [hmapEq]
        exact hnd.map fun _ _ heq => string_append_left_inj' heq
      have evBodyOrig : EvalExprN world D [] (pNames.zip vs) (qualifyExprF F callee.body) hm r h' := by
        refine evalExprN_prefixExpr_untyped_backward (inlinePfx c1) pNames hcCal (fun x hfx => ?_) evBodyPref
        have hxMem : x ∈ pNames := hclosedCal x hfx
        refine ⟨hxMem, ?_⟩
        have hmemRev : inlinePfx c1 ++ x ∈
            (((pNames.map (inlinePfx c1 ++ ·)).zip vs).reverse).map Prod.fst := by
          rw [List.map_reverse]
          refine List.mem_reverse.mpr ?_
          rw [List.map_fst_zip (by simp [hlen', hlenVs])]
          exact List.mem_map.mpr ⟨x, hxMem, rfl⟩
        rw [find?_append_left_of_mem hmemRev, find?_reverse_of_nodup' hndPref]
        have hzipMap : (pNames.map (inlinePfx c1 ++ ·)).zip vs =
            (pNames.zip vs).map (fun q => (inlinePfx c1 ++ q.1, q.2)) := by
          clear hmemRev hndPref hnd hlen' hlenVs evArgs' evBodyPref evArgsOrig
          induction pNames generalizing vs with
          | nil => cases vs <;> rfl
          | cons p ps ih =>
            cases vs with
            | nil => rfl
            | cons v vs' => simp [ih]
        rw [hzipMap]
        exact find?_prefix_map (inlinePfx c1) (pNames.zip vs) x
      have hq : qualifyName nm = qualified nm := by simp [qualifyName, hnoCol]
      rw [qualifyExprF_call]
      refine .call (Nat.lt_succ_self D) evArgsOrig ?_
      rw [hq]
      have hfn : EvalFnN world D (qualified nm) vs hm r h' :=
        .intro (hprovCal vs (by rw [hlenVs, ← hlen']; simp [pNames])) evBodyOrig
      simpa [instanceName, Instance.symbol] using hfn
termination_by _ e _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals try simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

theorem evalArgsN_inlineCallsListM_untyped_backward {world : World F} {imap : List (String × Fn)}
    {D : Nat} (hvalid : UntypedInlineMapValid world imap) :
    ∀ {locals : Environment F Nat} {xs : List Expr} (c : Nat)
      {h h' : Heap F} {vs : List (SourceValue F)},
      isCleanList xs = true →
      ListNoPrefixGe c xs →
      EvalArgsN world D [] locals (((inlineCallsListM imap xs).run c).1.map (qualifyExprF F)) h vs h' →
      EvalArgsN world (D + 1) [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, [], _, _, _, _, _, _, .nil => .nil
  | _, x :: xs, c, _, _, _, hc, hnp, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    have hcl := untypedInlineMapValid_closed hvalid
    have hle := (inlineCallsM_vars hcl x c).1
    have hnpX : ExprNoPrefixGe c x :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]),
       fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    have hnpXs : ListNoPrefixGe ((inlineCallsM imap x).run c).2 xs :=
      ListNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]),
         fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    rw [inlineCallsListM_run_cons'] at ev
    simp only [List.map_cons] at ev ⊢
    cases ev with | cons hd tl =>
      exact .cons
        (evalExprN_inlineCallsM_untyped_backward hvalid c hc.1 hnpX hd)
        (evalArgsN_inlineCallsListM_untyped_backward hvalid _ hc.2 hnpXs tl)
termination_by _ xs _ _ _ _ _ _ _ => sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals omega

end

end UntypedEvalN

/-! ## Section 4: Untyped World-Level Depth-Bounded Composition (`8 * d + 7`) -/

section WorldComposition

variable {F : Type} [Field F] [DecidableEq F]

mutual

private theorem evalExprN_transfer_world_N {w1 w2 : World F} {d1 d2 : Nat}
    (haux : SameAuxWorld w1 w2)
    (hcall : ∀ d' < d1, ∀ nm args h1 r1 h2,
      EvalFnN w1 d' nm args h1 r1 h2 → ∃ d'', d'' < d2 ∧ EvalFnN w2 d'' nm args h1 r1 h2) :
    ∀ {ts : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {r : SourceValue F},
      EvalExprN w1 d1 ts locals e h r h' → EvalExprN w2 d2 ts locals e h r h'
  | _, _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, _, .var hf => .var hf
  | _, _, _, _, _, _, .global hl hi hv =>
    .global (by rw [← haux.constant_eq]; exact hl) hi (evalExprN_transfer_world_N haux hcall hv)
  | _, _, _, _, _, _, .tuple items => .tuple (evalArgsN_transfer_world_N haux hcall items)
  | _, _, _, _, _, _, .array items => .array (evalArgsN_transfer_world_N haux hcall items)
  | _, _, _, _, _, _, .repeat item => .repeat (evalExprN_transfer_world_N haux hcall item)
  | _, _, _, _, _, _, .index item hp => .index (evalExprN_transfer_world_N haux hcall item) hp
  | _, _, _, _, _, _, .slice item hs => .slice (evalExprN_transfer_world_N haux hcall item) hs
  | _, _, _, _, _, _, .builtin items ha => .builtin (evalArgsN_transfer_world_N haux hcall items) ha
  | _, _, _, _, _, _, .update items hu => .update (evalArgsN_transfer_world_N haux hcall items) hu
  | _, _, _, _, _, _, .record items => .record (evalArgsN_transfer_world_N haux hcall items)
  | _, _, _, _, _, _, .member item hp => .member (evalExprN_transfer_world_N haux hcall item) hp
  | _, _, _, _, _, _, .construct items => .construct (evalArgsN_transfer_world_N haux hcall items)
  | _, _, _, _, _, _, .constructAs items => .constructAs (evalArgsN_transfer_world_N haux hcall items)
  | _, _, _, _, _, _, .project item hp => .project (evalExprN_transfer_world_N haux hcall item) hp
  | _, _, _, _, _, _, .letValue evX hm evB =>
    .letValue (evalExprN_transfer_world_N haux hcall evX)
      (by rw [← haux.matchPattern_eq]; exact hm)
      (evalExprN_transfer_world_N haux hcall evB)
  | _, _, _, _, _, _, .store item => .store (evalExprN_transfer_world_N haux hcall item)
  | _, _, _, _, _, _, .load item hl => .load (evalExprN_transfer_world_N haux hcall item) hl
  | _, _, _, _, _, _, .hint item ht =>
    .hint (evalExprN_transfer_world_N haux hcall item) (by rw [← haux.typed_eq]; exact ht)
  | _, _, _, _, _, _, .neg item ho => .neg (evalExprN_transfer_world_N haux hcall item) ho
  | _, _, _, _, _, _, .binary evL evR ha =>
    .binary (evalExprN_transfer_world_N haux hcall evL)
      (evalExprN_transfer_world_N haux hcall evR) ha
  | _, _, _, _, _, _, .call hlt items hfn => by
    obtain ⟨d'', hlt'', hfn'⟩ := hcall _ hlt _ _ _ _ _ hfn
    exact .call hlt'' (evalArgsN_transfer_world_N haux hcall items) hfn'
  | _, _, _, _, _, _, .matchValue evS hsel evB =>
    .matchValue (evalExprN_transfer_world_N haux hcall evS)
      (by rw [← haux.selectArm_eq]; exact hsel)
      (evalExprN_transfer_world_N haux hcall evB)
  | _, _, _, _, _, _, .block evB => .block (evalExprN_transfer_world_N haux hcall evB)
  | _, _, _, _, _, _, .blockExit evE => .blockExit (evalExitN_transfer_world_N haux hcall evE)

private theorem evalArgsN_transfer_world_N {w1 w2 : World F} {d1 d2 : Nat}
    (haux : SameAuxWorld w1 w2)
    (hcall : ∀ d' < d1, ∀ nm args h1 r1 h2,
      EvalFnN w1 d' nm args h1 r1 h2 → ∃ d'', d'' < d2 ∧ EvalFnN w2 d'' nm args h1 r1 h2) :
    ∀ {ts : Types} {locals : Environment F Nat} {xs : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgsN w1 d1 ts locals xs h vs h' → EvalArgsN w2 d2 ts locals xs h vs h'
  | _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, .cons hd tl =>
    .cons (evalExprN_transfer_world_N haux hcall hd) (evalArgsN_transfer_world_N haux hcall tl)

private theorem evalExitN_transfer_world_N {w1 w2 : World F} {d1 d2 : Nat}
    (haux : SameAuxWorld w1 w2)
    (hcall : ∀ d' < d1, ∀ nm args h1 r1 h2,
      EvalFnN w1 d' nm args h1 r1 h2 → ∃ d'', d'' < d2 ∧ EvalFnN w2 d'' nm args h1 r1 h2) :
    ∀ {ts : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {tgt : ExitTarget} {r : SourceValue F},
      EvalExitN w1 d1 ts locals e h tgt r h' → EvalExitN w2 d2 ts locals e h tgt r h'
  | _, _, _, _, _, _, _, .exit v => .exit (evalExprN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .exitPayload v => .exitPayload (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .fromBlock hd b => .fromBlock hd (evalExitN_transfer_world_N haux hcall b)
  | _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    .fromGlobal (by rw [← haux.constant_eq]; exact hl) hi (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .fromTuple xs => .fromTuple (evalArgsExitN_transfer_world_N haux hcall xs)
  | _, _, _, _, _, _, _, .fromArray xs => .fromArray (evalArgsExitN_transfer_world_N haux hcall xs)
  | _, _, _, _, _, _, _, .fromRepeat v => .fromRepeat (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .fromIndex v => .fromIndex (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .fromSlice v => .fromSlice (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .fromBuiltin xs => .fromBuiltin (evalArgsExitN_transfer_world_N haux hcall xs)
  | _, _, _, _, _, _, _, .fromUpdate xs => .fromUpdate (evalArgsExitN_transfer_world_N haux hcall xs)
  | _, _, _, _, _, _, _, .fromRecord xs => .fromRecord (evalArgsExitN_transfer_world_N haux hcall xs)
  | _, _, _, _, _, _, _, .fromMember v => .fromMember (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .fromConstruct xs => .fromConstruct (evalArgsExitN_transfer_world_N haux hcall xs)
  | _, _, _, _, _, _, _, .fromConstructAs xs => .fromConstructAs (evalArgsExitN_transfer_world_N haux hcall xs)
  | _, _, _, _, _, _, _, .fromProject v => .fromProject (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .fromLetValue v => .fromLetValue (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .letBody v hm b =>
    .letBody (evalExprN_transfer_world_N haux hcall v)
      (by rw [← haux.matchPattern_eq]; exact hm) (evalExitN_transfer_world_N haux hcall b)
  | _, _, _, _, _, _, _, .fromStore v => .fromStore (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .fromLoad v => .fromLoad (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .fromHint v => .fromHint (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .fromNeg v => .fromNeg (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .binaryLeft v => .binaryLeft (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .binaryRight l r =>
    .binaryRight (evalExprN_transfer_world_N haux hcall l) (evalExitN_transfer_world_N haux hcall r)
  | _, _, _, _, _, _, _, .fromCall xs => .fromCall (evalArgsExitN_transfer_world_N haux hcall xs)
  | _, _, _, _, _, _, _, .fromMatchValue v => .fromMatchValue (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .matchBody v hs b =>
    .matchBody (evalExprN_transfer_world_N haux hcall v)
      (by rw [← haux.selectArm_eq]; exact hs) (evalExitN_transfer_world_N haux hcall b)

private theorem evalArgsExitN_transfer_world_N {w1 w2 : World F} {d1 d2 : Nat}
    (haux : SameAuxWorld w1 w2)
    (hcall : ∀ d' < d1, ∀ nm args h1 r1 h2,
      EvalFnN w1 d' nm args h1 r1 h2 → ∃ d'', d'' < d2 ∧ EvalFnN w2 d'' nm args h1 r1 h2) :
    ∀ {ts : Types} {locals : Environment F Nat} {xs : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {tgt : ExitTarget} {r : SourceValue F},
      EvalArgsExitN w1 d1 ts locals xs h tgt r h' → EvalArgsExitN w2 d2 ts locals xs h tgt r h'
  | _, _, _, _, _, _, _, .head v => .head (evalExitN_transfer_world_N haux hcall v)
  | _, _, _, _, _, _, _, .tail hd tl =>
    .tail (evalExprN_transfer_world_N haux hcall hd) (evalArgsExitN_transfer_world_N haux hcall tl)

end

/-- **Untyped Depth-Bounded Program-Body Lifting Lemma (`d ↦ 2 * d + 1`):**
requires zero `HasTy`, zero `U32WorldSpec`, and zero `LibSelfContained`. -/
theorem world_transformBodies_untyped_backward_N {wOpt wOrig : World F}
    {fns fns' : List Fn}
    (haux : SameAuxWorld wOpt wOrig)
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns fns')
    (hOptHas : WorldHasFns wOpt fns')
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ f' ∈ fns', qualified f'.name ≠ nm) →
      wOpt.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hPlain : ∀ f' ∈ fns', isPlainExpr f'.body = true)
    (hBodySim : ∀ f f', f ∈ fns → f' ∈ fns' → f'.name = f.name → f'.params = f.params →
      ∀ D args h r h', args.length = f.params.length →
        EvalExprN wOrig D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExprN wOrig (D + 1) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')
    {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN wOpt d nm args h r h') :
    EvalFnN wOrig (2 * d + 1) nm args h r h' := by
  have hPair : ∀ f' ∈ fns', ∃ f ∈ fns, f'.name = f.name ∧ f'.params = f.params := by
    clear hOptHas hOrigProv hExt hPlain hBodySim ev
    induction hrel with
    | nil => intro _ h; cases h
    | cons h1 _ ih =>
      intro f' hf'
      rcases List.mem_cons.mp hf' with rfl | htl
      · exact ⟨_, List.mem_cons_self, h1.1, h1.2⟩
      · obtain ⟨f, hf, hn, hp⟩ := ih f' htl
        exact ⟨f, List.mem_cons_of_mem _ hf, hn, hp⟩
  revert nm args h h' r ev
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro nm args h h' r ev
    have hcall : ∀ d' < d, ∀ nm' args' h1 r1 h2,
        EvalFnN wOpt d' nm' args' h1 r1 h2 →
        ∃ d'', d'' < 2 * d ∧ EvalFnN wOrig d'' nm' args' h1 r1 h2 := by
      intro d' hlt nm' args' h1 r1 h2 e
      exact ⟨2 * d' + 1, by omega, ih d' hlt e⟩
    by_cases hex : ∃ f' ∈ fns', qualified f'.name = nm
    · obtain ⟨f', hf', rfl⟩ := hex
      obtain ⟨f, hf, hnm, hpar⟩ := hPair f' hf'
      cases ev with
      | intro hprep evB =>
        obtain ⟨rfl, hlen', rfl, rfl⟩ := hOptHas f' hf' args _ _ _ hprep
        have evBOrig := evalExprN_transfer_world_N haux hcall evB
        have hlen : args.length = f.params.length := by
          rw [← hpar]; simpa using hlen'
        rw [hpar] at evBOrig
        have evBody := hBodySim f f' hf hf' hnm hpar (2 * d) args h r h' hlen evBOrig
        have hprepOrig := hOrigProv f hf args (by simpa using hlen)
        rw [hnm]
        exact .intro hprepOrig evBody
      | returned hprep evE =>
        obtain ⟨rfl, _, rfl, rfl⟩ := hOptHas f' hf' args _ _ _ hprep
        exact False.elim (no_evalExit_of_plain
          ((isPlainExpr_qualifyExprF f'.body).trans (hPlain f' hf')) evE.toEvalExit)
    · have hnot : ∀ f' ∈ fns', qualified f'.name ≠ nm := fun f' hf' heq => hex ⟨f', hf', heq⟩
      cases ev with
      | intro hprep evB =>
        have hprepOrig := hExt nm args _ hnot hprep
        have evBOrig := evalExprN_transfer_world_N haux hcall evB
        exact .intro hprepOrig (evBOrig.mono (Nat.le_succ _))
      | returned hprep evE =>
        have hprepOrig := hExt nm args _ hnot hprep
        have evEOrig := evalExitN_transfer_world_N haux hcall evE
        exact .returned hprepOrig (evEOrig.mono (Nat.le_succ _))

omit [DecidableEq F] in
private theorem buildInlineMap_untyped_valid {world : World F} {fns : List Fn} {c : Nat}
    (hok : ProgJoinPointInlineOk fns c) (hProv : WorldProvidesFns world fns) :
    UntypedInlineMapValid world (buildInlineMap fns) := by
  refine ⟨fun nm callee hmem => ?_⟩
  unfold buildInlineMap at hmem
  obtain ⟨f, hf, hcond⟩ := List.mem_filterMap.mp hmem
  split at hcond
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hcond
    obtain ⟨rfl, rfl⟩ := hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hc
    exact ⟨rfl, hc.1.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hok.clean f hf, hok.closed f hf,
      fun args hlen => hProv f hf args (by simpa using hlen)⟩
  · cases hcond

omit [DecidableEq F] in
private theorem untypedInlineMapValid_filter {world : World F} {imap : List (String × Fn)}
    (hvalid : UntypedInlineMapValid world imap) (p : String × Fn → Bool) :
    UntypedInlineMapValid world (imap.filter p) :=
  ⟨fun nm callee hmem => hvalid.mem nm callee (List.mem_filter.mp hmem).1⟩

private theorem inlineJoinPointsGo_props {world : World F} {imap : List (String × Fn)}
    (hvalid : UntypedInlineMapValid world imap) :
    ∀ (xs : List Fn) (c : Nat),
      (∀ f ∈ xs, isCleanExpr f.body = true) →
      (∀ f ∈ xs, ∀ v, hasFreeVar v f.body = true → v ∈ f.params.map Prod.fst) →
      (∀ f ∈ xs, (∀ p ∈ f.params.map Prod.fst, NoPrefixGe c p) ∧ ExprNoPrefixGe c f.body) →
      let res := inlineJoinPointsGo imap xs c
      c ≤ res.2 ∧
      res.1.map (·.name) = xs.map (·.name) ∧
      List.Forall₂ (fun f f' =>
        f'.name = f.name ∧ f'.params = f.params ∧
        ∀ D args h r h', args.length = f.params.length →
          EvalExprN world D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
          EvalExprN world (D + 1) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')
        xs res.1 ∧
      (∀ f ∈ res.1, isCleanExpr f.body = true) ∧
      (∀ f ∈ res.1, ∀ v, hasFreeVar v f.body = true → v ∈ f.params.map Prod.fst) ∧
      (∀ f ∈ res.1, (∀ p ∈ f.params.map Prod.fst, NoPrefixGe res.2 p) ∧ ExprNoPrefixGe res.2 f.body)
  | [], c, _, _, _ => by
    refine ⟨Nat.le_refl c, rfl, .nil, ?_, ?_, ?_⟩ <;> (intro _ h; cases h)
  | f :: rest, c, hXc, hXcl, hXnp => by
    have hfClean : isCleanExpr f.body = true := hXc f List.mem_cons_self
    have hfClosed : ∀ v, hasFreeVar v f.body = true → v ∈ f.params.map Prod.fst :=
      hXcl f List.mem_cons_self
    have ⟨hfPnp, hfBnp⟩ := hXnp f List.mem_cons_self
    let imapHere := imap.filter fun p => p.1 != f.name
    have hvh : UntypedInlineMapValid world imapHere := untypedInlineMapValid_filter hvalid _
    have hcl := untypedInlineMapValid_closed hvh
    rcases hrun : (inlineCallsM imapHere f.body).run c with ⟨inlined, c1⟩
    let flat := flattenLets 4096 inlined
    let f' : Fn := { f with body := flat }
    have hvars := inlineCallsM_vars hcl f.body c
    rw [hrun] at hvars
    have hle1 : c ≤ c1 := hvars.1
    have hInlClean : isCleanExpr inlined = true := by
      have h := isCleanExpr_inlineCallsM (untypedInlineMapValid_clean hvh) f.body c hfClean
      rwa [hrun] at h
    have hFlatClean : isCleanExpr flat = true := isCleanExpr_flattenLets 4096 inlined hInlClean
    have hFlatClosed : ∀ v, hasFreeVar v flat = true → v ∈ f.params.map Prod.fst := fun v hv =>
      hfClosed v (hvars.2.1 v (hasFreeVar_flattenLets 4096 inlined v hv))
    have hInlNp : ExprNoPrefixGe c1 inlined := by
      have h := exprNoPrefixGe_inlineCallsM hcl hfBnp
      rwa [hrun] at h
    have hFlatNp : ExprNoPrefixGe c1 flat := exprNoPrefixGe_flattenLets 4096 hInlNp
    have hSimF : ∀ D args h r h', args.length = f.params.length →
        EvalExprN world D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExprN world (D + 1) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h' := by
      intro D args h r h' _ evFlat
      have evInl := evalExprN_flattenLets_untyped_backward 4096 hInlClean evFlat
      refine evalExprN_inlineCallsM_untyped_backward hvh c hfClean hfBnp ?_
      rwa [hrun]
    have hRestNp : ∀ g ∈ rest,
        (∀ p ∈ g.params.map Prod.fst, NoPrefixGe c1 p) ∧ ExprNoPrefixGe c1 g.body := fun g hg => by
      have ⟨h1, h2⟩ := hXnp g (List.mem_cons_of_mem _ hg)
      exact ⟨fun p hp => (h1 p hp).mono hle1, h2.mono hle1⟩
    obtain ⟨hle2, hnamesRest, hrelRest, hRc, hRcl, hRnp⟩ :=
      inlineJoinPointsGo_props hvalid rest c1
        (fun g hg => hXc g (List.mem_cons_of_mem _ hg))
        (fun g hg => hXcl g (List.mem_cons_of_mem _ hg))
        hRestNp
    simp only [inlineJoinPointsGo, show (imap.filter fun p => p.1 != f.name) = imapHere from rfl, hrun]
    refine ⟨Nat.le_trans hle1 hle2, by simp [hnamesRest],
      .cons ⟨rfl, rfl, hSimF⟩ hrelRest, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | htl
      · exact hFlatClean
      · exact hRc g htl
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | htl
      · exact hFlatClosed
      · exact hRcl g htl
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | htl
      · exact ⟨fun p hp => (hfPnp p hp).mono (Nat.le_trans hle1 hle2), hFlatNp.mono hle2⟩
      · exact hRnp g htl

private theorem forall₂_bodySim_lookup {world : World F} {fns fns' : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hrel : List.Forall₂ (fun f f' =>
      f'.name = f.name ∧ f'.params = f.params ∧
      ∀ D args h r h', args.length = f.params.length →
        EvalExprN world D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExprN world (D + 1) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')
      fns fns') :
    ∀ f f', f ∈ fns → f' ∈ fns' → f'.name = f.name → f'.params = f.params →
      ∀ D args h r h', args.length = f.params.length →
        EvalExprN world D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExprN world (D + 1) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h' := by
  induction hrel with
  | nil => intro _ _ hf; cases hf
  | cons h1 htl ih =>
    rename_i g g' gs gs'
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnamesEq : gs'.map (·.name) = gs.map (·.name) := by
      clear h1 hnd ih
      induction htl with
      | nil => rfl
      | cons a _ ih' => simp [a.1, ih']
    intro f f' hf hf' hnm hpar
    rcases List.mem_cons.mp hf with rfl | hfTl <;>
    rcases List.mem_cons.mp hf' with rfl | hf'Tl
    · exact h1.2.2
    · exfalso
      have hmem : f'.name ∈ gs'.map (·.name) := List.mem_map_of_mem hf'Tl
      rw [hnamesEq, hnm] at hmem
      exact hnd.1 hmem
    · exfalso
      have hmem : f.name ∈ gs.map (·.name) := List.mem_map_of_mem hfTl
      rw [← hnm, h1.1] at hmem
      exact hnd.1 hmem
    · exact ih hnd.2 f f' hfTl hf'Tl hnm hpar

private theorem inlineJoinPointsOnce_props {world : World F} {fns : List Fn} {c : Nat}
    (hok : ProgJoinPointInlineOk fns c) (hProv : WorldProvidesFns world fns) :
    let res := inlineJoinPointsOnce fns c
    c ≤ res.2 ∧
    res.1.map (·.name) = fns.map (·.name) ∧
    ProgJoinPointInlineOk res.1 res.2 ∧
    List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns res.1 ∧
    (∀ f f', f ∈ fns → f' ∈ res.1 → f'.name = f.name → f'.params = f.params →
      ∀ D args h r h', args.length = f.params.length →
        EvalExprN world D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExprN world (D + 1) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h') := by
  unfold inlineJoinPointsOnce
  dsimp only
  split
  · refine ⟨Nat.le_refl c, rfl, hok, ?_, ?_⟩
    · clear hok hProv
      generalize hF : fns = fs
      clear hF
      induction fs with
      | nil => exact .nil
      | cons hd tl ih => exact .cons ⟨rfl, rfl⟩ ih
    · intro f f' hf hf' hnm _ D args h r h' _ ev
      have heq : f' = f := by
        have hnd := hok.nodup
        clear ev hok hProv
        generalize hF : fns = fs at hnd hf hf'
        clear hF
        induction fs with
        | nil => cases hf
        | cons hd tl ih =>
          simp only [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hf with rfl | hfTl <;>
          rcases List.mem_cons.mp hf' with rfl | hf'Tl
          · rfl
          · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hf'Tl))
          · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem hfTl))
          · exact ih hnd.2 hfTl hf'Tl
      subst heq
      exact ev.mono (Nat.le_succ D)
  · have hvalid := buildInlineMap_untyped_valid hok hProv
    obtain ⟨hle, hnames, hrelFull, hclean, hclosed, hnp⟩ :=
      inlineJoinPointsGo_props hvalid fns c hok.clean hok.closed hok.noPrefix
    have hnd' : ((inlineJoinPointsGo (buildInlineMap fns) fns c).1.map (·.name)).Nodup := by
      rw [hnames]; exact hok.nodup
    refine ⟨hle, hnames, ⟨hnd', hclean, hclosed, hnp⟩, ?_,
      forall₂_bodySim_lookup hok.nodup hrelFull⟩
    exact hrelFull.imp fun _ _ h => ⟨h.1, h.2.1⟩

private theorem inlineJoinPointsOnce_backward_N {wOpt wOrig : World F} {fns : List Fn} {c : Nat}
    (hok : ProgJoinPointInlineOk fns c)
    (haux : SameAuxWorld wOpt wOrig)
    (hOptHas : WorldHasFns wOpt (inlineJoinPointsOnce fns c).1)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ f' ∈ (inlineJoinPointsOnce fns c).1, qualified f'.name ≠ nm) →
      wOpt.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN wOpt d nm args h r h') :
    EvalFnN wOrig (2 * d + 1) nm args h r h' := by
  obtain ⟨_, _, hok', hrel, hBodySim⟩ := inlineJoinPointsOnce_props hok hOrigProv
  refine world_transformBodies_untyped_backward_N haux hrel hOptHas hOrigProv hExt ?_ hBodySim ev
  intro f' hf'
  exact isPlainExpr_of_isCleanExpr (hok'.clean f' hf')

omit [DecidableEq F] in
private theorem overlayPreserving_prepare_other' (base : World F) {orig fns : List Fn}
    {nm : String} (hnot : ∀ f' ∈ fns, qualified f'.name ≠ nm) (args : List (SourceValue F)) :
    (overlayPreserving base orig fns).prepare nm args = base.prepare nm args := by
  unfold overlayPreserving
  simp only
  have hfindNone : fns.find? (fun f => qualified f.name == nm) = none := by
    rw [List.find?_eq_none]
    intro f' hf' heq
    exact hnot f' hf' (by simpa [beq_iff_eq] using heq)
  simp [hfindNone]

/-- **Depth-Bounded `inlineJoinPointsFns` Backward Simulation (`d ↦ 8 * d + 7`):**
composes all 3 rounds of `inlineJoinPointsOnce` without any typechecker or `UInt32` assumptions. -/
theorem inlineJoinPointsFns_backward_N {wOpt wOrig : World F} {fns : List Fn}
    (hok0 : ProgJoinPointInlineOk fns 0)
    (haux : SameAuxWorld wOpt wOrig)
    (hOptHas : WorldHasFns wOpt (inlineJoinPointsFns fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ f' ∈ inlineJoinPointsFns fns, qualified f'.name ≠ nm) →
      wOpt.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN wOpt d nm args h r h') :
    EvalFnN wOrig (joinPointInlineDepthBound d) nm args h r h' := by
  let p1 := inlineJoinPointsOnce fns 0
  let p2 := inlineJoinPointsOnce p1.1 p1.2
  let p3 := inlineJoinPointsOnce p2.1 p2.2
  have hfnEq : inlineJoinPointsFns fns = p3.1 := rfl
  rw [hfnEq] at hOptHas hExt
  obtain ⟨_, hnames1, hok1, _, _⟩ := inlineJoinPointsOnce_props hok0 hOrigProv
  let w1 := overlayPreserving wOrig fns p1.1
  have hHas1 : WorldHasFns w1 p1.1 := overlayPreserving_hasFns hok1.nodup hOrigHas
  have hProv1 : WorldProvidesFns w1 p1.1 := overlayPreserving_providesFns hok1.nodup hOrigProv
  obtain ⟨_, hnames2, hok2, _, _⟩ := inlineJoinPointsOnce_props hok1 hProv1
  let w2 := overlayPreserving wOrig fns p2.1
  have hHas2 : WorldHasFns w2 p2.1 := overlayPreserving_hasFns hok2.nodup hOrigHas
  have hProv2 : WorldProvidesFns w2 p2.1 := overlayPreserving_providesFns hok2.nodup hOrigProv
  obtain ⟨_, hnames3, _, _, _⟩ := inlineJoinPointsOnce_props hok2 hProv2
  -- Round 3: wOpt → w2 (d ↦ 2 * d + 1)
  have ev2 : EvalFnN w2 (2 * d + 1) nm args h r h' := by
    refine inlineJoinPointsOnce_backward_N hok2
      (haux.trans (sameAuxWorld_overlayPreserving wOrig fns p2.1).symm)
      hOptHas hProv2 ?_ ev
    intro nm' args' res hnot hprep
    have hnot2 : ∀ g ∈ p2.1, qualified g.name ≠ nm' := by
      intro g hg heq
      have hmem : g.name ∈ p3.1.map (·.name) := hnames3 ▸ List.mem_map_of_mem hg
      obtain ⟨g', hg', hgn⟩ := List.mem_map.mp hmem
      exact hnot g' hg' (hgn ▸ heq)
    rw [overlayPreserving_prepare_other' wOrig hnot2 args']
    exact hExt nm' args' res hnot hprep
  -- Round 2: w2 → w1 (2 * d + 1 ↦ 4 * d + 3)
  have ev1 : EvalFnN w1 (2 * (2 * d + 1) + 1) nm args h r h' := by
    refine inlineJoinPointsOnce_backward_N hok1
      ((sameAuxWorld_overlayPreserving wOrig fns p2.1).trans
        (sameAuxWorld_overlayPreserving wOrig fns p1.1).symm)
      hHas2 hProv1 ?_ ev2
    intro nm' args' res hnot hprep
    have hnot1 : ∀ g ∈ p1.1, qualified g.name ≠ nm' := by
      intro g hg heq
      have hmem : g.name ∈ p2.1.map (·.name) := hnames2 ▸ List.mem_map_of_mem hg
      obtain ⟨g', hg', hgn⟩ := List.mem_map.mp hmem
      exact hnot g' hg' (hgn ▸ heq)
    rw [overlayPreserving_prepare_other' wOrig hnot args'] at hprep
    rw [overlayPreserving_prepare_other' wOrig hnot1 args']
    exact hprep
  -- Round 1: w1 → wOrig (4 * d + 3 ↦ 8 * d + 7)
  have ev0 : EvalFnN wOrig (2 * (2 * (2 * d + 1) + 1) + 1) nm args h r h' := by
    refine inlineJoinPointsOnce_backward_N hok0
      (sameAuxWorld_overlayPreserving wOrig fns p1.1)
      hHas1 hOrigProv ?_ ev1
    intro nm' args' res hnot hprep
    rw [overlayPreserving_prepare_other' wOrig hnot args'] at hprep
    exact hprep
  have hdEq : 2 * (2 * (2 * d + 1) + 1) + 1 = joinPointInlineDepthBound d := by
    unfold joinPointInlineDepthBound; omega
  rw [hdEq] at ev0
  exact ev0

/-- **Full Type-Free Join-Point Inlining + Pruning Backward Simulation (`d ↦ 8 * d + 7`).** -/
theorem joinPointInline_backward_N {wPruned wOrig : World F} {roots : List String} {fns : List Fn}
    (hok0 : ProgJoinPointInlineOk fns 0)
    (haux : SameAuxWorld wPruned wOrig)
    (hPrunedHas : WorldHasFns wPruned (inlineJoinPoints roots fns))
    (hOnlyPruned : ∀ f ∈ inlineJoinPointsFns fns, f ∉ inlineJoinPoints roots fns →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hNoExtraProg : ∀ nm args res, isProgQName nm = true →
      (∀ f ∈ inlineJoinPointsFns fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wPruned.prepare m a = wOrig.prepare m a)
    {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN wPruned d nm args h r h') :
    EvalFnN wOrig (joinPointInlineDepthBound d) nm args h r h' := by
  have hnd3 : ((inlineJoinPointsFns fns).map (·.name)).Nodup := by
    let p1 := inlineJoinPointsOnce fns 0
    let p2 := inlineJoinPointsOnce p1.1 p1.2
    obtain ⟨_, hnames1, hok1, _, _⟩ := inlineJoinPointsOnce_props hok0 hOrigProv
    have hProv1 := overlayPreserving_providesFns hok1.nodup hOrigProv
    obtain ⟨_, hnames2, hok2, _, _⟩ := inlineJoinPointsOnce_props hok1 hProv1
    have hProv2 := overlayPreserving_providesFns hok2.nodup hOrigProv
    obtain ⟨_, hnames3, _, _, _⟩ := inlineJoinPointsOnce_props hok2 hProv2
    change ((inlineJoinPointsOnce p2.1 p2.2).1.map (·.name)).Nodup
    rw [hnames3, hnames2, hnames1]
    exact hok0.nodup
  have evOpt : EvalFnN (overlayWorld wPruned (inlineJoinPointsFns fns)) d nm args h r h' :=
    pruneUnreachable_overlay_backward_N hnd3 hPrunedHas hOnlyPruned ev
  refine inlineJoinPointsFns_backward_N hok0
    ((sameAuxWorld_overlayWorld wPruned (inlineJoinPointsFns fns)).trans haux)
    (overlayWorld_hasFns wPruned hnd3) hOrigHas hOrigProv ?_ evOpt
  intro nm' args' res hnot hprep
  rw [overlayWorld_prepare_other wPruned (inlineJoinPointsFns fns) hnot args'] at hprep
  by_cases hprog : isProgQName nm' = true
  · exact False.elim (hNoExtraProg nm' args' res hprog hnot hprep)
  · have hnp : isProgQName nm' = false := by cases h : isProgQName nm' <;> simp_all
    rwa [← hNonProg nm' args' hnp]

/-- Unbounded `EvalFn` corollary of `joinPointInline_backward_N`. -/
theorem joinPointInline_backward {wPruned wOrig : World F} {roots : List String} {fns : List Fn}
    (hok0 : ProgJoinPointInlineOk fns 0)
    (haux : SameAuxWorld wPruned wOrig)
    (hPrunedHas : WorldHasFns wPruned (inlineJoinPoints roots fns))
    (hOnlyPruned : ∀ f ∈ inlineJoinPointsFns fns, f ∉ inlineJoinPoints roots fns →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hNoExtraProg : ∀ nm args res, isProgQName nm = true →
      (∀ f ∈ inlineJoinPointsFns fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wPruned.prepare m a = wOrig.prepare m a)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact (joinPointInline_backward_N hok0 haux hPrunedHas hOnlyPruned hNoExtraProg
    hOrigHas hOrigProv hNonProg evN).toEvalFn

end WorldComposition

/-! ## Section 5: Computable Driver Gate & Wrapper-Exempt Soundness Theorems -/

section DriverBridge

variable {F : Type} [Field F] [DecidableEq F]

/-- Every function retained by `inlineJoinPoints roots fns` matches `World.checkFunction s`. -/
def checkJoinPointPrunedFunctions (s : Generic.Source F) (roots : List String) (fns : List Fn) : Bool :=
  (inlineJoinPoints roots fns).all (World.checkFunction s)

/-- Every `"Prog::"` function or map in `s` belongs to `inlineJoinPoints roots fns`, and every
dropped function from `inlineJoinPointsFns fns` is absent from both `s.program` and `s.tables.maps`. -/
def checkJoinPointOnlyPruned (s : Generic.Source F) (roots : List String) (fns : List Fn) : Bool :=
  let opt := inlineJoinPointsFns fns
  let prunedQNames := (inlineJoinPoints roots fns).map fun f => qualified f.name
  decide ((opt.map (·.name)).Nodup) &&
  s.program.functions.all (fun sf => !isProgQName sf.name || prunedQNames.contains sf.name) &&
  s.tables.maps.all (fun m => !isProgQName m.name)

/-- **Type-Free Wrapper-Exempt Driver Gate (`checkJoinPointInlineDriverExcept`):**
requires zero `HasTy`, zero `U32WorldSpec`, zero `checkHelpersSelfContained`, and zero
library-signature allowlist — works unconditionally with `IxVMIO::*`, `Blake3::*`,
`BytesPrim::*`, `KernelPrim::*`, `CodecPrim::*`, and `UInt64::*`. -/
def checkJoinPointInlineDriverExcept (skip : List String) (sPruned : Generic.Source F)
    (roots : List String) (lpOrig : LoweredProgram) : Bool :=
  skip.all (fun nm => !isProgQName nm) &&
  checkJoinPointInlineSideCond lpOrig.program.functions &&
  checkJoinPointPrunedFunctions sPruned roots lpOrig.program.functions &&
  checkJoinPointOnlyPruned sPruned roots lpOrig.program.functions &&
  checkNoDollarCalls sPruned &&
  checkNoCallsTo skip sPruned &&
  checkProgNonGeneric sPruned &&
  checkNoDollarMaps sPruned

/-- Type-free driver gate with `skip := []`. -/
def checkJoinPointInlineDriver (sPruned : Generic.Source F)
    (roots : List String) (lpOrig : LoweredProgram) : Bool :=
  checkJoinPointInlineDriverExcept [] sPruned roots lpOrig

private theorem worldHasFns_of_checkJoinPointPrunedFunctions {s : Generic.Source F}
    {roots : List String} {fns : List Fn}
    (h : checkJoinPointPrunedFunctions s roots fns = true) :
    WorldHasFns s.world (inlineJoinPoints roots fns) := by
  intro f hf
  have hchk := List.all_eq_true.mp h f hf
  obtain ⟨sf, hfind, htp, hparams, hbody⟩ := World.checkFunction_sound hchk
  have hw := worldHasFn_of_findFunction? s (head?_ne_dollar_of_qualified f.name) hfind htp
  rwa [hparams, hbody] at hw

omit [Field F] in
private theorem sourceWorld_prepare_prog_absent {s : Generic.Source F} {nm : String}
    (hnoFn : s.program.sourceFunction? nm = none)
    (hnoMap : s.tables.findMap? nm = none)
    (args : List (SourceValue F)) (res : Types × Environment F Nat × Aiur.Generic.Expr F) :
    s.world.prepare nm args ≠ .ok res := by
  intro hprep
  simp [Source.world, sourceWorld, hnoFn, lookupMap, hnoMap,
    throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hprep

omit [Field F] in
private theorem findFunction?_none_of_all {s : Generic.Source F} {nm : String}
    (hnoDollar : nm.toList.head? ≠ some '$')
    (hall : ∀ sf ∈ s.program.functions, sf.name ≠ nm) :
    s.program.sourceFunction? nm = none := by
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c cs =>
      rw [hl] at hnoDollar
      simp [show c ≠ '$' by simpa using hnoDollar]
  have hnone : s.program.findFunction? nm = none := by
    unfold Aiur.Generic.Program.findFunction?
    rw [List.find?_eq_none]
    intro sf hsf hEq
    exact hall sf hsf (by simpa [beq_iff_eq] using hEq)
  simp [Aiur.Generic.Program.sourceFunction?, hsym, Except.toOption, bind, Option.bind, hnone]

omit [Field F] in
private theorem findMap?_none_of_all {s : Generic.Source F} {nm : String}
    (hall : ∀ m ∈ s.tables.maps, m.name ≠ nm) :
    s.tables.findMap? nm = none := by
  unfold Aiur.Program.findMap?
  rw [List.find?_eq_none]
  intro m hm hEq
  exact hall m hm (by simpa [beq_iff_eq] using hEq)

private theorem head?_ne_dollar_of_isProgQName {nm : String} (h : isProgQName nm = true) :
    nm.toList.head? ≠ some '$' := by
  intro hdol
  unfold isProgQName at h
  cases hl : nm.toList with
  | nil => rw [hl] at hdol; cases hdol
  | cons c cs =>
    rw [hl] at h hdol
    have hc : c = '$' := by simpa using hdol
    subst hc
    simp at h

omit [Field F] in
private theorem onlyPruned_and_noExtraProg_of_check {skip : List String} {s : Generic.Source F}
    {roots : List String} {fns : List Fn}
    (hskipNP : skip.all (fun nm => !isProgQName nm) = true)
    (honly : checkJoinPointOnlyPruned s roots fns = true) :
    (∀ f ∈ inlineJoinPointsFns fns, f ∉ inlineJoinPoints roots fns →
      ∀ args res, (stripBogusProgDollarAndSkip skip s.world).prepare (qualified f.name) args ≠ .ok res) ∧
    (∀ nm args res, isProgQName nm = true →
      (∀ f ∈ inlineJoinPointsFns fns, qualified f.name ≠ nm) →
      (stripBogusProgDollarAndSkip skip s.world).prepare nm args ≠ .ok res) := by
  unfold checkJoinPointOnlyPruned at honly
  dsimp only at honly
  simp only [Bool.and_eq_true, decide_eq_true_eq] at honly
  obtain ⟨⟨hnd, hfnsAll⟩, hmapsAll⟩ := honly
  have hmapsNoProg : ∀ nm, isProgQName nm = true → s.tables.findMap? nm = none := by
    intro nm hprog
    refine findMap?_none_of_all fun m hm heq => ?_
    have h1 := List.all_eq_true.mp hmapsAll m hm
    rw [heq, hprog] at h1
    cases h1
  have hskipFalse : ∀ nm, isProgQName nm = true → skip.contains nm = false := by
    intro nm hprog
    cases hc : skip.contains nm with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      have h1 := List.all_eq_true.mp hskipNP nm hm
      rw [hprog] at h1
      cases h1
  refine ⟨?_, ?_⟩
  · intro f hf hnot args res hprep
    have hns := hskipFalse (qualified f.name) (isProgQName_qualified f.name)
    rw [stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped skip s.world
      (head?_ne_dollar_of_qualified f.name) hns] at hprep
    have hnoFn : s.program.sourceFunction? (qualified f.name) = none := by
      refine findFunction?_none_of_all (head?_ne_dollar_of_qualified f.name) fun sf hsf heq => ?_
      have h1 := List.all_eq_true.mp hfnsAll sf hsf
      rw [heq, isProgQName_qualified] at h1
      simp only [Bool.not_true, Bool.false_or] at h1
      have hmem : qualified f.name ∈ (inlineJoinPoints roots fns).map fun g => qualified g.name :=
        List.contains_iff_mem.mp h1
      obtain ⟨g, hgPruned, hgQ⟩ := List.mem_map.mp hmem
      have hgn : g.name = f.name := by
        unfold qualified Lower.moduleName at hgQ
        exact string_append_left_inj' hgQ
      have hgOpt : g ∈ inlineJoinPointsFns fns := by
        unfold inlineJoinPoints pruneUnreachable at hgPruned
        exact (List.mem_filter.mp hgPruned).1
      have hgf : g = f := by
        clear hprep h1 hmem hgQ hgPruned hfnsAll hmapsAll hmapsNoProg hskipFalse hns
        generalize hL : inlineJoinPointsFns fns = L at hnd hgOpt hf
        clear hL
        induction L with
        | nil => cases hf
        | cons hd tl ih =>
          simp only [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hgOpt with rfl | hgTl <;>
          rcases List.mem_cons.mp hf with rfl | hfTl
          · rfl
          · exact False.elim (hnd.1 (hgn ▸ List.mem_map_of_mem hfTl))
          · exact False.elim (hnd.1 (hgn.symm ▸ List.mem_map_of_mem hgTl))
          · exact ih hnd.2 hgTl hfTl
      exact hnot (hgf ▸ hgPruned)
    exact sourceWorld_prepare_prog_absent hnoFn (hmapsNoProg _ (isProgQName_qualified f.name)) args res hprep
  · intro nm args res hprog hnot hprep
    have hdol := head?_ne_dollar_of_isProgQName hprog
    have hns := hskipFalse nm hprog
    rw [stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped skip s.world hdol hns] at hprep
    have hnoFn : s.program.sourceFunction? nm = none := by
      refine findFunction?_none_of_all hdol fun sf hsf heq => ?_
      have h1 := List.all_eq_true.mp hfnsAll sf hsf
      rw [heq, hprog] at h1
      simp only [Bool.not_true, Bool.false_or] at h1
      have hmem : nm ∈ (inlineJoinPoints roots fns).map fun g => qualified g.name :=
        List.contains_iff_mem.mp h1
      obtain ⟨g, hgPruned, hgQ⟩ := List.mem_map.mp hmem
      have hgOpt : g ∈ inlineJoinPointsFns fns := by
        unfold inlineJoinPoints pruneUnreachable at hgPruned
        exact (List.mem_filter.mp hgPruned).1
      exact hnot g hgOpt hgQ
    exact sourceWorld_prepare_prog_absent hnoFn (hmapsNoProg nm hprog) args res hprep

/-- **Headline Type-Free Depth-Bounded Driver Bridge (`d ↦ 8 * d + 7`):**
lifts ANY `EvalFnN sPruned.world d qnm args h r h'` directly into
`EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions) (8 * d + 7) qnm args h r h'`
from the single computable gate `checkJoinPointInlineDriverExcept skip sPruned roots lpOrig = true`,
with zero `HasTy`, zero `U32WorldSpec`, and zero `checkHelpersSelfContained`. -/
theorem joinPointInline_driver_backward_except_N {skip : List String}
    {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {d : Nat}
    (hdrv : checkJoinPointInlineDriverExcept skip sPruned roots lpOrig = true)
    {qnm : String}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hqns : skip.contains qnm = false)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN sPruned.world d qnm args h r h') :
    EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
      (joinPointInlineDepthBound d) qnm args h r h' := by
  unfold checkJoinPointInlineDriverExcept at hdrv
  simp only [Bool.and_eq_true] at hdrv
  obtain ⟨⟨⟨⟨⟨⟨⟨hskipNP, hchk⟩, hpruned⟩, honly⟩, hndCalls⟩, hnoSkip⟩, hng⟩, hmaps⟩ := hdrv
  have hok0 := checkJoinPointInlineSideCond_sound hchk
  have evClean : EvalFnN (stripBogusProgDollarAndSkip skip sPruned.world) d qnm args h r h' :=
    evalFnN_to_stripBogusProgDollarAndSkip hndCalls hnoSkip hng hmaps hqnd hqns ev
  obtain ⟨hOnlyPruned, hNoExtraProg⟩ := onlyPruned_and_noExtraProg_of_check hskipNP honly
  exact joinPointInline_backward_N
    (wPruned := stripBogusProgDollarAndSkip skip sPruned.world)
    (wOrig := unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
    hok0
    ((sameAuxWorld_stripBogusProgDollarAndSkip skip sPruned.world).trans
      (sameAuxWorld_unfusedWorldExcept skip sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollarAndSkip_worldHasFns sPruned.world hskipNP
      (worldHasFns_of_checkJoinPointPrunedFunctions hpruned))
    hOnlyPruned
    hNoExtraProg
    (overlayWorld_hasFns (stripProgAndSkipWorld skip sPruned.world) hok0.nodup)
    (overlayWorld_providesFns (stripProgAndSkipWorld skip sPruned.world) hok0.nodup)
    (fun m a hm => stripBogusProgDollarAndSkip_prepare_nonProg skip sPruned.world lpOrig.program.functions hm a)
    evClean

/-- Unbounded `EvalFn` driver corollary (`skip`-exempt). -/
theorem joinPointInline_driver_backward_except {skip : List String}
    {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram}
    (hdrv : checkJoinPointInlineDriverExcept skip sPruned roots lpOrig = true)
    {qnm : String}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hqns : skip.contains qnm = false)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn sPruned.world qnm args h r h') :
    EvalFn (unfusedWorldExcept skip sPruned.world lpOrig.program.functions) qnm args h r h' := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact (joinPointInline_driver_backward_except_N hdrv hqnd hqns evN).toEvalFn

/-- Depth-bounded driver bridge for `skip = []`. -/
theorem joinPointInline_driver_backward_N {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {d : Nat}
    (hdrv : checkJoinPointInlineDriver sPruned roots lpOrig = true)
    {qnm : String} (hqnd : qnm.toList.head? ≠ some '$')
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN sPruned.world d qnm args h r h') :
    EvalFnN (unfusedWorldExcept [] sPruned.world lpOrig.program.functions)
      (joinPointInlineDepthBound d) qnm args h r h' :=
  joinPointInline_driver_backward_except_N hdrv hqnd rfl ev

end DriverBridge

/-! ## Section 6: Compile-Time Goldilocks Non-Vacuity Witness & Axiom Pins -/

section NonVacuityAndAxioms

private def demoIxVMReadTag (F : Type) : Aiur.Generic.Function F :=
  { name := "IxVMIO::read_tag"
    params := [("ch", .field), ("key", .array .field 32)]
    result := .field
    body := .var "ch" }

private def demoBlake3Hash (F : Type) : Aiur.Generic.Function F :=
  { name := "Blake3::hash_words"
    params := [("w", .field)]
    result := .field
    body := .var "w" }

private def demoVerifyClaim (F : Type) : Aiur.Generic.Function F :=
  { name := "IxVM::verify_claim"
    params := [("ch", .field), ("key", .array .field 32)]
    result := .field
    body := .call "Prog::f0" (some []) [.var "ch", .var "key"] }

private def demoJp2 : Fn :=
  { name := "j0_2"
    params := [("t", .field)]
    result := .field
    body := .call "Blake3::hash_words" (some []) [.var "t"] }

private def demoJp1 : Fn :=
  { name := "j0_1"
    params := [("ch", .field), ("key", .array .field 32)]
    result := .field
    body :=
      .letValue (.bind "tag") (.call "IxVMIO::read_tag" (some []) [.var "ch", .var "key"])
        (.call "j0_2" (some []) [.var "tag"]) }

private def demoEntry : Fn :=
  { name := "f0"
    params := [("ch", .field), ("key", .array .field 32)]
    result := .field
    body := .call "j0_1" (some []) [.var "ch", .var "key"] }

private def demoOrigFns : List Fn := [demoEntry, demoJp1, demoJp2]

private def demoPrunedFns : List Fn := inlineJoinPoints ["f0"] demoOrigFns

private def demoLpOrig : LoweredProgram :=
  { program := { enums := [], functions := demoOrigFns }
    cert := default
    tier := .none
    exportReps := []
    demand := {} }

private def demoSource (F : Type) [Field F] [DecidableEq F] : Generic.Source F :=
  let progFns : List (Aiur.Generic.Function F) :=
    demoPrunedFns.map fun f =>
      { name := qualified f.name
        typeParams := f.typeParams
        params := f.params
        result := f.result
        body := qualifyExprF F f.body
        isInline := f.isInline }
  { program :=
      { enums := []
        functions := [demoIxVMReadTag F,
                      demoBlake3Hash F,
                      demoVerifyClaim F] ++ progFns }
    tables := { functions := [] }
    tablesChecked := rfl }

-- Both `j0_1` and `j0_2` (which call `IxVMIO::read_tag` and `Blake3::hash_words`) are collapsed
-- into `f0` and pruned, leaving only 1 `Prog::` function, while static `checkInlineFuseSideCond`
-- rejects the same program.
#guard demoPrunedFns.length == 1
#guard !InlineFuseProof.checkInlineFuseSideCond [] demoOrigFns
#guard checkJoinPointInlineDriverExcept ["IxVM::verify_claim"] (demoSource U32.Goldilocks.F) ["f0"] demoLpOrig

/--
info: 'IxCC.AiurBackend.JoinPointInlineProof.evalExprN_inlineCallsM_untyped_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms evalExprN_inlineCallsM_untyped_backward

/--
info: 'IxCC.AiurBackend.JoinPointInlineProof.joinPointInline_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joinPointInline_backward_N

/--
info: 'IxCC.AiurBackend.JoinPointInlineProof.joinPointInline_driver_backward_except_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms joinPointInline_driver_backward_except_N

end NonVacuityAndAxioms

end IxCC.AiurBackend.JoinPointInlineProof
