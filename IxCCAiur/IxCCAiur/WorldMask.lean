import IxCCAiur.InlineFusePreds
import IxCCAiur.TypedWorld
import Aiur.Generic.SymbolFacts

set_option linter.unusedTactic false
set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseDriverBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN EvalExitN EvalArgsExitN
   evalExprN_literal_inv evalExprN_var_inv evalExprN_let_bind_inv evalExprN_call_inv)
open IxCC.AiurBackend.World
open IxCC.AiurBackend.InlineFuse
open IxCC.AiurBackend.InlineFuseProof

/-! ## Section 1: Closed-Callset Predicates and Generic World Transfer -/

section ClosedTransfer

variable {F : Type}

mutual

/-- Every syntactic `.call name ts _` inside `e` satisfies `P (instanceName types name ts)`. -/
def exprCallsSatisfy (P : String → Prop) (types : Types) : Aiur.Generic.Expr F → Prop
  | .literal _ | .var _ | .global _ _ => True
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprListCallsSatisfy P types xs
  | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _
  | .store v | .load v | .hint _ v _ | .neg v | .control _ v => exprCallsSatisfy P types v
  | .letValue _ v b => exprCallsSatisfy P types v ∧ exprCallsSatisfy P types b
  | .binary _ l r => exprCallsSatisfy P types l ∧ exprCallsSatisfy P types r
  | .call name ts xs => P (instanceName types name ts) ∧ exprListCallsSatisfy P types xs
  | .matchValue s arms => exprCallsSatisfy P types s ∧ exprArmsCallsSatisfy P types arms

def exprListCallsSatisfy (P : String → Prop) (types : Types) : List (Aiur.Generic.Expr F) → Prop
  | [] => True
  | x :: xs => exprCallsSatisfy P types x ∧ exprListCallsSatisfy P types xs

def exprArmsCallsSatisfy (P : String → Prop) (types : Types) :
    List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F) → Prop
  | [] => True
  | (_, b) :: rest => exprCallsSatisfy P types b ∧ exprArmsCallsSatisfy P types rest

end

theorem exprListCallsSatisfy_iff {P : String → Prop} {types : Types}
    {es : List (Aiur.Generic.Expr F)} :
    exprListCallsSatisfy P types es ↔ ∀ e ∈ es, exprCallsSatisfy P types e := by
  induction es with
  | nil => simp [exprListCallsSatisfy]
  | cons x xs ih => simp [exprListCallsSatisfy, ih]

mutual

private theorem exprCallsSatisfy_true (types : Types) :
    ∀ (e : Aiur.Generic.Expr F), exprCallsSatisfy (fun _ => True) types e
  | .literal _ | .var _ | .global _ _ => trivial
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprListCallsSatisfy_true types xs
  | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _
  | .store v | .load v | .hint _ v _ | .neg v | .control _ v => exprCallsSatisfy_true types v
  | .letValue _ v b => ⟨exprCallsSatisfy_true types v, exprCallsSatisfy_true types b⟩
  | .binary _ l r => ⟨exprCallsSatisfy_true types l, exprCallsSatisfy_true types r⟩
  | .call _ _ xs => ⟨trivial, exprListCallsSatisfy_true types xs⟩
  | .matchValue s arms => ⟨exprCallsSatisfy_true types s, exprArmsCallsSatisfy_true types arms⟩
termination_by e => sizeOf e

private theorem exprListCallsSatisfy_true (types : Types) :
    ∀ (xs : List (Aiur.Generic.Expr F)), exprListCallsSatisfy (fun _ => True) types xs
  | [] => trivial
  | x :: xs => ⟨exprCallsSatisfy_true types x, exprListCallsSatisfy_true types xs⟩
termination_by xs => sizeOf xs

private theorem exprArmsCallsSatisfy_true (types : Types) :
    ∀ (arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)),
      exprArmsCallsSatisfy (fun _ => True) types arms
  | [] => trivial
  | (_, b) :: rest => ⟨exprCallsSatisfy_true types b, exprArmsCallsSatisfy_true types rest⟩
termination_by arms => sizeOf arms

end

mutual

theorem exprCallsSatisfy_mono {P Q : String → Prop} {types : Types}
    (himp : ∀ x, P x → Q x) :
    ∀ {e : Aiur.Generic.Expr F}, exprCallsSatisfy P types e → exprCallsSatisfy Q types e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h => exprListCallsSatisfy_mono himp h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsSatisfy_mono himp (e := v) h
  | .letValue _ _ _, h => ⟨exprCallsSatisfy_mono himp h.1, exprCallsSatisfy_mono himp h.2⟩
  | .binary _ _ _, h => ⟨exprCallsSatisfy_mono himp h.1, exprCallsSatisfy_mono himp h.2⟩
  | .call _ _ _, h => ⟨himp _ h.1, exprListCallsSatisfy_mono himp h.2⟩
  | .matchValue _ _, h => ⟨exprCallsSatisfy_mono himp h.1, exprArmsCallsSatisfy_mono himp h.2⟩
termination_by e _ => sizeOf e

theorem exprListCallsSatisfy_mono {P Q : String → Prop} {types : Types}
    (himp : ∀ x, P x → Q x) :
    ∀ {xs : List (Aiur.Generic.Expr F)},
      exprListCallsSatisfy P types xs → exprListCallsSatisfy Q types xs
  | [], _ => trivial
  | _ :: _, h => ⟨exprCallsSatisfy_mono himp h.1, exprListCallsSatisfy_mono himp h.2⟩
termination_by xs _ => sizeOf xs

theorem exprArmsCallsSatisfy_mono {P Q : String → Prop} {types : Types}
    (himp : ∀ x, P x → Q x) :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      exprArmsCallsSatisfy P types arms → exprArmsCallsSatisfy Q types arms
  | [], _ => trivial
  | (_, _) :: _, h => ⟨exprCallsSatisfy_mono himp h.1, exprArmsCallsSatisfy_mono himp h.2⟩
termination_by arms _ => sizeOf arms

end

theorem exprCallsSatisfy_of_mem_arms {P : String → Prop} {types : Types}
    {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    (h : exprArmsCallsSatisfy P types arms) {pat : Aiur.Generic.Pattern F}
    {body : Aiur.Generic.Expr F} (hm : (pat, body) ∈ arms) :
    exprCallsSatisfy P types body := by
  induction arms with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨_, _⟩
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq; exact h.1
    · exact ih h.2 htl

theorem selectArm_mem [DecidableEq F] {world : World F} {types : Types} {h : Heap F}
    {v : SourceValue F} {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {bindings : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hs : SourceSemantics.selectArm world types h v arms = .ok (some (bindings, body))) :
    ∃ pat, (pat, body) ∈ arms := by
  induction arms with
  | nil => simp [SourceSemantics.selectArm] at hs
  | cons hd tl ih =>
    rcases hd with ⟨pat, _⟩
    simp only [SourceSemantics.selectArm, bind, Except.bind] at hs
    cases hm : world.matchPattern types h pat v with
    | error _ => rw [hm] at hs; cases hs
    | ok res =>
      rw [hm] at hs
      cases res with
      | some _ =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨_, rfl⟩ := hs
        exact ⟨pat, List.mem_cons_self⟩
      | none =>
        obtain ⟨p, hp⟩ := ih hs
        exact ⟨p, List.mem_cons_of_mem _ hp⟩

theorem exprCallsSatisfy_constantExpr (P : String → Prop) (types : Types) :
    ∀ (c : Constant F), exprCallsSatisfy P types (Generic.constantExpr c)
  | .field _ => by simp [Generic.constantExpr, exprCallsSatisfy]
  | .tuple xs => by
    simp only [Generic.constantExpr, exprCallsSatisfy, exprListCallsSatisfy_iff, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    have : sizeOf y < sizeOf (Value.tuple xs) := by
      have := List.sizeOf_lt_of_mem hy
      simp [Value.tuple.sizeOf_spec]; omega
    exact exprCallsSatisfy_constantExpr P types y
  | .construct en cn xs => by
    simp only [Generic.constantExpr, exprCallsSatisfy, exprListCallsSatisfy_iff, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    have : sizeOf y < sizeOf (Value.construct en cn xs) := by
      have := List.sizeOf_lt_of_mem hy
      simp [Value.construct.sizeOf_spec]; omega
    exact exprCallsSatisfy_constantExpr P types y
  | .ptr _ a => Empty.elim a
termination_by c => sizeOf c

private theorem mapM_ok_forall {α β ε : Type} {f : α → Except ε β} {Q : β → Prop}
    {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys)
    (hf : ∀ x ∈ xs, ∀ y, f x = .ok y → Q y) :
    ∀ y ∈ ys, Q y := by
  induction xs generalizing ys with
  | nil =>
    simp [List.mapM, List.mapM.loop, pure, Except.pure] at h
    subst h
    intro y hy
    cases hy
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    cases hx : f x with
    | error _ => rw [hx] at h; cases h
    | ok y0 =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | error _ => rw [hxs] at h; cases h
      | ok ys0 =>
        rw [hxs] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hf x List.mem_cons_self y hx
        · exact ih hxs (fun a ha => hf a (List.mem_cons_of_mem _ ha)) y hy'

theorem exprCallsSatisfy_toExpr (P : String → Prop) (types : Types) :
    ∀ (pat : Aiur.Generic.Pattern F) (e : Aiur.Generic.Expr F),
      Consts.toExpr pat = .ok e → exprCallsSatisfy P types e
  | .literal _, _, h => by simp [Consts.toExpr, pure, Except.pure] at h; subst h; trivial
  | .global _ _, _, h => by simp [Consts.toExpr, pure, Except.pure] at h; subst h; trivial
  | .wildcard, _, h | .bind _, _, h | .orElse .., _, h => by
    simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
  | .load p, _, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hp : Consts.toExpr p with
    | error _ => rw [hp] at h; cases h
    | ok ep =>
      rw [hp] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact exprCallsSatisfy_toExpr P types p ep hp
  | .repeat p _, _, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hp : Consts.toExpr p with
    | error _ => rw [hp] at h; cases h
    | ok ep =>
      rw [hp] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact exprCallsSatisfy_toExpr P types p ep hp
  | .tuple ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [exprCallsSatisfy, exprListCallsSatisfy_iff]
      exact mapM_ok_forall hm fun p hp ep hep =>
        have : sizeOf p < sizeOf (Aiur.Generic.Pattern.tuple ps) := by
          have := List.sizeOf_lt_of_mem hp
          simp [Aiur.Generic.Pattern.tuple.sizeOf_spec]; omega
        exprCallsSatisfy_toExpr P types p ep hep
  | .array ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [exprCallsSatisfy, exprListCallsSatisfy_iff]
      exact mapM_ok_forall hm fun p hp ep hep =>
        have : sizeOf p < sizeOf (Aiur.Generic.Pattern.array ps) := by
          have := List.sizeOf_lt_of_mem hp
          simp [Aiur.Generic.Pattern.array.sizeOf_spec]; omega
        exprCallsSatisfy_toExpr P types p ep hep
  | .record head ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [exprCallsSatisfy, exprListCallsSatisfy_iff]
      exact mapM_ok_forall hm fun p hp ep hep =>
        have : sizeOf p < sizeOf (Aiur.Generic.Pattern.record head ps) := by
          have := List.sizeOf_lt_of_mem hp
          simp [Aiur.Generic.Pattern.record.sizeOf_spec]; omega
        exprCallsSatisfy_toExpr P types p ep hep
  | .constructAs params t c ps, _, h => by
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => rw [hm] at h; cases h
    | ok es =>
      rw [hm] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [exprCallsSatisfy, exprListCallsSatisfy_iff]
      exact mapM_ok_forall hm fun p hp ep hep =>
        have : sizeOf p < sizeOf (Aiur.Generic.Pattern.constructAs params t c ps) := by
          have := List.sizeOf_lt_of_mem hp
          simp [Aiur.Generic.Pattern.constructAs.sizeOf_spec]; omega
        exprCallsSatisfy_toExpr P types p ep hep
  | .construct t c ps, _, h => by
    cases t with
    | named n ts =>
      simp only [Consts.toExpr, bind, Except.bind] at h
      cases hm : ps.mapM Consts.toExpr with
      | error _ => rw [hm] at h; cases h
      | ok es =>
        rw [hm] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [exprCallsSatisfy, exprListCallsSatisfy_iff]
        exact mapM_ok_forall hm fun p hp ep hep =>
          have : sizeOf p < sizeOf (Aiur.Generic.Pattern.construct (.named n ts) c ps) := by
            have := List.sizeOf_lt_of_mem hp
            simp [Aiur.Generic.Pattern.construct.sizeOf_spec]; omega
          exprCallsSatisfy_toExpr P types p ep hep
    | field | tuple _ | array _ _ | ptr _ | param _ =>
      simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
termination_by pat => sizeOf pat

section EvalTransfer

variable [Field F] [DecidableEq F]

mutual

theorem evalExpr_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {r : SourceValue F},
      exprCallsSatisfy P types e →
      EvalExpr w1 types locals e h r h' → EvalExpr w2 types locals e h r h'
  | _, _, _, _, _, _, hc, .block b =>
    .block (evalExpr_transfer_closed haux hprep hclosed hc b)
  | _, _, _, _, _, _, hc, .blockExit b =>
    .blockExit (evalExit_transfer_closed haux hprep hclosed hc b)
  | _, _, _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, _, _, .var hl => .var hl
  | _, _, _, _, _, _, _, .global hl hi v =>
    .global (by rw [← haux.constant_eq]; exact hl) hi
      (evalExpr_transfer_closed haux hprep hclosed
        (exprCallsSatisfy_toExpr P [] _ _ hi) v)
  | _, _, _, _, _, _, hc, .tuple xs =>
    .tuple (evalArgs_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, hc, .array xs =>
    .array (evalArgs_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, hc, .repeat v =>
    .repeat (evalExpr_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, hc, .index v hp =>
    .index (evalExpr_transfer_closed haux hprep hclosed hc v) hp
  | _, _, _, _, _, _, hc, .slice v hs =>
    .slice (evalExpr_transfer_closed haux hprep hclosed hc v) hs
  | _, _, _, _, _, _, hc, .builtin xs ha =>
    .builtin (evalArgs_transfer_closed haux hprep hclosed hc xs) ha
  | _, _, _, _, _, _, hc, .update xs ha =>
    .update (evalArgs_transfer_closed haux hprep hclosed hc xs) ha
  | _, _, _, _, _, _, hc, .record xs =>
    .record (evalArgs_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, hc, .member v hp =>
    .member (evalExpr_transfer_closed haux hprep hclosed hc v) hp
  | _, _, _, _, _, _, hc, .construct xs =>
    .construct (evalArgs_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, hc, .constructAs xs =>
    .constructAs (evalArgs_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, hc, .project v hp =>
    .project (evalExpr_transfer_closed haux hprep hclosed hc v) hp
  | _, _, _, _, _, _, hc, .letValue v hm b =>
    .letValue (evalExpr_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.matchPattern_eq]; exact hm)
      (evalExpr_transfer_closed haux hprep hclosed hc.2 b)
  | _, _, _, _, _, _, hc, .store v =>
    .store (evalExpr_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, hc, .load v hl =>
    .load (evalExpr_transfer_closed haux hprep hclosed hc v) hl
  | _, _, .hint _ keyExpr _, _, _, _, hc, .hint k ht =>
    .hint (evalExpr_transfer_closed (e := keyExpr) haux hprep hclosed hc k)
      (by rw [← haux.typed_eq]; exact ht)
  | _, _, _, _, _, _, hc, .neg v hop =>
    .neg (evalExpr_transfer_closed haux hprep hclosed hc v) hop
  | _, _, _, _, _, _, hc, .binary l r hop =>
    .binary (evalExpr_transfer_closed haux hprep hclosed hc.1 l)
      (evalExpr_transfer_closed haux hprep hclosed hc.2 r) hop
  | _, _, _, _, _, _, hc, .call xs cal =>
    .call (evalArgs_transfer_closed haux hprep hclosed hc.2 xs)
      (evalFn_transfer_closed haux hprep hclosed hc.1 cal)
  | _, _, _, _, _, _, hc, .matchValue v hs b =>
    let ⟨_, hmem⟩ := selectArm_mem hs
    .matchValue (evalExpr_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.selectArm_eq]; exact hs)
      (evalExpr_transfer_closed haux hprep hclosed
        (exprCallsSatisfy_of_mem_arms hc.2 hmem) b)

theorem evalArgs_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {vs : List (SourceValue F)},
      exprListCallsSatisfy P types es →
      EvalArgs w1 types locals es h vs h' → EvalArgs w2 types locals es h vs h'
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, hc, .cons hd tl =>
    .cons (evalExpr_transfer_closed haux hprep hclosed hc.1 hd)
      (evalArgs_transfer_closed haux hprep hclosed hc.2 tl)

theorem evalFn_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F},
      P nm → EvalFn w1 nm args h r h' → EvalFn w2 nm args h r h'
  | nm, args, _, _, _, hP, .intro hp b =>
    .intro (hprep nm args _ hP hp)
      (evalExpr_transfer_closed haux hprep hclosed (hclosed nm args _ _ _ hP hp) b)
  | nm, args, _, _, _, hP, .returned hp b =>
    .returned (hprep nm args _ hP hp)
      (evalExit_transfer_closed haux hprep hclosed (hclosed nm args _ _ _ hP hp) b)

theorem evalExit_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      exprCallsSatisfy P types e →
      EvalExit w1 types locals e h t r h' → EvalExit w2 types locals e h t r h'
  | _, _, _, _, _, _, _, hc, .exit v =>
    .exit (evalExpr_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .exitPayload v =>
    .exitPayload (evalExit_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .fromBlock hd b =>
    .fromBlock hd (evalExit_transfer_closed haux hprep hclosed hc b)
  | _, _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    .fromGlobal (by rw [← haux.constant_eq]; exact hl) hi
      (evalExit_transfer_closed haux hprep hclosed
        (exprCallsSatisfy_toExpr P [] _ _ hi) v)
  | _, _, _, _, _, _, _, hc, .fromTuple xs =>
    .fromTuple (evalArgsExit_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .fromArray xs =>
    .fromArray (evalArgsExit_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .fromRepeat v =>
    .fromRepeat (evalExit_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .fromIndex v =>
    .fromIndex (evalExit_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .fromSlice v =>
    .fromSlice (evalExit_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .fromBuiltin xs =>
    .fromBuiltin (evalArgsExit_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .fromUpdate xs =>
    .fromUpdate (evalArgsExit_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .fromRecord xs =>
    .fromRecord (evalArgsExit_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .fromMember v =>
    .fromMember (evalExit_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .fromConstruct xs =>
    .fromConstruct (evalArgsExit_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .fromConstructAs xs =>
    .fromConstructAs (evalArgsExit_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .fromProject v =>
    .fromProject (evalExit_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .fromLetValue v =>
    .fromLetValue (evalExit_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, hc, .letBody v hm b =>
    .letBody (evalExpr_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.matchPattern_eq]; exact hm)
      (evalExit_transfer_closed haux hprep hclosed hc.2 b)
  | _, _, _, _, _, _, _, hc, .fromStore v =>
    .fromStore (evalExit_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .fromLoad v =>
    .fromLoad (evalExit_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .fromHint v =>
    .fromHint (evalExit_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .fromNeg v =>
    .fromNeg (evalExit_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .binaryLeft v =>
    .binaryLeft (evalExit_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, hc, .binaryRight l r =>
    .binaryRight (evalExpr_transfer_closed haux hprep hclosed hc.1 l)
      (evalExit_transfer_closed haux hprep hclosed hc.2 r)
  | _, _, _, _, _, _, _, hc, .fromCall xs =>
    .fromCall (evalArgsExit_transfer_closed haux hprep hclosed hc.2 xs)
  | _, _, _, _, _, _, _, hc, .fromMatchValue v =>
    .fromMatchValue (evalExit_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, hc, .matchBody v hs b =>
    let ⟨_, hmem⟩ := selectArm_mem hs
    .matchBody (evalExpr_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.selectArm_eq]; exact hs)
      (evalExit_transfer_closed haux hprep hclosed
        (exprCallsSatisfy_of_mem_arms hc.2 hmem) b)

theorem evalArgsExit_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      exprListCallsSatisfy P types es →
      EvalArgsExit w1 types locals es h t r h' → EvalArgsExit w2 types locals es h t r h'
  | _, _, _, _, _, _, _, hc, .head v =>
    .head (evalExit_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, hc, .tail hd tl =>
    .tail (evalExpr_transfer_closed haux hprep hclosed hc.1 hd)
      (evalArgsExit_transfer_closed haux hprep hclosed hc.2 tl)

end

/-! ### Exact-Depth Closed-Callset Transfer and `WorldSub` Transfer (`EvalFnN`) -/

mutual

theorem evalExprN_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {r : SourceValue F},
      exprCallsSatisfy P types e →
      EvalExprN w1 d types locals e h r h' → EvalExprN w2 d types locals e h r h'
  | _, _, _, _, _, _, _, hc, .block b =>
    .block (evalExprN_transfer_closed haux hprep hclosed hc b)
  | _, _, _, _, _, _, _, hc, .blockExit b =>
    .blockExit (evalExitN_transfer_closed haux hprep hclosed hc b)
  | _, _, _, _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, _, _, _, .var hl => .var hl
  | _, _, _, _, _, _, _, _, .global hl hi v =>
    .global (by rw [← haux.constant_eq]; exact hl) hi
      (evalExprN_transfer_closed haux hprep hclosed
        (exprCallsSatisfy_toExpr P [] _ _ hi) v)
  | _, _, _, _, _, _, _, hc, .tuple xs =>
    .tuple (evalArgsN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .array xs =>
    .array (evalArgsN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .repeat v =>
    .repeat (evalExprN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .index v hp =>
    .index (evalExprN_transfer_closed haux hprep hclosed hc v) hp
  | _, _, _, _, _, _, _, hc, .slice v hs =>
    .slice (evalExprN_transfer_closed haux hprep hclosed hc v) hs
  | _, _, _, _, _, _, _, hc, .builtin xs ha =>
    .builtin (evalArgsN_transfer_closed haux hprep hclosed hc xs) ha
  | _, _, _, _, _, _, _, hc, .update xs ha =>
    .update (evalArgsN_transfer_closed haux hprep hclosed hc xs) ha
  | _, _, _, _, _, _, _, hc, .record xs =>
    .record (evalArgsN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .member v hp =>
    .member (evalExprN_transfer_closed haux hprep hclosed hc v) hp
  | _, _, _, _, _, _, _, hc, .construct xs =>
    .construct (evalArgsN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .constructAs xs =>
    .constructAs (evalArgsN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, hc, .project v hp =>
    .project (evalExprN_transfer_closed haux hprep hclosed hc v) hp
  | _, _, _, _, _, _, _, hc, .letValue v hm b =>
    .letValue (evalExprN_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.matchPattern_eq]; exact hm)
      (evalExprN_transfer_closed haux hprep hclosed hc.2 b)
  | _, _, _, _, _, _, _, hc, .store v =>
    .store (evalExprN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, hc, .load v hl =>
    .load (evalExprN_transfer_closed haux hprep hclosed hc v) hl
  | _, _, _, .hint _ keyExpr _, _, _, _, hc, .hint k ht =>
    .hint (evalExprN_transfer_closed (e := keyExpr) haux hprep hclosed hc k)
      (by rw [← haux.typed_eq]; exact ht)
  | _, _, _, _, _, _, _, hc, .neg v hop =>
    .neg (evalExprN_transfer_closed haux hprep hclosed hc v) hop
  | _, _, _, _, _, _, _, hc, .binary l r hop =>
    .binary (evalExprN_transfer_closed haux hprep hclosed hc.1 l)
      (evalExprN_transfer_closed haux hprep hclosed hc.2 r) hop
  | _, _, _, _, _, _, _, hc, .call hlt xs cal =>
    .call hlt (evalArgsN_transfer_closed haux hprep hclosed hc.2 xs)
      (evalFnN_transfer_closed haux hprep hclosed hc.1 cal)
  | _, _, _, _, _, _, _, hc, .matchValue v hs b =>
    let ⟨_, hmem⟩ := selectArm_mem hs
    .matchValue (evalExprN_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.selectArm_eq]; exact hs)
      (evalExprN_transfer_closed haux hprep hclosed
        (exprCallsSatisfy_of_mem_arms hc.2 hmem) b)

theorem evalArgsN_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {vs : List (SourceValue F)},
      exprListCallsSatisfy P types es →
      EvalArgsN w1 d types locals es h vs h' → EvalArgsN w2 d types locals es h vs h'
  | _, _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, hc, .cons hd tl =>
    .cons (evalExprN_transfer_closed haux hprep hclosed hc.1 hd)
      (evalArgsN_transfer_closed haux hprep hclosed hc.2 tl)

theorem evalFnN_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F},
      P nm → EvalFnN w1 d nm args h r h' → EvalFnN w2 d nm args h r h'
  | _, nm, args, _, _, _, hP, .intro hp b =>
    .intro (hprep nm args _ hP hp)
      (evalExprN_transfer_closed haux hprep hclosed (hclosed nm args _ _ _ hP hp) b)
  | _, nm, args, _, _, _, hP, .returned hp b =>
    .returned (hprep nm args _ hP hp)
      (evalExitN_transfer_closed haux hprep hclosed (hclosed nm args _ _ _ hP hp) b)

theorem evalExitN_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {e : Aiur.Generic.Expr F}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      exprCallsSatisfy P types e →
      EvalExitN w1 d types locals e h t r h' → EvalExitN w2 d types locals e h t r h'
  | _, _, _, _, _, _, _, _, hc, .exit v =>
    .exit (evalExprN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .exitPayload v =>
    .exitPayload (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromBlock hd b =>
    .fromBlock hd (evalExitN_transfer_closed haux hprep hclosed hc b)
  | _, _, _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    .fromGlobal (by rw [← haux.constant_eq]; exact hl) hi
      (evalExitN_transfer_closed haux hprep hclosed
        (exprCallsSatisfy_toExpr P [] _ _ hi) v)
  | _, _, _, _, _, _, _, _, hc, .fromTuple xs =>
    .fromTuple (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromArray xs =>
    .fromArray (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromRepeat v =>
    .fromRepeat (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromIndex v =>
    .fromIndex (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromSlice v =>
    .fromSlice (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromBuiltin xs =>
    .fromBuiltin (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromUpdate xs =>
    .fromUpdate (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromRecord xs =>
    .fromRecord (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromMember v =>
    .fromMember (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromConstruct xs =>
    .fromConstruct (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromConstructAs xs =>
    .fromConstructAs (evalArgsExitN_transfer_closed haux hprep hclosed hc xs)
  | _, _, _, _, _, _, _, _, hc, .fromProject v =>
    .fromProject (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromLetValue v =>
    .fromLetValue (evalExitN_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, _, hc, .letBody v hm b =>
    .letBody (evalExprN_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.matchPattern_eq]; exact hm)
      (evalExitN_transfer_closed haux hprep hclosed hc.2 b)
  | _, _, _, _, _, _, _, _, hc, .fromStore v =>
    .fromStore (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromLoad v =>
    .fromLoad (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromHint v =>
    .fromHint (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .fromNeg v =>
    .fromNeg (evalExitN_transfer_closed haux hprep hclosed hc v)
  | _, _, _, _, _, _, _, _, hc, .binaryLeft v =>
    .binaryLeft (evalExitN_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, _, hc, .binaryRight l r =>
    .binaryRight (evalExprN_transfer_closed haux hprep hclosed hc.1 l)
      (evalExitN_transfer_closed haux hprep hclosed hc.2 r)
  | _, _, _, _, _, _, _, _, hc, .fromCall xs =>
    .fromCall (evalArgsExitN_transfer_closed haux hprep hclosed hc.2 xs)
  | _, _, _, _, _, _, _, _, hc, .fromMatchValue v =>
    .fromMatchValue (evalExitN_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, _, hc, .matchBody v hs b =>
    let ⟨_, hmem⟩ := selectArm_mem hs
    .matchBody (evalExprN_transfer_closed haux hprep hclosed hc.1 v)
      (by rw [← haux.selectArm_eq]; exact hs)
      (evalExitN_transfer_closed haux hprep hclosed
        (exprCallsSatisfy_of_mem_arms hc.2 hmem) b)

theorem evalArgsExitN_transfer_closed {w1 w2 : World F} {P : String → Prop}
    (haux : SameAuxWorld w1 w2)
    (hprep : ∀ m a res, P m → w1.prepare m a = .ok res → w2.prepare m a = .ok res)
    (hclosed : ∀ m a ts locs body, P m → w1.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy P ts body) :
    ∀ {d : Nat} {types : Types} {locals : Environment F Nat} {es : List (Aiur.Generic.Expr F)}
      {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      exprListCallsSatisfy P types es →
      EvalArgsExitN w1 d types locals es h t r h' → EvalArgsExitN w2 d types locals es h t r h'
  | _, _, _, _, _, _, _, _, hc, .head v =>
    .head (evalExitN_transfer_closed haux hprep hclosed hc.1 v)
  | _, _, _, _, _, _, _, _, hc, .tail hd tl =>
    .tail (evalExprN_transfer_closed haux hprep hclosed hc.1 hd)
      (evalArgsExitN_transfer_closed haux hprep hclosed hc.2 tl)

end

/-- Exact-depth `WorldSub` transfer for `EvalFnN`. -/
theorem evalFnN_of_worldSub {w1 w2 : World F} (hsub : WorldSub w1 w2)
    {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN w1 d nm args h r h') :
    EvalFnN w2 d nm args h r h' :=
  evalFnN_transfer_closed (P := fun _ => True) hsub.aux
    (fun m a res _ hp => hsub.prepare_sub m a res hp)
    (fun _ _ ts _ body _ _ => exprCallsSatisfy_true ts body) trivial ev

/-- Exact-depth `pruneUnreachable` overlay backward simulation. -/
theorem pruneUnreachable_overlay_backward_N {wPruned : World F}
    {roots : List String} {fns : List Fn}
    (hnd : (fns.map (·.name)).Nodup)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots fns))
    (hOnlyPruned : ∀ f ∈ fns, f ∉ pruneUnreachable roots fns →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    {d : Nat} {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN wPruned d nm args h r h') :
    EvalFnN (overlayWorld wPruned fns) d nm args h r h' := by
  have hsub : WorldSub wPruned (overlayWorld wPruned fns) := by
    refine pruneUnreachable_worldSub (sameAuxWorld_overlayWorld wPruned fns).symm
      hPrunedHas (overlayWorld_providesFns wPruned hnd) ?_
    intro nm' args' res hnot hprep
    have hnotFns : ∀ f ∈ fns, qualified f.name ≠ nm' := by
      intro f hf heq
      subst heq
      have hnotMem : f ∉ pruneUnreachable roots fns := fun hm => hnot f hm rfl
      exact hOnlyPruned f hf hnotMem args' res hprep
    rw [overlayWorld_prepare_other wPruned fns hnotFns]
    exact hprep
  exact evalFnN_of_worldSub hsub ev

end EvalTransfer

/-! ### Boolean Call-Name Predicates on `Aiur.Generic.Expr` -/

mutual

/-- Check that every syntactic `.call name _ _` in `e` satisfies `p name = true`. -/
def exprCallsBool {α : Type} (p : String → Bool) : Aiur.Generic.Expr α → Bool
  | .literal _ | .var _ | .global _ _ => true
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprListCallsBool p xs
  | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _
  | .store v | .load v | .hint _ v _ | .neg v | .control _ v => exprCallsBool p v
  | .letValue _ v b => exprCallsBool p v && exprCallsBool p b
  | .binary _ l r => exprCallsBool p l && exprCallsBool p r
  | .call name _ xs => p name && exprListCallsBool p xs
  | .matchValue s arms => exprCallsBool p s && exprArmsCallsBool p arms

def exprListCallsBool {α : Type} (p : String → Bool) : List (Aiur.Generic.Expr α) → Bool
  | [] => true
  | x :: xs => exprCallsBool p x && exprListCallsBool p xs

def exprArmsCallsBool {α : Type} (p : String → Bool) :
    List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α) → Bool
  | [] => true
  | (_, b) :: rest => exprCallsBool p b && exprArmsCallsBool p rest

end

mutual

theorem exprCallsBool_map {α β : Type} (p : String → Bool) (f : α → β) :
    ∀ (e : Aiur.Generic.Expr α), exprCallsBool p (e.map f) = exprCallsBool p e
  | .literal _ | .var _ | .global _ _ => by simp [Aiur.Generic.Expr.map, exprCallsBool]
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => by
    simp only [Aiur.Generic.Expr.map, exprCallsBool]
    exact exprListCallsBool_map p f xs
  | .repeat v _ | .index v _ | .slice v _ _ | .member v _ | .project v _
  | .store v | .load v | .hint _ v _ | .neg v | .control _ v => by
    simp only [Aiur.Generic.Expr.map, exprCallsBool]
    exact exprCallsBool_map p f v
  | .letValue _ v b => by
    simp only [Aiur.Generic.Expr.map, exprCallsBool,
      exprCallsBool_map p f v, exprCallsBool_map p f b]
  | .binary _ l r => by
    simp only [Aiur.Generic.Expr.map, exprCallsBool,
      exprCallsBool_map p f l, exprCallsBool_map p f r]
  | .call _ _ xs => by
    simp only [Aiur.Generic.Expr.map, exprCallsBool, exprListCallsBool_map p f xs]
  | .matchValue s arms => by
    simp only [Aiur.Generic.Expr.map, exprCallsBool,
      exprCallsBool_map p f s, exprArmsCallsBool_map p f arms]
termination_by e => sizeOf e

theorem exprListCallsBool_map {α β : Type} (p : String → Bool) (f : α → β) :
    ∀ (xs : List (Aiur.Generic.Expr α)),
      exprListCallsBool p (xs.map (Aiur.Generic.Expr.map f)) = exprListCallsBool p xs
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, exprListCallsBool,
      exprCallsBool_map p f x, exprListCallsBool_map p f xs]
termination_by xs => sizeOf xs

theorem exprArmsCallsBool_map {α β : Type} (p : String → Bool) (f : α → β) :
    ∀ (arms : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α)),
      exprArmsCallsBool p (arms.map fun arm => (arm.1.map f, arm.2.map f)) =
        exprArmsCallsBool p arms
  | [] => rfl
  | (_, b) :: rest => by
    simp only [List.map_cons, exprArmsCallsBool,
      exprCallsBool_map p f b, exprArmsCallsBool_map p f rest]
termination_by arms => sizeOf arms

end

mutual

theorem exprCallsSatisfy_of_bool {p : String → Bool} {P : String → Prop} {types : Types}
    (himp : ∀ name ts, p name = true → P (instanceName types name ts)) :
    ∀ {e : Aiur.Generic.Expr F}, exprCallsBool p e = true → exprCallsSatisfy P types e
  | .literal _, _ | .var _, _ | .global _ _, _ => trivial
  | .tuple _, h | .array _, h | .construct _ _ _ _, h | .constructAs _ _ _ _, h
  | .record _ _, h | .update _ _, h | .builtin _ _, h => exprListCallsSatisfy_of_bool himp h
  | .repeat v _, h | .index v _, h | .slice v _ _, h | .member v _, h | .project v _, h
  | .store v, h | .load v, h | .hint _ v _, h | .neg v, h | .control _ v, h =>
    exprCallsSatisfy_of_bool himp (e := v) h
  | .letValue _ _ _, h => by
    simp only [exprCallsBool, Bool.and_eq_true] at h
    exact ⟨exprCallsSatisfy_of_bool himp h.1, exprCallsSatisfy_of_bool himp h.2⟩
  | .binary _ _ _, h => by
    simp only [exprCallsBool, Bool.and_eq_true] at h
    exact ⟨exprCallsSatisfy_of_bool himp h.1, exprCallsSatisfy_of_bool himp h.2⟩
  | .call name ts _, h => by
    simp only [exprCallsBool, Bool.and_eq_true] at h
    exact ⟨himp name ts h.1, exprListCallsSatisfy_of_bool himp h.2⟩
  | .matchValue _ _, h => by
    simp only [exprCallsBool, Bool.and_eq_true] at h
    exact ⟨exprCallsSatisfy_of_bool himp h.1, exprArmsCallsSatisfy_of_bool himp h.2⟩
termination_by e _ => sizeOf e

theorem exprListCallsSatisfy_of_bool {p : String → Bool} {P : String → Prop} {types : Types}
    (himp : ∀ name ts, p name = true → P (instanceName types name ts)) :
    ∀ {xs : List (Aiur.Generic.Expr F)},
      exprListCallsBool p xs = true → exprListCallsSatisfy P types xs
  | [], _ => trivial
  | _ :: _, h => by
    simp only [exprListCallsBool, Bool.and_eq_true] at h
    exact ⟨exprCallsSatisfy_of_bool himp h.1, exprListCallsSatisfy_of_bool himp h.2⟩
termination_by xs _ => sizeOf xs

theorem exprArmsCallsSatisfy_of_bool {p : String → Bool} {P : String → Prop} {types : Types}
    (himp : ∀ name ts, p name = true → P (instanceName types name ts)) :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)},
      exprArmsCallsBool p arms = true → exprArmsCallsSatisfy P types arms
  | [], _ => trivial
  | (_, _) :: _, h => by
    simp only [exprArmsCallsBool, Bool.and_eq_true] at h
    exact ⟨exprCallsSatisfy_of_bool himp h.1, exprArmsCallsSatisfy_of_bool himp h.2⟩
termination_by arms _ => sizeOf arms

end

end ClosedTransfer

/-! ## Section 2: World Masking and `unfusedWorld` -/

section WorldMask

variable {F : Type} [Field F] [DecidableEq F]

/-- Strip all `"Prog::"` function bindings (including any `$`-wrapped instance
symbol whose underlying base name begins with `"Prog::"`) from `w`. -/
def stripProgWorld (w : World F) : World F where
  prepare name args :=
    match (Instance.ofSymbol name).toOption with
    | some key =>
      if isProgQName key.name then .error (.unboundVariable name)
      else w.prepare name args
    | none => w.prepare name args
  typed := w.typed
  constant := w.constant
  constDepth := w.constDepth

/-- Strip only `$`-prefixed symbols whose underlying base name starts with `"Prog::"`.
Every plain `"Prog::*"` call and every non-`"Prog::"` call (monomorphic or generic)
is untouched. -/
def stripBogusProgDollar (w : World F) : World F where
  prepare name args :=
    if name.toList.head? = some '$' then
      match (Instance.ofSymbol name).toOption with
      | some key =>
        if isProgQName key.name then .error (.unboundVariable name)
        else w.prepare name args
      | none => w.prepare name args
    else w.prepare name args
  typed := w.typed
  constant := w.constant
  constDepth := w.constDepth

/-- Canonical reference world for unfused `Prog` functions `fns` over base world `base`:
library/table bindings come from `stripProgWorld base` and `"Prog::"` functions come
exclusively from `fns`. -/
def unfusedWorld (base : World F) (fns : List Fn) : World F :=
  overlayWorld (stripProgWorld base) fns

omit [Field F] [DecidableEq F] in
theorem sourceFunction?_eq_some {p : Aiur.Generic.Program F} {nm : String}
    {sf : SourceFunction F} (h : p.sourceFunction? nm = some sf) :
    ∃ key sfn tenv,
      (Instance.ofSymbol nm).toOption = some key ∧
      p.findFunction? key.name = some sfn ∧
      (arguments sfn.typeParams key.types).toOption = some tenv ∧
      sf = { types := tenv,
             params := sfn.params.map fun (n, t) => (n, (t.subst tenv).toCore),
             body := sfn.body } := by
  unfold Program.sourceFunction? at h
  cases hof : (Instance.ofSymbol nm).toOption with
  | none => simp [hof] at h
  | some key =>
    cases hf : p.findFunction? key.name with
    | none => simp [hof, hf] at h
    | some sfn =>
      cases ha : (arguments sfn.typeParams key.types).toOption with
      | none => simp [hof, hf, ha] at h
      | some tenv =>
        simp only [hof, hf, ha, bind, Option.bind, pure, Option.some.injEq] at h
        exact ⟨key, sfn, tenv, rfl, hf, ha, h.symm⟩

omit [Field F] [DecidableEq F] in
theorem sameAuxWorld_stripProgWorld (w : World F) : SameAuxWorld (stripProgWorld w) w :=
  ⟨rfl, rfl, rfl⟩

omit [Field F] [DecidableEq F] in
theorem sameAuxWorld_stripBogusProgDollar (w : World F) :
    SameAuxWorld (stripBogusProgDollar w) w :=
  ⟨rfl, rfl, rfl⟩

omit [DecidableEq F] in
theorem sameAuxWorld_unfusedWorld (w : World F) (fns : List Fn) :
    SameAuxWorld (unfusedWorld w fns) w :=
  (sameAuxWorld_overlayWorld (stripProgWorld w) fns).trans (sameAuxWorld_stripProgWorld w)

omit [Field F] [DecidableEq F] in
theorem worldSub_stripProgWorld (w : World F) : WorldSub (stripProgWorld w) w := by
  refine ⟨sameAuxWorld_stripProgWorld w, fun nm args res hprep => ?_⟩
  simp only [stripProgWorld] at hprep
  cases hof : (Instance.ofSymbol nm).toOption with
  | none => simpa [hof] using hprep
  | some key =>
    rw [hof] at hprep
    dsimp only at hprep
    by_cases hp : isProgQName key.name = true
    · simp [hp] at hprep
    · simp [hp] at hprep; exact hprep

omit [Field F] [DecidableEq F] in
theorem stripBogusProgDollar_prepare_of_noDollar (w : World F) {nm : String}
    (hnd : nm.toList.head? ≠ some '$') (args : List (SourceValue F)) :
    (stripBogusProgDollar w).prepare nm args = w.prepare nm args := by
  simp only [stripBogusProgDollar, hnd, ↓reduceIte]

omit [DecidableEq F] in
theorem stripBogusProgDollar_prepare_nonProg (w : World F) (fns : List Fn)
    {nm : String} (hnp : isProgQName nm = false) (args : List (SourceValue F)) :
    (stripBogusProgDollar w).prepare nm args = (unfusedWorld w fns).prepare nm args := by
  rw [unfusedWorld, overlayWorld_prepare_nonProg (stripProgWorld w) fns hnp args]
  simp only [stripBogusProgDollar, stripProgWorld]
  by_cases hdol : nm.toList.head? = some '$'
  · simp only [hdol, ↓reduceIte]
  · simp only [hdol, ↓reduceIte]
    have hof : (Instance.ofSymbol nm).toOption = some ⟨nm, []⟩ := by
      cases hlist : nm.toList with
      | nil => simp [Instance.ofSymbol, hlist, Except.toOption]
      | cons c _ =>
        rw [hlist] at hdol
        have hc : c ≠ '$' := by simpa using hdol
        simp [Instance.ofSymbol, hlist, hc, Except.toOption]
    simp [hof, hnp]

omit [Field F] [DecidableEq F] in
theorem isProgQName_instanceName_false (types : Types) {name : String}
    (ts : Option (List Aiur.Generic.Ty)) (hnp : isProgQName name = false) :
    isProgQName (instanceName types name ts) = false := by
  unfold instanceName Instance.symbol
  split
  · exact hnp
  · simp [isProgQName, String.toList_ofList]

omit [Field F] [DecidableEq F] in
theorem head?_ne_dollar_of_qualified (nm : String) :
    (qualified nm).toList.head? ≠ some '$' := by
  simp [qualified, moduleName, String.toList_append]

omit [DecidableEq F] in
theorem stripBogusProgDollar_worldHasFns (w : World F) {fns : List Fn}
    (h : WorldHasFns w fns) : WorldHasFns (stripBogusProgDollar w) fns := by
  intro f hf args types locals expr hprep
  rw [stripBogusProgDollar_prepare_of_noDollar w (head?_ne_dollar_of_qualified f.name)] at hprep
  exact h f hf args types locals expr hprep

/-! ### Lifting `s.world` into `stripBogusProgDollar s.world` -/

/-- No syntactic `.call` inside `s.program.functions` uses a `$`-prefixed callee name. -/
def checkNoDollarCalls (s : Generic.Source F) : Bool :=
  s.program.functions.all fun f =>
    exprCallsBool (fun nm => nm.toList.head? != some '$') f.body

/-- Every `"Prog::"` function in `s.program.functions` is monomorphic (`typeParams.isEmpty`). -/
def checkProgNonGeneric (s : Generic.Source F) : Bool :=
  s.program.functions.all fun f => !isProgQName f.name || f.typeParams.isEmpty

/-- No static map in `s.tables` has a `$`-prefixed name. -/
def checkNoDollarMaps (s : Generic.Source F) : Bool :=
  s.tables.maps.all fun m => m.name.toList.head? != some '$'

private def NonBogusName (nm : String) : Prop :=
  if nm.toList.head? = some '$' then
    match (Instance.ofSymbol nm).toOption with
    | some key => isProgQName key.name = true → key.types ≠ []
    | none => True
  else True

omit [Field F] [DecidableEq F] in
private theorem nonBogusName_of_noDollar {nm : String} (h : nm.toList.head? ≠ some '$') :
    NonBogusName nm := by
  simp [NonBogusName, h]

omit [Field F] [DecidableEq F] in
private theorem nonBogusName_instanceName (types : Types) {name : String}
    (ts : Option (List Aiur.Generic.Ty)) (hnd : name.toList.head? ≠ some '$') :
    NonBogusName (instanceName types name ts) := by
  unfold instanceName
  set targs := (ts.getD []).map (Aiur.Generic.Ty.subst types)
  cases ht : targs with
  | nil =>
    have hsym : (Instance.mk name []).symbol = name := by simp [Instance.symbol]
    rw [hsym]
    exact nonBogusName_of_noDollar hnd
  | cons t rest =>
    have hne : (Instance.mk name (t :: rest)).types ≠ [] := by simp
    have hof := Instance.ofSymbol_symbol_of_ne_nil ⟨name, t :: rest⟩ hne
    have hsym : (Instance.mk name (t :: rest)).symbol =
        String.ofList ('$' :: Symbol.key ⟨name, t :: rest⟩) := by
      simp [Instance.symbol]
    have hhd : (Instance.mk name (t :: rest)).symbol.toList.head? = some '$' := by
      rw [hsym, String.toList_ofList]; rfl
    simp [NonBogusName, hhd, hof, Except.toOption]

omit [Field F] in
private theorem sourceFunction?_none_of_nonGeneric_dollar {s : Generic.Source F}
    (hng : checkProgNonGeneric s = true) {nm : String} {key : Instance}
    (hof : Instance.ofSymbol nm = .ok key) (hprog : isProgQName key.name = true)
    (hne : key.types ≠ []) :
    s.program.sourceFunction? nm = none := by
  have hof' : (Instance.ofSymbol nm).toOption = some key := by rw [hof]; rfl
  unfold Program.sourceFunction?
  cases hf : s.program.findFunction? key.name with
  | none => simp only [hof', hf, bind, Option.bind]
  | some sfn =>
    have hmem : sfn ∈ s.program.functions := List.mem_of_find?_eq_some hf
    have hname : sfn.name = key.name := by simpa using List.find?_some hf
    have hall := List.all_eq_true.mp hng sfn hmem
    rw [hname, hprog] at hall
    simp only [Bool.not_true, Bool.false_or, List.isEmpty_iff] at hall
    have hlen : key.types.length ≠ 0 := by intro h0; exact hne (List.eq_nil_of_length_eq_zero h0)
    have hne' : (0 != key.types.length) = true := by
      simp [Nat.ne_of_lt (Nat.pos_of_ne_zero hlen)]
    have harg : (arguments sfn.typeParams key.types).toOption = none := by
      simp [arguments, hall, hne', throw, throwThe, MonadExceptOf.throw, Except.toOption]
    simp only [hof', hf, harg, bind, Option.bind]

omit [Field F] in
private theorem lookupMap_err_of_noDollarMaps {s : Generic.Source F}
    (hmaps : checkNoDollarMaps s = true) {nm : String}
    (hdol : nm.toList.head? = some '$') (args : List (SourceValue F)) :
    ∃ err, lookupMap s.tables nm args = .error err := by
  have hnone : s.tables.findMap? nm = none := by
    unfold Aiur.Program.findMap?
    rw [List.find?_eq_none]
    intro m hm hbeq
    have hnm : m.name = nm := by simpa using hbeq
    have hok := List.all_eq_true.mp hmaps m hm
    rw [hnm, hdol] at hok
    simp at hok
  exact ⟨.unknownFunction nm, by simp [lookupMap, hnone, throw, throwThe, MonadExceptOf.throw]⟩

omit [Field F] in
private theorem stripBogusProgDollar_prepare_of_nonBogus {s : Generic.Source F}
    (hng : checkProgNonGeneric s = true) (hmaps : checkNoDollarMaps s = true)
    {nm : String} (hnb : NonBogusName nm) (args : List (SourceValue F))
    {res : Types × Environment F Nat × Aiur.Generic.Expr F}
    (hprep : s.world.prepare nm args = .ok res) :
    (stripBogusProgDollar s.world).prepare nm args = .ok res := by
  simp only [stripBogusProgDollar]
  by_cases hdol : nm.toList.head? = some '$'
  · simp only [hdol, ↓reduceIte]
    unfold NonBogusName at hnb
    simp only [hdol, ↓reduceIte] at hnb
    cases hof : Instance.ofSymbol nm with
    | error _ => simp only [Except.toOption]; exact hprep
    | ok key =>
      simp only [hof, Except.toOption] at hnb ⊢
      by_cases hp : isProgQName key.name = true
      · have hne : key.types ≠ [] := hnb hp
        have hsf := sourceFunction?_none_of_nonGeneric_dollar hng hof hp hne
        have ⟨_, hlm⟩ := lookupMap_err_of_noDollarMaps hmaps hdol args
        simp [Source.world, sourceWorld, hsf, hlm, bind, Except.bind] at hprep
      · simp [hp]; exact hprep
  · simp only [hdol, ↓reduceIte]; exact hprep

/-- Lift any `EvalFn` in `s.world` on a non-`$` entrypoint into `stripBogusProgDollar s.world`. -/
theorem evalFn_to_stripBogusProgDollar {s : Generic.Source F}
    (hndCalls : checkNoDollarCalls s = true)
    (hng : checkProgNonGeneric s = true)
    (hmaps : checkNoDollarMaps s = true)
    {nm : String} (hnd : nm.toList.head? ≠ some '$')
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world nm args h r h') :
    EvalFn (stripBogusProgDollar s.world) nm args h r h' := by
  have hclosed : ∀ m a ts locs body, NonBogusName m →
      s.world.prepare m a = .ok (ts, locs, body) → exprCallsSatisfy NonBogusName ts body := by
    intro m a ts locs body _ hprep
    simp only [Source.world, sourceWorld] at hprep
    cases hsf : s.program.sourceFunction? m with
    | none =>
      rw [hsf] at hprep
      simp only [bind, Except.bind] at hprep
      cases hlm : lookupMap s.tables m a with
      | error _ => rw [hlm] at hprep; cases hprep
      | ok cv =>
        rw [hlm] at hprep
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, _, rfl⟩ := hprep
        exact exprCallsSatisfy_constantExpr NonBogusName [] cv
    | some sf =>
      rw [hsf] at hprep
      simp only [SourceFunction.prepare] at hprep
      split at hprep
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, _, rfl⟩ := hprep
        obtain ⟨_, sfn, tenv, _, hfn, _, hsfEq⟩ := sourceFunction?_eq_some hsf
        subst hsfEq
        have hmem := List.mem_of_find?_eq_some hfn
        have hbool := List.all_eq_true.mp hndCalls sfn hmem
        exact exprCallsSatisfy_of_bool
          (fun _ cts hcb => nonBogusName_instanceName tenv cts (by simpa using hcb))
          hbool
      · cases hprep
  exact evalFn_transfer_closed (sameAuxWorld_stripBogusProgDollar s.world).symm
    (fun m a _ hnb hp => stripBogusProgDollar_prepare_of_nonBogus hng hmaps hnb a hp)
    hclosed (nonBogusName_of_noDollar hnd) ev

/-- Exact-depth lift of any `EvalFnN` in `s.world` on a non-`$` entrypoint into
`stripBogusProgDollar s.world`. -/
theorem evalFnN_to_stripBogusProgDollar {s : Generic.Source F}
    (hndCalls : checkNoDollarCalls s = true)
    (hng : checkProgNonGeneric s = true)
    (hmaps : checkNoDollarMaps s = true)
    {d : Nat} {nm : String} (hnd : nm.toList.head? ≠ some '$')
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN s.world d nm args h r h') :
    EvalFnN (stripBogusProgDollar s.world) d nm args h r h' := by
  have hclosed : ∀ m a ts locs body, NonBogusName m →
      s.world.prepare m a = .ok (ts, locs, body) → exprCallsSatisfy NonBogusName ts body := by
    intro m a ts locs body _ hprep
    simp only [Source.world, sourceWorld] at hprep
    cases hsf : s.program.sourceFunction? m with
    | none =>
      rw [hsf] at hprep
      simp only [bind, Except.bind] at hprep
      cases hlm : lookupMap s.tables m a with
      | error _ => rw [hlm] at hprep; cases hprep
      | ok cv =>
        rw [hlm] at hprep
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, _, rfl⟩ := hprep
        exact exprCallsSatisfy_constantExpr NonBogusName [] cv
    | some sf =>
      rw [hsf] at hprep
      simp only [SourceFunction.prepare] at hprep
      split at hprep
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, _, rfl⟩ := hprep
        obtain ⟨_, sfn, tenv, _, hfn, _, hsfEq⟩ := sourceFunction?_eq_some hsf
        subst hsfEq
        have hmem := List.mem_of_find?_eq_some hfn
        have hbool := List.all_eq_true.mp hndCalls sfn hmem
        exact exprCallsSatisfy_of_bool
          (fun _ cts hcb => nonBogusName_instanceName tenv cts (by simpa using hcb))
          hbool
      · cases hprep
  exact evalFnN_transfer_closed (sameAuxWorld_stripBogusProgDollar s.world).symm
    (fun m a _ hnb hp => stripBogusProgDollar_prepare_of_nonBogus hng hmaps hnb a hp)
    hclosed (nonBogusName_of_noDollar hnd) ev

/-! ### `Except skip` World Masking (Exempting Outer Wrappers such as `IxVM::verify_claim`) -/

/-- Strip all `"Prog::"` function bindings AND any function whose base name is in `skip`
(e.g., an outer alias wrapper `IxVM::verify_claim` that calls `Prog::main0`). -/
def stripProgAndSkipWorld (skip : List String) (w : World F) : World F where
  prepare name args :=
    match (Instance.ofSymbol name).toOption with
    | some key =>
      if isProgQName key.name || skip.contains key.name then .error (.unboundVariable name)
      else w.prepare name args
    | none => w.prepare name args
  typed := w.typed
  constant := w.constant
  constDepth := w.constDepth

/-- Strip both bogus `$`-prefixed `"Prog::*"` symbols and any symbol whose base name is in `skip`. -/
def stripBogusProgDollarAndSkip (skip : List String) (w : World F) : World F where
  prepare name args :=
    match (Instance.ofSymbol name).toOption with
    | some key =>
      if skip.contains key.name then .error (.unboundVariable name)
      else if name.toList.head? = some '$' && isProgQName key.name then
        .error (.unboundVariable name)
      else w.prepare name args
    | none => w.prepare name args
  typed := w.typed
  constant := w.constant
  constDepth := w.constDepth

/-- Canonical reference world for unfused `Prog` functions `fns` over base world `base`,
masking out both `"Prog::*"` and outer wrapper names in `skip` (e.g. `["IxVM::verify_claim"]`). -/
def unfusedWorldExcept (skip : List String) (base : World F) (fns : List Fn) : World F :=
  overlayWorld (stripProgAndSkipWorld skip base) fns

omit [Field F] [DecidableEq F] in
theorem sameAuxWorld_stripProgAndSkipWorld (skip : List String) (w : World F) :
    SameAuxWorld (stripProgAndSkipWorld skip w) w :=
  ⟨rfl, rfl, rfl⟩

omit [Field F] [DecidableEq F] in
theorem sameAuxWorld_stripBogusProgDollarAndSkip (skip : List String) (w : World F) :
    SameAuxWorld (stripBogusProgDollarAndSkip skip w) w :=
  ⟨rfl, rfl, rfl⟩

omit [DecidableEq F] in
theorem sameAuxWorld_unfusedWorldExcept (skip : List String) (w : World F) (fns : List Fn) :
    SameAuxWorld (unfusedWorldExcept skip w fns) w :=
  (sameAuxWorld_overlayWorld (stripProgAndSkipWorld skip w) fns).trans
    (sameAuxWorld_stripProgAndSkipWorld skip w)

omit [Field F] [DecidableEq F] in
theorem worldSub_stripProgAndSkipWorld (skip : List String) (w : World F) :
    WorldSub (stripProgAndSkipWorld skip w) w := by
  refine ⟨sameAuxWorld_stripProgAndSkipWorld skip w, fun nm args res hprep => ?_⟩
  simp only [stripProgAndSkipWorld] at hprep
  cases hof : (Instance.ofSymbol nm).toOption with
  | none => simpa [hof] using hprep
  | some key =>
    rw [hof] at hprep
    dsimp only at hprep
    cases h1 : isProgQName key.name with
    | true =>
      simp only [h1, Bool.true_or, ↓reduceIte] at hprep
      cases hprep
    | false =>
      cases h2 : skip.contains key.name with
      | true =>
        simp only [h2, Bool.or_true, ↓reduceIte] at hprep
        cases hprep
      | false =>
        simp only [h1, h2, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hprep
        exact hprep

omit [Field F] [DecidableEq F] in
private theorem ofSymbol_toOption_of_noDollar {nm : String}
    (hnd : nm.toList.head? ≠ some '$') :
    (Instance.ofSymbol nm).toOption = some ⟨nm, []⟩ := by
  cases hlist : nm.toList with
  | nil => simp [Instance.ofSymbol, hlist, Except.toOption]
  | cons c _ =>
    rw [hlist] at hnd
    have hc : c ≠ '$' := by simpa using hnd
    simp [Instance.ofSymbol, hlist, hc, Except.toOption]

omit [Field F] [DecidableEq F] in
theorem stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped (skip : List String)
    (w : World F) {nm : String} (hnd : nm.toList.head? ≠ some '$')
    (hns : skip.contains nm = false) (args : List (SourceValue F)) :
    (stripBogusProgDollarAndSkip skip w).prepare nm args = w.prepare nm args := by
  simp only [stripBogusProgDollarAndSkip, ofSymbol_toOption_of_noDollar hnd, hns,
    Bool.false_eq_true, ↓reduceIte, decide_eq_false hnd, Bool.false_and]

omit [DecidableEq F] in
theorem stripBogusProgDollarAndSkip_prepare_nonProg (skip : List String) (w : World F)
    (fns : List Fn) {nm : String} (hnp : isProgQName nm = false) (args : List (SourceValue F)) :
    (stripBogusProgDollarAndSkip skip w).prepare nm args =
      (unfusedWorldExcept skip w fns).prepare nm args := by
  rw [unfusedWorldExcept, overlayWorld_prepare_nonProg (stripProgAndSkipWorld skip w) fns hnp args]
  simp only [stripBogusProgDollarAndSkip, stripProgAndSkipWorld]
  cases hof : (Instance.ofSymbol nm).toOption with
  | none => rfl
  | some key =>
    dsimp only
    cases skip.contains key.name with
    | true =>
      simp only [Bool.or_true, ↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false]
      by_cases hdol : nm.toList.head? = some '$'
      · simp only [hdol, decide_true, Bool.true_and]
      · have hof' := ofSymbol_toOption_of_noDollar hdol
        rw [hof'] at hof
        cases hof
        simp only [decide_eq_false hdol, Bool.false_and, hnp, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq F] in
theorem stripBogusProgDollarAndSkip_worldHasFns {skip : List String} (w : World F) {fns : List Fn}
    (hskipNonProg : skip.all (fun nm => !isProgQName nm) = true)
    (h : WorldHasFns w fns) : WorldHasFns (stripBogusProgDollarAndSkip skip w) fns := by
  intro f hf args types locals expr hprep
  have hns : skip.contains (qualified f.name) = false := by
    cases hc : skip.contains (qualified f.name) with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      have h1 := List.all_eq_true.mp hskipNonProg (qualified f.name) hm
      rw [isProgQName_qualified] at h1
      cases h1
  rw [stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped skip w
    (head?_ne_dollar_of_qualified f.name) hns] at hprep
  exact h f hf args types locals expr hprep

/-- No syntactic `.call` inside `s.program.functions` invokes any name in `skip`. -/
def checkNoCallsTo (skip : List String) (s : Generic.Source F) : Bool :=
  s.program.functions.all fun f =>
    exprCallsBool (fun nm => !skip.contains nm) f.body

private def NonBogusNotSkipped (skip : List String) (nm : String) : Prop :=
  NonBogusName nm ∧
    ∀ key, (Instance.ofSymbol nm).toOption = some key → skip.contains key.name = false

omit [Field F] [DecidableEq F] in
private theorem nonBogusNotSkipped_of_noDollar {skip : List String} {nm : String}
    (hnd : nm.toList.head? ≠ some '$') (hns : skip.contains nm = false) :
    NonBogusNotSkipped skip nm := by
  refine ⟨nonBogusName_of_noDollar hnd, fun key hof => ?_⟩
  rw [ofSymbol_toOption_of_noDollar hnd] at hof
  cases hof
  exact hns

omit [Field F] [DecidableEq F] in
private theorem nonBogusNotSkipped_instanceName {skip : List String} (types : Types)
    {name : String} (ts : Option (List Aiur.Generic.Ty))
    (hnd : name.toList.head? ≠ some '$') (hns : skip.contains name = false) :
    NonBogusNotSkipped skip (instanceName types name ts) := by
  refine ⟨nonBogusName_instanceName types ts hnd, fun key hof => ?_⟩
  unfold instanceName at hof
  set targs := (ts.getD []).map (Aiur.Generic.Ty.subst types)
  cases ht : targs with
  | nil =>
    rw [ht] at hof
    have hsym : (Instance.mk name []).symbol = name := by simp [Instance.symbol]
    rw [hsym, ofSymbol_toOption_of_noDollar hnd] at hof
    cases hof
    exact hns
  | cons t rest =>
    rw [ht] at hof
    have hne : (Instance.mk name (t :: rest)).types ≠ [] := by simp
    have hof2 := Instance.ofSymbol_symbol_of_ne_nil ⟨name, t :: rest⟩ hne
    rw [hof2] at hof
    simp only [Except.toOption, Option.some.injEq] at hof
    subst hof
    exact hns

omit [Field F] in
private theorem stripBogusProgDollarAndSkip_prepare_of_nonBogus {skip : List String}
    {s : Generic.Source F}
    (hng : checkProgNonGeneric s = true) (hmaps : checkNoDollarMaps s = true)
    {nm : String} (hnb : NonBogusNotSkipped skip nm) (args : List (SourceValue F))
    {res : Types × Environment F Nat × Aiur.Generic.Expr F}
    (hprep : s.world.prepare nm args = .ok res) :
    (stripBogusProgDollarAndSkip skip s.world).prepare nm args = .ok res := by
  simp only [stripBogusProgDollarAndSkip]
  cases hof : (Instance.ofSymbol nm).toOption with
  | none => exact hprep
  | some key =>
    dsimp only
    have hns : skip.contains key.name = false := hnb.2 key hof
    simp only [hns, Bool.false_eq_true, ↓reduceIte]
    by_cases hdol : nm.toList.head? = some '$'
    · simp only [hdol, decide_true, Bool.true_and]
      have hnb1 := hnb.1
      unfold NonBogusName at hnb1
      simp only [hdol, ↓reduceIte, hof] at hnb1
      by_cases hp : isProgQName key.name = true
      · have hne : key.types ≠ [] := hnb1 hp
        cases hofE : Instance.ofSymbol nm with
        | error _ => rw [hofE] at hof; simp [Except.toOption] at hof
        | ok key' =>
          rw [hofE] at hof; simp only [Except.toOption, Option.some.injEq] at hof
          subst hof
          have hsf := sourceFunction?_none_of_nonGeneric_dollar hng hofE hp hne
          have ⟨_, hlm⟩ := lookupMap_err_of_noDollarMaps hmaps hdol args
          simp [Source.world, sourceWorld, hsf, hlm, bind, Except.bind] at hprep
      · simp [hp]; exact hprep
    · simp only [hdol, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hprep

mutual

private theorem exprCallsBool_and {α : Type} {p q : String → Bool} :
    ∀ {e : Aiur.Generic.Expr α},
      exprCallsBool p e = true → exprCallsBool q e = true →
      exprCallsBool (fun nm => p nm && q nm) e = true
  | .literal _, _, _ | .var _, _, _ | .global _ _, _, _ => rfl
  | .tuple _, hp, hq | .array _, hp, hq | .construct _ _ _ _, hp, hq
  | .constructAs _ _ _ _, hp, hq | .record _ _, hp, hq | .update _ _, hp, hq
  | .builtin _ _, hp, hq => exprListCallsBool_and hp hq
  | .repeat v _, hp, hq | .index v _, hp, hq | .slice v _ _, hp, hq
  | .member v _, hp, hq | .project v _, hp, hq | .store v, hp, hq | .load v, hp, hq
  | .hint _ v _, hp, hq | .neg v, hp, hq | .control _ v, hp, hq =>
    exprCallsBool_and (e := v) hp hq
  | .letValue _ _ _, hp, hq => by
    simp only [exprCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨exprCallsBool_and hp.1 hq.1, exprCallsBool_and hp.2 hq.2⟩
  | .binary _ _ _, hp, hq => by
    simp only [exprCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨exprCallsBool_and hp.1 hq.1, exprCallsBool_and hp.2 hq.2⟩
  | .call _ _ _, hp, hq => by
    simp only [exprCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨⟨hp.1, hq.1⟩, exprListCallsBool_and hp.2 hq.2⟩
  | .matchValue _ _, hp, hq => by
    simp only [exprCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨exprCallsBool_and hp.1 hq.1, exprArmsCallsBool_and hp.2 hq.2⟩
termination_by e _ _ => sizeOf e

private theorem exprListCallsBool_and {α : Type} {p q : String → Bool} :
    ∀ {xs : List (Aiur.Generic.Expr α)},
      exprListCallsBool p xs = true → exprListCallsBool q xs = true →
      exprListCallsBool (fun nm => p nm && q nm) xs = true
  | [], _, _ => rfl
  | _ :: _, hp, hq => by
    simp only [exprListCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨exprCallsBool_and hp.1 hq.1, exprListCallsBool_and hp.2 hq.2⟩
termination_by xs _ _ => sizeOf xs

private theorem exprArmsCallsBool_and {α : Type} {p q : String → Bool} :
    ∀ {arms : List (Aiur.Generic.Pattern α × Aiur.Generic.Expr α)},
      exprArmsCallsBool p arms = true → exprArmsCallsBool q arms = true →
      exprArmsCallsBool (fun nm => p nm && q nm) arms = true
  | [], _, _ => rfl
  | (_, _) :: _, hp, hq => by
    simp only [exprArmsCallsBool, Bool.and_eq_true] at hp hq ⊢
    exact ⟨exprCallsBool_and hp.1 hq.1, exprArmsCallsBool_and hp.2 hq.2⟩
termination_by arms _ _ => sizeOf arms

end

/-- Exact-depth lift of any `EvalFnN` in `s.world` on a non-`$` non-skipped entrypoint into
`stripBogusProgDollarAndSkip skip s.world`. -/
theorem evalFnN_to_stripBogusProgDollarAndSkip {skip : List String} {s : Generic.Source F}
    (hndCalls : checkNoDollarCalls s = true)
    (hnoSkipCalls : checkNoCallsTo skip s = true)
    (hng : checkProgNonGeneric s = true)
    (hmaps : checkNoDollarMaps s = true)
    {d : Nat} {nm : String} (hnd : nm.toList.head? ≠ some '$')
    (hns : skip.contains nm = false)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN s.world d nm args h r h') :
    EvalFnN (stripBogusProgDollarAndSkip skip s.world) d nm args h r h' := by
  have hclosed : ∀ m a ts locs body, NonBogusNotSkipped skip m →
      s.world.prepare m a = .ok (ts, locs, body) →
      exprCallsSatisfy (NonBogusNotSkipped skip) ts body := by
    intro m a ts locs body _ hprep
    simp only [Source.world, sourceWorld] at hprep
    cases hsf : s.program.sourceFunction? m with
    | none =>
      rw [hsf] at hprep
      simp only [bind, Except.bind] at hprep
      cases hlm : lookupMap s.tables m a with
      | error _ => rw [hlm] at hprep; cases hprep
      | ok cv =>
        rw [hlm] at hprep
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, _, rfl⟩ := hprep
        exact exprCallsSatisfy_constantExpr (NonBogusNotSkipped skip) [] cv
    | some sf =>
      rw [hsf] at hprep
      simp only [SourceFunction.prepare] at hprep
      split at hprep
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, _, rfl⟩ := hprep
        obtain ⟨_, sfn, tenv, _, hfn, _, hsfEq⟩ := sourceFunction?_eq_some hsf
        subst hsfEq
        have hmem := List.mem_of_find?_eq_some hfn
        have hbool1 := List.all_eq_true.mp hndCalls sfn hmem
        have hbool2 := List.all_eq_true.mp hnoSkipCalls sfn hmem
        exact exprCallsSatisfy_of_bool
          (fun _ cts hcb => by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hcb
            exact nonBogusNotSkipped_instanceName tenv cts hcb.1 hcb.2)
          (exprCallsBool_and hbool1 hbool2)
      · cases hprep
  exact evalFnN_transfer_closed (sameAuxWorld_stripBogusProgDollarAndSkip skip s.world).symm
    (fun m a _ hnb hp => stripBogusProgDollarAndSkip_prepare_of_nonBogus hng hmaps hnb a hp)
    hclosed (nonBogusNotSkipped_of_noDollar hnd hns) ev

/-- Lift any `EvalFn` in `s.world` on a non-`$` non-skipped entrypoint into
`stripBogusProgDollarAndSkip skip s.world`. -/
theorem evalFn_to_stripBogusProgDollarAndSkip {skip : List String} {s : Generic.Source F}
    (hndCalls : checkNoDollarCalls s = true)
    (hnoSkipCalls : checkNoCallsTo skip s = true)
    (hng : checkProgNonGeneric s = true)
    (hmaps : checkNoDollarMaps s = true)
    {nm : String} (hnd : nm.toList.head? ≠ some '$')
    (hns : skip.contains nm = false)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world nm args h r h') :
    EvalFn (stripBogusProgDollarAndSkip skip s.world) nm args h r h' := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact (evalFnN_to_stripBogusProgDollarAndSkip hndCalls hnoSkipCalls hng hmaps hnd hns evN).toEvalFn

end WorldMask

/-! ## Section 3: Computable Driver Checks and Soundness -/

section DriverChecks

variable {F : Type} [Field F] [DecidableEq F]

/-- Every function retained by `pruneUnreachable roots (optimizeFns fns profileRows)` matches
`World.checkFunction s`. -/
def checkPrunedFunctions (s : Generic.Source F) (roots : List String) (fns : List Fn)
    (profileRows : Std.HashMap String Nat := {}) : Bool :=
  (pruneUnreachable roots (optimizeFns fns profileRows)).all (World.checkFunction s)

/-- Every function dropped by `pruneUnreachable roots (optimizeFns fns profileRows)` is absent from both
`s.program` and `s.tables.maps`, and `optimizeFns fns profileRows` has distinct names. -/
def checkOnlyPruned (s : Generic.Source F) (roots : List String) (fns : List Fn)
    (profileRows : Std.HashMap String Nat := {}) : Bool :=
  let opt := optimizeFns fns profileRows
  let prunedNames := (pruneUnreachable roots opt).map (·.name)
  decide ((opt.map (·.name)).Nodup) &&
  opt.all fun f =>
    prunedNames.contains f.name ||
    (World.checkNoFunction s (qualified f.name) && (s.tables.findMap? (qualified f.name)).isNone)

/-- Every non-`"Prog::"` function in `s.program.functions` never calls a `"Prog::"` function. -/
def checkLibNoProgCalls (s : Generic.Source F) : Bool :=
  s.program.functions.all fun sf =>
    isProgQName sf.name || exprCallsBool (fun nm => !isProgQName nm) sf.body

/-- Every non-`"Prog::"` function in `s.program.functions` not listed in `skip` never calls
a `"Prog::"` function or a function in `skip` (exempting outer alias wrappers such as
`"IxVM::verify_claim"` that call `"Prog::main0"`). -/
def checkLibNoProgCallsExcept (skip : List String) (s : Generic.Source F) : Bool :=
  s.program.functions.all fun sf =>
    isProgQName sf.name || skip.contains sf.name ||
      exprCallsBool (fun nm => !isProgQName nm && !skip.contains nm) sf.body

/-- Boolean decision procedure for `InlineFuseProof.IsFixedHelper`. -/
def isFixedHelperB (f : Fn) : Bool :=
  noInlinableCalls f.body &&
  (simpExpr 16 [] [] [] f.body == f.body) &&
  (simpExpr 32 [] [] [] f.body == f.body)

/-- Fixed names of the four `UInt32` helpers referenced by `HelpersSelfContained`. -/
def u32HelperNames : List String :=
  ["u32_of_field", "u32_shr", "u32_shl", "u32_mul"]

/-- Check that the four `UInt32` helpers are present in `fns` as fixed helpers and that
every fixed helper in `fns` calls only non-`"Prog::"` library functions or fixed helpers. -/
def checkHelpersSelfContained (fns : List Fn) : Bool :=
  let fixedQNames : List String :=
    (fns.filter isFixedHelperB).map fun f => qualified f.name
  u32HelperNames.all (fun h => fixedQNames.contains (qualified h)) &&
  fns.all fun f =>
    !isFixedHelperB f ||
    exprCallsBool (fun nm => !isProgQName nm || fixedQNames.contains nm) (qualifyExpr f.body)

/-- Tier-level library and table check matching `TypedWorld.checkTypedWorld`'s first conjunct. -/
def checkTypedTier (s : Generic.Source F) (tier : TableTier) : Bool :=
  match tier with
  | .none => true
  | .byte256 => checkU8ByteTable s
  | .u32 => checkTables s && checkU32Functions s
  | .u64 => checkTables s && checkU32Functions s && checkU64Functions s

theorem worldHasFns_of_checkPrunedFunctions {s : Generic.Source F} {roots : List String}
    {fns : List Fn} {profileRows : Std.HashMap String Nat}
    (h : checkPrunedFunctions s roots fns profileRows = true) :
    WorldHasFns s.world (pruneUnreachable roots (optimizeFns fns profileRows)) := by
  intro f hf
  have hchk := List.all_eq_true.mp h f hf
  obtain ⟨sf, hfind, htp, hparams, hbody⟩ := World.checkFunction_sound hchk
  have hw := worldHasFn_of_findFunction? s (head?_ne_dollar_of_qualified f.name) hfind htp
  rwa [hparams, hbody] at hw

omit [Field F] [DecidableEq F] in
private theorem eq_of_name_eq_of_nodup {xs : List Fn}
    (hnd : (xs.map (·.name)).Nodup) {g f : Fn}
    (hg : g ∈ xs) (hf : f ∈ xs) (hname : g.name = f.name) : g = f := by
  induction xs with
  | nil => cases hf
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hg with rfl | hgTl
    · rcases List.mem_cons.mp hf with rfl | hfTl
      · rfl
      · exact False.elim (hnd.1 (List.mem_map.mpr ⟨f, hfTl, hname.symm⟩))
    · rcases List.mem_cons.mp hf with rfl | hfTl
      · exact False.elim (hnd.1 (List.mem_map.mpr ⟨g, hgTl, hname⟩))
      · exact ih hnd.2 hgTl hfTl

omit [Field F] in
theorem onlyPruned_of_checkOnlyPruned {s : Generic.Source F} {roots : List String}
    {fns : List Fn} {profileRows : Std.HashMap String Nat}
    (h : checkOnlyPruned s roots fns profileRows = true) :
    ∀ f ∈ optimizeFns fns profileRows, f ∉ pruneUnreachable roots (optimizeFns fns profileRows) →
      ∀ args res, (stripBogusProgDollar s.world).prepare (qualified f.name) args ≠ .ok res := by
  unfold checkOnlyPruned at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hnd, hall⟩ := h
  intro f hf hnot args res hprep
  rw [stripBogusProgDollar_prepare_of_noDollar s.world (head?_ne_dollar_of_qualified f.name)] at hprep
  have hfOk := List.all_eq_true.mp hall f hf
  simp only [Bool.or_eq_true] at hfOk
  rcases hfOk with hmemName | habsent
  · have hmem : f.name ∈ (pruneUnreachable roots (optimizeFns fns profileRows)).map (·.name) := by
      simpa using hmemName
    obtain ⟨g, hgPruned, hgName⟩ := List.mem_map.mp hmem
    have hgOpt : g ∈ optimizeFns fns profileRows := by
      unfold pruneUnreachable at hgPruned
      exact (List.mem_filter.mp hgPruned).1
    have hfg : g = f := eq_of_name_eq_of_nodup hnd hgOpt hf hgName
    exact hnot (hfg ▸ hgPruned)
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at habsent
    have hnoFn : s.program.sourceFunction? (qualified f.name) = none :=
      World.checkNoFunction_sound habsent.1
    have hnoMap : s.tables.findMap? (qualified f.name) = none := habsent.2
    simp [Source.world, sourceWorld, hnoFn, lookupMap, hnoMap,
      throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hprep

omit [Field F] in
theorem onlyPruned_of_checkOnlyPruned_skip {skip : List String} {s : Generic.Source F}
    {roots : List String} {fns : List Fn} {profileRows : Std.HashMap String Nat}
    (hskipNonProg : skip.all (fun nm => !isProgQName nm) = true)
    (h : checkOnlyPruned s roots fns profileRows = true) :
    ∀ f ∈ optimizeFns fns profileRows, f ∉ pruneUnreachable roots (optimizeFns fns profileRows) →
      ∀ args res, (stripBogusProgDollarAndSkip skip s.world).prepare (qualified f.name) args ≠ .ok res := by
  intro f hf hnot args res hprep
  have hns : skip.contains (qualified f.name) = false := by
    cases hc : skip.contains (qualified f.name) with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      have h1 := List.all_eq_true.mp hskipNonProg (qualified f.name) hm
      rw [isProgQName_qualified] at h1
      cases h1
  rw [stripBogusProgDollarAndSkip_prepare_of_noDollar_notSkipped skip s.world
    (head?_ne_dollar_of_qualified f.name) hns] at hprep
  have hbase := onlyPruned_of_checkOnlyPruned h f hf hnot args res
  rw [stripBogusProgDollar_prepare_of_noDollar s.world (head?_ne_dollar_of_qualified f.name)] at hbase
  exact hbase hprep

omit [Field F] [DecidableEq F] in
theorem isFixedHelperB_sound {f : Fn} (h : isFixedHelperB f = true) : IsFixedHelper f := by
  simp only [isFixedHelperB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

omit [Field F] in
private theorem stripProgWorld_body_noProgCalls {s : Generic.Source F}
    (hlib : checkLibNoProgCalls s = true) {m : String} {a : List (SourceValue F)}
    {ts : Types} {locs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hprep : (stripProgWorld s.world).prepare m a = .ok (ts, locs, body)) :
    exprCallsSatisfy (fun x => isProgQName x = false) ts body := by
  simp only [stripProgWorld] at hprep
  cases hof : (Instance.ofSymbol m).toOption with
  | none =>
    rw [hof] at hprep
    have hsf : s.program.sourceFunction? m = none := by
      simp [Program.sourceFunction?, hof]
    simp only [Source.world, sourceWorld, hsf, bind, Except.bind] at hprep
    cases hlm : lookupMap s.tables m a with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok cv =>
      rw [hlm] at hprep
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, _, rfl⟩ := hprep
      exact exprCallsSatisfy_constantExpr _ [] cv
  | some key =>
    rw [hof] at hprep
    by_cases hp : isProgQName key.name = true
    · simp [hp] at hprep
    · have hpf : isProgQName key.name = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hprep
      simp only [Source.world, sourceWorld] at hprep
      cases hsf : s.program.sourceFunction? m with
      | none =>
        rw [hsf] at hprep
        simp only [bind, Except.bind] at hprep
        cases hlm : lookupMap s.tables m a with
        | error _ => rw [hlm] at hprep; cases hprep
        | ok cv =>
          rw [hlm] at hprep
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
          obtain ⟨rfl, _, rfl⟩ := hprep
          exact exprCallsSatisfy_constantExpr _ [] cv
      | some sf =>
        rw [hsf] at hprep
        simp only [SourceFunction.prepare] at hprep
        split at hprep
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
          obtain ⟨rfl, _, rfl⟩ := hprep
          obtain ⟨key', sfn, tenv, hof', hfn, _, hsfEq⟩ := sourceFunction?_eq_some hsf
          rw [hof] at hof'
          cases hof'
          subst hsfEq
          have hmem := List.mem_of_find?_eq_some hfn
          have hname : sfn.name = key.name := by simpa using List.find?_some hfn
          have hall := List.all_eq_true.mp hlib sfn hmem
          rw [hname, hpf] at hall
          simp only [Bool.false_or] at hall
          exact exprCallsSatisfy_of_bool
            (fun _ cts hcb =>
              isProgQName_instanceName_false tenv cts (by simpa using hcb))
            hall
        · cases hprep

/-- Any prepared source passing `checkLibNoProgCalls` yields `LibSelfContained` for
`unfusedWorld s.world fns`. -/
theorem libSelfContained_unfusedWorld {s : Generic.Source F}
    (hlib : checkLibNoProgCalls s = true) (fns : List Fn) :
    LibSelfContained (unfusedWorld s.world fns) := by
  intro w1 w2 nm args h h' r haux1 haux2 hnp1 hnp2 hnm ev
  refine evalFn_transfer_closed (P := fun x => isProgQName x = false)
    (haux1.trans haux2.symm)
    (fun m a res hm hp => by rw [hnp2 m a hm, ← hnp1 m a hm]; exact hp)
    (fun m a ts locs body hm hp => ?_) hnm ev
  rw [hnp1 m a hm, unfusedWorld, overlayWorld_prepare_nonProg (stripProgWorld s.world) fns hm a] at hp
  exact stripProgWorld_body_noProgCalls hlib hp

/-- Any prepared source passing `checkLibNoProgCalls` and `fns` passing
`checkHelpersSelfContained` yields `HelpersSelfContained` for `unfusedWorld s.world fns`. -/
theorem helpersSelfContained_unfusedWorld {s : Generic.Source F} {fns : List Fn}
    (hlib : checkLibNoProgCalls s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelp : checkHelpersSelfContained fns = true) :
    HelpersSelfContained (unfusedWorld s.world fns) fns := by
  unfold checkHelpersSelfContained at hhelp
  dsimp only at hhelp
  simp only [Bool.and_eq_true] at hhelp
  obtain ⟨hfour, hall⟩ := hhelp
  let P : String → Prop :=
    fun m => isProgQName m = false ∨ ∃ f ∈ fns, IsFixedHelper f ∧ m = qualified f.name
  have hmemFixed : ∀ m,
      ((fns.filter isFixedHelperB).map fun f => qualified f.name).contains m = true →
      ∃ f ∈ fns, IsFixedHelper f ∧ m = qualified f.name := by
    intro m hm
    have hmem' : m ∈ (fns.filter isFixedHelperB).map fun f => qualified f.name := by
      simpa using hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem'
    obtain ⟨hfIn, hfB⟩ := List.mem_filter.mp hf
    exact ⟨f, hfIn, isFixedHelperB_sound hfB, rfl⟩
  intro w1 w2 nm args h h' r haux1 haux2 hnp1 hnp2 hfix1 hfix2 hnm ev
  have hPnm : P nm := by
    right
    rcases hnm with rfl | rfl | rfl | rfl
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_of_field" (by simp [u32HelperNames]))
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_shr" (by simp [u32HelperNames]))
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_shl" (by simp [u32HelperNames]))
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_mul" (by simp [u32HelperNames]))
  have hprep1 : ∀ m a, P m → w1.prepare m a = (unfusedWorld s.world fns).prepare m a := by
    intro m a hP
    rcases hP with hnp | ⟨f, hf, hfx, rfl⟩
    · exact hnp1 m a hnp
    · exact hfix1 f hf hfx a
  have hprep2 : ∀ m a, P m → w2.prepare m a = (unfusedWorld s.world fns).prepare m a := by
    intro m a hP
    rcases hP with hnp | ⟨f, hf, hfx, rfl⟩
    · exact hnp2 m a hnp
    · exact hfix2 f hf hfx a
  refine evalFn_transfer_closed (P := P) (haux1.trans haux2.symm)
    (fun m a res hP hp => by rw [hprep2 m a hP, ← hprep1 m a hP]; exact hp)
    (fun m a ts locs body hP hp => ?_) hPnm ev
  rw [hprep1 m a hP] at hp
  rcases hP with hnp | ⟨f, hf, hfx, rfl⟩
  · rw [unfusedWorld, overlayWorld_prepare_nonProg (stripProgWorld s.world) fns hnp a] at hp
    exact exprCallsSatisfy_mono (fun _ hx => .inl hx) (stripProgWorld_body_noProgCalls hlib hp)
  · have hhas := overlayWorld_hasFns (stripProgWorld s.world) hnd f hf a ts locs body hp
    obtain ⟨rfl, _, _, rfl⟩ := hhas
    have hfb : isFixedHelperB f = true := by
      simp [isFixedHelperB, hfx.1, hfx.2.1, hfx.2.2]
    have hbodyB := List.all_eq_true.mp hall f hf
    rw [hfb] at hbodyB
    simp only [Bool.not_true, Bool.false_or] at hbodyB
    have hbodyF : exprCallsBool
        (fun nm => !isProgQName nm ||
          ((fns.filter isFixedHelperB).map fun g => qualified g.name).contains nm)
        (qualifyExprF F f.body) = true := by
      rw [qualifyExprF, exprCallsBool_map]
      exact hbodyB
    refine exprCallsSatisfy_of_bool (fun cname _ hcb => ?_) hbodyF
    unfold instanceName Instance.symbol
    split
    · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcb
      rcases hcb with hnp | hfxm
      · exact .inl hnp
      · exact .inr (hmemFixed cname hfxm)
    · exact .inl (by simp [isProgQName, String.toList_ofList])

/-- Depth-preserving standard-library self-containment: any `EvalFnN` of a non-`"Prog::"`
function transfers at the exact same call depth `d` between worlds agreeing with `w0` on
auxiliary tables and non-`"Prog::"` definitions. -/
def LibSelfContainedN (w0 : World F) : Prop :=
  ∀ (w1 w2 : World F) (d : Nat) (nm : String) (args : List (SourceValue F))
    (h h' : Heap F) (r : SourceValue F),
    SameAuxWorld w1 w0 → SameAuxWorld w2 w0 →
    (∀ m a, isProgQName m = false → w1.prepare m a = w0.prepare m a) →
    (∀ m a, isProgQName m = false → w2.prepare m a = w0.prepare m a) →
    isProgQName nm = false →
    EvalFnN w1 d nm args h r h' → EvalFnN w2 d nm args h r h'

theorem LibSelfContainedN.toLibSelfContained {w0 : World F} (h : LibSelfContainedN w0) :
    LibSelfContained w0 := by
  intro w1 w2 nm args h1 h2 r ha1 ha2 hn1 hn2 hnp ev
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact (h w1 w2 d nm args h1 h2 r ha1 ha2 hn1 hn2 hnp evN).toEvalFn

/-- Depth-preserving arithmetic-helper self-containment for `Prog::u32_of_field`,
`Prog::u32_shr`, `Prog::u32_shl`, and `Prog::u32_mul`. -/
def HelpersSelfContainedN (w0 : World F) (fns : List Fn) : Prop :=
  ∀ (w1 w2 : World F) (d : Nat) (nm : String) (args : List (SourceValue F))
    (h h' : Heap F) (r : SourceValue F),
    SameAuxWorld w1 w0 → SameAuxWorld w2 w0 →
    (∀ m a, isProgQName m = false → w1.prepare m a = w0.prepare m a) →
    (∀ m a, isProgQName m = false → w2.prepare m a = w0.prepare m a) →
    (∀ f ∈ fns, IsFixedHelper f → ∀ a, w1.prepare (qualified f.name) a = w0.prepare (qualified f.name) a) →
    (∀ f ∈ fns, IsFixedHelper f → ∀ a, w2.prepare (qualified f.name) a = w0.prepare (qualified f.name) a) →
    (nm = qualified "u32_of_field" ∨ nm = qualified "u32_shr" ∨
     nm = qualified "u32_shl" ∨ nm = qualified "u32_mul") →
    EvalFnN w1 d nm args h r h' → EvalFnN w2 d nm args h r h'

theorem HelpersSelfContainedN.toHelpersSelfContained {w0 : World F} {fns : List Fn}
    (h : HelpersSelfContainedN w0 fns) : HelpersSelfContained w0 fns := by
  intro w1 w2 nm args h1 h2 r ha1 ha2 hn1 hn2 hf1 hf2 hnm ev
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact (h w1 w2 d nm args h1 h2 r ha1 ha2 hn1 hn2 hf1 hf2 hnm evN).toEvalFn

theorem libSelfContainedN_unfusedWorld {s : Generic.Source F}
    (hlib : checkLibNoProgCalls s = true) (fns : List Fn) :
    LibSelfContainedN (unfusedWorld s.world fns) := by
  intro w1 w2 d nm args h h' r haux1 haux2 hnp1 hnp2 hnm ev
  refine evalFnN_transfer_closed (P := fun x => isProgQName x = false)
    (haux1.trans haux2.symm)
    (fun m a res hm hp => by rw [hnp2 m a hm, ← hnp1 m a hm]; exact hp)
    (fun m a ts locs body hm hp => ?_) hnm ev
  rw [hnp1 m a hm, unfusedWorld, overlayWorld_prepare_nonProg (stripProgWorld s.world) fns hm a] at hp
  exact stripProgWorld_body_noProgCalls hlib hp

theorem helpersSelfContainedN_unfusedWorld {s : Generic.Source F} {fns : List Fn}
    (hlib : checkLibNoProgCalls s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelp : checkHelpersSelfContained fns = true) :
    HelpersSelfContainedN (unfusedWorld s.world fns) fns := by
  unfold checkHelpersSelfContained at hhelp
  dsimp only at hhelp
  simp only [Bool.and_eq_true] at hhelp
  obtain ⟨hfour, hall⟩ := hhelp
  let P : String → Prop :=
    fun m => isProgQName m = false ∨ ∃ f ∈ fns, IsFixedHelper f ∧ m = qualified f.name
  have hmemFixed : ∀ m,
      ((fns.filter isFixedHelperB).map fun f => qualified f.name).contains m = true →
      ∃ f ∈ fns, IsFixedHelper f ∧ m = qualified f.name := by
    intro m hm
    have hmem' : m ∈ (fns.filter isFixedHelperB).map fun f => qualified f.name := by
      simpa using hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem'
    obtain ⟨hfIn, hfB⟩ := List.mem_filter.mp hf
    exact ⟨f, hfIn, isFixedHelperB_sound hfB, rfl⟩
  intro w1 w2 d nm args h h' r haux1 haux2 hnp1 hnp2 hfix1 hfix2 hnm ev
  have hPnm : P nm := by
    right
    rcases hnm with rfl | rfl | rfl | rfl
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_of_field" (by simp [u32HelperNames]))
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_shr" (by simp [u32HelperNames]))
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_shl" (by simp [u32HelperNames]))
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_mul" (by simp [u32HelperNames]))
  have hprep1 : ∀ m a, P m → w1.prepare m a = (unfusedWorld s.world fns).prepare m a := by
    intro m a hP
    rcases hP with hnp | ⟨f, hf, hfx, rfl⟩
    · exact hnp1 m a hnp
    · exact hfix1 f hf hfx a
  have hprep2 : ∀ m a, P m → w2.prepare m a = (unfusedWorld s.world fns).prepare m a := by
    intro m a hP
    rcases hP with hnp | ⟨f, hf, hfx, rfl⟩
    · exact hnp2 m a hnp
    · exact hfix2 f hf hfx a
  refine evalFnN_transfer_closed (P := P) (haux1.trans haux2.symm)
    (fun m a res hP hp => by rw [hprep2 m a hP, ← hprep1 m a hP]; exact hp)
    (fun m a ts locs body hP hp => ?_) hPnm ev
  rw [hprep1 m a hP] at hp
  rcases hP with hnp | ⟨f, hf, hfx, rfl⟩
  · rw [unfusedWorld, overlayWorld_prepare_nonProg (stripProgWorld s.world) fns hnp a] at hp
    exact exprCallsSatisfy_mono (fun _ hx => .inl hx) (stripProgWorld_body_noProgCalls hlib hp)
  · have hhas := overlayWorld_hasFns (stripProgWorld s.world) hnd f hf a ts locs body hp
    obtain ⟨rfl, _, _, rfl⟩ := hhas
    have hfb : isFixedHelperB f = true := by
      simp [isFixedHelperB, hfx.1, hfx.2.1, hfx.2.2]
    have hbodyB := List.all_eq_true.mp hall f hf
    rw [hfb] at hbodyB
    simp only [Bool.not_true, Bool.false_or] at hbodyB
    have hbodyF : exprCallsBool
        (fun nm => !isProgQName nm ||
          ((fns.filter isFixedHelperB).map fun g => qualified g.name).contains nm)
        (qualifyExprF F f.body) = true := by
      rw [qualifyExprF, exprCallsBool_map]
      exact hbodyB
    refine exprCallsSatisfy_of_bool (fun cname _ hcb => ?_) hbodyF
    unfold instanceName Instance.symbol
    split
    · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcb
      rcases hcb with hnp | hfxm
      · exact .inl hnp
      · exact .inr (hmemFixed cname hfxm)
    · exact .inl (by simp [isProgQName, String.toList_ofList])

omit [Field F] in
private theorem stripProgAndSkipWorld_body_noProgCalls {skip : List String} {s : Generic.Source F}
    (hlib : checkLibNoProgCallsExcept skip s = true) {m : String} {a : List (SourceValue F)}
    {ts : Types} {locs : Environment F Nat} {body : Aiur.Generic.Expr F}
    (hprep : (stripProgAndSkipWorld skip s.world).prepare m a = .ok (ts, locs, body)) :
    exprCallsSatisfy (fun x => isProgQName x = false) ts body := by
  simp only [stripProgAndSkipWorld] at hprep
  cases hof : (Instance.ofSymbol m).toOption with
  | none =>
    rw [hof] at hprep
    have hsf : s.program.sourceFunction? m = none := by
      simp [Program.sourceFunction?, hof]
    simp only [Source.world, sourceWorld, hsf, bind, Except.bind] at hprep
    cases hlm : lookupMap s.tables m a with
    | error _ => rw [hlm] at hprep; cases hprep
    | ok cv =>
      rw [hlm] at hprep
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, _, rfl⟩ := hprep
      exact exprCallsSatisfy_constantExpr _ [] cv
  | some key =>
    rw [hof] at hprep
    cases hpf : isProgQName key.name with
    | true =>
      simp only [hpf, Bool.true_or, ↓reduceIte] at hprep
      cases hprep
    | false =>
      cases hsf0 : skip.contains key.name with
      | true =>
        simp only [hsf0, Bool.or_true, ↓reduceIte] at hprep
        cases hprep
      | false =>
        simp only [hpf, hsf0, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hprep
        simp only [Source.world, sourceWorld] at hprep
        cases hsf : s.program.sourceFunction? m with
        | none =>
          rw [hsf] at hprep
          simp only [bind, Except.bind] at hprep
          cases hlm : lookupMap s.tables m a with
          | error _ => rw [hlm] at hprep; cases hprep
          | ok cv =>
            rw [hlm] at hprep
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, _, rfl⟩ := hprep
            exact exprCallsSatisfy_constantExpr _ [] cv
        | some sf =>
          rw [hsf] at hprep
          simp only [SourceFunction.prepare] at hprep
          split at hprep
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
            obtain ⟨rfl, _, rfl⟩ := hprep
            obtain ⟨key', sfn, tenv, hof', hfn, _, hsfEq⟩ := sourceFunction?_eq_some hsf
            rw [hof] at hof'
            cases hof'
            subst hsfEq
            have hmem := List.mem_of_find?_eq_some hfn
            have hname : sfn.name = key.name := by simpa using List.find?_some hfn
            have hall := List.all_eq_true.mp hlib sfn hmem
            rw [hname, hpf, hsf0] at hall
            simp only [Bool.false_or] at hall
            exact exprCallsSatisfy_of_bool
              (fun _ cts hcb => by
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcb
                exact isProgQName_instanceName_false tenv cts hcb.1)
              hall
          · cases hprep

theorem libSelfContainedN_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    (hlib : checkLibNoProgCallsExcept skip s = true) (fns : List Fn) :
    LibSelfContainedN (unfusedWorldExcept skip s.world fns) := by
  intro w1 w2 d nm args h h' r haux1 haux2 hnp1 hnp2 hnm ev
  refine evalFnN_transfer_closed (P := fun x => isProgQName x = false)
    (haux1.trans haux2.symm)
    (fun m a res hm hp => by rw [hnp2 m a hm, ← hnp1 m a hm]; exact hp)
    (fun m a ts locs body hm hp => ?_) hnm ev
  rw [hnp1 m a hm, unfusedWorldExcept,
    overlayWorld_prepare_nonProg (stripProgAndSkipWorld skip s.world) fns hm a] at hp
  exact stripProgAndSkipWorld_body_noProgCalls hlib hp

theorem libSelfContained_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    (hlib : checkLibNoProgCallsExcept skip s = true) (fns : List Fn) :
    LibSelfContained (unfusedWorldExcept skip s.world fns) :=
  (libSelfContainedN_unfusedWorldExcept hlib fns).toLibSelfContained

theorem helpersSelfContainedN_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fns : List Fn}
    (hlib : checkLibNoProgCallsExcept skip s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelp : checkHelpersSelfContained fns = true) :
    HelpersSelfContainedN (unfusedWorldExcept skip s.world fns) fns := by
  unfold checkHelpersSelfContained at hhelp
  dsimp only at hhelp
  simp only [Bool.and_eq_true] at hhelp
  obtain ⟨hfour, hall⟩ := hhelp
  let P : String → Prop :=
    fun m => isProgQName m = false ∨ ∃ f ∈ fns, IsFixedHelper f ∧ m = qualified f.name
  have hmemFixed : ∀ m,
      ((fns.filter isFixedHelperB).map fun f => qualified f.name).contains m = true →
      ∃ f ∈ fns, IsFixedHelper f ∧ m = qualified f.name := by
    intro m hm
    have hmem' : m ∈ (fns.filter isFixedHelperB).map fun f => qualified f.name := by
      simpa using hm
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem'
    obtain ⟨hfIn, hfB⟩ := List.mem_filter.mp hf
    exact ⟨f, hfIn, isFixedHelperB_sound hfB, rfl⟩
  intro w1 w2 d nm args h h' r haux1 haux2 hnp1 hnp2 hfix1 hfix2 hnm ev
  have hPnm : P nm := by
    right
    rcases hnm with rfl | rfl | rfl | rfl
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_of_field" (by simp [u32HelperNames]))
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_shr" (by simp [u32HelperNames]))
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_shl" (by simp [u32HelperNames]))
    · exact hmemFixed _ (List.all_eq_true.mp hfour "u32_mul" (by simp [u32HelperNames]))
  have hprep1 : ∀ m a, P m → w1.prepare m a = (unfusedWorldExcept skip s.world fns).prepare m a := by
    intro m a hP
    rcases hP with hnp | ⟨f, hf, hfx, rfl⟩
    · exact hnp1 m a hnp
    · exact hfix1 f hf hfx a
  have hprep2 : ∀ m a, P m → w2.prepare m a = (unfusedWorldExcept skip s.world fns).prepare m a := by
    intro m a hP
    rcases hP with hnp | ⟨f, hf, hfx, rfl⟩
    · exact hnp2 m a hnp
    · exact hfix2 f hf hfx a
  refine evalFnN_transfer_closed (P := P) (haux1.trans haux2.symm)
    (fun m a res hP hp => by rw [hprep2 m a hP, ← hprep1 m a hP]; exact hp)
    (fun m a ts locs body hP hp => ?_) hPnm ev
  rw [hprep1 m a hP] at hp
  rcases hP with hnp | ⟨f, hf, hfx, rfl⟩
  · rw [unfusedWorldExcept,
      overlayWorld_prepare_nonProg (stripProgAndSkipWorld skip s.world) fns hnp a] at hp
    exact exprCallsSatisfy_mono (fun _ hx => .inl hx) (stripProgAndSkipWorld_body_noProgCalls hlib hp)
  · have hhas := overlayWorld_hasFns (stripProgAndSkipWorld skip s.world) hnd f hf a ts locs body hp
    obtain ⟨rfl, _, _, rfl⟩ := hhas
    have hfb : isFixedHelperB f = true := by
      simp [isFixedHelperB, hfx.1, hfx.2.1, hfx.2.2]
    have hbodyB := List.all_eq_true.mp hall f hf
    rw [hfb] at hbodyB
    simp only [Bool.not_true, Bool.false_or] at hbodyB
    have hbodyF : exprCallsBool
        (fun nm => !isProgQName nm ||
          ((fns.filter isFixedHelperB).map fun g => qualified g.name).contains nm)
        (qualifyExprF F f.body) = true := by
      rw [qualifyExprF, exprCallsBool_map]
      exact hbodyB
    refine exprCallsSatisfy_of_bool (fun cname _ hcb => ?_) hbodyF
    unfold instanceName Instance.symbol
    split
    · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcb
      rcases hcb with hnp | hfxm
      · exact .inl hnp
      · exact .inr (hmemFixed cname hfxm)
    · exact .inl (by simp [isProgQName, String.toList_ofList])

theorem helpersSelfContained_unfusedWorldExcept {skip : List String} {s : Generic.Source F}
    {fns : List Fn}
    (hlib : checkLibNoProgCallsExcept skip s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelp : checkHelpersSelfContained fns = true) :
    HelpersSelfContained (unfusedWorldExcept skip s.world fns) fns :=
  (helpersSelfContainedN_unfusedWorldExcept hlib hnd hhelp).toHelpersSelfContained

end DriverChecks

section WorldTransferHelpers

variable {F : Type} [Field F] [DecidableEq F]

/-- Transfer any non-`"Prog::"` `EvalFn` from `unfusedWorld s.world fns` back to `s.world`. -/
theorem evalFn_unfusedWorld_to_source {s : Generic.Source F}
    (hlib : checkLibNoProgCalls s = true) (fns : List Fn)
    {nm : String} (hnp : isProgQName nm = false)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn (unfusedWorld s.world fns) nm args h r h') :
    EvalFn s.world nm args h r h' := by
  have hL := libSelfContained_unfusedWorld hlib fns
  have evStrip : EvalFn (stripProgWorld s.world) nm args h r h' :=
    hL (unfusedWorld s.world fns) (stripProgWorld s.world) nm args h h' r
      (.refl _) (sameAuxWorld_overlayWorld (stripProgWorld s.world) fns).symm
      (fun _ _ _ => rfl)
      (fun m a hm => (overlayWorld_prepare_nonProg (stripProgWorld s.world) fns hm a).symm)
      hnp ev
  exact evalFn_of_worldSub (worldSub_stripProgWorld s.world) evStrip

/-- Exact-depth transfer of any non-`"Prog::"` `EvalFnN` from `unfusedWorld s.world fns` back
to `s.world`. -/
theorem evalFnN_unfusedWorld_to_source {s : Generic.Source F}
    (hlib : checkLibNoProgCalls s = true) (fns : List Fn)
    {d : Nat} {nm : String} (hnp : isProgQName nm = false)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN (unfusedWorld s.world fns) d nm args h r h') :
    EvalFnN s.world d nm args h r h' := by
  have hL := libSelfContainedN_unfusedWorld hlib fns
  have evStrip : EvalFnN (stripProgWorld s.world) d nm args h r h' :=
    hL (unfusedWorld s.world fns) (stripProgWorld s.world) d nm args h h' r
      (.refl _) (sameAuxWorld_overlayWorld (stripProgWorld s.world) fns).symm
      (fun _ _ _ => rfl)
      (fun m a hm => (overlayWorld_prepare_nonProg (stripProgWorld s.world) fns hm a).symm)
      hnp ev
  exact evalFnN_of_worldSub (worldSub_stripProgWorld s.world) evStrip

/-- Exact-depth transfer of any non-`"Prog::"` `EvalFnN` from `unfusedWorldExcept skip s.world fns`
back to `s.world`. -/
theorem evalFnN_unfusedWorldExcept_to_source {skip : List String} {s : Generic.Source F}
    (hlib : checkLibNoProgCallsExcept skip s = true) (fns : List Fn)
    {d : Nat} {nm : String} (hnp : isProgQName nm = false)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFnN (unfusedWorldExcept skip s.world fns) d nm args h r h') :
    EvalFnN s.world d nm args h r h' := by
  have hL := libSelfContainedN_unfusedWorldExcept hlib fns
  have evStrip : EvalFnN (stripProgAndSkipWorld skip s.world) d nm args h r h' :=
    hL (unfusedWorldExcept skip s.world fns) (stripProgAndSkipWorld skip s.world) d nm args h h' r
      (.refl _) (sameAuxWorld_overlayWorld (stripProgAndSkipWorld skip s.world) fns).symm
      (fun _ _ _ => rfl)
      (fun m a hm => (overlayWorld_prepare_nonProg (stripProgAndSkipWorld skip s.world) fns hm a).symm)
      hnp ev
  exact evalFnN_of_worldSub (worldSub_stripProgAndSkipWorld skip s.world) evStrip

/-- Transfer any non-`"Prog::"` `EvalFn` from `unfusedWorldExcept skip s.world fns` back to `s.world`. -/
theorem evalFn_unfusedWorldExcept_to_source {skip : List String} {s : Generic.Source F}
    (hlib : checkLibNoProgCallsExcept skip s = true) (fns : List Fn)
    {nm : String} (hnp : isProgQName nm = false)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn (unfusedWorldExcept skip s.world fns) nm args h r h') :
    EvalFn s.world nm args h r h' := by
  obtain ⟨d, evN⟩ := EvalFnN.ofEvalFn ev
  exact (evalFnN_unfusedWorldExcept_to_source hlib fns hnp evN).toEvalFn

theorem byteCheckSpec_transfer {w1 w2 : World F}
    (htr : ∀ nm args h r h', isProgQName nm = false →
      EvalFn w1 nm args h r h' → EvalFn w2 nm args h r h')
    {b : Bool} (hb : ByteCheckSpec w2 b) : ByteCheckSpec w1 b := by
  cases b with
  | false =>
    intro v h r h' ev
    exact hb v h r h' (htr "U8Byte::check" [v] h r h' (by decide) ev)
  | true =>
    intro v1 v2 h r h' ev
    exact hb v1 v2 h r h' (htr "UInt8::from_fields" [v1, v2] h r h' (by decide) ev)

theorem u64Contracts_transfer {w1 w2 : World F}
    (htr : ∀ nm args h r h', isProgQName nm = false →
      EvalFn w1 nm args h r h' → EvalFn w2 nm args h r h')
    (hc : U64Contracts w2) : U64Contracts w1 where
  to_field := fun n w h r h' hw ev =>
    hc.to_field n w h r h' hw (htr "UInt64::to_field" [w] h r h' (by decide) ev)
  from_field := fun v h r h' ev =>
    hc.from_field v h r h' (htr "UInt64::from_field" [v] h r h' (by decide) ev)
  is_zero := fun n w h r h' hw ev =>
    hc.is_zero n w h r h' hw (htr "UInt64::is_zero" [w] h r h' (by decide) ev)
  sub_with_borrow := fun a b wa wb h r h' ha hb ev =>
    hc.sub_with_borrow a b wa wb h r h' ha hb (htr "UInt64::sub_with_borrow" [wa, wb] h r h' (by decide) ev)
  mul := fun a b wa wb h r h' ha hb ev =>
    hc.mul a b wa wb h r h' ha hb (htr "UInt64::mul" [wa, wb] h r h' (by decide) ev)
  and := fun a b wa wb h r h' ha hb ev =>
    hc.and a b wa wb h r h' ha hb (htr "UInt64::and" [wa, wb] h r h' (by decide) ev)
  or := fun a b wa wb h r h' ha hb ev =>
    hc.or a b wa wb h r h' ha hb (htr "UInt64::or" [wa, wb] h r h' (by decide) ev)
  xor := fun a b wa wb h r h' ha hb ev =>
    hc.xor a b wa wb h r h' ha hb (htr "UInt64::xor" [wa, wb] h r h' (by decide) ev)

theorem u32LibraryContracts_transfer {w1 w2 : World F}
    (htr : ∀ nm args h r h', isProgQName nm = false →
      EvalFn w1 nm args h r h' → EvalFn w2 nm args h r h')
    (hc : U32LibraryContracts w2) : U32LibraryContracts w1 where
  u8_to_field := fun v h r h' ev =>
    hc.u8_to_field v h r h' (htr "UInt8::to_field" [v] h r h' (by decide) ev)
  u8_from_fields := fun v1 v2 h r h' ev =>
    hc.u8_from_fields v1 v2 h r h' (htr "UInt8::from_fields" [v1, v2] h r h' (by decide) ev)
  u8_xor := fun a b h r h' ha hb ev =>
    hc.u8_xor a b h r h' ha hb (htr "UInt8::xor" _ h r h' (by decide) ev)
  u8_and := fun a b h r h' ha hb ev =>
    hc.u8_and a b h r h' ha hb (htr "UInt8::and" _ h r h' (by decide) ev)
  u8_or := fun a b h r h' ha hb ev =>
    hc.u8_or a b h r h' ha hb (htr "UInt8::or" _ h r h' (by decide) ev)
  u8_raw_xor := fun a b h r h' ha hb ev =>
    hc.u8_raw_xor a b h r h' ha hb (htr "UInt8::raw_xor" _ h r h' (by decide) ev)
  u8_raw_and := fun a b h r h' ha hb ev =>
    hc.u8_raw_and a b h r h' ha hb (htr "UInt8::raw_and" _ h r h' (by decide) ev)
  u8_raw_or := fun a b h r h' ha hb ev =>
    hc.u8_raw_or a b h r h' ha hb (htr "UInt8::raw_or" _ h r h' (by decide) ev)
  from_bytes := fun n w h r h' hw ev =>
    hc.from_bytes n w h r h' hw (htr "UInt32::from_bytes" [w] h r h' (by decide) ev)
  to_bytes := fun n w h r h' hw ev =>
    hc.to_bytes n w h r h' hw (htr "UInt32::to_bytes" [w] h r h' (by decide) ev)
  compact := fun n w h r h' hw ev =>
    hc.compact n w h r h' hw (htr "UInt32::compact" [w] h r h' (by decide) ev)
  compact_field := fun v h r h' ev =>
    hc.compact_field v h r h' (htr "UInt32::compact_field" [v] h r h' (by decide) ev)
  from_fields := fun v0 v1 v2 v3 h r h' ev =>
    hc.from_fields v0 v1 v2 v3 h r h' (htr "UInt32::from_fields" _ h r h' (by decide) ev)
  from_field := fun v h r h' ev =>
    hc.from_field v h r h' (htr "UInt32::from_field" [v] h r h' (by decide) ev)
  add := fun a b wa wb h r h' ha hb ev =>
    hc.add a b wa wb h r h' ha hb (htr "UInt32::add" [wa, wb] h r h' (by decide) ev)
  add3 := fun a b c wa wb wc h r h' ha hb hcw ev =>
    hc.add3 a b c wa wb wc h r h' ha hb hcw (htr "UInt32::add3" [wa, wb, wc] h r h' (by decide) ev)
  sub_borrow := fun a b h r h' ha hb ev =>
    hc.sub_borrow a b h r h' ha hb (htr "UInt32::sub_borrow" _ h r h' (by decide) ev)
  sub := fun a b wa wb h r h' ha hb ev =>
    hc.sub a b wa wb h r h' ha hb (htr "UInt32::sub" [wa, wb] h r h' (by decide) ev)
  compact_less_than := fun a b h r h' ha hb ev =>
    hc.compact_less_than a b h r h' ha hb (htr "UInt32::compact_less_than" _ h r h' (by decide) ev)
  less_than := fun a b wa wb h r h' ha hb ev =>
    hc.less_than a b wa wb h r h' ha hb (htr "UInt32::less_than" [wa, wb] h r h' (by decide) ev)
  xor := fun a b wa wb h r h' ha hb ev =>
    hc.xor a b wa wb h r h' ha hb (htr "UInt32::xor" [wa, wb] h r h' (by decide) ev)
  and := fun a b wa wb h r h' ha hb ev =>
    hc.and a b wa wb h r h' ha hb (htr "UInt32::and" [wa, wb] h r h' (by decide) ev)
  or := fun a b wa wb h r h' ha hb ev =>
    hc.or a b wa wb h r h' ha hb (htr "UInt32::or" [wa, wb] h r h' (by decide) ev)
  rotr8 := fun a wa h r h' ha ev =>
    hc.rotr8 a wa h r h' ha (htr "UInt32::rotr8" [wa] h r h' (by decide) ev)
  rotr16 := fun a wa h r h' ha ev =>
    hc.rotr16 a wa h r h' ha (htr "UInt32::rotr16" [wa] h r h' (by decide) ev)


end WorldTransferHelpers

end IxCC.AiurBackend.InlineFuseDriverBridge
