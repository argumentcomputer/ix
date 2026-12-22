import IxCCAiur.InlineFuseCheck
import IxCCAiur.TypedBackward
import Aiur.Generic.SymbolFacts

set_option linter.unusedTactic false

/-! # Driver Bridge for `InlineFuseCheck` and Reference World Construction

Connects the computable `InlineFuse` side-condition checker
(`InlineFuseCheck.checkInlineFuseSideCond`) and source-level world checks
(`TypedWorld.checkTypedWorld`, `World.checkFunction`, `World.checkNoFunction`)
directly to `InlineFuseProof.inlineFuse_backward_checked` and
`TypedBackward.typed_backward_sound`, without editing `Driver.lean`.

## Key Components

1. **Closed-callset world transfer (`evalFn_transfer_closed`)**:
   If a predicate `P : String → Prop` on callable names is closed under every
   body prepared in `w1`, and `w1`/`w2` agree on auxiliary tables and `.ok`
   preparations on `P`, then every `EvalFn w1` on a name in `P` transfers to
   `EvalFn w2`.
2. **World masking (`stripProgWorld`, `stripBogusProgDollar`, `unfusedWorld`)**:
   - `stripProgWorld w` removes all `"Prog::"` function bindings (including any
     `$`-wrapped instance symbol whose base name begins with `"Prog::"`),
     yielding `WorldSub (stripProgWorld w) w`.
   - `stripBogusProgDollar w` masks only `$`-prefixed symbols whose base name
     begins with `"Prog::"`. Under computable checks (`checkNoDollarCalls`,
     `checkProgNonGeneric`, `checkNoDollarMaps`), every `EvalFn s.world` on a
     plain entrypoint lifts into `stripBogusProgDollar s.world`.
   - `unfusedWorld base fns := overlayWorld (stripProgWorld base) fns`
     automatically supplies `WorldHasFns`, `WorldProvidesFns`, `SameAuxWorld`,
     and non-`"Prog::"` agreement with `stripBogusProgDollar base`, and
     discharges `LibSelfContained` and `HelpersSelfContained` from computable
     Boolean checks (`checkLibNoProgCalls`, `checkHelpersSelfContained`).
3. **Driver-level wrappers**:
   - `checkInlineFuseDriver`: single computable gate combining
     `checkInlineFuseSideCond`, tier table/library checks, pruned-function
     checks, non-dollar / non-generic guards, and library/helper containment.
   - `inlineFuse_driver_backward`, `inlineFuse_driver_entry_backward`, and
     `inlineFuse_driver_typed_backward`: lift an execution in the pruned fused
     source `sPruned.world` into `unfusedWorld sPruned.world fns` and through
     `TypedBackward.typed_backward_sound` to `Fir.run`.
   - `inlineFuse_twoSource_driver_backward`: connects a separately prepared and
     checked unfused source `sOrig` (`checkTypedWorld sOrig lpOrig = true`) and
     pruned source `sPruned` directly to `inlineFuse_backward_checked` and
     `TypedLoweredWorld`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.InlineFuseDriverBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Gadgets
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedBackward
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

/-- Combined computable driver check on a pruned fused source `sPruned` and unfused
`LoweredProgram` `lpOrig`. -/
def checkInlineFuseDriver (sPruned : Generic.Source F) (roots : List String)
    (lpOrig : LoweredProgram) (profileRows : Std.HashMap String Nat := {}) : Bool :=
  checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions &&
  checkTypedTier sPruned lpOrig.tier &&
  checkPrunedFunctions sPruned roots lpOrig.program.functions profileRows &&
  checkOnlyPruned sPruned roots lpOrig.program.functions profileRows &&
  checkNoDollarCalls sPruned &&
  checkProgNonGeneric sPruned &&
  checkNoDollarMaps sPruned &&
  checkLibNoProgCalls sPruned &&
  checkHelpersSelfContained lpOrig.program.functions

/-- Combined computable driver check exempting outer non-`"Prog::"` wrapper names in `skip`
(e.g., `skip := ["IxVM::verify_claim"]`, closing `A1-7`). -/
def checkInlineFuseDriverExcept (skip : List String) (sPruned : Generic.Source F)
    (roots : List String) (lpOrig : LoweredProgram)
    (profileRows : Std.HashMap String Nat := {}) : Bool :=
  skip.all (fun nm => !isProgQName nm) &&
  checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions &&
  checkTypedTier sPruned lpOrig.tier &&
  checkPrunedFunctions sPruned roots lpOrig.program.functions profileRows &&
  checkOnlyPruned sPruned roots lpOrig.program.functions profileRows &&
  checkNoDollarCalls sPruned &&
  checkNoCallsTo skip sPruned &&
  checkProgNonGeneric sPruned &&
  checkNoDollarMaps sPruned &&
  checkLibNoProgCallsExcept skip sPruned &&
  checkHelpersSelfContained lpOrig.program.functions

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

/-! ## Section 4: `TypedLoweredWorld` Transfer and Driver-Level Backward Bridges -/

section DriverBridges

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

/-- Discharge `TypedLoweredWorld` for `unfusedWorld s.world lpOrig.program.functions`
directly from `checkTypedTier s lpOrig.tier`, `checkLibNoProgCalls s`, and function-name
uniqueness (no duplicate preparation of the unfused source required). -/
theorem typedLoweredWorld_unfusedWorld (fc : FieldCompatible64 F)
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lpOrig)
    {s : Generic.Source F}
    (htier : checkTypedTier s lpOrig.tier = true)
    (hlib : checkLibNoProgCalls s = true)
    (hnd : (lpOrig.program.functions.map (·.name)).Nodup) :
    TypedLoweredWorld P cert sched lpOrig (unfusedWorld s.world lpOrig.program.functions) := by
  have htr : ∀ nm args h r h', isProgQName nm = false →
      EvalFn (unfusedWorld s.world lpOrig.program.functions) nm args h r h' →
      EvalFn s.world nm args h r h' :=
    fun _ _ _ _ _ hnp ev => evalFn_unfusedWorld_to_source hlib lpOrig.program.functions hnp ev
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, overlayWorld_hasFns (stripProgWorld s.world) hnd⟩
  · intro hne
    apply byteCheckSpec_transfer htr
    cases ht : lpOrig.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htier
      exact byteCheckSpec_false_of_check htier
    | u32 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1 htier.2).u8_from_fields
    | u64 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact byteCheckSpec_true_of_u64LibraryWorld
        (u64LibraryWorld_of_check s (u8TablesMatch_of_check htier.1.1) htier.2)
  · intro hu64
    apply u64Contracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact U64Contracts.ofLibraryWorld
      (u64LibraryWorld_of_check s (u8TablesMatch_of_check htier.1.1) htier.2)
      fc.toFieldCompatible
  · intro hu64
    apply u32LibraryContracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1.1 htier.1.2

/-- Discharge `TypedLoweredWorld` for `unfusedWorldExcept skip s.world lpOrig.program.functions`. -/
theorem typedLoweredWorld_unfusedWorldExcept (fc : FieldCompatible64 F)
    {skip : List String}
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lpOrig)
    {s : Generic.Source F}
    (htier : checkTypedTier s lpOrig.tier = true)
    (hlib : checkLibNoProgCallsExcept skip s = true)
    (hnd : (lpOrig.program.functions.map (·.name)).Nodup) :
    TypedLoweredWorld P cert sched lpOrig
      (unfusedWorldExcept skip s.world lpOrig.program.functions) := by
  have htr : ∀ nm args h r h', isProgQName nm = false →
      EvalFn (unfusedWorldExcept skip s.world lpOrig.program.functions) nm args h r h' →
      EvalFn s.world nm args h r h' :=
    fun _ _ _ _ _ hnp ev =>
      evalFn_unfusedWorldExcept_to_source hlib lpOrig.program.functions hnp ev
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, overlayWorld_hasFns (stripProgAndSkipWorld skip s.world) hnd⟩
  · intro hne
    apply byteCheckSpec_transfer htr
    cases ht : lpOrig.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htier
      exact byteCheckSpec_false_of_check htier
    | u32 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1 htier.2).u8_from_fields
    | u64 =>
      rw [ht] at htier
      simp only [checkTypedTier, Bool.and_eq_true] at htier
      exact byteCheckSpec_true_of_u64LibraryWorld
        (u64LibraryWorld_of_check s (u8TablesMatch_of_check htier.1.1) htier.2)
  · intro hu64
    apply u64Contracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact U64Contracts.ofLibraryWorld
      (u64LibraryWorld_of_check s (u8TablesMatch_of_check htier.1.1) htier.2)
      fc.toFieldCompatible
  · intro hu64
    apply u32LibraryContracts_transfer htr
    rw [hu64] at htier
    simp only [checkTypedTier, Bool.and_eq_true] at htier
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htier.1.1 htier.1.2

private theorem unpack_checkInlineFuseDriver {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {profileRows : Std.HashMap String Nat}
    (h : checkInlineFuseDriver sPruned roots lpOrig profileRows = true) :
    checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions = true ∧
    checkTypedTier sPruned lpOrig.tier = true ∧
    checkPrunedFunctions sPruned roots lpOrig.program.functions profileRows = true ∧
    checkOnlyPruned sPruned roots lpOrig.program.functions profileRows = true ∧
    checkNoDollarCalls sPruned = true ∧
    checkProgNonGeneric sPruned = true ∧
    checkNoDollarMaps sPruned = true ∧
    checkLibNoProgCalls sPruned = true ∧
    checkHelpersSelfContained lpOrig.program.functions = true := by
  unfold checkInlineFuseDriver at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2,
    h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Driver-level `InlineFuse` backward bridge (single prepared pruned source):**
connects `checkInlineFuseDriver sPruned roots lpOrig profileRows = true` directly to
`InlineFuseProof.inlineFuse_backward_checked`, lifting any `EvalFn sPruned.world` on a
function in `lpOrig.program.functions` into `unfusedWorld sPruned.world lpOrig.program.functions`. -/
theorem inlineFuse_driver_backward {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriver sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpec (unfusedWorld sPruned.world lpOrig.program.functions))
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hsig : fnSigsOf lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFn sPruned.world qnm args h r h') :
    EvalFn (unfusedWorld sPruned.world lpOrig.program.functions) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r := by
  obtain ⟨hchk, _, hpruned, honly, hndCalls, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriver hdrv
  have hnd := (checkInlineFuseSideCond_sound hchk).nodup
  have evClean : EvalFn (stripBogusProgDollar sPruned.world) qnm args h r h' :=
    evalFn_to_stripBogusProgDollar hndCalls hng hmaps hqnd ev
  exact inlineFuse_backward_checked
    (wPruned := stripBogusProgDollar sPruned.world)
    (wOrig := unfusedWorld sPruned.world lpOrig.program.functions)
    hchk
    ((sameAuxWorld_stripBogusProgDollar sPruned.world).trans
      (sameAuxWorld_unfusedWorld sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollar_worldHasFns sPruned.world (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned honly)
    (overlayWorld_hasFns (stripProgWorld sPruned.world) hnd)
    (overlayWorld_providesFns (stripProgWorld sPruned.world) hnd)
    (fun m a hm => stripBogusProgDollar_prepare_nonProg sPruned.world lpOrig.program.functions hm a)
    (libSelfContained_unfusedWorld hlib lpOrig.program.functions)
    (helpersSelfContained_unfusedWorld hlib hnd hhelp)
    spec0 hsig hargs evClean

/-- **Driver-level `InlineFuse` entrypoint bridge (automatic `ValOk` discharge):**
for any `Field`-only entrypoint `f ∈ lpOrig.program.functions`, lifts
`EvalFn sPruned.world (qualified f.name)` straight into
`EvalFn (unfusedWorld sPruned.world lpOrig.program.functions) (qualified f.name)`. -/
theorem inlineFuse_driver_entry_backward {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriver sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpec (unfusedWorld sPruned.world lpOrig.program.functions))
    {f : Fn} (hf : f ∈ lpOrig.program.functions)
    (hfo : ∀ p ∈ f.params, isFieldOnlyTy p.2 = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalFn sPruned.world (qualified f.name) args h r h') :
    EvalFn (unfusedWorld sPruned.world lpOrig.program.functions) (qualified f.name) args h r h' := by
  obtain ⟨hchk, _, hpruned, honly, hndCalls, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriver hdrv
  have hok0 := checkInlineFuseSideCond_sound hchk
  have evClean : EvalFn (stripBogusProgDollar sPruned.world) (qualified f.name) args h r h' :=
    evalFn_to_stripBogusProgDollar hndCalls hng hmaps (head?_ne_dollar_of_qualified f.name) ev
  exact inlineFuse_entry_backward
    (wPruned := stripBogusProgDollar sPruned.world)
    (wOrig := unfusedWorld sPruned.world lpOrig.program.functions)
    hok0
    ((sameAuxWorld_stripBogusProgDollar sPruned.world).trans
      (sameAuxWorld_unfusedWorld sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollar_worldHasFns sPruned.world (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned honly)
    (overlayWorld_hasFns (stripProgWorld sPruned.world) hok0.nodup)
    (overlayWorld_providesFns (stripProgWorld sPruned.world) hok0.nodup)
    (fun m a hm => stripBogusProgDollar_prepare_nonProg sPruned.world lpOrig.program.functions hm a)
    (libSelfContained_unfusedWorld hlib lpOrig.program.functions)
    (helpersSelfContained_unfusedWorld hlib hok0.nodup hhelp)
    spec0 hf hfo hlen evClean

/-- **End-to-end driver bridge composing `InlineFuse` with `TypedBackward.typed_backward_sound`:**
any `EvalFn` in the fused & pruned source `sPruned.world` on a `Fir` function `Prog::f<fid>`
lifts through `inlineFuse_driver_backward` and `typedLoweredWorld_unfusedWorld` directly to a
terminating `Fir.run P k fid vs = .ok v` with `TVR`-related output. -/
theorem inlineFuse_driver_typed_backward (fc : FieldCompatible64 F)
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram} {sPruned : Generic.Source F} {roots : List String}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lpOrig)
    (hnc : natCoreProgram P cert = true)
    (hdrv : checkInlineFuseDriver sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpec (unfusedWorld sPruned.world lpOrig.program.functions))
    {fid : Fir.FunId} {fd : Fir.Fun} (hfun : P.fun? fid = some fd) (hsz : fid < P.size)
    {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOf lpOrig.program.functions (qualified (funName fid)) = some (ptys, rty))
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys ws)
    (htvrs : TVRs P cert (scanFeatures P) h
      ((fd.params.map Prod.fst).map fun p => repOf P cert (scanFeatures P) ((cert.fn fid).var p))
      vs ws)
    (hvsOk : Fir.Shape.ValsOk cert dummyEnc (cert.fn fid).params vs)
    (ev : EvalFn sPruned.world (qualified (funName fid)) ws h r h') :
    ∃ k v, Fir.run P k fid vs = .ok v ∧
      TVR P cert (scanFeatures P) h' (repOf P cert (scanFeatures P) (cert.fn fid).ret) v r := by
  obtain ⟨hchk, htier, _, _, _, _, _, hlib, _⟩ := unpack_checkInlineFuseDriver hdrv
  have hnd := (checkInlineFuseSideCond_sound hchk).nodup
  have lwOrig : TypedLoweredWorld P cert sched lpOrig
      (unfusedWorld sPruned.world lpOrig.program.functions) :=
    typedLoweredWorld_unfusedWorld fc hlow htier hlib hnd
  have evOrig : EvalFn (unfusedWorld sPruned.world lpOrig.program.functions)
      (qualified (funName fid)) ws h r h' :=
    (inlineFuse_driver_backward hdrv spec0 (head?_ne_dollar_of_qualified (funName fid))
      hsig hargs ev).1
  exact typed_backward_sound fc lwOrig (natCoreProgram_coreProgram hnc) hfun hsz htvrs hvsOk evOrig

/-- **Two-source driver bridge (`sPruned` + checked unfused `sOrig`):**
connects a separately prepared unfused source `sOrig` checked with
`TypedWorld.checkTypedWorld sOrig lpOrig = true` and a fused & pruned source `sPruned`
directly through `inlineFuse_backward_checked`, producing both the lifted `EvalFn` in
`unfusedWorld sOrig.world lpOrig.program.functions` and `TypedLoweredWorld` for it. -/
theorem inlineFuse_twoSource_driver_backward (fc : FieldCompatible64 F)
    {P : Fir.Program} {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lpOrig : LoweredProgram} {sPruned sOrig : Generic.Source F} {roots : List String}
    {profileRows : Std.HashMap String Nat}
    (hlow : TypedLower.lowerProgram P cert sched = .ok lpOrig)
    (hchk : checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions = true)
    (hOrigChk : checkTypedWorld sOrig lpOrig = true)
    (hPrunedChk : checkPrunedFunctions sPruned roots lpOrig.program.functions profileRows = true)
    (hOnlyChk : checkOnlyPruned sPruned roots lpOrig.program.functions profileRows = true)
    (hndCalls : checkNoDollarCalls sPruned = true)
    (hng : checkProgNonGeneric sPruned = true)
    (hmaps : checkNoDollarMaps sPruned = true)
    (hlibOrig : checkLibNoProgCalls sOrig = true)
    (hhelp : checkHelpersSelfContained lpOrig.program.functions = true)
    (hauxSrc : SameAuxWorld sPruned.world sOrig.world)
    (hNonProgSrc : ∀ m a, isProgQName m = false →
      (stripBogusProgDollar sPruned.world).prepare m a = (stripProgWorld sOrig.world).prepare m a)
    (spec0 : U32WorldSpec (unfusedWorld sOrig.world lpOrig.program.functions))
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hsig : fnSigsOf lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFn sPruned.world qnm args h r h') :
    TypedLoweredWorld P cert sched lpOrig (unfusedWorld sOrig.world lpOrig.program.functions) ∧
      EvalFn (unfusedWorld sOrig.world lpOrig.program.functions) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r := by
  have hnd := (checkInlineFuseSideCond_sound hchk).nodup
  have htierOrig : checkTypedTier sOrig lpOrig.tier = true := by
    unfold checkTypedWorld at hOrigChk
    simp only [Bool.and_eq_true] at hOrigChk
    have h1 := hOrigChk.1
    cases ht : lpOrig.tier with
    | none => rfl
    | byte256 => rw [ht] at h1; exact h1
    | u32 => rw [ht] at h1; exact h1
    | u64 => rw [ht] at h1; exact h1
  have lwOrig : TypedLoweredWorld P cert sched lpOrig
      (unfusedWorld sOrig.world lpOrig.program.functions) :=
    typedLoweredWorld_unfusedWorld fc hlow htierOrig hlibOrig hnd
  have evClean : EvalFn (stripBogusProgDollar sPruned.world) qnm args h r h' :=
    evalFn_to_stripBogusProgDollar hndCalls hng hmaps hqnd ev
  have hback := inlineFuse_backward_checked
    (wPruned := stripBogusProgDollar sPruned.world)
    (wOrig := unfusedWorld sOrig.world lpOrig.program.functions)
    hchk
    (((sameAuxWorld_stripBogusProgDollar sPruned.world).trans hauxSrc).trans
      (sameAuxWorld_unfusedWorld sOrig.world lpOrig.program.functions).symm)
    (stripBogusProgDollar_worldHasFns sPruned.world (worldHasFns_of_checkPrunedFunctions hPrunedChk))
    (onlyPruned_of_checkOnlyPruned hOnlyChk)
    (overlayWorld_hasFns (stripProgWorld sOrig.world) hnd)
    (overlayWorld_providesFns (stripProgWorld sOrig.world) hnd)
    (fun m a hm => (hNonProgSrc m a hm).trans
      (overlayWorld_prepare_nonProg (stripProgWorld sOrig.world) lpOrig.program.functions hm a).symm)
    (libSelfContained_unfusedWorld hlibOrig lpOrig.program.functions)
    (helpersSelfContained_unfusedWorld hlibOrig hnd hhelp)
    spec0 hsig hargs evClean
  exact ⟨lwOrig, hback.1, hback.2⟩

end DriverBridges

/-! ## Section 5: Depth-Bounded `InlineFuse` Backward Simulation (`H4` / `R1-1`)

Preserves `EvalFnN` call-depth bounds end-to-end through `pruneUnreachable`, the 5-stage
`postInlineBody` pipeline, and all 3 rounds of `inlineAndFoldOnce`, completely eliminating
the unsatisfiable universal `hclock` hypothesis in `IxVMCertChain.ixvmC_sound_inlineFuse`. -/

section BoundedInlineFuse

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Part 5A: Depth-Bounded `U32WorldSpecBounded` & Constructive `EvalFnN` Builders -/

/-- Depth-bounded extension of `InlineFuseProof.U32WorldSpec`: every constructive forward
builder (`*_mk_N`) produces an `EvalFnN` derivation at depth `u32D` (typically a small
constant such as `40`, independent of trace size or inputs). -/
structure U32WorldSpecBounded (world : World F) (u32D : Nat) : Prop extends U32WorldSpec world where
  compact_mk_N : ∀ n w h, isU32Val n w →
    EvalFnN world u32D "UInt32::compact" [w] h (.field (n : F)) h
  compact_field_mk_N : ∀ (x : F) h,
    EvalFnN world u32D "UInt32::compact_field" [.field x] h (.field x) h
  from_fields_mk_N : ∀ n w h, isU32Val n w →
    EvalFnN world u32D "UInt32::from_fields" [w] h w h
  from_field_mk_N : ∀ n w h, isU32Val n w →
    EvalFnN world u32D "UInt32::from_field" [.field (n : F)] h w h
  u32_of_field_mk_N : ∀ n w h, n < natLimit → isU32Val (n % U32.base) w →
    EvalFnN world u32D (qualified "u32_of_field") [.field (n : F)] h w h
  add_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val ((a + b) % U32.base) wr →
    EvalFnN world u32D "UInt32::add" [wa, wb] h wr h
  sub_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val ((U32.base + a - b) % U32.base) wr →
    EvalFnN world u32D "UInt32::sub" [wa, wb] h wr h
  xor_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (Nat.xor a b) wr →
    EvalFnN world u32D "UInt32::xor" [wa, wb] h wr h
  or_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a ||| b) wr →
    EvalFnN world u32D "UInt32::or" [wa, wb] h wr h
  shr_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a >>> (b % 32)) wr →
    EvalFnN world u32D (qualified "u32_shr") [wa, wb] h wr h
  shl_mk_N : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
    isU32Val ((a <<< (b % 32)) % U32.base) wr →
    EvalFnN world u32D (qualified "u32_shl") [wa, wb] h wr h

/-- Transfer `U32WorldSpecBounded` at the exact same `u32D` across worlds agreeing on
auxiliary tables, non-`"Prog::"` definitions, and `IsFixedHelper` functions. -/
theorem U32WorldSpecBounded.transfer {w0 w' : World F} {fns : List Fn} {u32D : Nat}
    (spec : U32WorldSpecBounded w0 u32D)
    (hLibN : LibSelfContainedN w0)
    (hHelpN : HelpersSelfContainedN w0 fns)
    (haux : SameAuxWorld w' w0)
    (hNonProg : ∀ m a, isProgQName m = false → w'.prepare m a = w0.prepare m a)
    (hFixed : ∀ f ∈ fns, IsFixedHelper f → ∀ a, w'.prepare (qualified f.name) a = w0.prepare (qualified f.name) a) :
    U32WorldSpecBounded w' u32D := by
  have toW' : ∀ nm args h r h', isProgQName nm = false →
      EvalFnN w0 u32D nm args h r h' → EvalFnN w' u32D nm args h r h' :=
    fun nm args h r h' hnp ev =>
      hLibN w0 w' u32D nm args h h' r (.refl w0) haux (fun _ _ _ => rfl) hNonProg hnp ev
  have hToW' : ∀ nm args h r h',
      (nm = qualified "u32_of_field" ∨ nm = qualified "u32_shr" ∨
       nm = qualified "u32_shl" ∨ nm = qualified "u32_mul") →
      EvalFnN w0 u32D nm args h r h' → EvalFnN w' u32D nm args h r h' :=
    fun nm args h r h' hnm ev =>
      hHelpN w0 w' u32D nm args h h' r (.refl w0) haux (fun _ _ _ => rfl) hNonProg
        (fun _ _ _ _ => rfl) hFixed hnm ev
  refine
    { toU32WorldSpec := spec.toU32WorldSpec.transfer
        hLibN.toLibSelfContained hHelpN.toHelpersSelfContained haux hNonProg hFixed
      compact_mk_N := fun n w h hw => toW' _ _ _ _ _ rfl (spec.compact_mk_N n w h hw)
      compact_field_mk_N := fun x h => toW' _ _ _ _ _ rfl (spec.compact_field_mk_N x h)
      from_fields_mk_N := fun n w h hw => toW' _ _ _ _ _ rfl (spec.from_fields_mk_N n w h hw)
      from_field_mk_N := fun n w h hw => toW' _ _ _ _ _ rfl (spec.from_field_mk_N n w h hw)
      u32_of_field_mk_N := fun n w h hn hw =>
        hToW' _ _ _ _ _ (Or.inl rfl) (spec.u32_of_field_mk_N n w h hn hw)
      add_mk_N := fun a b wa wb wr h ha hb hr =>
        toW' _ _ _ _ _ rfl (spec.add_mk_N a b wa wb wr h ha hb hr)
      sub_mk_N := fun a b wa wb wr h ha hb hr =>
        toW' _ _ _ _ _ rfl (spec.sub_mk_N a b wa wb wr h ha hb hr)
      xor_mk_N := fun a b wa wb wr h ha hb hr =>
        toW' _ _ _ _ _ rfl (spec.xor_mk_N a b wa wb wr h ha hb hr)
      or_mk_N := fun a b wa wb wr h ha hb hr =>
        toW' _ _ _ _ _ rfl (spec.or_mk_N a b wa wb wr h ha hb hr)
      shr_mk_N := fun a b wa wb wr h ha hb hr =>
        hToW' _ _ _ _ _ (Or.inr (Or.inl rfl)) (spec.shr_mk_N a b wa wb wr h ha hb hr)
      shl_mk_N := fun a b wa wb wr h ha hb hr =>
        hToW' _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))) (spec.shl_mk_N a b wa wb wr h ha hb hr) }

theorem overlayPreserving_libSelfContainedN {base : World F} {orig fns : List Fn}
    (hLibN : LibSelfContainedN base) :
    LibSelfContainedN (overlayPreserving base orig fns) := by
  intro w1 w2 d nm args h h' r ha1 ha2 hn1 hn2 hnp ev
  exact hLibN w1 w2 d nm args h h' r
    (ha1.trans (sameAuxWorld_overlayPreserving base orig fns))
    (ha2.trans (sameAuxWorld_overlayPreserving base orig fns))
    (fun m a hm => (hn1 m a hm).trans (overlayPreserving_prepare_nonProg base orig fns hm a))
    (fun m a hm => (hn2 m a hm).trans (overlayPreserving_prepare_nonProg base orig fns hm a))
    hnp ev

theorem overlayPreserving_u32SpecBounded {base : World F} {orig fns : List Fn} {u32D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (spec : U32WorldSpecBounded base u32D)
    (hLibN : LibSelfContainedN base)
    (hHelpN : HelpersSelfContainedN base orig)
    (hFixed : ∀ f ∈ orig, IsFixedHelper f → f ∈ fns) :
    U32WorldSpecBounded (overlayPreserving base orig fns) u32D :=
  spec.transfer hLibN hHelpN
    (sameAuxWorld_overlayPreserving base orig fns)
    (fun _ a hm => overlayPreserving_prepare_nonProg base orig fns hm a)
    (fun f hf hfix a => overlayPreserving_prepare_orig base hnd (hFixed f hf hfix) hf a)

/-! ### Part 5B: `EvalExprN` Inversion, Local Agreement & Typed World Transfer -/

private theorem evalExprN_call3_inv {world : World F} {d : Nat} {locals : Environment F Nat}
    {name : String} {e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (.call name (some []) [e1, e2, e3]) h r h') :
    ∃ d' v1 v2 v3 h1 h2 hm, d' < d ∧
      EvalExprN world d [] locals e1 h v1 h1 ∧
      EvalExprN world d [] locals e2 h1 v2 h2 ∧
      EvalExprN world d [] locals e3 h2 v3 hm ∧
      EvalFnN world d' name [v1, v2, v3] hm r h' := by
  obtain ⟨d', vs, hm, hd', hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with
  | cons ev1 htl1 =>
    cases htl1 with
    | cons ev2 htl2 =>
      cases htl2 with
      | cons ev3 htl3 =>
        cases htl3
        exact ⟨d', _, _, _, _, _, hm, hd', ev1, ev2, ev3, hcal⟩

private theorem evalExprN_array4_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e0 e1 e2 e3 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.array [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3,
      EvalExprN world d types locals e0 h v0 h1 ∧
      EvalExprN world d types locals e1 h1 v1 h2 ∧
      EvalExprN world d types locals e2 h2 v2 h3 ∧
      EvalExprN world d types locals e3 h3 v3 h' ∧
      r = .tuple [v0, v1, v2, v3] := by
  cases ev with
  | array items =>
    cases items with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2 with | cons ev2 t3 =>
    cases t3 with | cons ev3 t4 =>
    cases t4
    exact ⟨_, _, _, _, _, _, _, ev0, ev1, ev2, ev3, rfl⟩

private theorem evalExprN_index_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {e : Aiur.Generic.Expr F} {idx : Nat}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.index e idx) h r h') :
    ∃ v, EvalExprN world d types locals e h v h' ∧ projectValue v idx = .ok r := by
  cases ev with | index evE hp => exact ⟨_, evE, hp⟩

private theorem evalExprN_let_tuple2_wild_inv {world : World F} {d : Nat} {types : Types}
    {locals : Environment F Nat} {x : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d types locals (.letValue (.tuple [.bind x, .wildcard]) e b) h r h') :
    ∃ vx vw hm,
      EvalExprN world d types locals e h (.tuple [vx, vw]) hm ∧
      EvalExprN world d types ((x, vx) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i val middle bs
    cases val with
    | tuple vs =>
      cases vs with
      | nil => simp [World.matchPattern, matchPatternWith] at hm
      | cons v0 rest =>
        cases rest with
        | nil => simp [World.matchPattern, matchPatternWith] at hm
        | cons v1 rest2 =>
          cases rest2 with
          | cons _ _ => simp [World.matchPattern, matchPatternWith] at hm
          | nil =>
            simp only [World.matchPattern] at hm
            rw [matchPatternWith] at hm
            simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
              ↓reduceIte, matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure] at hm
            rw [matchPatternWith] at hm
            simp only [pure, Except.pure] at hm
            rw [matchPatternWith] at hm
            simp only [pure, Except.pure, List.cons_append, List.nil_append,
              Except.ok.injEq, Option.some.injEq] at hm
            subst hm
            exact ⟨v0, v1, middle, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith] at hm

omit [DecidableEq F] in
private theorem qualifyExprF_letValue' (p : Lower.Pat) (x b : Lower.Expr) :
    qualifyExprF F (.letValue p x b) =
      .letValue (qualifyPatF F p) (qualifyExprF F x) (qualifyExprF F b) := by
  simp [qualifyExprF, qualifyPatF, qualifyExpr, Aiur.Generic.Expr.map]

private theorem matchPattern_bind_ok' {world : World F} {h : Heap F} (nm : String) (v : SourceValue F) :
    world.matchPattern [] h (qualifyPatF F (.bind nm)) v = .ok (some [(nm, v)]) := by
  simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith]

private theorem evalExprN_let_bind_qual_inv {world : World F} {d : Nat}
    {locals : Environment F Nat} {nm : String} {v b : Lower.Expr}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world d [] locals (qualifyExprF F (.letValue (.bind nm) v b)) h r h') :
    ∃ val hm, EvalExprN world d [] locals (qualifyExprF F v) h val hm ∧
      EvalExprN world d [] ((nm, val) :: locals) (qualifyExprF F b) hm r h' := by
  rw [qualifyExprF_letValue'] at ev
  simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map] at ev
  exact evalExprN_let_bind_inv ev

mutual

private theorem evalExprN_localsAgree_clean {world : World F} {d : Nat} :
    ∀ {e : Lower.Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      (∀ x, hasFreeVar x e = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalExprN world d [] loc1 (qualifyExprF F e) h r h' →
      EvalExprN world d [] loc2 (qualifyExprF F e) h r h'
  | .control .., _, _, _, _, _, hc, _, _ | .global .., _, _, _, _, _, hc, _, _ => by
    simp [isCleanExpr] at hc
  | .literal _, _, _, _, _, _, _, _, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
    exact .literal
  | .var nm, _, _, _, _, _, _, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    obtain ⟨hl, rfl⟩ := evalExprN_var_inv ev
    exact .var (by rw [← hag nm (by simp [hasFreeVar])]; exact hl)
  | .tuple xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items)
  | .array xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items)
  | .repeat x n, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_localsAgree_clean hc hag item)
  | .index x i, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_localsAgree_clean hc hag item) hp
  | .slice x s t, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_localsAgree_clean hc hag item) hs
  | .builtin op xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items) ha
  | .update ps xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items) ha
  | .record hd xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items)
  | .member x f, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_localsAgree_clean hc hag item) hp
  | .construct n ts c xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items)
  | .constructAs ps t c xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items)
  | .project x i, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExprN_localsAgree_clean hc hag item) hp
  | .store x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_localsAgree_clean hc hag item)
  | .load x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_localsAgree_clean hc hag item) hl
  | .hint t x ch, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_localsAgree_clean (e := x) hc hag item) ht
  | .neg x, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExprN_localsAgree_clean hc hag item) hop
  | .binary op l r, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary
        (evalExprN_localsAgree_clean hc.1 (fun x hx => hag x (by simp [hasFreeVar, hx])) el)
        (evalExprN_localsAgree_clean hc.2 (fun x hx => hag x (by simp [hasFreeVar, hx])) er) hop
  | .call nm ts xs, _, _, _, _, _, hc, hag, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call hlt items hcal =>
      exact .call hlt (evalArgsN_localsAgree_clean hc (fun x hx => hag x hx) items) hcal
  | .letValue p v b, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    obtain ⟨⟨hp, hv⟩, hb⟩ := hc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evV hm evB =>
      have hnames := matchPattern_names_of_simple hp hm
      refine .letValue
        (evalExprN_localsAgree_clean hv (fun x hx => hag x (by simp [hasFreeVar, hx])) evV) hm ?_
      apply evalExprN_localsAgree_clean hb _ evB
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
        (evalExprN_localsAgree_clean hc.1 (fun x hx => hag x (by simp [hasFreeVar, hx])) evS) hsel ?_
      apply evalExprN_localsAgree_clean hpa.2 _ evB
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

private theorem evalArgsN_localsAgree_clean {world : World F} {d : Nat} :
    ∀ {xs : List Lower.Expr} {loc1 loc2 : Environment F Nat} {h h' : Heap F}
      {ws : List (SourceValue F)},
      isCleanList xs = true →
      (∀ x, hasFreeVarList x xs = true → loc1.find? (·.1 == x) = loc2.find? (·.1 == x)) →
      EvalArgsN world d [] loc1 (xs.map (qualifyExprF F)) h ws h' →
      EvalArgsN world d [] loc2 (xs.map (qualifyExprF F)) h ws h'
  | [], _, _, _, _, _, _, _, ev => by cases ev; exact .nil
  | a :: tl, _, _, _, _, _, hc, hag, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    cases ev with
    | cons hd rest =>
      exact .cons
        (evalExprN_localsAgree_clean hc.1 (fun x hx => hag x (by simp [hasFreeVarList, hx])) hd)
        (evalArgsN_localsAgree_clean hc.2 (fun x hx => hag x (by simp [hasFreeVarList, hx])) rest)
termination_by xs => sizeOf xs

end

omit [Field F] [DecidableEq F] in
private theorem mem_zip_of_getElem?' {α β : Type} {xs : List α} {ys : List β} {i : Nat}
    {a : α} {b : β} (hx : xs[i]? = some a) (hy : ys[i]? = some b) : (a, b) ∈ xs.zip ys := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons x tl ih =>
    cases ys with
    | nil => simp at hy
    | cons y tl' =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
        subst hx; subst hy
        exact List.mem_cons_self
      | succ j =>
        exact List.mem_cons_of_mem _ (ih hx hy)

omit [Field F] [DecidableEq F] in
private theorem find?_eq_of_nodup' {fns : List Fn} (hnd : (fns.map (·.name)).Nodup)
    {f : Fn} (hf : f ∈ fns) :
    fns.find? (fun g => qualified g.name == qualified f.name) = some f := by
  induction fns with
  | nil => cases hf
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hf with rfl | htl
    · simp
    · have hne : hd.name ≠ f.name := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨f, htl, rfl⟩)
      have hqne : qualified hd.name ≠ qualified f.name := fun h => hne (qualified_inj h)
      simp only [List.find?_cons, beq_false_of_ne hqne]
      exact ih hnd.2 htl

section TransferTypedN

set_option linter.unusedSectionVars false

private theorem transfer_matchPattern' {w1 w2 : World F} (haux : SameAuxWorld w1 w2)
    {h : Heap F} {p : Lower.Pat} {v : SourceValue F} {bs : Environment F Nat}
    (hm : w1.matchPattern [] h (qualifyPatF F p) v = .ok (some bs)) :
    w2.matchPattern [] h (qualifyPatF F p) v = .ok (some bs) := by
  rw [← haux.matchPattern_eq]; exact hm

private theorem transfer_selectArm' {w1 w2 : World F} (haux : SameAuxWorld w1 w2)
    {h : Heap F} {v : SourceValue F} {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {res : Environment F Nat × Aiur.Generic.Expr F}
    (hsel : SourceSemantics.selectArm w1 [] h v arms = .ok (some res)) :
    SourceSemantics.selectArm w2 [] h v arms = .ok (some res) := by
  rw [← haux.selectArm_eq]; exact hsel

variable {w1 w2 : World F} {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {d D : Nat}
  (haux : SameAuxWorld w1 w2)
  (hcall : ∀ d' < d, ∀ qnm ptys rty args h r h',
    sigs qnm = some (ptys, rty) →
    List.Forall₂ (ValOk enums h h.length) ptys args →
    EvalFnN w1 d' qnm args h r h' →
    ∃ d2 < D, EvalFnN w2 d2 qnm args h r h' ∧ ValOk enums h' h'.length rty r)

include haux hcall in
mutual

private theorem evalExprN_transfer_typed_N :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {e : Lower.Expr} {t : Lower.Ty}
      {h h' : Heap F} {r : SourceValue F},
      HasTy sigs enums Γ e t →
      EnvOk enums h h.length Γ locals →
      EvalExprN w1 d [] locals (qualifyExprF F e) h r h' →
      EvalExprN w2 D [] locals (qualifyExprF F e) h r h' ∧ ValOk enums h' h'.length t r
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
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N items henv xs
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
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N items henv xs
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
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
      refine ⟨.repeat item2, ValOk_array_of_elems (List.length_replicate) ?_⟩
      intro x hxMem
      rw [List.eq_of_mem_replicate hxMem]
      exact hok
  | _, _, _, _, _, _, _, .index (i := idx) hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | index item hproj =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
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
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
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
          exact hok (_, _) (mem_zip_of_getElem?' hget hgv)
      | field _ | ptr _ _ | construct _ _ _ => simp [projectValue] at hproj
  | _, _, _, _, _, _, _, .slice (t := t) (m := m) hnot hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | slice item hsliced =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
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
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N items henv xs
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
      obtain ⟨xs2, _⟩ := evalArgsN_transfer_typed_N items henv xs
      refine ⟨.builtin xs2 ha, ?_⟩
      cases op <;> (unfold builtinResultTy ValOk; cases r <;> simp)
  | _, _, _, _, _, _, _, .store hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | store item =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
      refine ⟨.store item2, ?_⟩
      unfold ValOk
      refine ⟨by simp, _, by simp, hok.mono (Heap.Extends.snoc _ _) (Nat.le_refl _)⟩
  | _, _, _, _, _, _, _, .load hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | load item hload =>
      obtain ⟨item2, hok⟩ := evalExprN_transfer_typed_N hx henv item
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
      obtain ⟨item2, _⟩ := evalExprN_transfer_typed_N hx henv item
      exact ⟨.hint item2 (by rw [← haux.typed_eq]; exact ht), ValOk_of_isFieldOnlyTy _ hfo⟩
  | _, _, _, _, _, _, _, .neg hx, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | neg item hop =>
      obtain ⟨item2, _⟩ := evalExprN_transfer_typed_N hx henv item
      exact ⟨.neg item2 hop, by simp⟩
  | _, _, _, _, _, _, _, .binary hl hr, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      obtain ⟨el2, _⟩ := evalExprN_transfer_typed_N hl henv el
      have hext := el2.heap_extends
      obtain ⟨er2, _⟩ := evalExprN_transfer_typed_N hr (henv.mono hext hext.length_le) er
      exact ⟨.binary el2 er2 hop, by simp⟩
  | _, _, _, _, _, _, _, .call (nm := nm) hsig items, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with
    | call hlt xs cal =>
      obtain ⟨xs2, hvals⟩ := evalArgsN_transfer_typed_N items henv xs
      have hinst : instanceName [] (qualifyName nm) (Option.map (List.map qualifyTy) (some [])) =
          qualifyName nm := by
        simp [instanceName, Instance.symbol]
      rw [hinst] at cal
      obtain ⟨d2, hlt2, cal2, hok⟩ := hcall _ hlt _ _ _ _ _ _ _ hsig hvals cal
      exact ⟨.call hlt2 xs2 (by rw [hinst]; exact cal2), hok⟩
  | _, _, _, _, _, _, _, .letValue hx hp hb, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evX hm evB =>
      obtain ⟨evX2, hokX⟩ := evalExprN_transfer_typed_N hx henv evX
      have hext := evX2.heap_extends
      have hm2 := transfer_matchPattern' haux hm
      have hbs := patHasTy_matchPattern hp hokX hm2
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      obtain ⟨evB2, hokB⟩ := evalExprN_transfer_typed_N hb henvB evB
      exact ⟨.letValue evX2 hm2 evB2, hokB⟩
  | _, _, _, _, _, _, _, .matchValue hs harms, henv, ev => by
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      obtain ⟨evS2, hokS⟩ := evalExprN_transfer_typed_N hs henv evS
      have hext := evS2.heap_extends
      have hsel2 := transfer_selectArm' haux hsel
      have hsel2' := hsel2
      rw [map_qualifyArmsF] at hsel2'
      obtain ⟨p, b, hmem, rfl, hm⟩ := selectArm_map_inv hsel2'
      obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
      have hbs := patHasTy_matchPattern hp hokS hm
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      obtain ⟨evB2, hokB⟩ := evalExprN_transfer_typed_N hb henvB evB
      exact ⟨.matchValue evS2 hsel2 evB2, hokB⟩
termination_by _ _ e _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_transfer_typed_N :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {xs : List Lower.Expr} {ts : List Lower.Ty}
      {h h' : Heap F} {vs : List (SourceValue F)},
      HasTyList sigs enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      EvalArgsN w1 d [] locals (xs.map (qualifyExprF F)) h vs h' →
      EvalArgsN w2 D [] locals (xs.map (qualifyExprF F)) h vs h' ∧
        List.Forall₂ (ValOk enums h' h'.length) ts vs
  | _, _, _, _, _, _, _, .nil, _, ev => by
    cases ev; exact ⟨.nil, .nil⟩
  | _, _, _, _, _, _, _, .cons hd tl, henv, ev => by
    cases ev with
    | cons evH evT =>
      obtain ⟨evH2, hokH⟩ := evalExprN_transfer_typed_N hd henv evH
      have hext1 := evH2.heap_extends
      obtain ⟨evT2, hokT⟩ := evalArgsN_transfer_typed_N tl (henv.mono hext1 hext1.length_le) evT
      have hext2 := evT2.heap_extends
      exact ⟨.cons evH2 evT2, .cons (hokH.mono hext2 hext2.length_le) hokT⟩
termination_by _ _ xs _ _ _ _ _ _ _ => sizeOf xs

end

end TransferTypedN

section ExtraSigsBridge

variable {extra : ExtraSigs}

/-- **Depth-Bounded Typed Program-Body Transformation Lifting Lemma:**
if per-body simulation lifts `EvalExprN wOrig D` (for `floor ≤ D`) to `EvalExprN wOrig (D + step)`,
then world-level `EvalFnN wOpt d` lifts to `EvalFnN wOrig ((step + 1) * d + floor + step)`. -/
theorem world_transformBodies_typed_backward_N {wOpt wOrig : World F}
    {enums : List Aiur.Generic.EnumDecl} {fns fns' : List Fn} (floor step : Nat)
    (haux : SameAuxWorld wOpt wOrig)
    (hnd : (fns.map (·.name)).Nodup)
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result)
      fns fns')
    (hOptHas : WorldHasFns wOpt fns')
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wOpt.prepare m a = wOrig.prepare m a)
    (hLibN : LibSelfContainedN wOrig)
    (spec : U32WorldSpec wOrig)
    (hWT' : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns')
    (hBodySim : ∀ f f', f ∈ fns → f' ∈ fns' →
      f'.name = f.name → f'.params = f.params → f'.result = f.result →
      ∀ D args h r h', floor ≤ D →
        List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
        EvalExprN wOrig D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExprN wOrig (D + step) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')
    {d : Nat} {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (evN : EvalFnN wOpt d qnm args h r h') :
    EvalFnN wOrig ((step + 1) * d + floor + step) qnm args h r h' ∧
      ValOk enums h' h'.length rty r := by
  have hPair : ∀ f' ∈ fns', ∃ f ∈ fns, f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result := by
    clear hnd hOptHas hOrigProv hNonProg hLibN spec hWT' hBodySim hsig hargs evN
    induction hrel with
    | nil => intro _ h; cases h
    | cons h1 _ ih =>
      intro f' hf'
      rcases List.mem_cons.mp hf' with rfl | htl
      · exact ⟨_, List.mem_cons_self, h1.1, h1.2.1, h1.2.2⟩
      · obtain ⟨f, hf, hn, hp, hr⟩ := ih f' htl
        exact ⟨f, List.mem_cons_of_mem _ hf, hn, hp, hr⟩
  have hPairRev : ∀ f ∈ fns, ∃ f' ∈ fns', f'.name = f.name := by
    clear hPair hnd hOptHas hOrigProv hNonProg hLibN spec hWT' hBodySim hsig hargs evN
    induction hrel with
    | nil => intro _ h; cases h
    | cons h1 _ ih =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | htl
      · exact ⟨_, List.mem_cons_self, h1.1⟩
      · obtain ⟨f', hf', hn⟩ := ih f htl
        exact ⟨f', List.mem_cons_of_mem _ hf', hn⟩
  revert qnm ptys rty hsig args h h' r hargs evN
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro qnm ptys rty hsig args h h' r hargs evN
    let D := (step + 1) * d + floor
    have hcall : ∀ d' < d, ∀ qnm' ptys' rty' args' h1 r1 h2,
        fnSigsOfExt enums extra fns qnm' = some (ptys', rty') →
        List.Forall₂ (ValOk enums h1 h1.length) ptys' args' →
        EvalFnN wOpt d' qnm' args' h1 r1 h2 →
        ∃ d2 < D, EvalFnN wOrig d2 qnm' args' h1 r1 h2 ∧ ValOk enums h2 h2.length rty' r1 := by
      intro d' hlt qnm' ptys' rty' args' h1 r1 h2 hs' ha' e
      obtain ⟨ev2, hok2⟩ := ih d' hlt hs' ha' e
      have hmul : (step + 1) * (d' + 1) ≤ (step + 1) * d := Nat.mul_le_mul_left (step + 1) hlt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact ⟨(step + 1) * d' + floor + step, by dsimp [D]; omega, ev2, hok2⟩
    by_cases hex : ∃ f' ∈ fns', qualified f'.name = qnm
    · obtain ⟨f', hf', rfl⟩ := hex
      obtain ⟨f, hf, hnm, hpar, hres⟩ := hPair f' hf'
      have hfind : fns.find? (fun g => qualified g.name == qualified f'.name) = some f := by
        rw [hnm]; exact find?_eq_of_nodup' hnd hf
      unfold fnSigsOfExt at hsig
      rw [hfind] at hsig
      simp only [Option.some.injEq, Prod.mk.injEq] at hsig
      obtain ⟨rfl, rfl⟩ := hsig
      cases evN with
      | intro prep body =>
        obtain ⟨rfl, hlen, rfl, rfl⟩ := hOptHas f' hf' args _ _ _ prep
        have henv : EnvOk enums h h.length f'.params ((f'.params.map Prod.fst).zip args) := by
          rw [hpar]; exact envOk_zip hargs
        have ⟨bodyOrig, hok⟩ := evalExprN_transfer_typed_N haux hcall (hWT' f' hf') henv body
        have bodyOrig' : EvalExprN wOrig D [] ((f.params.map Prod.fst).zip args)
            (qualifyExprF F f'.body) h r h' := by
          rw [← hpar]; exact bodyOrig
        have bodySim := hBodySim f f' hf hf' hnm hpar hres D args h r h' (by dsimp [D]; omega) hargs bodyOrig'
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
      have evOrig : EvalFnN wOrig d qnm args h r h' :=
        hLibN wOpt wOrig d qnm args h h' r haux (.refl wOrig) hNonProg (fun _ _ _ => rfl) hnp evN
      have hdLe : d ≤ (step + 1) * d + floor + step := by
        have h1 : d ≤ (step + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos step)
        omega
      exact ⟨evOrig.mono hdLe, libFnSigExt_valOk spec hsig hargs evOrig.toEvalFn⟩

/-! ### Part 5C: Passes 1 & 2 (`foldConstU32OfField` & `flattenLets`) at `EvalExprN` -/

private theorem foldConstU32OfFieldArms_eq_map' (arms : List (Lower.Pat × Lower.Expr)) :
    foldConstU32OfFieldArms arms = arms.map fun arm => (arm.1, foldConstU32OfField arm.2) := by
  induction arms with
  | nil => rfl
  | cons a tl ih => rcases a with ⟨p, b⟩; simp [foldConstU32OfFieldArms, ih]

mutual

private theorem evalExprN_foldConstU32OfField_backward {world : World F} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D) :
    ∀ {e : Lower.Expr} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      EvalExprN world D [] locals (qualifyExprF F (foldConstU32OfField e)) h r h' →
      EvalExprN world D [] locals (qualifyExprF F e) h r h'
  | .literal _, _, _, _, _, ev | .var _, _, _, _, _, ev
  | .global _ _, _, _, _, _, ev | .control _ _, _, _, _, _, ev => ev
  | .tuple xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_foldConstU32OfField_backward spec hu32D items)
  | .array xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_foldConstU32OfField_backward spec hu32D items)
  | .construct ty targs nm xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsN_foldConstU32OfField_backward spec hu32D items)
  | .constructAs ps ty nm xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsN_foldConstU32OfField_backward spec hu32D items)
  | .record hd xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgsN_foldConstU32OfField_backward spec hu32D items)
  | .update ps xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgsN_foldConstU32OfField_backward spec hu32D items) ha
  | .builtin op xs, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgsN_foldConstU32OfField_backward spec hu32D items) ha
  | .repeat x n, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_foldConstU32OfField_backward spec hu32D item)
  | .index x i, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_foldConstU32OfField_backward spec hu32D item) hp
  | .slice x a b, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_foldConstU32OfField_backward spec hu32D item) hs
  | .member x f, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_foldConstU32OfField_backward spec hu32D item) hp
  | .project x i, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExprN_foldConstU32OfField_backward spec hu32D item) hp
  | .store x, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_foldConstU32OfField_backward spec hu32D item)
  | .load x, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_foldConstU32OfField_backward spec hu32D item) hl
  | .hint ty x ch, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_foldConstU32OfField_backward spec hu32D item) ht
  | .neg x, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExprN_foldConstU32OfField_backward spec hu32D item) hop
  | .binary op l r, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary
        (evalExprN_foldConstU32OfField_backward spec hu32D el)
        (evalExprN_foldConstU32OfField_backward spec hu32D er) hop
  | .letValue p x b, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evX hm evB =>
      exact .letValue
        (evalExprN_foldConstU32OfField_backward spec hu32D evX) hm
        (evalExprN_foldConstU32OfField_backward spec hu32D evB)
  | .matchValue s arms, _, _, _, _, ev => by
    simp only [foldConstU32OfField, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      rw [map_qualifyArmsF, foldConstU32OfFieldArms_eq_map', List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F (foldConstU32OfField arm.2))) =
          .ok (some (_, _)) := hsel
      obtain ⟨p, b, hmem, rfl, _, hselOrig⟩ :=
        selectArm_mapBody (fun _ b => foldConstU32OfField b) hsel'
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue
        (evalExprN_foldConstU32OfField_backward spec hu32D evS)
        hselOrig
        (evalExprN_foldConstU32OfField_backward spec hu32D evB)
  | .call nm targs xs, _, _, _, _, ev => by
    unfold foldConstU32OfField at ev
    split at ev
    · next n =>
      split at ev
      · next hn =>
        simp only [qualifyExprF, qualifyExpr, TypedGadgets.qualifyName_u32_from_fields,
          TypedGadgets.qualifyName_u32_of_field, Option.map_some, List.map,
          Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨_, varr, hm, _, evArr, hfn⟩ := evalExprN_call1_inv ev
        obtain ⟨v0, v1, v2, v3, h1, h2, h3, e0, e1, e2, e3, rfl⟩ := evalExprN_array4_inv evArr
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e0
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e1
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e2
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv e3
        obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, he0, he1, he2, he3, hrU32, rfl⟩ :=
          spec.tg.from_fields _ _ _ _ _ _ _ hfn.toEvalFn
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
        exact .call hu32D (.cons .literal .nil)
          (by simpa [instanceName, Instance.symbol] using spec.u32_of_field_mk_N n _ _ hn hrU32)
      · simpa only [foldConstU32OfFieldList, foldConstU32OfField] using ev
    · simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      rw [map_qualifyExprF] at ev ⊢
      cases ev with | call hlt items hcal =>
        exact .call hlt (evalArgsN_foldConstU32OfField_backward spec hu32D items) hcal
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_foldConstU32OfField_backward {world : World F} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D) :
    ∀ {xs : List Lower.Expr} {locals : Environment F Nat} {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgsN world D [] locals ((foldConstU32OfFieldList xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs h'
  | [], _, _, _, _, ev => by cases ev; exact .nil
  | x :: xs, _, _, _, _, ev => by
    cases ev with
    | cons hd tl =>
      exact .cons
        (evalExprN_foldConstU32OfField_backward spec hu32D hd)
        (evalArgsN_foldConstU32OfField_backward spec hu32D tl)
termination_by xs => sizeOf xs

end

private theorem flattenLetsArms_eq_map' (fuel : Nat) (arms : List (Lower.Pat × Lower.Expr)) :
    flattenLetsArms fuel arms = arms.map fun arm => (arm.1, flattenLets fuel arm.2) := by
  induction arms with
  | nil => simp [flattenLetsArms]
  | cons a tl ih => rcases a with ⟨p, b⟩; simp [flattenLetsArms, ih]

private theorem flattenLets_letValue_other' (fuel : Nat) (p : Lower.Pat) (x body : Lower.Expr)
    (hx : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1) :
    flattenLets fuel (.letValue p x body) =
      .letValue p (flattenLets fuel x) (flattenLets fuel body) := by
  cases x <;> first | exact absurd rfl (hx _ _ _) | simp only [flattenLets]

mutual

private theorem evalExprN_flattenLets_backward {world : World F} {D : Nat} :
    ∀ (fuel : Nat) {e : Lower.Expr} {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      EvalExprN world D [] locals (qualifyExprF F (flattenLets fuel e)) h r h' →
      EvalExprN world D [] locals (qualifyExprF F e) h r h'
  | _, .control .., _, _, _, _, hc, _ | _, .global .., _, _, _, _, hc, _ => by
    simp [isCleanExpr] at hc
  | _, .literal _, _, _, _, _, _, ev | _, .var _, _, _, _, _, _, ev => by
    simpa only [flattenLets] using ev
  | fuel, .tuple xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple items => exact .tuple (evalArgsN_flattenLets_backward fuel hc items)
  | fuel, .array xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array items => exact .array (evalArgsN_flattenLets_backward fuel hc items)
  | fuel, .construct ty targs nm xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct items => exact .construct (evalArgsN_flattenLets_backward fuel hc items)
  | fuel, .constructAs ps ty nm xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs items => exact .constructAs (evalArgsN_flattenLets_backward fuel hc items)
  | fuel, .record hd xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record items => exact .record (evalArgsN_flattenLets_backward fuel hc items)
  | fuel, .update ps xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update items ha => exact .update (evalArgsN_flattenLets_backward fuel hc items) ha
  | fuel, .builtin op xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin items ha => exact .builtin (evalArgsN_flattenLets_backward fuel hc items) ha
  | fuel, .call nm targs xs, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call hlt items hcal => exact .call hlt (evalArgsN_flattenLets_backward fuel hc items) hcal
  | fuel, .repeat x n, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item => exact .repeat (evalExprN_flattenLets_backward fuel hc item)
  | fuel, .index x i, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp => exact .index (evalExprN_flattenLets_backward fuel hc item) hp
  | fuel, .slice x a b, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs => exact .slice (evalExprN_flattenLets_backward fuel hc item) hs
  | fuel, .member x f, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp => exact .member (evalExprN_flattenLets_backward fuel hc item) hp
  | fuel, .project x i, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp => exact .project (evalExprN_flattenLets_backward fuel hc item) hp
  | fuel, .store x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item => exact .store (evalExprN_flattenLets_backward fuel hc item)
  | fuel, .load x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl => exact .load (evalExprN_flattenLets_backward fuel hc item) hl
  | fuel, .hint ty x ch, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht => exact .hint (evalExprN_flattenLets_backward fuel (e := x) hc item) ht
  | fuel, .neg x, _, _, _, _, hc, ev => by
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop => exact .neg (evalExprN_flattenLets_backward fuel hc item) hop
  | fuel, .binary op l r, _, _, _, _, hc, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary el er hop =>
      exact .binary
        (evalExprN_flattenLets_backward fuel hc.1 el)
        (evalExprN_flattenLets_backward fuel hc.2 er) hop
  | fuel, .matchValue s arms, _, _, _, _, hc, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [flattenLets, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | matchValue evS hsel evB =>
      rw [map_qualifyArmsF, flattenLetsArms_eq_map', List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F (flattenLets fuel arm.2))) =
          .ok (some (_, _)) := hsel
      obtain ⟨p, b, hmem, rfl, _, hselOrig⟩ :=
        selectArm_mapBody (fun _ b => flattenLets fuel b) hsel'
      have hcb := ((isCleanArms_iff.mp hc.2) (p, b) hmem).2
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue
        (evalExprN_flattenLets_backward fuel hc.1 evS)
        hselOrig
        (evalExprN_flattenLets_backward fuel hcb evB)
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
        rw [qualifyExprF_letValue'] at ev ⊢
        cases ev with
        | letValue evX hm evB =>
          exact .letValue
            (evalExprN_flattenLets_backward 0 hxc evX) hm
            (evalExprN_flattenLets_backward 0 hb evB)
      | succ fuel' =>
        rw [flattenLets] at ev
        dsimp only at ev
        split at ev
        · next hfresh =>
          have hcHoist : isCleanExpr (.letValue p1 rhs1 (.letValue p body1 body)) = true := by
            simp [isCleanExpr, hp1, hrhs1, hp, hbody1, hb]
          have evHoist := evalExprN_flattenLets_backward fuel' hcHoist ev
          rw [qualifyExprF_letValue', qualifyExprF_letValue'] at evHoist ⊢
          cases evHoist with
          | letValue evRhs1 hm1 evInner =>
            rename_i _ _ bs1
            cases evInner with
            | letValue evBody1 hm evBody =>
              have hnames1 := matchPattern_names_of_simple hp1 hm1
              refine .letValue (.letValue evRhs1 hm1 evBody1) hm ?_
              refine evalExprN_localsAgree_clean hb ?_ evBody
              intro z hz
              refine find?_append_agree fun _ => ?_
              have hnot1 : z ∉ bs1.map Prod.fst := by
                rw [hnames1]
                exact hasFreeVar_not_in_pat hfresh hz
              exact find?_append_of_not_mem hnot1
        · rw [qualifyExprF_letValue'] at ev ⊢
          cases ev with
          | letValue evX hm evB =>
            exact .letValue
              (evalExprN_flattenLets_backward (fuel' + 1) hxc evX) hm
              (evalExprN_flattenLets_backward (fuel' + 1) hb evB)
    · have hnot : ∀ p1 rhs1 body1, x ≠ .letValue p1 rhs1 body1 := fun p1 rhs1 body1 heq =>
        hlet ⟨p1, rhs1, body1, heq⟩
      rw [flattenLets_letValue_other' fuel p x body hnot] at ev
      rw [qualifyExprF_letValue'] at ev ⊢
      cases ev with
      | letValue evX hm evB =>
        exact .letValue
          (evalExprN_flattenLets_backward fuel hx evX) hm
          (evalExprN_flattenLets_backward fuel hb evB)
termination_by fuel e _ _ _ _ _ _ => (fuel, sizeOf e)
decreasing_by
  all_goals simp_wf
  all_goals try subst_vars
  all_goals try simp only [Aiur.Generic.Expr.letValue.sizeOf_spec]
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_flattenLets_backward {world : World F} {D : Nat} :
    ∀ (fuel : Nat) {xs : List Lower.Expr} {locals : Environment F Nat}
      {h h' : Heap F} {vs : List (SourceValue F)},
      isCleanList xs = true →
      EvalArgsN world D [] locals ((flattenLetsList fuel xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, [], _, _, _, _, _, ev => by
    simp only [flattenLetsList, List.map_nil] at ev ⊢
    cases ev; exact .nil
  | fuel, x :: xs, _, _, _, _, hc, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    simp only [flattenLetsList, List.map_cons] at ev ⊢
    cases ev with
    | cons hd tl =>
      exact .cons
        (evalExprN_flattenLets_backward fuel hc.1 hd)
        (evalArgsN_flattenLets_backward fuel hc.2 tl)
termination_by fuel xs _ _ _ _ _ _ => (fuel, sizeOf xs)

end

/-! ### Part 5D: Pass 3 (`Peephole.lowerByteShifts`) at `EvalExprN` -/

private theorem evalExprN_isPureU32Atom_heapIndep {world : World F} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    {locals : Environment F Nat} {e : Lower.Expr} {h h' h2 : Heap F} {r : SourceValue F}
    (hatom : Peephole.isPureU32Atom e = true)
    (ev : EvalExprN world D [] locals (qualifyExprF F e) h r h') :
    h' = h ∧ EvalExprN world D [] locals (qualifyExprF F e) h2 r h2 := by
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
    obtain ⟨_, v0, hm, _, evL, hfn⟩ := evalExprN_call1_inv ev
    obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL
    have hinst : instanceName [] (qualifyName nm) (some []) = qualifyName nm := by
      simp [instanceName, Instance.symbol]
    rcases hatom with (rfl | rfl) | rfl
    · obtain ⟨⟨k, hk, hfeq, hr⟩, rfl⟩ := spec.u32_of_field _ _ _ _ hfn.toEvalFn
      refine ⟨rfl, .call hu32D (.cons .literal .nil) ?_⟩
      rw [hinst, show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl, hfeq]
      exact spec.u32_of_field_mk_N k r h2 hk hr
    · obtain ⟨⟨k, hk, hfeq, hr⟩, rfl⟩ := spec.u32_of_field _ _ _ _ hfn.toEvalFn
      refine ⟨rfl, .call hu32D (.cons .literal .nil) ?_⟩
      rw [hinst, show qualifyName "Prog::u32_of_field" = qualified "u32_of_field" from rfl, hfeq]
      exact spec.u32_of_field_mk_N k r h2 hk hr
    · obtain ⟨k, _, hfeq, hr, rfl⟩ := spec.tg.from_field _ _ _ _ hfn.toEvalFn
      refine ⟨rfl, .call hu32D (.cons .literal .nil) ?_⟩
      rw [hinst, show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl, hfeq]
      exact spec.from_field_mk_N k r h2 hr
  · cases hatom

omit [Field F] [DecidableEq F] in
private theorem extractU32Const?_inv' {env : Peephole.ConstEnv} {e : Lower.Expr} {k : Nat}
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

private theorem evalExprN_extractU32Const?_mk {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {e : Lower.Expr} {k : Nat} {t : Lower.Ty} (h : Heap F)
    (hex : Peephole.extractU32Const? env e = some k)
    (hlb : literalsBounded e = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t)
    (hce : ConstEnvOk env locals Γ) :
    ∃ v, EvalExprN world D [] locals (qualifyExprF F e) h v h ∧
      (t = u32Ty → isU32Val k v) := by
  rcases extractU32Const?_inv' hex with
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
      exact .call hu32D (.cons .literal .nil)
        (by simpa [instanceName, Instance.symbol] using spec.u32_of_field_mk_N n _ h hlb hw)
    · simp only [literalsBounded, allLitsLt, beq_self_eq_true, Bool.or_true, ↓reduceIte,
        Bool.and_true, decide_eq_true_eq] at hlb
      exact .call hu32D (.cons .literal .nil)
        (by simpa [instanceName, Instance.symbol, show qualifyName "Prog::u32_of_field" = qualified "u32_of_field" from rfl] using
          spec.u32_of_field_mk_N n _ h hlb hw)
    · simp [literalsBounded, allLitsLt] at hlb
      have hw' : isU32Val n (u32ValOfNat F (n % U32.base)) := by
        rw [Nat.mod_eq_of_lt hlb]; exact isU32Val_u32ValOfNat hlb
      exact .call hu32D (.cons .literal .nil)
        (by simpa [instanceName, Instance.symbol] using spec.from_field_mk_N n _ h hw')
  · let w : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
    have hw : isU32Val (U32.pack b0 b1 b2 b3) w := ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
    refine ⟨w, ?_, fun _ => hw⟩
    rw [qualifyExprF_call]
    simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_array,
      qualifyExprF_literal, TypedGadgets.qualifyName_u32_from_fields]
    exact .call hu32D (.cons (.array (.cons .literal (.cons .literal (.cons .literal (.cons .literal .nil))))) .nil)
      (by simpa [instanceName, Instance.symbol] using spec.from_fields_mk_N _ w h hw)
  · cases hty with | call hsig items =>
    rw [show qualifyName "UInt32::sub" = "UInt32::sub" from rfl,
        sigsWithU32OfField_ext_lib fns rfl] at hsig
    simp only [libFnSig, Option.some.injEq, Prod.mk.injEq] at hsig
    obtain ⟨rfl, rfl⟩ := hsig
    cases items with | cons htyA items1 =>
    cases items1 with | cons htyB items2 =>
    have hlbArgs := literalsBounded_call_args hlb
    simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
    obtain ⟨wa, evA, hwa⟩ := evalExprN_extractU32Const?_mk spec hu32D h ha hlbArgs.1 htyA hce
    obtain ⟨wb, evB, hwb⟩ := evalExprN_extractU32Const?_mk spec hu32D h hb hlbArgs.2.1 htyB hce
    let wr := u32ValOfNat F ((U32.base + va - vb) % U32.base)
    have hwr : isU32Val ((U32.base + va - vb) % U32.base) wr :=
      isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    refine ⟨wr, ?_, fun _ => hwr⟩
    rw [qualifyExprF_call]
    simp only [Option.map_some, List.map_nil, List.map_cons,
      show qualifyName "UInt32::sub" = "UInt32::sub" from rfl]
    exact .call hu32D (.cons evA (.cons evB .nil))
      (by simpa [instanceName, Instance.symbol] using
        spec.sub_mk_N va vb wa wb wr h (hwa rfl) (hwb rfl) hwr)
termination_by sizeOf e
decreasing_by
  all_goals try subst_vars
  all_goals simp only [Aiur.Generic.Expr.call.sizeOf_spec, List.cons.sizeOf_spec]
  all_goals omega

private def pickSlotByte' (b0 b1 b2 b3 : Nat) : Option Nat → Nat
  | some 0 => b0
  | some 1 => b1
  | some 2 => b2
  | some 3 => b3
  | _ => 0

private theorem evalExprN_byteShuffleE_inv_gen {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpec world)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns)
    {Γ : TyEnv} {locals : Environment F Nat} {x : Lower.Expr}
    {s0 s1 s2 s3 : Option Nat} {h h' : Heap F} {r : SourceValue F}
    (hs0 : s0.all (· < 4) = true) (hs1 : s1.all (· < 4) = true)
    (hs2 : s2.all (· < 4) = true) (hs3 : s3.all (· < 4) = true)
    (hx : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ x u32Ty)
    (henv : EnvOk enums h h.length Γ locals)
    (ev : EvalExprN world D [] locals (qualifyExprF F (Peephole.byteShuffleE x [s0, s1, s2, s3])) h r h') :
    ∃ vx b0 b1 b2 b3,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      EvalExprN world D [] locals (qualifyExprF F x) h vx h' ∧
      isU32Val (U32.pack b0 b1 b2 b3) vx ∧
      isU32Val (U32.pack (pickSlotByte' b0 b1 b2 b3 s0) (pickSlotByte' b0 b1 b2 b3 s1)
        (pickSlotByte' b0 b1 b2 b3 s2) (pickSlotByte' b0 b1 b2 b3 s3)) r := by
  unfold Peephole.byteShuffleE Lower.letE Lower.callE Lower.litE Lower.vE at ev
  rw [qualifyExprF_letValue', qualifyExprF_call, qualifyExprF_letValue', qualifyExprF_call,
    qualifyExprF_call] at ev
  simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, Option.map_some, List.map_nil,
    List.map_cons, qualifyExprF_array, qualifyExprF_literal,
    TypedGadgets.qualifyName_u32_to_bytes, TypedGadgets.qualifyName_u8_from_fields,
    show qualifyName "UInt32::from_bytes" = "UInt32::from_bytes" from rfl] at ev
  obtain ⟨vb, h1, evTb, evRest1⟩ := evalExprN_let_bind_inv ev
  obtain ⟨_, vx, h0', _, evX, hfnTb⟩ := evalExprN_call1_inv evTb
  have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec hWT hx henv evX.toEvalExpr
  obtain ⟨nx, hvx⟩ := (ValOk_u32 ..).mp hokX
  obtain ⟨rfl, rfl⟩ := spec.peep.to_bytes nx vx h0' vb h1 hvx hfnTb.toEvalFn
  obtain ⟨vz, vw, h2, evZ, evRest2⟩ := evalExprN_let_tuple2_wild_inv evRest1
  obtain ⟨_, v0, v1, hz1, hz2, _, evL0, evL1, hfnZ⟩ := evalExprN_call2_inv evZ
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL0
  obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL1
  obtain ⟨rfl, a0, a1, _ha0, _ha1, hfa0, _hfa1, htupZ⟩ := spec.peep.u8_from_fields _ _ _ _ _ hfnZ.toEvalFn
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupZ
  obtain ⟨rfl, _⟩ := htupZ
  have ha0Zero : a0 = 0 := by
    have heq : ((0 : Nat) : F) = (a0 : F) := by simpa [Value.field.injEq] using hfa0
    exact (spec.fc.toU32Compatible (by unfold U32.base; change 0 < 3 * 4294967296; omega)
      (by unfold U32.base; change a0 < 3 * 4294967296; omega) heq).symm
  subst ha0Zero
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hvx
  obtain ⟨_, varr, h3, _, evArr, hfnFb⟩ := evalExprN_call1_inv evRest2
  obtain ⟨w0, w1, w2, w3, ha1, ha2, ha3, ev0, ev1, ev2, ev3, rfl⟩ := evalExprN_array4_inv evArr
  have evalSlot : ∀ (s : Option Nat) (hf : Heap F) (w : SourceValue F) (hf' : Heap F),
      EvalExprN world D []
        (("__peep_z", Value.field ((0 : Nat) : F)) ::
          ("__peep_b", Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) ::
          locals)
        (qualifyExprF F (match s with | some idx => .index (.var "__peep_b") idx | none => .var "__peep_z"))
        hf w hf' →
      s.all (· < 4) = true →
      w = .field ((pickSlotByte' b0 b1 b2 b3 s : Nat) : F) ∧ hf' = hf := by
    intro s hf w hf' evs hi
    cases s with
    | none =>
      rw [qualifyExprF_var] at evs
      obtain ⟨hlook, rfl⟩ := evalExprN_var_inv evs
      simp at hlook
      exact ⟨by simpa [pickSlotByte'] using hlook.symm, rfl⟩
    | some idx =>
      rw [qualifyExprF_index, qualifyExprF_var] at evs
      obtain ⟨vv, evv, hproj⟩ := evalExprN_index_inv evs
      obtain ⟨hlook, rfl⟩ := evalExprN_var_inv evv
      simp at hlook; subst hlook
      simp only [Option.all_some, decide_eq_true_eq] at hi
      rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with rfl | rfl | rfl | rfl <;>
        · simp [Aiur.projectValue] at hproj
          exact ⟨by simpa [pickSlotByte'] using hproj.symm, rfl⟩
  obtain ⟨rfl, rfl⟩ := evalSlot s0 _ w0 ha1 ev0 hs0
  obtain ⟨rfl, rfl⟩ := evalSlot s1 _ w1 ha2 ev1 hs1
  obtain ⟨rfl, rfl⟩ := evalSlot s2 _ w2 ha3 ev2 hs2
  obtain ⟨rfl, rfl⟩ := evalSlot s3 _ w3 h3 ev3 hs3
  have pickLt : ∀ s : Option Nat, pickSlotByte' b0 b1 b2 b3 s < 256 := by
    intro s; cases s with
    | none => simp [pickSlotByte']
    | some idx => rcases idx with _ | _ | _ | _ | _ <;> simp [pickSlotByte'] <;> omega
  have hU32Arr : isU32Val
      (U32.pack (pickSlotByte' b0 b1 b2 b3 s0) (pickSlotByte' b0 b1 b2 b3 s1)
        (pickSlotByte' b0 b1 b2 b3 s2) (pickSlotByte' b0 b1 b2 b3 s3))
      (.tuple [
        .field ((pickSlotByte' b0 b1 b2 b3 s0 : Nat) : F),
        .field ((pickSlotByte' b0 b1 b2 b3 s1 : Nat) : F),
        .field ((pickSlotByte' b0 b1 b2 b3 s2 : Nat) : F),
        .field ((pickSlotByte' b0 b1 b2 b3 s3 : Nat) : F)]) :=
    ⟨_, _, _, _, pickLt s0, pickLt s1, pickLt s2, pickLt s3, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := spec.peep.from_bytes _ _ _ _ _ hU32Arr hfnFb.toEvalFn
  exact ⟨_, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX,
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩, hU32Arr⟩

private theorem evalExprN_tryLowerByteShift_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {nm : String} {xs : List Lower.Expr} {e' : Lower.Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (htr : Peephole.tryLowerByteShift env nm (some []) xs = some e')
    (hlb : literalsBounded (.call nm (some []) xs) = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (.call nm (some []) xs) t)
    (henv : EnvOk enums h h.length Γ locals)
    (hce : ConstEnvOk env locals Γ)
    (ev : EvalExprN world D [] locals (qualifyExprF F e') h r h') :
    EvalExprN world D [] locals (qualifyExprF F (.call nm (some []) xs)) h r h' := by
  unfold Peephole.tryLowerByteShift at htr
  cases xs with
  | nil => cases htr
  | cons x rest =>
    cases rest with
    | nil => cases htr
    | cons c rest2 =>
      cases rest2 with
      | cons _ _ => cases htr
      | nil =>
        cases hty with | call hsig items =>
        cases items with | cons hx items1 =>
        cases items1 with | cons hc items2 =>
        cases items2
        have hlbArgs := literalsBounded_call_args hlb
        simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
        dsimp only at htr
        split at htr
        · next hshr =>
          have hq := qualifyName_of_isShrName hshr
          rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
          obtain ⟨hpt, rfl⟩ := hSigs.2.1 _ _ hsig
          simp only [List.cons.injEq, and_true] at hpt
          obtain ⟨rfl, rfl⟩ := hpt
          cases hcext : Peephole.extractU32Const? env c with
          | none => simp [hcext] at htr
          | some k =>
            rw [hcext] at htr; simp only [Option.bind_some, Peephole.byteShrE] at htr
            rw [qualifyExprF_call]
            simp only [Option.map_some, List.map_nil, List.map_cons, hq]
            have hinst : instanceName [] (qualified "u32_shr") (some []) = qualified "u32_shr" := by
              simp [instanceName, Instance.symbol]
            split at htr
            · next hk0 =>
              simp only [Option.some.injEq] at htr; subst htr
              have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hx henv ev.toEvalExpr
              obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
              obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
              have hres : isU32Val (nx >>> (k % 32)) r := by rwa [hk0, Nat.shiftRight_zero]
              exact .call hu32D (.cons ev (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk_N nx k r vc r h' hnx (hvc rfl) hres)
            · next hk8 =>
              simp only [Option.some.injEq] at htr; subst htr
              obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
              obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
              have hpack : U32.pack b0 b1 b2 b3 >>> (k % 32) =
                  U32.pack (pickSlotByte' b0 b1 b2 b3 (some 1)) (pickSlotByte' b0 b1 b2 b3 (some 2))
                    (pickSlotByte' b0 b1 b2 b3 (some 3)) (pickSlotByte' b0 b1 b2 b3 none) := by
                rw [hk8]; exact Peephole.shr8_pack hb0 hb1 hb2 hb3
              rw [← hpack] at hres
              exact .call hu32D (.cons evX (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
            · next hk16 =>
              simp only [Option.some.injEq] at htr; subst htr
              obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
              obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
              have hpack : U32.pack b0 b1 b2 b3 >>> (k % 32) =
                  U32.pack (pickSlotByte' b0 b1 b2 b3 (some 2)) (pickSlotByte' b0 b1 b2 b3 (some 3))
                    (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 none) := by
                rw [hk16]; exact Peephole.shr16_pack hb0 hb1 hb2 hb3
              rw [← hpack] at hres
              exact .call hu32D (.cons evX (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
            · next hk24 =>
              simp only [Option.some.injEq] at htr; subst htr
              obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
              obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
              have hpack : U32.pack b0 b1 b2 b3 >>> (k % 32) =
                  U32.pack (pickSlotByte' b0 b1 b2 b3 (some 3)) (pickSlotByte' b0 b1 b2 b3 none)
                    (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 none) := by
                rw [hk24]; exact Peephole.shr24_pack hb0 hb1 hb2 hb3
              rw [← hpack] at hres
              exact .call hu32D (.cons evX (.cons evC .nil))
                (by rw [hinst]; exact spec.shr_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
            · cases htr
        · split at htr
          · next hshl =>
            have hq := qualifyName_of_isShlName hshl
            rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
            obtain ⟨hpt, rfl⟩ := hSigs.2.2.1 _ _ hsig
            simp only [List.cons.injEq, and_true] at hpt
            obtain ⟨rfl, rfl⟩ := hpt
            cases hcext : Peephole.extractU32Const? env c with
            | none => simp [hcext] at htr
            | some k =>
              rw [hcext] at htr; simp only [Option.bind_some, Peephole.byteShlE] at htr
              rw [qualifyExprF_call]
              simp only [Option.map_some, List.map_nil, List.map_cons, hq]
              have hinst : instanceName [] (qualified "u32_shl") (some []) = qualified "u32_shl" := by
                simp [instanceName, Instance.symbol]
              split at htr
              · next hk0 =>
                simp only [Option.some.injEq] at htr; subst htr
                have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hx henv ev.toEvalExpr
                obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
                obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
                have hres : isU32Val ((nx <<< (k % 32)) % U32.base) r := by
                  rwa [hk0, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (isU32Val_lt hnx)]
                exact .call hu32D (.cons ev (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk_N nx k r vc r h' hnx (hvc rfl) hres)
              · next hk8 =>
                simp only [Option.some.injEq] at htr; subst htr
                obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                  evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
                obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
                have hpack : (U32.pack b0 b1 b2 b3 <<< (k % 32)) % U32.base =
                    U32.pack (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 (some 0))
                      (pickSlotByte' b0 b1 b2 b3 (some 1)) (pickSlotByte' b0 b1 b2 b3 (some 2)) := by
                  rw [hk8]; exact Peephole.shl8_pack hb0 hb1 hb2 hb3
                rw [← hpack] at hres
                exact .call hu32D (.cons evX (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
              · next hk16 =>
                simp only [Option.some.injEq] at htr; subst htr
                obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                  evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
                obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
                have hpack : (U32.pack b0 b1 b2 b3 <<< (k % 32)) % U32.base =
                    U32.pack (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 none)
                      (pickSlotByte' b0 b1 b2 b3 (some 0)) (pickSlotByte' b0 b1 b2 b3 (some 1)) := by
                  rw [hk16]; exact Peephole.shl16_pack hb0 hb1 hb2 hb3
                rw [← hpack] at hres
                exact .call hu32D (.cons evX (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
              · next hk24 =>
                simp only [Option.some.injEq] at htr; subst htr
                obtain ⟨vx, b0, b1, b2, b3, hb0, hb1, hb2, hb3, evX, hvx, hres⟩ :=
                  evalExprN_byteShuffleE_inv_gen hnd hHas hProv hLib spec.toU32WorldSpec hWT rfl rfl rfl rfl hx henv ev
                obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h' hcext hlbArgs.2.1 hc hce
                have hpack : (U32.pack b0 b1 b2 b3 <<< (k % 32)) % U32.base =
                    U32.pack (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 none)
                      (pickSlotByte' b0 b1 b2 b3 none) (pickSlotByte' b0 b1 b2 b3 (some 0)) := by
                  rw [hk24]; exact Peephole.shl24_pack hb0 hb1 hb2 hb3
                rw [← hpack] at hres
                exact .call hu32D (.cons evX (.cons evC .nil))
                  (by rw [hinst]; exact spec.shl_mk_N _ k vx vc r h' hvx (hvc rfl) hres)
              · cases htr
          · cases htr

private theorem lowerByteShiftsArms_eq_map' (env : Peephole.ConstEnv) (arms : List (Lower.Pat × Lower.Expr)) :
    Peephole.lowerByteShiftsArms env arms =
      arms.map fun arm => (arm.1, Peephole.lowerByteShifts (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2) := by
  induction arms with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨p, b⟩; simp [Peephole.lowerByteShiftsArms, ih]

mutual

private theorem evalExprN_lowerByteShifts_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {locals : Environment F Nat}
      {e : Lower.Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F},
      literalsBounded e = true →
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalExprN world D [] locals (qualifyExprF F (Peephole.lowerByteShifts env e)) h r h' →
      EvalExprN world D [] locals (qualifyExprF F e) h r h'
  | _, _, _, _, _, _, _, _, _, .literal, _, _, ev => ev
  | _, _, _, _, _, _, _, _, _, .var _, _, _, ev => ev
  | env, _, _, _, _, _, _, _, hlb, .tuple items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb items henv hce evs)
  | env, _, _, _, _, _, _, _, hlb, .array _ items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb items henv hce evs)
  | env, _, _, _, _, _, _, _, hlb, .repeat hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item)
  | env, _, _, _, _, _, _, _, hlb, .index hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) hp
  | env, _, _, _, _, _, _, _, hlb, .project hx _, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) hp
  | env, _, _, _, _, _, _, _, hlb, .slice _ hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) hs
  | env, _, _, _, _, _, _, _, hlb, .construct _ _ _ _ _ items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb items henv hce evs)
  | env, _, _, _, _, _, _, _, hlb, .builtin items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb items henv hce evs) ha
  | env, _, _, _, _, _, _, _, hlb, .store hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item)
  | env, _, _, _, _, _, _, _, hlb, .load hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) hl
  | env, _, _, _, _, _, _, _, hlb, .hint _ hx, henv, hce, ev => by
    simp only [literalsBounded] at hlb
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) ht
  | env, _, _, _, _, _, _, _, hlb, .neg hx, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hx henv hce item) hop
  | env, _, _, _, _, _, _, _, hlb, .binary hl hr, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      have evL' := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hl henv hce evL
      have hext := evL'.heap_extends
      have evR' := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.2 hr
        (henv.mono hext hext.length_le) hce evR
      exact .binary evL' evR' hop
  | env, Γ, locals, .call nm (some []) xs, t, h, h', r, hlb, .call hsig items, henv, hce, ev => by
    simp only [Peephole.lowerByteShifts] at ev
    have hlbXs := literalsBounded_call_args hlb
    have hlbXs' := literalsBounded_lowerByteShiftsList env hlbXs
    have htyCall' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ
        (.call nm (some []) (Peephole.lowerByteShiftsList env xs)) t :=
      .call hsig (hasTy_lowerByteShiftsList hSigs env items)
    have evCall' : EvalExprN world D [] locals
        (qualifyExprF F (.call nm (some []) (Peephole.lowerByteShiftsList env xs))) h r h' := by
      cases htr : Peephole.tryLowerByteShift env nm (some []) (Peephole.lowerByteShiftsList env xs) with
      | none => simpa [htr] using ev
      | some e' =>
        rw [htr, Option.getD_some] at ev
        have hlbCall' : literalsBounded (.call nm (some []) (Peephole.lowerByteShiftsList env xs)) = true := by
          unfold Peephole.tryLowerByteShift at htr
          split at htr
          · next x' c' heq => rw [heq]; simpa [literalsBounded, heq] using hlbXs'
          · cases htr
        exact evalExprN_tryLowerByteShift_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          htr hlbCall' htyCall' henv hce ev
    rw [qualifyExprF_call] at evCall' ⊢
    cases evCall' with | call hlt evArgs hfn =>
      exact .call hlt
        (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlbXs items henv hce evArgs) hfn
  | env, Γ, locals, .letValue p v b, _, h, h', r, hlb, .letValue (tx := tv) (Δ := Δ) hv hp hb,
      henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    cases p with
    | bind nm =>
      cases hp
      simp only [Peephole.lowerByteShifts] at ev
      rw [qualifyExprF_letValue'] at ev ⊢
      cases ev with | letValue evV' hm evB' =>
        rename_i inp _ _
        have evV := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hv henv evV.toEvalExpr
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern .bind hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
        subst hm
        have hceB : ConstEnvOk
            (match Peephole.extractU32Const? env (Peephole.lowerByteShifts env v) with
             | some k => (nm, k) :: Peephole.envRemove [nm] env
             | none => Peephole.envRemove [nm] env)
            ([(nm, inp)] ++ locals) ([(nm, tv)] ++ Γ) := by
          cases hcext : Peephole.extractU32Const? env (Peephole.lowerByteShifts env v) with
          | none =>
            exact constEnvOk_envRemove (by simp) (by simp) hce
          | some k =>
            refine constEnvOk_cons_val hce fun htv => ?_
            subst htv
            have hlbV' := literalsBounded_lowerByteShifts env hlb.1
            have htyV' := hasTy_lowerByteShifts hSigs env hv
            exact (evalExpr_extractU32Const?_sound spec.toU32WorldSpec hcext hlbV' htyV' hce evV'.toEvalExpr).1
        exact .letValue evV (by simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
          World.matchPattern, matchPatternWith])
          (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs _ hlb.2 hb henvB hceB evB')
    | wildcard | literal _ | tuple _ | array _ | construct _ _ _ =>
      simp only [Peephole.lowerByteShifts] at ev
      rw [qualifyExprF_letValue'] at ev ⊢
      cases ev with | letValue evV' hm evB' =>
        rename_i _ _ bs
        have evV := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hv henv evV.toEvalExpr
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern hp hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomB := matchPattern_names_of_simple hp.isSimple hm
        have hceB := constEnvOk_envRemove hdomB hp.dom_eq hce
        rw [patBoundVars_eq_patBoundNames hp.isSimple] at hceB
        exact .letValue evV hm
          (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs _ hlb.2 hb henvB hceB evB')
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => cases hp
  | env, Γ, locals, .matchValue s arms, _, h, h', r, hlb, .matchValue hs harms, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    simp only [Peephole.lowerByteShifts, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS' hsel evB' =>
      rename_i _ _ bindings _
      have evS := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hs henv hce evS'
      have hokS := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hs henv evS.toEvalExpr
      have hext := evS.heap_extends
      rw [map_qualifyArmsF, lowerByteShiftsArms_eq_map', List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1,
            qualifyExprF F (Peephole.lowerByteShifts (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2))) =
          .ok (some (bindings, _)) := hsel
      obtain ⟨p, b, hmem, rfl, hm, hselOrig⟩ :=
        selectArm_mapBody (fun p b => Peephole.lowerByteShifts (Peephole.envRemove (Peephole.patBoundNames p) env) b) hsel'
      obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
      have hlbB := literalsBounded_mem_arms hlb.2 hmem
      have hbs := patHasTy_matchPattern hp hokS hm
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      have hdomB := matchPattern_names_of_simple hp.isSimple hm
      have hceB : ConstEnvOk (Peephole.envRemove (Peephole.patBoundNames p) env) (bindings ++ locals) (Δ ++ Γ) := by
        rw [← patBoundVars_eq_patBoundNames hp.isSimple]
        exact constEnvOk_envRemove hdomB hp.dom_eq hce
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evS hselOrig
        (evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs _ hlbB hb henvB hceB evB')
termination_by _ _ _ e _ _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_lowerByteShifts_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {Γ : TyEnv} {locals : Environment F Nat}
      {xs : List Lower.Expr} {ts : List Lower.Ty} {h h' : Heap F} {vs : List (SourceValue F)},
      literalsBoundedList xs = true →
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalArgsN world D [] locals ((Peephole.lowerByteShiftsList env xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, .nil, _, _, ev => by cases ev; exact .nil
  | env, _, _, _, _, _, _, _, hlb, .cons hd tl, henv, hce, ev => by
    simp only [literalsBoundedList, Bool.and_eq_true] at hlb
    cases ev with | cons evH evT =>
      have evH' := evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hd henv hce evH
      have hext := evH'.heap_extends
      exact .cons evH'
        (evalArgsN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.2 tl
          (henv.mono hext hext.length_le) hce evT)
termination_by _ _ _ xs _ _ _ _ _ _ _ _ _ => sizeOf xs

end

/-! ### Part 5E: Pass 4 (`Peephole.fuseExpr` & `Peephole.rewriteExpr`) at `EvalExprN` -/

private theorem hasTy_drop_bind' {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {nm : String} {tv tb : Lower.Ty} {b : Lower.Expr}
    (hb : HasTy sigs enums ((nm, tv) :: Γ) b tb)
    (hnot : Peephole.occursFree nm b = false) :
    HasTy sigs enums Γ b tb := by
  refine hasTy_envAgree hb fun z hz => ?_
  have hne : z ≠ nm := by
    intro heq; subst heq
    rw [hasFreeVar_eq_occursFree z hb.isClean, hnot] at hz; cases hz
  simp [List.lookup, beq_false_of_ne hne]

private theorem hasTy_u32Bin_inv' {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {nm : String} {a b : Lower.Expr} {t : Lower.Ty}
    (hnm : nm = "UInt32::add" ∨ nm = "UInt32::xor" ∨ nm = "UInt32::or")
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (.call nm (some []) [a, b]) t) :
    t = u32Ty ∧
    HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ a u32Ty ∧
    HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ b u32Ty := by
  cases hty with | call hsig items =>
  cases items with | cons ha items1 =>
  cases items1 with | cons hb items2 =>
  cases items2
  rcases hnm with rfl | rfl | rfl <;>
    · rw [show qualifyName _ = _ from rfl, sigsWithU32OfField_ext_lib fns rfl] at hsig
      injection hsig with hsig; cases hsig; exact ⟨rfl, ha, hb⟩

private theorem hasTy_shift_inv' {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    (hSigs : HasU32HelperSigs fns) {env : Peephole.ConstEnv} {Γ : TyEnv}
    {e x : Lower.Expr} {isR : Bool} {k : Nat} {t : Lower.Ty}
    (hsh : Peephole.matchShiftConst env e = some (isR, x, k))
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t) :
    t = u32Ty ∧ HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ x u32Ty := by
  obtain ⟨nm, c, k0, rfl, _, _, hdir⟩ := matchShiftConst_inv hsh
  cases hty with | call hsig items =>
  cases items with | cons hx items1 =>
  cases items1 with | cons hc items2 =>
  cases items2
  rcases hdir with ⟨_, hshr⟩ | ⟨_, hshl⟩
  · rw [qualifyName_of_isShrName hshr, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, rfl⟩ := hSigs.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    exact ⟨rfl, hx⟩
  · rw [qualifyName_of_isShlName hshl, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, rfl⟩ := hSigs.2.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    exact ⟨rfl, hx⟩

private theorem evalExprN_lift_bind {world : World F} {D : Nat} {locals : Environment F Nat}
    {nm : String} {v : SourceValue F} {e : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (hc : isCleanExpr e = true) (hnot : Peephole.occursFree nm e = false)
    (ev : EvalExprN world D [] locals (qualifyExprF F e) h r h') :
    EvalExprN world D [] ((nm, v) :: locals) (qualifyExprF F e) h r h' := by
  refine evalExprN_localsAgree_clean hc (fun z hz => ?_) ev
  have hne : z ≠ nm := by
    intro heq; subst heq; rw [hasFreeVar_eq_occursFree z hc, hnot] at hz; cases hz
  simp [beq_false_of_ne (Ne.symm hne)]

private theorem evalExprN_lift_bind_under {world : World F} {D : Nat} {locals : Environment F Nat}
    {y nm : String} {vy v : SourceValue F} {e : Lower.Expr} {h h' : Heap F} {r : SourceValue F}
    (hc : isCleanExpr e = true)
    (hcond : (nm == y || !Peephole.occursFree nm e) = true)
    (ev : EvalExprN world D [] ((y, vy) :: locals) (qualifyExprF F e) h r h') :
    EvalExprN world D [] ((y, vy) :: (nm, v) :: locals) (qualifyExprF F e) h r h' := by
  refine evalExprN_localsAgree_clean hc (fun z hz => ?_) ev
  by_cases hzy : z = y
  · subst hzy; simp
  · simp only [List.find?_cons, beq_false_of_ne (Ne.symm hzy)]
    have hznm : z ≠ nm := by
      intro heq; subst heq
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
      rcases hcond with rfl | hnf
      · exact hzy rfl
      · rw [hasFreeVar_eq_occursFree z hc, hnf] at hz; cases hz
    simp [beq_false_of_ne (Ne.symm hznm)]

private theorem evalExprN_shift_mk {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {e x : Lower.Expr} {isR : Bool} {k nx : Nat} {vx : SourceValue F} {h h1 : Heap F}
    (hsh : Peephole.matchShiftConst env e = some (isR, x, k))
    (hlb : literalsBounded e = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e u32Ty)
    (hce : ConstEnvOk env locals Γ)
    (evX : EvalExprN world D [] locals (qualifyExprF F x) h vx h1)
    (hvx : isU32Val nx vx) :
    ∃ r, EvalExprN world D [] locals (qualifyExprF F e) h r h1 ∧
      (if isR then isU32Val (nx >>> k) r else isU32Val ((nx <<< k) % U32.base) r) := by
  obtain ⟨nm, c, k0, rfl, hcext, rfl, hdir⟩ := matchShiftConst_inv hsh
  cases hty with | call hsig items =>
  cases items with | cons _ items1 =>
  cases items1 with | cons hc items2 =>
  cases items2
  have hlbArgs := literalsBounded_call_args hlb
  simp only [literalsBoundedList, Bool.and_eq_true] at hlbArgs
  rw [qualifyExprF_call]
  simp only [Option.map_some, List.map_nil, List.map_cons]
  rcases hdir with ⟨rfl, hshr⟩ | ⟨rfl, hshl⟩
  · have hq := qualifyName_of_isShrName hshr
    rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, _⟩ := hSigs.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h1 hcext hlbArgs.2.1 hc hce
    have hlt : nx >>> (k0 % 32) < U32.base := by
      rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (isU32Val_lt hvx)
    let wr := u32ValOfNat F (nx >>> (k0 % 32))
    have hwr : isU32Val (nx >>> (k0 % 32)) wr := isU32Val_u32ValOfNat hlt
    refine ⟨wr, .call hu32D (.cons evX (.cons evC .nil)) ?_, hwr⟩
    rw [hq]
    simpa [instanceName, Instance.symbol] using spec.shr_mk_N nx k0 vx vc wr h1 hvx (hvc rfl) hwr
  · have hq := qualifyName_of_isShlName hshl
    rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
    obtain ⟨hpt, _⟩ := hSigs.2.2.1 _ _ hsig
    simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
    obtain ⟨vc, evC, hvc⟩ := evalExprN_extractU32Const?_mk spec hu32D h1 hcext hlbArgs.2.1 hc hce
    let wr := u32ValOfNat F ((nx <<< (k0 % 32)) % U32.base)
    have hwr : isU32Val ((nx <<< (k0 % 32)) % U32.base) wr :=
      isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
    refine ⟨wr, .call hu32D (.cons evX (.cons evC .nil)) ?_, hwr⟩
    rw [hq]
    simpa [instanceName, Instance.symbol] using spec.shl_mk_N nx k0 vx vc wr h1 hvx (hvc rfl) hwr

private theorem nat_lor_comm' (a b : Nat) : a ||| b = b ||| a := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]

private theorem evalExprN_rotPair_mk {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {e1 e2 x : Lower.Expr} {kShr kShl nx : Nat} {vx r : SourceValue F} {h : Heap F}
    (hrp : Peephole.matchRotPair env e1 e2 = some (x, kShr, kShl))
    (hlb1 : literalsBounded e1 = true) (hlb2 : literalsBounded e2 = true)
    (hty1 : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e1 u32Ty)
    (hty2 : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e2 u32Ty)
    (hce : ConstEnvOk env locals Γ)
    (evX : EvalExprN world D [] locals (qualifyExprF F x) h vx h)
    (hvx : isU32Val nx vx)
    (hr : isU32Val ((nx >>> kShr) ||| ((nx <<< kShl) % U32.base)) r) :
    EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::or" (some []) [e1, e2])) h r h := by
  rw [qualifyExprF_call]
  simp only [Option.map_some, List.map_nil, List.map_cons,
    show qualifyName "UInt32::or" = "UInt32::or" from rfl]
  rcases (matchRotPair_inv hrp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨v1, ev1, hv1⟩ := evalExprN_shift_mk spec hu32D hSigs h1 hlb1 hty1 hce evX hvx
    obtain ⟨v2, ev2, hv2⟩ := evalExprN_shift_mk spec hu32D hSigs h2 hlb2 hty2 hce evX hvx
    exact .call hu32D (.cons ev1 (.cons ev2 .nil))
      (by simpa [instanceName, Instance.symbol] using spec.or_mk_N _ _ v1 v2 r h hv1 hv2 hr)
  · obtain ⟨v1, ev1, hv1⟩ := evalExprN_shift_mk spec hu32D hSigs h1 hlb1 hty1 hce evX hvx
    obtain ⟨v2, ev2, hv2⟩ := evalExprN_shift_mk spec hu32D hSigs h2 hlb2 hty2 hce evX hvx
    have hr' : isU32Val (((nx <<< kShl) % U32.base) ||| (nx >>> kShr)) r := by
      rwa [nat_lor_comm']
    exact .call hu32D (.cons ev1 (.cons ev2 .nil))
      (by simpa [instanceName, Instance.symbol] using spec.or_mk_N _ _ v1 v2 r h hv1 hv2 hr')

private theorem evalExprN_tryFuseCall_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {nm : String} {xs : List Lower.Expr} {e' : Lower.Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (htr : Peephole.tryFuseCall env nm (some []) xs = some e')
    (hlb : literalsBoundedList xs = true)
    (hty : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ (.call nm (some []) xs) t)
    (henv : EnvOk enums h h.length Γ locals)
    (hce : ConstEnvOk env locals Γ)
    (ev : EvalExprN world D [] locals (qualifyExprF F e') h r h') :
    EvalExprN world D [] locals (qualifyExprF F (.call nm (some []) xs)) h r h' := by
  unfold Peephole.tryFuseCall at htr; split at htr
  · next a b _ =>
    simp only [literalsBoundedList, Bool.and_eq_true] at hlb
    obtain ⟨hlbA, hlbB, _⟩ := hlb
    split at htr
    · next hadd =>
      simp only [beq_iff_eq] at hadd; subst hadd
      obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) hty
      cases hma : Peephole.matchAdd a with
      | some pab =>
        rcases pab with ⟨x, y⟩; rw [hma] at htr; simp only [Option.some.injEq] at htr; subst htr
        have haEq := matchAdd_eq hma; subst haEq
        obtain ⟨_, hxTy, hyTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) haTy
        rw [Lower.callE, qualifyExprF_call] at ev
        simp only [Option.map_some, List.map_nil, List.map_cons,
          show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
        obtain ⟨_, vx, vy, vb, h1, h2, hm, _, evX, evY, evB, hfn⟩ := evalExprN_call3_inv ev
        have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hxTy henv evX.toEvalExpr
        have hext1 := evX.heap_extends
        have hokY := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hyTy (henv.mono hext1 hext1.length_le) evY.toEvalExpr
        have hext2 := hext1.trans evY.heap_extends
        have hokB := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henv.mono hext2 hext2.length_le) evB.toEvalExpr
        obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
        obtain ⟨ny, hny⟩ := (ValOk_u32 ..).mp hokY
        obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp hokB
        obtain ⟨hr, rfl⟩ := spec.peep.add3 nx ny nb vx vy vb hm r h' hnx hny hnb hfn.toEvalFn
        let vxy := u32ValOfNat F ((nx + ny) % U32.base)
        have hvxy : isU32Val ((nx + ny) % U32.base) vxy := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
        have hr' : isU32Val (((nx + ny) % U32.base + nb) % U32.base) r := by
          rwa [Peephole.add3_left_nat]
        rw [qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons,
          show qualifyName "UInt32::add" = "UInt32::add" from rfl]
        refine .call hu32D (.cons ?_ (.cons evB .nil))
          (by simpa [instanceName, Instance.symbol] using spec.add_mk_N _ nb vxy vb r h' hvxy hnb hr')
        rw [qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons,
          show qualifyName "UInt32::add" = "UInt32::add" from rfl]
        exact .call hu32D (.cons evX (.cons evY .nil))
          (by simpa [instanceName, Instance.symbol] using spec.add_mk_N nx ny vx vy vxy h2 hnx hny hvxy)
      | none =>
        rw [hma] at htr; dsimp only at htr
        cases hmb : Peephole.matchAdd b with
        | none => simp [hmb] at htr
        | some pyz =>
          rcases pyz with ⟨y, z⟩; rw [hmb] at htr; simp only [Option.some.injEq] at htr; subst htr
          have hbEq := matchAdd_eq hmb; subst hbEq
          obtain ⟨_, hyTy, hzTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) hbTy
          rw [Lower.callE, qualifyExprF_call] at ev
          simp only [Option.map_some, List.map_nil, List.map_cons,
            show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
          obtain ⟨_, va, vy, vz, h1, h2, hm, _, evA, evY, evZ, hfn⟩ := evalExprN_call3_inv ev
          have hokA := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr
          have hext1 := evA.heap_extends
          have hokY := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hyTy (henv.mono hext1 hext1.length_le) evY.toEvalExpr
          have hext2 := hext1.trans evY.heap_extends
          have hokZ := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hzTy (henv.mono hext2 hext2.length_le) evZ.toEvalExpr
          obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp hokA
          obtain ⟨ny, hny⟩ := (ValOk_u32 ..).mp hokY
          obtain ⟨nz, hnz⟩ := (ValOk_u32 ..).mp hokZ
          obtain ⟨hr, rfl⟩ := spec.peep.add3 na ny nz va vy vz hm r h' hna hny hnz hfn.toEvalFn
          let vyz := u32ValOfNat F ((ny + nz) % U32.base)
          have hvyz : isU32Val ((ny + nz) % U32.base) vyz := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
          have hr' : isU32Val ((na + (ny + nz) % U32.base) % U32.base) r := by
            rwa [Peephole.add3_right_nat]
          rw [qualifyExprF_call]
          simp only [Option.map_some, List.map_nil, List.map_cons,
            show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          refine .call hu32D (.cons evA (.cons ?_ .nil))
            (by simpa [instanceName, Instance.symbol] using spec.add_mk_N na _ va vyz r h' hna hvyz hr')
          rw [qualifyExprF_call]
          simp only [Option.map_some, List.map_nil, List.map_cons,
            show qualifyName "UInt32::add" = "UInt32::add" from rfl]
          exact .call hu32D (.cons evY (.cons evZ .nil))
            (by simpa [instanceName, Instance.symbol] using spec.add_mk_N ny nz vy vz vyz h' hny hnz hvyz)
    · split at htr
      · next hor =>
        simp only [beq_iff_eq] at hor; subst hor
        obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inr rfl)) hty
        cases hr : Peephole.matchRotPair env a b with
        | none => simp [hr] at htr
        | some tr =>
          rcases tr with ⟨x, kShr, kShl⟩; rw [hr] at htr; dsimp only at htr
          obtain ⟨hpX, hpair⟩ := matchRotPair_inv hr
          have hxTy : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ x u32Ty := by
            rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hasTy_shift_inv' hSigs h1 haTy).2
          cases hrot : Peephole.rotrFnOf? kShr kShl with
          | some rnm =>
            rw [hrot] at htr; simp only [Option.some.injEq] at htr; subst htr
            rw [Lower.callE, qualifyExprF_call] at ev
            simp only [Option.map_some, List.map_nil, List.map_cons] at ev
            obtain ⟨_, vx, hm, _, evX, hfn⟩ := evalExprN_call1_inv ev
            have h1 := evalExpr_isHeapPure hnd hHas hProv hLib spec.toU32WorldSpec hWT hSigs hpX hxTy henv evX.toEvalExpr
            subst h1
            have hokX := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hxTy henv evX.toEvalExpr
            obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp hokX
            rcases rotrFnOf?_inv hrot with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · obtain ⟨hrU, rfl⟩ := spec.peep.rotr16 nx vx hm r h' hnx hfn.toEvalFn
              exact evalExprN_rotPair_mk spec hu32D hSigs hr hlbA hlbB haTy hbTy hce evX hnx hrU
            · obtain ⟨hrU, rfl⟩ := spec.peep.rotr8 nx vx hm r h' hnx hfn.toEvalFn
              exact evalExprN_rotPair_mk spec hu32D hSigs hr hlbA hlbB haTy hbTy hce evX hnx hrU
          | none =>
            rw [hrot] at htr; dsimp only at htr
            cases hxr : Peephole.xorRotrFnOf? kShr kShl with
            | none => simp [hxr] at htr
            | some xfn =>
              cases hxor : Peephole.matchXor x with
              | none => simp [hxr, hxor] at htr
              | some puv =>
                rcases puv with ⟨u, w⟩; rw [hxr, hxor] at htr
                simp only [Option.some.injEq] at htr; subst htr
                have hxEq := matchXor_eq hxor; subst hxEq
                obtain ⟨_, huTy, hwTy⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inl rfl)) hxTy
                simp only [Peephole.isHeapPure, Peephole.isHeapPureList, Bool.and_eq_true] at hpX
                obtain ⟨_, hpU, hpW, _⟩ := hpX
                rw [Lower.callE, qualifyExprF_call] at ev
                simp only [Option.map_some, List.map_nil, List.map_cons] at ev
                obtain ⟨_, vu, vw, h1, hm, _, evU, evW, hfn⟩ := evalExprN_call2_inv ev
                have hh1 := evalExpr_isHeapPure hnd hHas hProv hLib spec.toU32WorldSpec hWT hSigs hpU huTy henv evU.toEvalExpr
                subst hh1
                have hh2 := evalExpr_isHeapPure hnd hHas hProv hLib spec.toU32WorldSpec hWT hSigs hpW hwTy henv evW.toEvalExpr
                subst hh2
                obtain ⟨nu, hnu⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT huTy henv evU.toEvalExpr)
                obtain ⟨nw, hnw⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hwTy henv evW.toEvalExpr)
                let vxor := u32ValOfNat F (Nat.xor nu nw)
                have hvxor : isU32Val (Nat.xor nu nw) vxor :=
                  isU32Val_u32ValOfNat (Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hnu) (isU32Val_lt hnw))
                have evXor : EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [u, w])) hm vxor hm := by
                  rw [qualifyExprF_call]
                  simp only [Option.map_some, List.map_nil, List.map_cons,
                    show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                  exact .call hu32D (.cons evU (.cons evW .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.xor_mk_N nu nw vu vw vxor hm hnu hnw hvxor)
                rcases xorRotrFnOf?_inv hxr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · obtain ⟨hrU, rfl⟩ := spec.peep.xor_rotr12 nu nw vu vw hm r h' hnu hnw hfn.toEvalFn
                  exact evalExprN_rotPair_mk spec hu32D hSigs hr hlbA hlbB haTy hbTy hce evXor hvxor hrU
                · obtain ⟨hrU, rfl⟩ := spec.peep.xor_rotr7 nu nw vu vw hm r h' hnu hnw hfn.toEvalFn
                  exact evalExprN_rotPair_mk spec hu32D hSigs hr hlbA hlbB haTy hbTy hce evXor hvxor hrU
      · split at htr
        · next hsh =>
          cases b with
          | var vn =>
            dsimp only at htr
            cases hl : env.lookup vn with
            | none => simp [hl] at htr
            | some k =>
              rw [hl] at htr; simp only [Option.some.injEq] at htr; subst htr
              cases hty with | call hsig items =>
              cases items with | cons haTy items1 =>
              cases items1 with | cons hbTy items2 =>
              cases items2
              cases hbTy with | var hΓvn =>
              obtain ⟨vvn, hfound, huVn⟩ := hce vn k hl
              rw [Lower.callE] at ev
              rw [qualifyExprF_call] at ev ⊢
              simp only [Option.map_some, List.map_nil, List.map_cons] at ev ⊢
              obtain ⟨_, va, vk, h1, h2, _, evA, evK, hfn⟩ := evalExprN_call2_inv ev
              rw [Lower.callE, Lower.litE, qualifyExprF_call] at evK
              simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_literal,
                show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl] at evK
              obtain ⟨_, vl, hl1, _, evL, hfnK⟩ := evalExprN_call1_inv evK
              obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv evL
              obtain ⟨⟨k', hk', hfeq, hvk⟩, rfl⟩ := spec.u32_of_field _ _ _ _ hfnK.toEvalFn
              have hkEq : k % 32 = k' := spec.fc.natCast_inj56
                (lt_trans (Nat.mod_lt k (by omega)) (by decide)) hk' (Value.field.inj hfeq)
              subst hkEq
              have hvk' : isU32Val (k % 32) vk := by
                rwa [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt k (by omega)) (by decide))] at hvk
              simp only [Bool.or_eq_true] at hsh
              rcases hsh with hshr | hshl
              · have hq := qualifyName_of_isShrName hshr
                rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
                obtain ⟨hpt, rfl⟩ := hSigs.2.1 _ _ hsig
                simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
                rw [hq] at hfn ⊢
                obtain ⟨hrU, rfl⟩ := spec.peep.shr na (k % 32) va vk h2 r h' hna hvk' hfn.toEvalFn
                rw [Nat.mod_mod] at hrU
                refine .call hu32D (.cons evA (.cons (by rw [qualifyExprF_var]; exact .var hfound) .nil)) ?_
                simpa [instanceName, Instance.symbol] using
                  spec.shr_mk_N na k va vvn r h' hna (huVn hΓvn) hrU
              · have hq := qualifyName_of_isShlName hshl
                rw [hq, sigsWithU32OfField_of_ne _ (by decide)] at hsig
                obtain ⟨hpt, rfl⟩ := hSigs.2.2.1 _ _ hsig
                simp only [List.cons.injEq, and_true] at hpt; obtain ⟨rfl, rfl⟩ := hpt
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
                rw [hq] at hfn ⊢
                obtain ⟨hrU, rfl⟩ := spec.peep.shl na (k % 32) va vk h2 r h' hna hvk' hfn.toEvalFn
                rw [Nat.mod_mod] at hrU
                refine .call hu32D (.cons evA (.cons (by rw [qualifyExprF_var]; exact .var hfound) .nil)) ?_
                simpa [instanceName, Instance.symbol] using
                  spec.shl_mk_N na k va vvn r h' hna (huVn hΓvn) hrU
          | _ => cases htr
        · cases htr
  · cases htr

private theorem evalExprN_tryFuseLet_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {env : Peephole.ConstEnv} {Γ : TyEnv} {locals : Environment F Nat}
    {nm : String} {val body e' : Lower.Expr} {tv tb : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (htr : Peephole.tryFuseLet env nm val body = some e')
    (hlbV : literalsBounded val = true) (hlbB : literalsBounded body = true)
    (hv : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ val tv)
    (hb : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, tv) :: Γ) body tb)
    (henv : EnvOk enums h h.length Γ locals)
    (hce : ConstEnvOk env locals Γ)
    (hnotNm : nm ∉ env.map Prod.fst)
    (hnotB : ∀ s, hasBoundVar s body = true → s ∉ env.map Prod.fst)
    (ev : EvalExprN world D [] locals (qualifyExprF F e') h r h') :
    EvalExprN world D [] locals (qualifyExprF F (.letValue (.bind nm) val body)) h r h' := by
  unfold Peephole.tryFuseLet at htr
  cases h1 : Peephole.tryDropDeadConst env nm val body with
  | some e =>
    rw [h1] at htr; simp only [Option.some.injEq] at htr; subst htr
    unfold Peephole.tryDropDeadConst at h1
    cases hcext : Peephole.extractU32Const? env val with
    | none => simp [hcext] at h1
    | some k =>
      rw [hcext] at h1; dsimp only at h1; split at h1
      · next hnf =>
        simp only [Option.some.injEq] at h1; subst h1
        simp only [Bool.not_eq_true'] at hnf
        obtain ⟨v0, evV, _⟩ := evalExprN_extractU32Const?_mk spec hu32D h hcext hlbV hv hce
        rw [qualifyExprF_letValue']
        exact .letValue evV (matchPattern_bind_ok' nm v0)
          (evalExprN_lift_bind hb.isClean hnf ev)
      · cases h1
  | none =>
    rw [h1] at htr
    cases h2 : Peephole.tryFuseLetAdd3 nm val body with
    | some e =>
      rw [h2] at htr; simp only [Option.some.injEq] at htr; subst htr
      unfold Peephole.tryFuseLetAdd3 at h2
      cases ha : Peephole.matchAdd val with
      | none => simp [ha] at h2
      | some pab =>
        rcases pab with ⟨a, b⟩; rw [ha] at h2; dsimp only at h2
        have hvalEq := matchAdd_eq ha; subst hvalEq
        obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) hv
        split at h2
        · next y rhs rest =>
          cases hb with | letValue hrhsTy hpY hrestTy =>
          cases hpY
          cases hr : Peephole.matchAdd rhs with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hrhsEq := matchAdd_eq hr; subst hrhsEq
            obtain ⟨rfl, hpTy, hqTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) hrhsTy
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
              obtain ⟨⟨rfl, hnfQ⟩, hcondRest⟩ := hcond
              have hqTy' := hasTy_drop_bind' hqTy hnfQ
              rw [Lower.letE] at ev
              obtain ⟨vy, h1', evAdd3, evRest⟩ := evalExprN_let_bind_qual_inv ev
              rw [Lower.callE, qualifyExprF_call] at evAdd3
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at evAdd3
              obtain ⟨_, va, vb, vq, ha1, hb1, hm, _, evA, evB, evQ, hfn⟩ := evalExprN_call3_inv evAdd3
              obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
              have hext1 := evA.heap_extends
              obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henv.mono hext1 hext1.length_le) evB.toEvalExpr)
              have hext2 := hext1.trans evB.heap_extends
              obtain ⟨nq, hnq⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hqTy' (henv.mono hext2 hext2.length_le) evQ.toEvalExpr)
              obtain ⟨hvy, rfl⟩ := spec.peep.add3 na nb nq va vb vq hm vy h1' hna hnb hnq hfn.toEvalFn
              let vnm := u32ValOfNat F ((na + nb) % U32.base)
              have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
              have hvy' : isU32Val (((na + nb) % U32.base + nq) % U32.base) vy := by
                rwa [Peephole.add3_left_nat]
              rw [qualifyExprF_letValue', qualifyExprF_call, qualifyExprF_letValue', qualifyExprF_call]
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add" = "UInt32::add" from rfl]
              refine .letValue (.call hu32D (.cons evA (.cons evB .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk_N na nb va vb vnm hb1 hna hnb hvnm))
                (matchPattern_bind_ok' nm vnm) ?_
              have evVar : EvalExprN world D [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) hb1 vnm hb1 := by
                rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
              refine .letValue (.call hu32D (.cons evVar (.cons (evalExprN_lift_bind hqTy.isClean hnfQ evQ) .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk_N _ nq vnm vq vy h1' hvnm hnq hvy'))
                (matchPattern_bind_ok' y vy)
                (evalExprN_lift_bind_under hrestTy.isClean hcondRest evRest)
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                obtain ⟨⟨⟨rfl, hnfP⟩, hatomP⟩, hcondRest⟩ := hcond
                have hpTy' := hasTy_drop_bind' hpTy hnfP
                rw [Lower.letE] at ev
                obtain ⟨vy, h1', evAdd3, evRest⟩ := evalExprN_let_bind_qual_inv ev
                rw [Lower.callE, qualifyExprF_call] at evAdd3
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at evAdd3
                obtain ⟨_, vp, va, vb, hp1, ha1, hm, _, evP, evA, evB, hfn⟩ := evalExprN_call3_inv evAdd3
                obtain ⟨rfl, evPm⟩ := evalExprN_isPureU32Atom_heapIndep spec hu32D (h2 := hm) hatomP evP
                obtain ⟨np, hnp⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hpTy' henv evP.toEvalExpr)
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
                have hext1 := evA.heap_extends
                obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henv.mono hext1 hext1.length_le) evB.toEvalExpr)
                obtain ⟨hvy, rfl⟩ := spec.peep.add3 np na nb vp va vb hm vy h1' hnp hna hnb hfn.toEvalFn
                let vnm := u32ValOfNat F ((na + nb) % U32.base)
                have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
                have hvy' : isU32Val ((np + (na + nb) % U32.base) % U32.base) vy := by
                  rwa [Peephole.add3_right_nat]
                rw [qualifyExprF_letValue', qualifyExprF_call, qualifyExprF_letValue', qualifyExprF_call]
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add" = "UInt32::add" from rfl]
                refine .letValue (.call hu32D (.cons evA (.cons evB .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.add_mk_N na nb va vb vnm h1' hna hnb hvnm))
                  (matchPattern_bind_ok' nm vnm) ?_
                have evVar : EvalExprN world D [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) h1' vnm h1' := by
                  rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
                refine .letValue (.call hu32D (.cons (evalExprN_lift_bind hpTy.isClean hnfP evPm) (.cons evVar .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.add_mk_N np _ vp vnm vy h1' hnp hvnm hvy'))
                  (matchPattern_bind_ok' y vy)
                  (evalExprN_lift_bind_under hrestTy.isClean hcondRest evRest)
              · cases h2
        · cases hr : Peephole.matchAdd body with
          | none => simp [hr] at h2
          | some pq =>
            rcases pq with ⟨p, q⟩; rw [hr] at h2; dsimp only at h2
            have hbodyEq := matchAdd_eq hr; subst hbodyEq
            obtain ⟨rfl, hpTy, hqTy⟩ := hasTy_u32Bin_inv' (Or.inl rfl) hb
            split at h2
            · next hcond =>
              simp only [Option.some.injEq] at h2; subst h2
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
              obtain ⟨rfl, hnfQ⟩ := hcond
              have hqTy' := hasTy_drop_bind' hqTy hnfQ
              rw [Lower.callE, qualifyExprF_call] at ev
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
              obtain ⟨_, va, vb, vq, ha1, hb1, hm, _, evA, evB, evQ, hfn⟩ := evalExprN_call3_inv ev
              obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
              have hext1 := evA.heap_extends
              obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henv.mono hext1 hext1.length_le) evB.toEvalExpr)
              have hext2 := hext1.trans evB.heap_extends
              obtain ⟨nq, hnq⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hqTy' (henv.mono hext2 hext2.length_le) evQ.toEvalExpr)
              obtain ⟨hvr, rfl⟩ := spec.peep.add3 na nb nq va vb vq hm r h' hna hnb hnq hfn.toEvalFn
              let vnm := u32ValOfNat F ((na + nb) % U32.base)
              have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
              have hvr' : isU32Val (((na + nb) % U32.base + nq) % U32.base) r := by
                rwa [Peephole.add3_left_nat]
              rw [qualifyExprF_letValue', qualifyExprF_call, qualifyExprF_call]
              simp only [Option.map_some, List.map_nil, List.map_cons,
                show qualifyName "UInt32::add" = "UInt32::add" from rfl]
              refine .letValue (.call hu32D (.cons evA (.cons evB .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk_N na nb va vb vnm hb1 hna hnb hvnm))
                (matchPattern_bind_ok' nm vnm) ?_
              have evVar : EvalExprN world D [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) hb1 vnm hb1 := by
                rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
              exact .call hu32D (.cons evVar (.cons (evalExprN_lift_bind hqTy.isClean hnfQ evQ) .nil))
                (by simpa [instanceName, Instance.symbol] using spec.add_mk_N _ nq vnm vq r h' hvnm hnq hvr')
            · split at h2
              · next hcond =>
                simp only [Option.some.injEq] at h2; subst h2
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                obtain ⟨⟨rfl, hnfP⟩, hatomP⟩ := hcond
                have hpTy' := hasTy_drop_bind' hpTy hnfP
                rw [Lower.callE, qualifyExprF_call] at ev
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add3" = "UInt32::add3" from rfl] at ev
                obtain ⟨_, vp, va, vb, hp1, ha1, hm, _, evP, evA, evB, hfn⟩ := evalExprN_call3_inv ev
                obtain ⟨rfl, evPm⟩ := evalExprN_isPureU32Atom_heapIndep spec hu32D (h2 := hm) hatomP evP
                obtain ⟨np, hnp⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hpTy' henv evP.toEvalExpr)
                obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henv evA.toEvalExpr)
                have hext1 := evA.heap_extends
                obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henv.mono hext1 hext1.length_le) evB.toEvalExpr)
                obtain ⟨hvr, rfl⟩ := spec.peep.add3 np na nb vp va vb hm r h' hnp hna hnb hfn.toEvalFn
                let vnm := u32ValOfNat F ((na + nb) % U32.base)
                have hvnm : isU32Val ((na + nb) % U32.base) vnm := isU32Val_u32ValOfNat (Nat.mod_lt _ (by decide))
                have hvr' : isU32Val ((np + (na + nb) % U32.base) % U32.base) r := by
                  rwa [Peephole.add3_right_nat]
                rw [qualifyExprF_letValue', qualifyExprF_call, qualifyExprF_call]
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::add" = "UInt32::add" from rfl]
                refine .letValue (.call hu32D (.cons evA (.cons evB .nil))
                    (by simpa [instanceName, Instance.symbol] using spec.add_mk_N na nb va vb vnm h' hna hnb hvnm))
                  (matchPattern_bind_ok' nm vnm) ?_
                have evVar : EvalExprN world D [] ((nm, vnm) :: locals) (qualifyExprF F (Lower.vE nm)) h' vnm h' := by
                  rw [Lower.vE, qualifyExprF_var]; exact .var (by simp)
                exact .call hu32D (.cons (evalExprN_lift_bind hpTy.isClean hnfP evPm) (.cons evVar .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.add_mk_N np _ vp vnm r h' hnp hvnm hvr')
              · cases h2
    | none =>
      rw [h2] at htr
      cases h3 : Peephole.tryFuseLetRotr env nm val body with
      | some e =>
        rw [h3] at htr; simp only [Option.some.injEq] at htr; subst htr
        unfold Peephole.tryFuseLetRotr at h3
        cases hs1 : Peephole.matchShiftConst env val with
        | none => simp [hs1] at h3
        | some t1 =>
          rcases t1 with ⟨d1, x1, k1⟩; rw [hs1] at h3; dsimp only at h3
          obtain ⟨rfl, hx1Ty⟩ := hasTy_shift_inv' hSigs hs1 hv
          split at h3
          · cases h3
          · next hpX1 =>
            have hpX1' : Peephole.isHeapPure x1 = true := by
              cases h : Peephole.isHeapPure x1 <;> simp_all
            split at h3
            · next s2 val2 body2 =>
              simp only [literalsBounded, Bool.and_eq_true] at hlbB
              cases hb with | letValue hval2Ty hpS2 hbody2Ty =>
              cases hpS2
              split at h3
              · cases h3
              · next hs2Ne =>
                have hs2Ne' : s2 ≠ nm := fun heq => hs2Ne (by simp [heq])
                cases hs2 : Peephole.matchShiftConst env val2 with
                | none => simp [hs2] at h3
                | some t2 =>
                  rcases t2 with ⟨d2, x2, k2⟩; rw [hs2] at h3; dsimp only at h3
                  obtain ⟨rfl, hx2Ty⟩ := hasTy_shift_inv' hSigs hs2 hval2Ty
                  split at h3
                  · cases h3
                  · next hchk =>
                    have hdNe : d1 ≠ d2 := fun heq => hchk (by simp [heq])
                    have hxEq : x1 = x2 := by
                      by_contra hneq; apply hchk; simp [beq_false_of_ne hneq]
                    have hnfX2 : Peephole.occursFree nm x2 = false := by
                      cases h : Peephole.occursFree nm x2
                      · rfl
                      · exact False.elim (hchk (by simp [h]))
                    subst hxEq
                    cases hrot : Peephole.rotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                    | none => simp [hrot] at h3
                    | some rnm =>
                      rw [hrot] at h3; dsimp only at h3
                      have buildOr : ∀ {o1 o2 : Lower.Expr} {vy : SourceValue F} {hh : Heap F},
                          Peephole.isVarPair nm s2 o1 o2 = true →
                          EvalExprN world D [] locals (qualifyExprF F (Lower.callE rnm [x1])) hh vy hh →
                          EnvOk enums hh hh.length Γ locals →
                          ∃ v1 v2,
                            EvalExprN world D [] locals (qualifyExprF F val) hh v1 hh ∧
                            EvalExprN world D [] ((nm, v1) :: locals) (qualifyExprF F val2) hh v2 hh ∧
                            EvalExprN world D [] ((s2, v2) :: (nm, v1) :: locals)
                              (qualifyExprF F (.call "UInt32::or" (some []) [o1, o2])) hh vy hh := by
                        intro o1 o2 vy hh hvp evRot henvH
                        rw [Lower.callE, qualifyExprF_call] at evRot
                        simp only [Option.map_some, List.map_nil, List.map_cons] at evRot
                        obtain ⟨_, vx, hm, _, evX, hfnRot⟩ := evalExprN_call1_inv evRot
                        have hhh := evalExpr_isHeapPure hnd hHas hProv hLib spec.toU32WorldSpec hWT hSigs hpX1' hx1Ty henvH evX.toEvalExpr
                        subst hhh
                        obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hx1Ty henvH evX.toEvalExpr)
                        have hvyRot : isU32Val ((nx >>> (if d1 = true then k1 else k2)) |||
                            ((nx <<< (if d1 = true then k2 else k1)) % U32.base)) vy := by
                          rcases rotrFnOf?_inv hrot with ⟨hk1, hk2, rfl⟩ | ⟨hk1, hk2, rfl⟩
                          · obtain ⟨hru, _⟩ := spec.peep.rotr16 nx vx hm vy hm hnx hfnRot.toEvalFn
                            rwa [hk1, hk2]
                          · obtain ⟨hru, _⟩ := spec.peep.rotr8 nx vx hm vy hm hnx hfnRot.toEvalFn
                            rwa [hk1, hk2]
                        obtain ⟨v1, ev1, hv1⟩ := evalExprN_shift_mk spec hu32D hSigs hs1 hlbV hv hce evX hnx
                        have evX' := evalExprN_lift_bind (v := v1) hx1Ty.isClean hnfX2 evX
                        have hce1 := constEnvOk_cons_not_mem (val := v1) (tv := u32Ty) hce hnotNm
                        obtain ⟨v2, ev2, hv2⟩ := evalExprN_shift_mk spec hu32D hSigs hs2 hlbB.1 hval2Ty hce1 evX' hnx
                        refine ⟨v1, v2, ev1, ev2, ?_⟩
                        rw [qualifyExprF_call]
                        simp only [Option.map_some, List.map_nil, List.map_cons,
                          show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                        have hvar1 : EvalExprN world D [] ((s2, v2) :: (nm, v1) :: locals) (.var nm) hm v1 hm :=
                          .var (by simp [beq_false_of_ne hs2Ne'])
                        have hvar2 : EvalExprN world D [] ((s2, v2) :: (nm, v1) :: locals) (.var s2) hm v2 hm :=
                          .var (by simp)
                        cases d1 <;> cases d2
                        · exact absurd rfl hdNe
                        · simp only [Bool.false_eq_true, ↓reduceIte] at hv1 hv2 hvyRot
                          rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar1)
                                (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk_N _ _ v1 v2 vy hm hv1 hv2 (by rwa [nat_lor_comm']))
                          · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar2)
                                (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk_N _ _ v2 v1 vy hm hv2 hv1 hvyRot)
                        · simp only [↓reduceIte, Bool.false_eq_true] at hv1 hv2 hvyRot
                          rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                          · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar1)
                                (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk_N _ _ v1 v2 vy hm hv1 hv2 hvyRot)
                          · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar2)
                                (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                              (by simpa [instanceName, Instance.symbol] using
                                spec.or_mk_N _ _ v2 v1 vy hm hv2 hv1 (by rwa [nat_lor_comm']))
                        · exact absurd rfl hdNe
                      have rotPure : ∀ {vy : SourceValue F} {hh hh' : Heap F},
                          EvalExprN world D [] locals (qualifyExprF F (Lower.callE rnm [x1])) hh vy hh' →
                          EnvOk enums hh hh.length Γ locals → hh' = hh := by
                        intro vy hh hh' evRot henvH
                        rw [Lower.callE, qualifyExprF_call] at evRot
                        simp only [Option.map_some, List.map_nil, List.map_cons] at evRot
                        obtain ⟨_, vx, hm, _, evX, hfnRot⟩ := evalExprN_call1_inv evRot
                        have hhh := evalExpr_isHeapPure hnd hHas hProv hLib spec.toU32WorldSpec hWT hSigs hpX1' hx1Ty henvH evX.toEvalExpr
                        subst hhh
                        obtain ⟨nx, hnx⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hx1Ty henvH evX.toEvalExpr)
                        rcases rotrFnOf?_inv hrot with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                        · exact (spec.peep.rotr16 nx vx hm vy hh' hnx hfnRot.toEvalFn).2
                        · exact (spec.peep.rotr8 nx vx hm vy hh' hnx hfnRot.toEvalFn).2
                      split at h3
                      · next y rhs rest =>
                        cases hbody2Ty with | letValue hrhsTy hpY hrestTy =>
                        cases hpY
                        cases hor : Peephole.matchOr rhs with
                        | none => simp [hor] at h3
                        | some po =>
                          rcases po with ⟨o1, o2⟩; rw [hor] at h3; dsimp only at h3
                          have hrhsEq := matchOr_eq hor; subst hrhsEq
                          split at h3
                          · next hcond =>
                            simp only [Option.some.injEq] at h3; subst h3
                            simp only [Bool.and_eq_true] at hcond
                            obtain ⟨⟨hvp, hcondNm⟩, hcondS2⟩ := hcond
                            rw [Lower.letE] at ev
                            obtain ⟨vy, h1', evRot, evRest⟩ := evalExprN_let_bind_qual_inv ev
                            have hh1 := rotPure evRot henv; subst hh1
                            obtain ⟨v1, v2, ev1, ev2, evOr⟩ := buildOr hvp evRot henv
                            have evRest1 := evalExprN_lift_bind_under (v := v1) hrestTy.isClean hcondNm evRest
                            have evRest2 := evalExprN_lift_bind_under (v := v2) hrestTy.isClean hcondS2 evRest1
                            rw [qualifyExprF_letValue', qualifyExprF_letValue', qualifyExprF_letValue']
                            exact .letValue ev1 (matchPattern_bind_ok' nm v1)
                              (.letValue ev2 (matchPattern_bind_ok' s2 v2)
                                (.letValue evOr (matchPattern_bind_ok' y vy) evRest2))
                          · cases h3
                      · cases hor : Peephole.matchOr body2 with
                        | none => simp [hor] at h3
                        | some po =>
                          rcases po with ⟨o1, o2⟩; rw [hor] at h3; dsimp only at h3
                          have hbody2Eq := matchOr_eq hor; subst hbody2Eq
                          split at h3
                          · next hvp =>
                            simp only [Option.some.injEq] at h3; subst h3
                            have hh1 := rotPure ev henv; subst hh1
                            obtain ⟨v1, v2, ev1, ev2, evOr⟩ := buildOr hvp ev henv
                            rw [qualifyExprF_letValue', qualifyExprF_letValue']
                            exact .letValue ev1 (matchPattern_bind_ok' nm v1)
                              (.letValue ev2 (matchPattern_bind_ok' s2 v2) evOr)
                          · cases h3
            · cases h3
      | none =>
        rw [h3] at htr
        cases h4 : Peephole.tryFuseLetXorRotr4 env nm val body with
        | some e =>
          rw [h4] at htr; simp only [Option.some.injEq] at htr; subst htr
          unfold Peephole.tryFuseLetXorRotr4 at h4; split at h4
          · next a b s1 val1 s2 val2 body2 hx =>
            have hvalEq := matchXor_eq hx; subst hvalEq
            obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inl rfl)) hv
            simp only [literalsBounded, Bool.and_eq_true] at hlbB
            cases hb with | letValue hval1Ty hpS1 hinner =>
            cases hpS1
            cases hinner with | letValue hval2Ty hpS2 hbody2Ty =>
            cases hpS2
            have hnotS1 : s1 ∉ env.map Prod.fst :=
              hnotB s1 (by simp [hasBoundVar, patBoundVars])
            split at h4
            · cases h4
            · next hne =>
              have hs1Nm : s1 ≠ nm := fun heq => hne (by simp [heq])
              have hs2Nm : s2 ≠ nm := fun heq => hne (by simp [heq])
              have hs1S2 : s1 ≠ s2 := fun heq => hne (by simp [heq])
              split at h4
              · next d1 x1 k1 d2 x2 k2 hs1 hs2 =>
                obtain ⟨rfl, _⟩ := hasTy_shift_inv' hSigs hs1 hval1Ty
                obtain ⟨rfl, _⟩ := hasTy_shift_inv' hSigs hs2 hval2Ty
                split at h4
                · cases h4
                · next hchk =>
                  have hdNe : d1 ≠ d2 := fun heq => hchk (by simp [heq])
                  have hx1Eq : x1 = .var nm := by
                    by_contra hneq; apply hchk; simp [Lower.vE, beq_false_of_ne hneq]
                  have hx2Eq : x2 = .var nm := by
                    by_contra hneq; apply hchk; simp [Lower.vE, beq_false_of_ne hneq]
                  subst hx1Eq; subst hx2Eq
                  dsimp only at h4
                  cases hxr : Peephole.xorRotrFnOf? (if d1 = true then k1 else k2) (if d1 = true then k2 else k1) with
                  | none => simp [hxr] at h4
                  | some xfn =>
                    rw [hxr] at h4; dsimp only at h4
                    have buildChain : ∀ {o1 o2 : Lower.Expr} {vy : SourceValue F} {hh hm : Heap F},
                        Peephole.isVarPair s1 s2 o1 o2 = true →
                        EvalExprN world D [] locals (qualifyExprF F (Lower.callE xfn [a, b])) hh vy hm →
                        EnvOk enums hh hh.length Γ locals →
                        ∃ vxor vs1 vs2,
                          EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm ∧
                          EvalExprN world D [] ((nm, vxor) :: locals) (qualifyExprF F val1) hm vs1 hm ∧
                          EvalExprN world D [] ((s1, vs1) :: (nm, vxor) :: locals) (qualifyExprF F val2) hm vs2 hm ∧
                          EvalExprN world D [] ((s2, vs2) :: (s1, vs1) :: (nm, vxor) :: locals)
                            (qualifyExprF F (.call "UInt32::or" (some []) [o1, o2])) hm vy hm := by
                      intro o1 o2 vy hh hm hvp evXr henvH
                      rw [Lower.callE, qualifyExprF_call] at evXr
                      simp only [Option.map_some, List.map_nil, List.map_cons] at evXr
                      obtain ⟨_, va, vb, h1', h2', _, evA, evB, hfnXr⟩ := evalExprN_call2_inv evXr
                      obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henvH evA.toEvalExpr)
                      have hext1 := evA.heap_extends
                      obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henvH.mono hext1 hext1.length_le) evB.toEvalExpr)
                      have hvyRot : isU32Val ((Nat.xor na nb >>> (if d1 = true then k1 else k2)) |||
                          ((Nat.xor na nb <<< (if d1 = true then k2 else k1)) % U32.base)) vy ∧ hm = h2' := by
                        rcases xorRotrFnOf?_inv hxr with ⟨hk1, hk2, rfl⟩ | ⟨hk1, hk2, rfl⟩
                        · obtain ⟨hru, heq⟩ := spec.peep.xor_rotr12 na nb va vb h2' vy hm hna hnb hfnXr.toEvalFn
                          rw [hk1, hk2]; exact ⟨hru, heq⟩
                        · obtain ⟨hru, heq⟩ := spec.peep.xor_rotr7 na nb va vb h2' vy hm hna hnb hfnXr.toEvalFn
                          rw [hk1, hk2]; exact ⟨hru, heq⟩
                      obtain ⟨hvyRot, rfl⟩ := hvyRot
                      let vxor := u32ValOfNat F (Nat.xor na nb)
                      have hvxor : isU32Val (Nat.xor na nb) vxor :=
                        isU32Val_u32ValOfNat (Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hna) (isU32Val_lt hnb))
                      have evXor : EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm := by
                        rw [qualifyExprF_call]
                        simp only [Option.map_some, List.map_nil, List.map_cons,
                          show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                        exact .call hu32D (.cons evA (.cons evB .nil))
                          (by simpa [instanceName, Instance.symbol] using spec.xor_mk_N na nb va vb vxor hm hna hnb hvxor)
                      have hce1 := constEnvOk_cons_not_mem (val := vxor) (tv := u32Ty) hce hnotNm
                      have evNm1 : EvalExprN world D [] ((nm, vxor) :: locals) (qualifyExprF F (.var nm)) hm vxor hm := by
                        rw [qualifyExprF_var]; exact .var (by simp)
                      obtain ⟨vs1, evS1, hvs1⟩ := evalExprN_shift_mk spec hu32D hSigs hs1 hlbB.1 hval1Ty hce1 evNm1 hvxor
                      have hce2 := constEnvOk_cons_not_mem (val := vs1) (tv := u32Ty) hce1 hnotS1
                      have evNm2 : EvalExprN world D [] ((s1, vs1) :: (nm, vxor) :: locals) (qualifyExprF F (.var nm)) hm vxor hm := by
                        rw [qualifyExprF_var]; exact .var (by simp [beq_false_of_ne hs1Nm])
                      obtain ⟨vs2, evS2, hvs2⟩ := evalExprN_shift_mk spec hu32D hSigs hs2 hlbB.2.1 hval2Ty hce2 evNm2 hvxor
                      refine ⟨vxor, vs1, vs2, evXor, evS1, evS2, ?_⟩
                      rw [qualifyExprF_call]
                      simp only [Option.map_some, List.map_nil, List.map_cons,
                        show qualifyName "UInt32::or" = "UInt32::or" from rfl]
                      have hvar1 : EvalExprN world D [] ((s2, vs2) :: (s1, vs1) :: (nm, vxor) :: locals) (.var s1) hm vs1 hm :=
                        .var (by simp [beq_false_of_ne (Ne.symm hs1S2)])
                      have hvar2 : EvalExprN world D [] ((s2, vs2) :: (s1, vs1) :: (nm, vxor) :: locals) (.var s2) hm vs2 hm :=
                        .var (by simp)
                      cases d1 <;> cases d2
                      · exact absurd rfl hdNe
                      · simp only [Bool.false_eq_true, ↓reduceIte] at hvs1 hvs2 hvyRot
                        rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar1)
                              (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk_N _ _ vs1 vs2 vy hm hvs1 hvs2 (by rwa [nat_lor_comm']))
                        · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar2)
                              (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk_N _ _ vs2 vs1 vy hm hvs2 hvs1 hvyRot)
                      · simp only [↓reduceIte, Bool.false_eq_true] at hvs1 hvs2 hvyRot
                        rcases isVarPair_inv hvp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                        · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar1)
                              (.cons (by rw [qualifyExprF_var]; exact hvar2) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk_N _ _ vs1 vs2 vy hm hvs1 hvs2 hvyRot)
                        · exact .call hu32D (.cons (by rw [qualifyExprF_var]; exact hvar2)
                              (.cons (by rw [qualifyExprF_var]; exact hvar1) .nil))
                            (by simpa [instanceName, Instance.symbol] using
                              spec.or_mk_N _ _ vs2 vs1 vy hm hvs2 hvs1 (by rwa [nat_lor_comm']))
                      · exact absurd rfl hdNe
                    split at h4
                    · next y rhs rest =>
                      cases hbody2Ty with | letValue hrhsTy hpY hrestTy =>
                      cases hpY
                      cases hor : Peephole.matchOr rhs with
                      | none => simp [hor] at h4
                      | some po =>
                        rcases po with ⟨o1, o2⟩; rw [hor] at h4; dsimp only at h4
                        have hrhsEq := matchOr_eq hor; subst hrhsEq
                        split at h4
                        · next hcond =>
                          simp only [Option.some.injEq] at h4; subst h4
                          simp only [Bool.and_eq_true] at hcond
                          obtain ⟨⟨⟨hvp, hcondNm⟩, hcondS1⟩, hcondS2⟩ := hcond
                          rw [Lower.letE] at ev
                          obtain ⟨vy, hm, evXr, evRest⟩ := evalExprN_let_bind_qual_inv ev
                          obtain ⟨vxor, vs1, vs2, evXor, evS1, evS2, evOr⟩ := buildChain hvp evXr henv
                          have evR1 := evalExprN_lift_bind_under (v := vxor) hrestTy.isClean hcondNm evRest
                          have evR2 := evalExprN_lift_bind_under (v := vs1) hrestTy.isClean hcondS1 evR1
                          have evR3 := evalExprN_lift_bind_under (v := vs2) hrestTy.isClean hcondS2 evR2
                          rw [qualifyExprF_letValue', qualifyExprF_letValue', qualifyExprF_letValue', qualifyExprF_letValue']
                          exact .letValue evXor (matchPattern_bind_ok' nm vxor)
                            (.letValue evS1 (matchPattern_bind_ok' s1 vs1)
                              (.letValue evS2 (matchPattern_bind_ok' s2 vs2)
                                (.letValue evOr (matchPattern_bind_ok' y vy) evR3)))
                        · cases h4
                    · cases hor : Peephole.matchOr body2 with
                      | none => simp [hor] at h4
                      | some po =>
                        rcases po with ⟨o1, o2⟩; rw [hor] at h4; dsimp only at h4
                        have hbody2Eq := matchOr_eq hor; subst hbody2Eq
                        split at h4
                        · next hvp =>
                          simp only [Option.some.injEq] at h4; subst h4
                          obtain ⟨vxor, vs1, vs2, evXor, evS1, evS2, evOr⟩ := buildChain hvp ev henv
                          rw [qualifyExprF_letValue', qualifyExprF_letValue', qualifyExprF_letValue']
                          exact .letValue evXor (matchPattern_bind_ok' nm vxor)
                            (.letValue evS1 (matchPattern_bind_ok' s1 vs1)
                              (.letValue evS2 (matchPattern_bind_ok' s2 vs2) evOr))
                        · cases h4
              · cases h4
          · cases h4
        | none =>
          rw [h4] at htr
          unfold Peephole.tryFuseLetXorRotrHalf at htr
          cases hx : Peephole.matchXor val with
          | none => simp [hx] at htr
          | some pab =>
            rcases pab with ⟨a, b⟩; rw [hx] at htr; dsimp only at htr
            have hvalEq := matchXor_eq hx; subst hvalEq
            obtain ⟨rfl, haTy, hbTy⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inl rfl)) hv
            have buildHalf : ∀ {e1 e2 : Lower.Expr} {kShr kShl : Nat} {xfn : String}
                {vy : SourceValue F} {hh hm : Heap F},
                Peephole.matchRotPair env e1 e2 = some (.var nm, kShr, kShl) →
                Peephole.xorRotrFnOf? kShr kShl = some xfn →
                literalsBounded e1 = true → literalsBounded e2 = true →
                HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, u32Ty) :: Γ) e1 u32Ty →
                HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, u32Ty) :: Γ) e2 u32Ty →
                EvalExprN world D [] locals (qualifyExprF F (Lower.callE xfn [a, b])) hh vy hm →
                EnvOk enums hh hh.length Γ locals →
                ∃ vxor,
                  EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm ∧
                  EvalExprN world D [] ((nm, vxor) :: locals)
                    (qualifyExprF F (.call "UInt32::or" (some []) [e1, e2])) hm vy hm := by
              intro e1 e2 kShr kShl xfn vy hh hm hrp hxr hlb1 hlb2 hty1 hty2 evXr henvH
              rw [Lower.callE, qualifyExprF_call] at evXr
              simp only [Option.map_some, List.map_nil, List.map_cons] at evXr
              obtain ⟨_, va, vb, h1', h2', _, evA, evB, hfnXr⟩ := evalExprN_call2_inv evXr
              obtain ⟨na, hna⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT haTy henvH evA.toEvalExpr)
              have hext1 := evA.heap_extends
              obtain ⟨nb, hnb⟩ := (ValOk_u32 ..).mp (evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hbTy (henvH.mono hext1 hext1.length_le) evB.toEvalExpr)
              have hvyRot : isU32Val ((Nat.xor na nb >>> kShr) ||| ((Nat.xor na nb <<< kShl) % U32.base)) vy ∧ hm = h2' := by
                rcases xorRotrFnOf?_inv hxr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · exact spec.peep.xor_rotr12 na nb va vb h2' vy hm hna hnb hfnXr.toEvalFn
                · exact spec.peep.xor_rotr7 na nb va vb h2' vy hm hna hnb hfnXr.toEvalFn
              obtain ⟨hvyRot, rfl⟩ := hvyRot
              let vxor := u32ValOfNat F (Nat.xor na nb)
              have hvxor : isU32Val (Nat.xor na nb) vxor :=
                isU32Val_u32ValOfNat (Nat.xor_lt_two_pow (n := 32) (isU32Val_lt hna) (isU32Val_lt hnb))
              have evXor : EvalExprN world D [] locals (qualifyExprF F (.call "UInt32::xor" (some []) [a, b])) hh vxor hm := by
                rw [qualifyExprF_call]
                simp only [Option.map_some, List.map_nil, List.map_cons,
                  show qualifyName "UInt32::xor" = "UInt32::xor" from rfl]
                exact .call hu32D (.cons evA (.cons evB .nil))
                  (by simpa [instanceName, Instance.symbol] using spec.xor_mk_N na nb va vb vxor hm hna hnb hvxor)
              have hce1 := constEnvOk_cons_not_mem (val := vxor) (tv := u32Ty) hce hnotNm
              have evNm : EvalExprN world D [] ((nm, vxor) :: locals) (qualifyExprF F (.var nm)) hm vxor hm := by
                rw [qualifyExprF_var]; exact .var (by simp)
              exact ⟨vxor, evXor, evalExprN_rotPair_mk spec hu32D hSigs hrp hlb1 hlb2 hty1 hty2 hce1 evNm hvxor hvyRot⟩
            split at htr
            · next y rhs rest =>
              simp only [literalsBounded, Bool.and_eq_true] at hlbB
              cases hb with | letValue hrhsTy hpY hrestTy =>
              cases hpY
              cases hor : Peephole.matchOr rhs with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                have hrhsEq := matchOr_eq hor; subst hrhsEq
                obtain ⟨rfl, hty1, hty2⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inr rfl)) hrhsTy
                have hlbRhs := literalsBounded_call_args hlbB.1
                simp only [literalsBoundedList, Bool.and_eq_true] at hlbRhs
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr
                  split at htr
                  · cases htr
                  · next hnot =>
                    have hxEq : x = .var nm := by
                      by_contra hneq; apply hnot; simp [Lower.vE, beq_false_of_ne hneq]
                    subst hxEq
                    have hcondNm : (nm == y || !Peephole.occursFree nm rest) = true := by
                      by_contra hf; apply hnot; simp [Bool.eq_false_iff.mpr hf]
                    cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      rw [Lower.letE] at ev
                      obtain ⟨vy, hm, evXr, evRest⟩ := evalExprN_let_bind_qual_inv ev
                      obtain ⟨vxor, evXor, evOr⟩ :=
                        buildHalf hrp hxr hlbRhs.1 hlbRhs.2.1 hty1 hty2 evXr henv
                      rw [qualifyExprF_letValue', qualifyExprF_letValue']
                      exact .letValue evXor (matchPattern_bind_ok' nm vxor)
                        (.letValue evOr (matchPattern_bind_ok' y vy)
                          (evalExprN_lift_bind_under hrestTy.isClean hcondNm evRest))
            · cases hor : Peephole.matchOr body with
              | none => simp [hor] at htr
              | some pe =>
                rcases pe with ⟨e1, e2⟩; rw [hor] at htr; dsimp only at htr
                have hbodyEq := matchOr_eq hor; subst hbodyEq
                obtain ⟨rfl, hty1, hty2⟩ := hasTy_u32Bin_inv' (Or.inr (Or.inr rfl)) hb
                have hlbOr := literalsBounded_call_args hlbB
                simp only [literalsBoundedList, Bool.and_eq_true] at hlbOr
                cases hrp : Peephole.matchRotPair env e1 e2 with
                | none => simp [hrp] at htr
                | some tr =>
                  rcases tr with ⟨x, kShr, kShl⟩; rw [hrp] at htr; dsimp only at htr
                  split at htr
                  · cases htr
                  · next hnot =>
                    have hxEq : x = .var nm := by
                      by_contra hneq; apply hnot; simp [Lower.vE, beq_false_of_ne hneq]
                    subst hxEq
                    cases hxr : Peephole.xorRotrFnOf? kShr kShl with
                    | none => simp [hxr] at htr
                    | some xfn =>
                      rw [hxr] at htr; simp only [Option.some.injEq] at htr; subst htr
                      obtain ⟨vxor, evXor, evOr⟩ :=
                        buildHalf hrp hxr hlbOr.1 hlbOr.2.1 hty1 hty2 ev henv
                      rw [qualifyExprF_letValue']
                      exact .letValue evXor (matchPattern_bind_ok' nm vxor) evOr

private theorem fuseArms_eq_map' (env : Peephole.ConstEnv) (arms : List (Lower.Pat × Lower.Expr)) :
    Peephole.fuseArms env arms =
      arms.map fun arm => (arm.1, Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2) := by
  induction arms with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨p, b⟩; simp [Peephole.fuseArms, ih]

mutual

private theorem evalExprN_fuseExpr_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {scope : List String} {Γ : TyEnv} {locals : Environment F Nat}
      {e : Lower.Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F},
      literalsBounded e = true →
      NoLetShadow scope e →
      (∀ k ∈ env.map Prod.fst, k ∈ scope) →
      HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ e t →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalExprN world D [] locals (qualifyExprF F (Peephole.fuseExpr env e)) h r h' →
      EvalExprN world D [] locals (qualifyExprF F e) h r h'
  | _, _, _, _, _, _, _, _, _, _, _, _, .literal, _, _, ev => ev
  | _, _, _, _, _, _, _, _, _, _, _, _, .var _, _, _, ev => ev
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .tuple items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub items henv hce evs)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .array _ items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub items henv hce evs)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .repeat hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .index hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) hp
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .project hx _, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) hp
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .slice _ hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) hs
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .construct _ _ _ _ _ items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub items henv hce evs)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .builtin items, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub items henv hce evs) ha
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .store hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item)
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .load hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) hl
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .hint _ hx, henv, hce, ev => by
    simp only [literalsBounded] at hlb
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) ht
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .neg hx, henv, hce, ev => by
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb hns hsub hx henv hce item) hop
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .binary hl hr, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    rcases hns with ⟨_, hnsL, hnsR⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      have evL' := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hnsL hsub hl henv hce evL
      have hext := evL'.heap_extends
      have evR' := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.2 hnsR hsub hr
        (henv.mono hext hext.length_le) hce evR
      exact .binary evL' evR' hop
  | env, _, Γ, locals, .call nm (some []) xs, t, h, h', r, hlb, hns, hsub, .call hsig items, henv, hce, ev => by
    simp only [Peephole.fuseExpr] at ev
    have hlbXs := literalsBounded_call_args hlb
    have hlbXs' := literalsBounded_fuseList env hlbXs
    have htyCall' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ
        (.call nm (some []) (Peephole.fuseList env xs)) t :=
      .call hsig (hasTy_fuseList hSigs env items)
    have evCall' : EvalExprN world D [] locals
        (qualifyExprF F (.call nm (some []) (Peephole.fuseList env xs))) h r h' := by
      cases htr : Peephole.tryFuseCall env nm (some []) (Peephole.fuseList env xs) with
      | none => simpa [htr] using ev
      | some e' =>
        rw [htr, Option.getD_some] at ev
        exact evalExprN_tryFuseCall_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          htr hlbXs' htyCall' henv hce ev
    rw [qualifyExprF_call] at evCall' ⊢
    cases evCall' with | call hlt evArgs hfn =>
      exact .call hlt
        (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlbXs hns hsub items henv hce evArgs) hfn
  | env, scope, Γ, locals, .letValue p v b, tb, h, h', r, hlb, hns, hsub,
      .letValue (tx := tv) (Δ := Δ) hv hp hb, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    rcases hns with ⟨hnp, _, hnsV, hnsB⟩
    cases p with
    | bind nm =>
      cases hp
      simp only [Peephole.fuseExpr] at ev
      let v' := Peephole.fuseExpr env v
      let env' : Peephole.ConstEnv :=
        match Peephole.extractU32Const? env v' with
        | some k => (nm, k) :: Peephole.envRemove [nm] env
        | none => Peephole.envRemove [nm] env
      let b' := Peephole.fuseExpr env' b
      have hlbV' : literalsBounded v' = true := literalsBounded_fuseExpr env hlb.1
      have hlbB' : literalsBounded b' = true := literalsBounded_fuseExpr env' hlb.2
      have hv' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ v' tv := hasTy_fuseExpr hSigs env hv
      have hb' : HasTy (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums ((nm, tv) :: Γ) b' tb := hasTy_fuseExpr hSigs env' hb
      have hnotNm : nm ∉ env.map Prod.fst := fun hmem => hnp nm (by simp [patBoundVars]) (hsub nm hmem)
      have hnotB' : ∀ s, hasBoundVar s b' = true → s ∉ env.map Prod.fst := by
        intro s hs hmem
        have hsB := hasBoundVar_fuseExpr_sub s env' b hs
        have hfalse := noLetShadow_implies_noBoundVar hnsB s (List.mem_append_right _ (hsub s hmem))
        rw [hfalse] at hsB; cases hsB
      have evLet' : EvalExprN world D [] locals (qualifyExprF F (.letValue (.bind nm) v' b')) h r h' := by
        cases htr : Peephole.tryFuseLet env nm v' b' with
        | none =>
          change EvalExprN world D [] locals (qualifyExprF F ((Peephole.tryFuseLet env nm v' b').getD (.letValue (.bind nm) v' b'))) h r h' at ev
          simpa [htr] using ev
        | some e' =>
          change EvalExprN world D [] locals (qualifyExprF F ((Peephole.tryFuseLet env nm v' b').getD (.letValue (.bind nm) v' b'))) h r h' at ev
          rw [htr, Option.getD_some] at ev
          exact evalExprN_tryFuseLet_backward hnd hHas hProv hLib spec hu32D hWT hSigs
            htr hlbV' hlbB' hv' hb' henv hce hnotNm hnotB' ev
      rw [qualifyExprF_letValue'] at evLet' ⊢
      cases evLet' with | letValue evV' hm evB' =>
        rename_i inp _ _
        have evV := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hnsV hsub hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hv henv evV.toEvalExpr
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern .bind hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
          matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
        subst hm
        have hsub' : ∀ k ∈ env'.map Prod.fst, k ∈ patBoundVars (.bind nm) ++ scope := by
          intro k hk
          dsimp only [env'] at hk
          cases hcext : Peephole.extractU32Const? env v' with
          | none =>
            rw [hcext] at hk; exact List.mem_append_right _ (hsub k (envRemove_subset hk))
          | some _ =>
            rw [hcext] at hk
            rcases List.mem_cons.mp hk with rfl | htl
            · exact List.mem_append_left _ (by simp [patBoundVars])
            · exact List.mem_append_right _ (hsub k (envRemove_subset htl))
        have hceB : ConstEnvOk env' ([(nm, inp)] ++ locals) ([(nm, tv)] ++ Γ) := by
          dsimp only [env']
          cases hcext : Peephole.extractU32Const? env v' with
          | none => exact constEnvOk_envRemove (by simp) (by simp) hce
          | some k =>
            refine constEnvOk_cons_val hce fun htv => ?_
            subst htv
            exact (evalExpr_extractU32Const?_sound spec.toU32WorldSpec hcext hlbV' hv' hce evV'.toEvalExpr).1
        exact .letValue evV (matchPattern_bind_ok' nm inp)
          (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env' hlb.2 hnsB hsub' hb henvB hceB evB')
    | wildcard | literal _ | tuple _ | array _ | construct _ _ _ =>
      simp only [Peephole.fuseExpr] at ev
      rw [qualifyExprF_letValue'] at ev ⊢
      cases ev with | letValue evV' hm evB' =>
        rename_i _ _ bs
        have evV := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hnsV hsub hv henv hce evV'
        have hokV := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hv henv evV.toEvalExpr
        have hext := evV.heap_extends
        have hbs := patHasTy_matchPattern hp hokV hm
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomB := matchPattern_names_of_simple hp.isSimple hm
        have hceB := constEnvOk_envRemove hdomB hp.dom_eq hce
        rw [patBoundVars_eq_patBoundNames hp.isSimple] at hceB
        exact .letValue evV hm
          (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs _ hlb.2 hnsB
            (fun k hk => List.mem_append_right _ (hsub k (envRemove_subset hk))) hb henvB hceB evB')
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => cases hp
  | env, scope, Γ, locals, .matchValue s arms, _, h, h', r, hlb, hns, hsub,
      .matchValue hs harms, henv, hce, ev => by
    simp only [literalsBounded, Bool.and_eq_true] at hlb
    rcases hns with ⟨hnsS, hnsArms⟩
    simp only [Peephole.fuseExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS' hsel evB' =>
      have evS := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hnsS hsub hs henv hce evS'
      have hokS := evalExpr_valOk_ext hnd hHas hProv hLib spec.toU32WorldSpec hWT hs henv evS.toEvalExpr
      have hext := evS.heap_extends
      rw [map_qualifyArmsF, fuseArms_eq_map', List.map_map] at hsel
      have hsel' : SourceSemantics.selectArm world [] _ _
          (arms.map fun arm => (qualifyPatF F arm.1,
            qualifyExprF F (Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames arm.1) env) arm.2))) =
          .ok (some (_, _)) := hsel
      obtain ⟨p, b, hmem, rfl, hm, hselOrig⟩ :=
        selectArm_mapBody (fun p b => Peephole.fuseExpr (Peephole.envRemove (Peephole.patBoundNames p) env) b) hsel'
      obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
      have hlbB := literalsBounded_mem_arms hlb.2 hmem
      have ⟨_, hnsB⟩ := noLetShadowArms_mem hnsArms hmem
      have hbs := patHasTy_matchPattern hp hokS hm
      have henvB := envOk_append hbs (henv.mono hext hext.length_le)
      have hdomB := matchPattern_names_of_simple hp.isSimple hm
      have hceB := constEnvOk_envRemove hdomB hp.dom_eq hce
      rw [patBoundVars_eq_patBoundNames hp.isSimple] at hceB
      have hsub' : ∀ k ∈ (Peephole.envRemove (Peephole.patBoundNames p) env).map Prod.fst,
          k ∈ patBoundVars p ++ scope :=
        fun k hk => List.mem_append_right _ (hsub k (envRemove_subset hk))
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evS hselOrig
        (evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs _ hlbB hnsB hsub' hb henvB hceB evB')
termination_by _ _ _ _ e _ _ _ _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_fuseExpr_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (env : Peephole.ConstEnv) {scope : List String} {Γ : TyEnv} {locals : Environment F Nat}
      {xs : List Lower.Expr} {ts : List Lower.Ty} {h h' : Heap F} {vs : List (SourceValue F)},
      literalsBoundedList xs = true →
      NoLetShadowList scope xs →
      (∀ k ∈ env.map Prod.fst, k ∈ scope) →
      HasTyList (sigsWithU32OfField (fnSigsOfExt enums extra fns)) enums Γ xs ts →
      EnvOk enums h h.length Γ locals →
      ConstEnvOk env locals Γ →
      EvalArgsN world D [] locals ((Peephole.fuseList env xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, _, ev => by cases ev; exact .nil
  | env, _, _, _, _, _, _, _, _, hlb, hns, hsub, .cons hd tl, henv, hce, ev => by
    simp only [literalsBoundedList, Bool.and_eq_true] at hlb
    rcases hns with ⟨_, hnsH, hnsT⟩
    cases ev with | cons evH evT =>
      have evH' := evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.1 hnsH hsub hd henv hce evH
      have hext := evH'.heap_extends
      exact .cons evH'
        (evalArgsN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs env hlb.2 hnsT hsub tl
          (henv.mono hext hext.length_le) hce evT)
termination_by _ _ _ _ xs _ _ _ _ _ _ _ _ _ _ _ => sizeOf xs

end

private theorem evalExprN_peephole_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    {scope : List String} {Γ : TyEnv} {locals : Environment F Nat}
    {e : Lower.Expr} {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (hlb : literalsBounded e = true)
    (hns : NoLetShadow scope e)
    (hty : HasTy (fnSigsOfExt enums extra fns) enums Γ e t)
    (henv : EnvOk enums h h.length Γ locals)
    (ev : EvalExprN world D [] locals (qualifyExprF F (Peephole.rewriteExpr e)) h r h') :
    EvalExprN world D [] locals (qualifyExprF F e) h r h' := by
  have htyExt := hasTy_to_sigsWithU32OfField hSigs hty
  have hlbFused := literalsBounded_fuseExpr [] hlb
  have htyFused := hasTy_fuseExpr hSigs [] htyExt
  have evFused : EvalExprN world D [] locals (qualifyExprF F (Peephole.fuseExpr [] e)) h r h' :=
    evalExprN_lowerByteShifts_backward hnd hHas hProv hLib spec hu32D hWT hSigs []
      hlbFused htyFused henv (constEnvOk_nil locals Γ) ev
  exact evalExprN_fuseExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs []
    hlb hns (fun _ hk => by cases hk) htyExt henv (constEnvOk_nil locals Γ) evFused

/-! ### Part 5F: Pass 5 (`prefixExpr`, `bindParams` & `inlineCallsM`) at `EvalExprN` -/

private theorem find?_append_map_prefix' {α : Type} (pfx : String)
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

private theorem evalExprN_prefixExpr_backward {world : World F} {D : Nat} (pfx : String) :
    ∀ (scope : List String) {locOrig locPref : Environment F Nat} {e : Lower.Expr}
      {h h' : Heap F} {r : SourceValue F},
      isCleanExpr e = true →
      (∀ x, hasFreeVar x e = true →
        x ∈ scope ∧ (locOrig.find? (·.1 == x)).map Prod.snd = (locPref.find? (·.1 == pfx ++ x)).map Prod.snd) →
      EvalExprN world D [] locPref (qualifyExprF F (prefixExpr pfx scope e)) h r h' →
      EvalExprN world D [] locOrig (qualifyExprF F e) h r h'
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
      exact .tuple (evalArgsN_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .array xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .construct _ _ _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .constructAs _ _ _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | constructAs evs =>
      exact .constructAs (evalArgsN_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .record _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | record evs =>
      exact .record (evalArgsN_prefixExprList_backward pfx scope hc hag evs)
  | scope, _, _, .update _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | update evs ha =>
      exact .update (evalArgsN_prefixExprList_backward pfx scope hc hag evs) ha
  | scope, _, _, .builtin _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_prefixExprList_backward pfx scope hc hag evs) ha
  | scope, _, _, .call _ _ xs, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | call hlt evs hfn =>
      exact .call hlt (evalArgsN_prefixExprList_backward pfx scope hc hag evs) hfn
  | scope, _, _, .repeat x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_prefixExpr_backward pfx scope hc hag item)
  | scope, _, _, .index x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_prefixExpr_backward pfx scope hc hag item) hp
  | scope, _, _, .slice x _ _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_prefixExpr_backward pfx scope hc hag item) hs
  | scope, _, _, .member x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | member item hp =>
      exact .member (evalExprN_prefixExpr_backward pfx scope hc hag item) hp
  | scope, _, _, .project x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_prefixExpr_backward pfx scope hc hag item) hp
  | scope, _, _, .store x, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_prefixExpr_backward pfx scope hc hag item)
  | scope, _, _, .load x, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_prefixExpr_backward pfx scope hc hag item) hl
  | scope, _, _, .hint _ x _, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_prefixExpr_backward pfx scope (e := x) hc hag item) ht
  | scope, _, _, .neg x, _, _, _, hc, hag, ev => by
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExprN_prefixExpr_backward pfx scope hc hag item) hop
  | scope, _, _, .binary _ l r, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      exact .binary
        (evalExprN_prefixExpr_backward pfx scope hc.1 (fun x hx => hag x (by simp [hasFreeVar, hx])) evL)
        (evalExprN_prefixExpr_backward pfx scope hc.2 (fun x hx => hag x (by simp [hasFreeVar, hx])) evR) hop
  | scope, locOrig, locPref, .letValue p x b, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr] at ev
    rw [qualifyExprF_letValue'] at ev ⊢
    cases ev with | letValue evX hm' evB =>
      rename_i val middle bs'
      have evXOrig := evalExprN_prefixExpr_backward pfx scope hc.1.2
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
          refine .letValue evXOrig hm (evalExprN_prefixExpr_backward pfx (patBoundVars p ++ scope) hc.2 ?_ evB)
          intro z hfz
          refine ⟨?_, find?_append_map_prefix' pfx fun hnot => ?_⟩
          · by_cases hp : z ∈ patBoundVars p
            · exact List.mem_append_left _ hp
            · exact List.mem_append_right _ (hag z (by simp [hasFreeVar, hp, hfz])).1
          · rw [hdom] at hnot
            exact (hag z (by simp [hasFreeVar, hnot, hfz])).2
  | scope, locOrig, locPref, .matchValue s arms, _, _, _, hc, hag, ev => by
    simp only [isCleanExpr, Bool.and_eq_true] at hc
    simp only [prefixExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS hsel evB =>
      have evSOrig := evalExprN_prefixExpr_backward pfx scope hc.1
        (fun z hz => hag z (by simp [hasFreeVar, hz])) evS
      rw [map_qualifyArmsF] at hsel
      obtain ⟨p, b, bs, hmem, rfl, rfl, hm, hselOrig⟩ :=
        selectArm_prefixArms pfx scope hc.2 hsel
      obtain ⟨hpSimple, hbClean⟩ := isCleanArms_iff.mp hc.2 (p, b) hmem
      have hdom := matchPattern_names_of_simple hpSimple hm
      rw [← map_qualifyArmsF] at hselOrig
      refine .matchValue evSOrig hselOrig
        (evalExprN_prefixExpr_backward pfx (patBoundVars p ++ scope) hbClean ?_ evB)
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
      refine ⟨?_, find?_append_map_prefix' pfx fun hnot => ?_⟩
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

private theorem evalArgsN_prefixExprList_backward {world : World F} {D : Nat} (pfx : String) :
    ∀ (scope : List String) {locOrig locPref : Environment F Nat} {xs : List Lower.Expr}
      {h h' : Heap F} {vs : List (SourceValue F)},
      isCleanList xs = true →
      (∀ x, hasFreeVarList x xs = true →
        x ∈ scope ∧ (locOrig.find? (·.1 == x)).map Prod.snd = (locPref.find? (·.1 == pfx ++ x)).map Prod.snd) →
      EvalArgsN world D [] locPref ((prefixExprList pfx scope xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locOrig (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, [], _, _, _, _, _, ev => by cases ev; exact .nil
  | scope, _, _, x :: xs, _, _, _, hc, hag, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hc
    cases ev with | cons evH evT =>
      exact .cons
        (evalExprN_prefixExpr_backward pfx scope hc.1 (fun z hz => hag z (by simp [hasFreeVarList, hz])) evH)
        (evalArgsN_prefixExprList_backward pfx scope hc.2 (fun z hz => hag z (by simp [hasFreeVarList, hz])) evT)
termination_by _ _ _ xs _ _ _ _ _ _ => sizeOf xs

end

private theorem evalExprN_bindParams_inv {world : World F} {D : Nat} (pfx : String) :
    ∀ (pNames : List String) (xs : List Lower.Expr) (body : Lower.Expr)
      {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F},
      pNames.length = xs.length →
      isCleanList xs = true →
      (∀ p ∈ pNames, hasFreeVarList (pfx ++ p) xs = false) →
      EvalExprN world D [] locals (qualifyExprF F (bindParams pfx (pNames.zip xs) body)) h r h' →
      ∃ vs hm, vs.length = xs.length ∧
        EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h vs hm ∧
        EvalExprN world D [] (((pNames.map (pfx ++ ·)).zip vs).reverse ++ locals)
          (qualifyExprF F body) hm r h'
  | [], [], body, locals, h, _, r, _, _, _, ev =>
    ⟨[], h, rfl, .nil, ev⟩
  | p :: ps, x :: xs, body, locals, h, h', r, hlen, hclean, hnf, ev => by
    simp only [isCleanList, Bool.and_eq_true] at hclean
    simp only [List.zip_cons_cons, bindParams] at ev
    obtain ⟨vx, h1, evX, evRest⟩ := evalExprN_let_bind_qual_inv ev
    have hnfP : hasFreeVarList (pfx ++ p) xs = false := by
      have h0 := hnf p List.mem_cons_self
      simp only [hasFreeVarList, Bool.or_eq_false_iff] at h0; exact h0.2
    obtain ⟨vs, hm, hlenVs, evXs', evBody⟩ := evalExprN_bindParams_inv pfx ps xs body
      (Nat.succ.inj hlen) hclean.2 (fun q hq => by
        have h0 := hnf q (List.mem_cons_of_mem _ hq)
        simp only [hasFreeVarList, Bool.or_eq_false_iff] at h0; exact h0.2) evRest
    have evXs : EvalArgsN world D [] locals (xs.map (qualifyExprF F)) h1 vs hm := by
      refine evalArgsN_localsAgree_clean hclean.2 (fun z hz => ?_) evXs'
      have hne : z ≠ pfx ++ p := by intro heq; subst heq; rw [hnfP] at hz; cases hz
      simp [beq_false_of_ne (Ne.symm hne)]
    refine ⟨vx :: vs, hm, congrArg Nat.succ hlenVs, .cons evX evXs, ?_⟩
    simpa [List.map_cons, List.zip_cons_cons, List.reverse_cons, List.append_assoc] using evBody

private theorem stateM_bind_eq' {σ α β : Type} (m : StateM σ α) (f : α → StateM σ β) (s : σ) :
    (m >>= f).run s = (f (m.run s).1).run (m.run s).2 := by
  change (match m.run s with | (a, s') => (f a).run s') = _
  cases m.run s; rfl

private theorem inlineCallsM_run_tuple' (imap : List (String × Fn)) (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.tuple xs)).run c =
      (.tuple ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_array' (imap : List (String × Fn)) (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.array xs)).run c =
      (.array ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_construct' (imap : List (String × Fn)) (ty : String)
    (targs : Option (List Lower.Ty)) (nm : String) (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.construct ty targs nm xs)).run c =
      (.construct ty targs nm ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_builtin' (imap : List (String × Fn)) (op : Builtin)
    (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.builtin op xs)).run c =
      (.builtin op ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_repeat' (imap : List (String × Fn)) (x : Lower.Expr) (n c : Nat) :
    (inlineCallsM imap (.repeat x n)).run c =
      (.repeat ((inlineCallsM imap x).run c).1 n, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_index' (imap : List (String × Fn)) (x : Lower.Expr) (i c : Nat) :
    (inlineCallsM imap (.index x i)).run c =
      (.index ((inlineCallsM imap x).run c).1 i, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_slice' (imap : List (String × Fn)) (x : Lower.Expr) (a : Nat) (b : Option Nat) (c : Nat) :
    (inlineCallsM imap (.slice x a b)).run c =
      (.slice ((inlineCallsM imap x).run c).1 a b, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_project' (imap : List (String × Fn)) (x : Lower.Expr) (i c : Nat) :
    (inlineCallsM imap (.project x i)).run c =
      (.project ((inlineCallsM imap x).run c).1 i, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_store' (imap : List (String × Fn)) (x : Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.store x)).run c =
      (.store ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_load' (imap : List (String × Fn)) (x : Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.load x)).run c =
      (.load ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_hint' (imap : List (String × Fn)) (ty : Lower.Ty) (x : Lower.Expr)
    (ch : String) (c : Nat) :
    (inlineCallsM imap (.hint ty x ch)).run c =
      (.hint ty ((inlineCallsM imap x).run c).1 ch, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_neg' (imap : List (String × Fn)) (x : Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.neg x)).run c =
      (.neg ((inlineCallsM imap x).run c).1, ((inlineCallsM imap x).run c).2) := by
  rw [inlineCallsM, stateM_bind_eq']; rfl
private theorem inlineCallsM_run_binary' (imap : List (String × Fn)) (op : BinOp)
    (l r : Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.binary op l r)).run c =
      (.binary op ((inlineCallsM imap l).run c).1 ((inlineCallsM imap r).run ((inlineCallsM imap l).run c).2).1,
       ((inlineCallsM imap r).run ((inlineCallsM imap l).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsM_run_letValue' (imap : List (String × Fn)) (p : Lower.Pat)
    (v b : Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.letValue p v b)).run c =
      (.letValue p ((inlineCallsM imap v).run c).1 ((inlineCallsM imap b).run ((inlineCallsM imap v).run c).2).1,
       ((inlineCallsM imap b).run ((inlineCallsM imap v).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsM_run_matchValue' (imap : List (String × Fn)) (s : Lower.Expr)
    (arms : List (Lower.Pat × Lower.Expr)) (c : Nat) :
    (inlineCallsM imap (.matchValue s arms)).run c =
      (.matchValue ((inlineCallsM imap s).run c).1 ((inlineCallsArmsM imap arms).run ((inlineCallsM imap s).run c).2).1,
       ((inlineCallsArmsM imap arms).run ((inlineCallsM imap s).run c).2).2) := by
  rw [inlineCallsM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsListM_run_cons' (imap : List (String × Fn)) (x : Lower.Expr)
    (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsListM imap (x :: xs)).run c =
      (((inlineCallsM imap x).run c).1 :: ((inlineCallsListM imap xs).run ((inlineCallsM imap x).run c).2).1,
       ((inlineCallsListM imap xs).run ((inlineCallsM imap x).run c).2).2) := by
  rw [inlineCallsListM, stateM_bind_eq', stateM_bind_eq']; rfl
private theorem inlineCallsArmsM_run_cons' (imap : List (String × Fn)) (p : Lower.Pat) (b : Lower.Expr)
    (rest : List (Lower.Pat × Lower.Expr)) (c : Nat) :
    (inlineCallsArmsM imap ((p, b) :: rest)).run c =
      ((p, ((inlineCallsM imap b).run c).1) :: ((inlineCallsArmsM imap rest).run ((inlineCallsM imap b).run c).2).1,
       ((inlineCallsArmsM imap rest).run ((inlineCallsM imap b).run c).2).2) := by
  rw [inlineCallsArmsM, stateM_bind_eq', stateM_bind_eq']; rfl

private theorem inlineCallsM_run_call_cases' (imap : List (String × Fn)) (nm : String)
    (xs : List Lower.Expr) (c : Nat) :
    (inlineCallsM imap (.call nm (some []) xs)).run c =
      (.call nm (some []) ((inlineCallsListM imap xs).run c).1, ((inlineCallsListM imap xs).run c).2) ∨
    (∃ callee, imap.lookup nm = some callee ∧
      callee.params.length = ((inlineCallsListM imap xs).run c).1.length ∧
      (inlineCallsM imap (.call nm (some []) xs)).run c =
        (bindParams (inlinePfx ((inlineCallsListM imap xs).run c).2)
          ((callee.params.map Prod.fst).zip ((inlineCallsListM imap xs).run c).1)
          (prefixExpr (inlinePfx ((inlineCallsListM imap xs).run c).2)
            (callee.params.map Prod.fst) callee.body),
         ((inlineCallsListM imap xs).run c).2 + 1)) := by
  cases hl : imap.lookup nm with
  | none =>
    exact Or.inl (by rw [inlineCallsM, stateM_bind_eq', hl]; rfl)
  | some callee =>
    by_cases hlen : callee.params.length = ((inlineCallsListM imap xs).run c).1.length
    · refine Or.inr ⟨callee, rfl, hlen, ?_⟩
      rw [inlineCallsM, stateM_bind_eq', hl]
      dsimp only
      simp only [beq_iff_eq.mpr hlen, ↓reduceIte]
      rfl
    · refine Or.inl ?_
      rw [inlineCallsM, stateM_bind_eq', hl]
      dsimp only
      rw [beq_false_of_ne hlen]
      rfl

private theorem inlineMapValid_closed' {world : World F} {sigs : FnSigs}
    {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ nm callee, imap.lookup nm = some callee →
      ∀ u, hasFreeVar u callee.body = true → u ∈ callee.params.map Prod.fst :=
  fun nm callee hl u hu => hasFreeVar_of_hasTy (hvalid.mem nm callee hl).2.2.2.2.2.2.2.1 u hu

private theorem find?_append_of_mem_poly' {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∈ l1.map Prod.fst → (l1 ++ l2).find? (·.1 == x) = l1.find? (·.1 == x)
  | [], _, _, hmem => by cases hmem
  | (k, _) :: tl, l2, x, hmem => by
    simp only [List.cons_append, List.find?_cons]
    by_cases hx : k = x
    · subst hx; simp
    · simp only [beq_false_of_ne hx]
      simp only [List.map_cons, List.mem_cons] at hmem
      exact find?_append_of_mem_poly' (hmem.resolve_left (Ne.symm hx))

private theorem armsNoPrefixGe_mem' {c : Nat} {arms : List (Lower.Pat × Lower.Expr)}
    {p : Lower.Pat} {b : Lower.Expr}
    (h : ArmsNoPrefixGe c arms) (hmem : (p, b) ∈ arms) : ExprNoPrefixGe c b := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact exprNoPrefixGe_arm_body h
    · exact ih (armsNoPrefixGe_tail h) htl

private theorem selectArm_inlineCallsArmsM' {world : World F} {h : Heap F}
    {imap : List (String × Fn)}
    (hcl : ∀ nm callee, imap.lookup nm = some callee →
      ∀ u, hasFreeVar u callee.body = true → u ∈ callee.params.map Prod.fst) :
    ∀ {arms : List (Lower.Pat × Lower.Expr)} (c : Nat) {v : SourceValue F} {bs : Environment F Nat}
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
    rw [inlineCallsArmsM_run_cons'] at hsel
    simp only [List.map_cons, SourceSemantics.selectArm] at hsel ⊢
    cases hm : world.matchPattern [] h (qualifyPatF F p) v with
    | error err => simp [hm, bind, Except.bind] at hsel
    | ok opt =>
      cases opt with
      | none =>
        simp only [hm, bind, Except.bind] at hsel ⊢
        obtain ⟨p0, b0, cb, hmem, hle, hbr, hm0, hsel0⟩ :=
          selectArm_inlineCallsArmsM' hcl (c := ((inlineCallsM imap b).run c).2) hsel
        exact ⟨p0, b0, cb, List.mem_cons_of_mem _ hmem,
          Nat.le_trans (inlineCallsM_vars hcl b c).1 hle, hbr, hm0, hsel0⟩
      | some bs0 =>
        simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq,
          Prod.mk.injEq] at hsel ⊢
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨p, b, c, List.mem_cons_self, Nat.le_refl c, rfl, hm, ⟨rfl, rfl⟩⟩

mutual

/-- **Depth-Bounded Stage 5 (`inlineCallsM`) Backward Soundness (`D → D + 1`):**
every inlined callee body evaluated at depth `D` wraps back into a depth-`D` `EvalFnN` call
at caller depth `D + 1`, with zero `u32D` requirement! -/
private theorem evalExprN_inlineCallsM_backward {world : World F} {sigs : FnSigs}
    {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)} {D : Nat}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {e : Lower.Expr} {t : Lower.Ty} (c : Nat)
      {h h' : Heap F} {r : SourceValue F},
      ExprNoPrefixGe c e →
      HasTy sigs enums Γ e t →
      EvalExprN world D [] locals (qualifyExprF F ((inlineCallsM imap e).run c).1) h r h' →
      EvalExprN world (D + 1) [] locals (qualifyExprF F e) h r h'
  | _, _, _, _, _, _, _, _, _, .literal, ev => ev.mono (Nat.le_succ D)
  | _, _, _, _, _, _, _, _, _, .var _, ev => ev.mono (Nat.le_succ D)
  | _, _, _, _, c, _, _, _, hnp, .tuple items, ev => by
    rw [inlineCallsM_run_tuple'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgsN_inlineCallsListM_backward hvalid c hnp items evs)
  | _, _, _, _, c, _, _, _, hnp, .array _ items, ev => by
    rw [inlineCallsM_run_array'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_inlineCallsListM_backward hvalid c hnp items evs)
  | _, _, _, _, c, _, _, _, hnp, .repeat hx, ev => by
    rw [inlineCallsM_run_repeat'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_inlineCallsM_backward hvalid c hnp hx item)
  | _, _, _, _, c, _, _, _, hnp, .index hx, ev => by
    rw [inlineCallsM_run_index'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_inlineCallsM_backward hvalid c hnp hx item) hp
  | _, _, _, _, c, _, _, _, hnp, .project hx _, ev => by
    rw [inlineCallsM_run_project'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_inlineCallsM_backward hvalid c hnp hx item) hp
  | _, _, _, _, c, _, _, _, hnp, .slice _ hx, ev => by
    rw [inlineCallsM_run_slice'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_inlineCallsM_backward hvalid c hnp hx item) hs
  | _, _, _, _, c, _, _, _, hnp, .construct _ _ _ _ _ items, ev => by
    rw [inlineCallsM_run_construct'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_inlineCallsListM_backward hvalid c hnp items evs)
  | _, _, _, _, c, _, _, _, hnp, .builtin items, ev => by
    rw [inlineCallsM_run_builtin'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_inlineCallsListM_backward hvalid c hnp items evs) ha
  | _, _, _, _, c, _, _, _, hnp, .store hx, ev => by
    rw [inlineCallsM_run_store'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_inlineCallsM_backward hvalid c hnp hx item)
  | _, _, _, _, c, _, _, _, hnp, .load hx, ev => by
    rw [inlineCallsM_run_load'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_inlineCallsM_backward hvalid c hnp hx item) hl
  | _, _, .hint _ x _, _, c, _, _, _, hnp, .hint _ hx, ev => by
    rw [inlineCallsM_run_hint'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_inlineCallsM_backward hvalid c (e := x) hnp hx item) ht
  | _, _, _, _, c, _, _, _, hnp, .neg hx, ev => by
    rw [inlineCallsM_run_neg'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExprN_inlineCallsM_backward hvalid c hnp hx item) hop
  | _, _, .binary _ l r, _, c, _, _, _, hnp, .binary hl hr, ev => by
    have hcl := inlineMapValid_closed' hvalid
    have hle := (inlineCallsM_vars hcl l c).1
    have hnpL : ExprNoPrefixGe c l :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩
    have hnpR : ExprNoPrefixGe ((inlineCallsM imap l).run c).2 r :=
      (ExprNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVar, hv]), fun v hv => hnp.2 v (by simp [hasBoundVar, hv])⟩)
    rw [inlineCallsM_run_binary'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      exact .binary
        (evalExprN_inlineCallsM_backward hvalid c hnpL hl evL)
        (evalExprN_inlineCallsM_backward hvalid _ hnpR hr evR) hop
  | _, _, .letValue _ v _, _, c, _, _, _, hnp, .letValue hx _ hb, ev => by
    have hcl := inlineMapValid_closed' hvalid
    have hle := (inlineCallsM_vars hcl v c).1
    rw [inlineCallsM_run_letValue'] at ev
    rw [qualifyExprF_letValue'] at ev ⊢
    cases ev with | letValue evX hm evB =>
      exact .letValue
        (evalExprN_inlineCallsM_backward hvalid c (exprNoPrefixGe_letValue_rhs hnp) hx evX)
        hm
        (evalExprN_inlineCallsM_backward hvalid _ ((exprNoPrefixGe_letValue_body hnp).mono hle) hb evB)
  | _, _, .matchValue s _, _, c, _, _, _, hnp, .matchValue hs harms, ev => by
    have hcl := inlineMapValid_closed' hvalid
    have hle := (inlineCallsM_vars hcl s c).1
    rw [inlineCallsM_run_matchValue'] at ev
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | matchValue evS hsel evB =>
      have evSOrig := evalExprN_inlineCallsM_backward hvalid c (exprNoPrefixGe_matchValue_scrut hnp) hs evS
      rw [map_qualifyArmsF] at hsel
      obtain ⟨p, b, cb, hmem, hleCb, rfl, _, hselOrig⟩ :=
        selectArm_inlineCallsArmsM' hcl (c := ((inlineCallsM imap s).run c).2) hsel
      obtain ⟨_, _, hb⟩ := harms.mem hmem
      have hnpB := (armsNoPrefixGe_mem' (armsNoPrefixGe_matchValue hnp) hmem).mono (Nat.le_trans hle hleCb)
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evSOrig hselOrig (evalExprN_inlineCallsM_backward hvalid cb hnpB hb evB)
  | Γ, locals, .call nm (some []) xs, t, c, h, h', r, hnp, .call hsig items, ev => by
    have hcl := inlineMapValid_closed' hvalid
    have hxsV := inlineCallsListM_vars hcl xs c
    have hxsTy := hasTyList_inlineCallsListM hvalid c hnp items
    rcases inlineCallsM_run_call_cases' imap nm xs c with hno | ⟨callee, hl, hlen, hres⟩
    · rw [hno] at ev
      rw [qualifyExprF_call] at ev ⊢
      cases ev with | call hlt evs hfn =>
        exact .call (Nat.lt_succ_of_lt hlt)
          (evalArgsN_inlineCallsListM_backward hvalid c hnp items evs) hfn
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
        evalExprN_bindParams_inv (inlinePfx c1) pNames xs'
          (prefixExpr (inlinePfx c1) pNames callee.body) hlen' hxsTy.isClean hnf ev
      have evArgsOrig := evalArgsN_inlineCallsListM_backward hvalid c hnp items evArgs'
      have hnd : pNames.Nodup := nodup_of_allDistinct hdist
      have hndPref : ((pNames.map (inlinePfx c1 ++ ·)).zip vs |>.map Prod.fst).Nodup := by
        have hmapEq : ((pNames.map (inlinePfx c1 ++ ·)).zip vs).map Prod.fst = pNames.map (inlinePfx c1 ++ ·) :=
          List.map_fst_zip (by simp [hlen', hlenVs])
        rw [hmapEq]
        exact hnd.map fun _ _ heq => string_append_left_inj heq
      have evBodyOrig : EvalExprN world D [] (pNames.zip vs) (qualifyExprF F callee.body) hm r h' := by
        refine evalExprN_prefixExpr_backward (inlinePfx c1) pNames htyCal.isClean (fun x hfx => ?_) evBodyPref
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
          find?_append_of_mem_poly' hmemRev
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
      refine .call (Nat.lt_succ_self D) evArgsOrig ?_
      rw [hq]
      have hfn : EvalFnN world D (qualified nm) vs hm r h' :=
        .intro (hprovCal vs (by rw [hlenVs, ← hlen'])) evBodyOrig
      simpa [instanceName, Instance.symbol] using hfn
termination_by _ _ e _ _ _ _ _ _ _ _ => sizeOf e
decreasing_by
  all_goals try simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp only [Prod.mk.sizeOf_spec] at this; omega)

private theorem evalArgsN_inlineCallsListM_backward {world : World F} {sigs : FnSigs}
    {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)} {D : Nat}
    (hvalid : InlineMapValid world sigs enums imap) :
    ∀ {Γ : TyEnv} {locals : Environment F Nat} {xs : List Lower.Expr} {ts : List Lower.Ty} (c : Nat)
      {h h' : Heap F} {vs : List (SourceValue F)},
      ListNoPrefixGe c xs →
      HasTyList sigs enums Γ xs ts →
      EvalArgsN world D [] locals (((inlineCallsListM imap xs).run c).1.map (qualifyExprF F)) h vs h' →
      EvalArgsN world (D + 1) [] locals (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, .nil, ev => by cases ev; exact .nil
  | _, _, x :: xs, _, c, _, _, _, hnp, .cons hd tl, ev => by
    have hcl := inlineMapValid_closed' hvalid
    have hle := (inlineCallsM_vars hcl x c).1
    have hnpH : ExprNoPrefixGe c x :=
      ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩
    have hnpT : ListNoPrefixGe ((inlineCallsM imap x).run c).2 xs :=
      (ListNoPrefixGe.mono hle
        ⟨fun v hv => hnp.1 v (by simp [hasFreeVarList, hv]), fun v hv => hnp.2 v (by simp [hasBoundVarList, hv])⟩)
    rw [inlineCallsListM_run_cons'] at ev
    simp only [List.map_cons] at ev ⊢
    cases ev with | cons evH evT =>
      exact .cons (evalExprN_inlineCallsM_backward hvalid c hnpH hd evH)
        (evalArgsN_inlineCallsListM_backward hvalid _ hnpT tl evT)
termination_by _ _ xs _ _ _ _ _ _ _ _ => sizeOf xs

end

/-! ### Part 5G: Pass 6 (`simpExpr`) at `EvalExprN` -/

omit [Field F] [DecidableEq F] in
private theorem lookup_append_of_not_mem_poly' {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∉ l1.map Prod.fst → (l1 ++ l2).lookup x = l2.lookup x
  | [], _, _, _ => rfl
  | (k, _) :: tl, l2, x, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.cons_append, List.lookup, beq_false_of_ne hnot.1]
    exact lookup_append_of_not_mem_poly' hnot.2

omit [Field F] [DecidableEq F] in
private theorem lookup_append_of_mem_poly' {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∈ l1.map Prod.fst → (l1 ++ l2).lookup x = l1.lookup x
  | [], _, _, hmem => by cases hmem
  | (k, _) :: tl, l2, x, hmem => by
    simp only [List.cons_append, List.lookup]
    by_cases hx : x = k
    · subst hx; simp
    · simp only [beq_false_of_ne hx]
      simp only [List.map_cons, List.mem_cons] at hmem
      exact lookup_append_of_mem_poly' (hmem.resolve_left hx)

omit [Field F] [DecidableEq F] in
private theorem find?_append_of_not_mem_poly' {α : Type} :
    ∀ {l1 l2 : List (String × α)} {x : String},
      x ∉ l1.map Prod.fst → (l1 ++ l2).find? (·.1 == x) = l2.find? (·.1 == x)
  | [], _, _, _ => rfl
  | (k, _) :: tl, l2, x, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.cons_append, List.find?_cons, beq_false_of_ne (Ne.symm hnot.1)]
    exact find?_append_of_not_mem_poly' hnot.2

omit [Field F] [DecidableEq F] in
private theorem not_mem_map_fst_of_lookup_none' {α : Type} {z : String} :
    ∀ {xs : List (String × α)}, xs.lookup z = none → z ∉ xs.map Prod.fst
  | [], _, hm => by cases hm
  | (k, _) :: tl, hnone, hm => by
    simp only [List.lookup] at hnone
    by_cases hzk : z = k
    · subst hzk; simp at hnone
    · simp only [beq_false_of_ne hzk] at hnone
      simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with rfl | htl
      · exact hzk rfl
      · exact not_mem_map_fst_of_lookup_none' hnone htl

omit [Field F] [DecidableEq F] in
private theorem hasBoundVarArms_of_mem' {v : String} {p : Lower.Pat} {b : Lower.Expr}
    {arms : List (Lower.Pat × Lower.Expr)}
    (hmem : (p, b) ∈ arms) (hb : hasBoundVar v b = true) :
    hasBoundVarArms v arms = true := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨p0, b0⟩
    simp only [hasBoundVarArms, Bool.or_eq_true]
    rcases List.mem_cons.mp hmem with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact Or.inl (Or.inr hb)
    · exact Or.inr (ih htl)

omit [Field F] [DecidableEq F] in
private theorem hasTyList_map_var_inv' {sigs : FnSigs} {enums : List Aiur.Generic.EnumDecl} {Γ : TyEnv} :
    ∀ {fvs : List String} {fts : List Lower.Ty},
      HasTyList sigs enums Γ (fvs.map Aiur.Generic.Expr.var) fts →
      List.Forall₂ (fun fv ft => Γ.lookup fv = some ft) fvs fts
  | [], _, .nil => .nil
  | _ :: _, _, .cons (.var hl) tl => .cons hl (hasTyList_map_var_inv' tl)

omit [Field F] [DecidableEq F] in
private theorem hasTy_compactU32_inv' {fns : List Fn} {enums : List Aiur.Generic.EnumDecl}
    {Γ : TyEnv} {e inner : Lower.Expr} {t : Lower.Ty}
    (hmc : matchCompactU32 e = some inner)
    (hty : HasTy (fnSigsOfExt enums extra fns) enums Γ e t) :
    t = .field ∧ HasTy (fnSigsOfExt enums extra fns) enums Γ inner u32Ty := by
  rw [matchCompactU32_inv hmc] at hty
  cases hty with | call hsig1 items1 =>
  cases items1 with | cons hcmp items1' =>
  cases items1'
  rw [show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
      fnSigsOfExt_lib fns rfl] at hsig1
  injection hsig1 with hsig1; cases hsig1
  cases hcmp with | call hsig2 items2 =>
  cases items2 with | cons hinner items2' =>
  cases items2'
  rw [show qualifyName "UInt32::compact" = "UInt32::compact" from rfl,
      fnSigsOfExt_lib fns rfl] at hsig2
  injection hsig2 with hsig2; cases hsig2
  exact ⟨rfl, hinner⟩

omit [Field F] [DecidableEq F] in
private theorem ctorTyInv_shadow' {ctors : CtorMap} {enums : List Aiur.Generic.EnumDecl}
    {ΓOpt Δ : TyEnv} {bs : List String} {a : AliasMap} {m : AliasMap}
    (hc : CtorTyInv ctors enums ΓOpt) (hdom : Δ.map Prod.fst = bs) :
    CtorTyInv (shadowMaps bs a ctors m).2.1 enums (Δ ++ ΓOpt) := by
  intro v en nm fvs hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hfilt
  have hvNot : v ∉ bs := fun hm => by
    have := List.contains_iff_mem.mpr hm; rw [this] at hfilt; cases hfilt.1
  obtain ⟨hvTy, fts, hctor, hall⟩ := hc v en nm fvs hmemOrig
  refine ⟨by rw [lookup_append_of_not_mem_poly' (hdom ▸ hvNot)]; exact hvTy, fts, hctor, ?_⟩
  have hnotAll : ∀ fv ∈ fvs, fv ∉ bs := fun fv hfv hm => by
    have h1 := hfilt.2 fv hfv
    have h2 := List.contains_iff_mem.mpr hm
    rw [h2] at h1; cases h1
  clear hfilt hmem hmemOrig hvNot hvTy hctor hc
  induction hall with
  | nil => exact .nil
  | @cons fv ft fvs' fts' hfv _ ih =>
    refine .cons ?_ (ih fun u hu => hnotAll u (List.mem_cons_of_mem _ hu))
    rw [lookup_append_of_not_mem_poly' (hdom ▸ hnotAll fv List.mem_cons_self)]
    exact hfv

omit [Field F] [DecidableEq F] in
private theorem compactTyInv_shadow' {compacts : AliasMap} {ΓOpt Δ : TyEnv}
    {bs : List String} {a : AliasMap} {c : CtorMap}
    (hm : CompactTyInv compacts ΓOpt) (hdom : Δ.map Prod.fst = bs) :
    CompactTyInv (shadowMaps bs a c compacts).2.2 (Δ ++ ΓOpt) := by
  intro t u hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfilt
  have huNot : u ∉ bs := fun h => by
    have := List.contains_iff_mem.mpr h; rw [this] at hfilt; cases hfilt.2
  rw [lookup_append_of_not_mem_poly' (hdom ▸ huNot)]
  exact hm t u hmemOrig

omit [Field F] [DecidableEq F] in
private theorem aliasTyInv_shadow' {aliases : AliasMap} {ctors : CtorMap} {compacts : AliasMap}
    {ΓOrig ΓOpt Δ : TyEnv} {p : Lower.Pat} {b : Lower.Expr}
    (hdom : Δ.map Prod.fst = patBoundVars p)
    (hno2 : ∀ q ∈ aliases, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false)
    (hfree : ∀ x, x ∉ patBoundVars p → hasFreeVar x b = true →
      ΓOrig.lookup x = ΓOpt.lookup (resolveAlias aliases x)) :
    AliasTyInv (shadowMaps (patBoundVars p) aliases ctors compacts).1 (Δ ++ ΓOrig) (Δ ++ ΓOpt) b := by
  refine ⟨fun q hq => (hno2 q (List.mem_filter.mp hq).1).2, fun x hfx => ?_⟩
  rw [resolveAlias_shadowMaps (patBoundVars p) aliases ctors compacts (fun q hq => (hno2 q hq).1)]
  by_cases hx : x ∈ patBoundVars p
  · simp only [hx, ↓reduceIte]
    rw [lookup_append_of_mem_poly' (hdom ▸ hx), lookup_append_of_mem_poly' (hdom ▸ hx)]
  · simp only [hx, ↓reduceIte]
    have hrNot : resolveAlias aliases x ∉ patBoundVars p := by
      unfold resolveAlias
      cases hl : aliases.lookup x with
      | none => exact hx
      | some y => exact (hno2 (x, y) (mem_of_lookup_eq_some hl)).1
    rw [lookup_append_of_not_mem_poly' (hdom ▸ hx), lookup_append_of_not_mem_poly' (hdom ▸ hrNot)]
    exact hfree x hx hfx

omit [Field F] [DecidableEq F] in
private theorem ctorLocInv_shadow' {ctors : CtorMap} {locOpt bsEnv : Environment F Nat}
    {bs : List String} {a : AliasMap} {m : AliasMap}
    (hc : CtorLocInv ctors locOpt) (hdom : bsEnv.map Prod.fst = bs) :
    CtorLocInv (shadowMaps bs a ctors m).2.1 (bsEnv ++ locOpt) := by
  intro v en nm fvs hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hfilt
  have hvNot : v ∉ bs := fun hm => by
    have := List.contains_iff_mem.mpr hm; rw [this] at hfilt; cases hfilt.1
  obtain ⟨vs, hvLoc, hall⟩ := hc v en nm fvs hmemOrig
  refine ⟨vs, by rw [find?_append_of_not_mem_poly' (hdom ▸ hvNot)]; exact hvLoc, ?_⟩
  have hnotAll : ∀ fv ∈ fvs, fv ∉ bs := fun fv hfv hm => by
    have h1 := hfilt.2 fv hfv; have := List.contains_iff_mem.mpr hm; rw [this] at h1; cases h1
  clear hfilt hmem hmemOrig hvLoc hvNot hc
  induction hall with
  | nil => exact .nil
  | @cons fv val fvs1 vs1 hfv _ ih =>
    refine .cons ?_ (ih fun x hx => hnotAll x (List.mem_cons_of_mem _ hx))
    rw [find?_append_of_not_mem_poly' (hdom ▸ hnotAll fv List.mem_cons_self)]; exact hfv

omit [DecidableEq F] in
private theorem compactLocInv_shadow' {compacts : AliasMap} {locOpt bsEnv : Environment F Nat}
    {bs : List String} {a : AliasMap} {c : CtorMap}
    (hm : CompactLocInv compacts locOpt) (hdom : bsEnv.map Prod.fst = bs) :
    CompactLocInv (shadowMaps bs a c compacts).2.2 (bsEnv ++ locOpt) := by
  intro t u hmem
  obtain ⟨hmemOrig, hfilt⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfilt
  have htNot : t ∉ bs := fun h => by
    have := List.contains_iff_mem.mpr h; rw [this] at hfilt; cases hfilt.1
  have huNot : u ∉ bs := fun h => by
    have := List.contains_iff_mem.mpr h; rw [this] at hfilt; cases hfilt.2
  obtain ⟨n, w, huLoc, hw, htLoc⟩ := hm t u hmemOrig
  exact ⟨n, w, by rw [find?_append_of_not_mem_poly' (hdom ▸ huNot)]; exact huLoc, hw,
    by rw [find?_append_of_not_mem_poly' (hdom ▸ htNot)]; exact htLoc⟩

omit [Field F] [DecidableEq F] in
private theorem aliasLocInv_shadow' {aliases : AliasMap} {ctors : CtorMap} {compacts : AliasMap}
    {locOrig locOpt bsEnv : Environment F Nat} {p : Lower.Pat} {b : Lower.Expr}
    (hdom : bsEnv.map Prod.fst = patBoundVars p)
    (hno2 : ∀ q ∈ aliases, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false)
    (hfree : ∀ x, x ∉ patBoundVars p → hasFreeVar x b = true →
      (locOrig.find? (·.1 == x)).map Prod.snd = (locOpt.find? (·.1 == resolveAlias aliases x)).map Prod.snd) :
    AliasLocInv (shadowMaps (patBoundVars p) aliases ctors compacts).1 (bsEnv ++ locOrig) (bsEnv ++ locOpt) b := by
  refine ⟨fun q hq => (hno2 q (List.mem_filter.mp hq).1).2, fun x hfx => ?_⟩
  rw [resolveAlias_shadowMaps (patBoundVars p) aliases ctors compacts (fun q hq => (hno2 q hq).1)]
  by_cases hx : x ∈ patBoundVars p
  · simp only [hx, ↓reduceIte]
    rw [find?_append_of_mem_poly' (hdom ▸ hx), find?_append_of_mem_poly' (hdom ▸ hx)]
  · simp only [hx, ↓reduceIte]
    have hrNot : resolveAlias aliases x ∉ patBoundVars p := by
      unfold resolveAlias
      cases hl : aliases.lookup x with
      | none => exact hx
      | some y => exact (hno2 (x, y) (mem_of_lookup_eq_some hl)).1
    rw [find?_append_of_not_mem_poly' (hdom ▸ hx), find?_append_of_not_mem_poly' (hdom ▸ hrNot)]
    exact hfree x hx hfx

private theorem evalArgsN_pureVarsOrLits {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {D : Nat} {ΓOpt : TyEnv} {locOpt : Environment F Nat} {h : Heap F}
    (henv : EnvOk enums h h.length ΓOpt locOpt) :
    ∀ {ys : List Lower.Expr} {ts : List Lower.Ty},
      (∀ y ∈ ys, (match y with | .var _ | .literal _ => true | _ => false) = true) →
      HasTyList (fnSigsOfExt enums extra fns) enums ΓOpt ys ts →
      ∃ vs, EvalArgsN world D [] locOpt (ys.map (qualifyExprF F)) h vs h
  | [], _, _, .nil => ⟨[], .nil⟩
  | y :: rest, ty :: ts', hall, .cons hy hrest => by
    have hyP := hall y List.mem_cons_self
    obtain ⟨vs, evRest⟩ := evalArgsN_pureVarsOrLits henv (fun z hz => hall z (List.mem_cons_of_mem _ hz)) hrest
    cases y with
    | var u =>
      cases hy with | var hΓu =>
      obtain ⟨v, hfound, _⟩ := henv u ty hΓu
      exact ⟨v :: vs, .cons (by rw [qualifyExprF_var]; exact .var hfound) evRest⟩
    | literal n =>
      exact ⟨.field (n : F) :: vs, .cons (by rw [qualifyExprF_literal]; exact .literal) evRest⟩
    | _ => simp at hyP

private theorem evalExprN_isPureCtorOrVar {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    {ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {x : Lower.Expr} {tx : Lower.Ty} (h : Heap F)
    (hpure : isPureCtorOrVar x = true)
    (hty : HasTy (fnSigsOfExt enums extra fns) enums ΓOpt x tx)
    (henv : EnvOk enums h h.length ΓOpt locOpt) :
    ∃ v, EvalExprN world D [] locOpt (qualifyExprF F x) h v h := by
  cases x with
  | var u =>
    cases hty with | var hΓu =>
    obtain ⟨v, hfound, _⟩ := henv u tx hΓu
    exact ⟨v, by rw [qualifyExprF_var]; exact .var hfound⟩
  | literal n =>
    exact ⟨.field (n : F), by rw [qualifyExprF_literal]; exact .literal⟩
  | construct en targs nm xs =>
    cases hty with | construct _ _ _ _ _ items =>
    simp only [isPureCtorOrVar, List.all_eq_true] at hpure
    obtain ⟨vs, evArgs⟩ := evalArgsN_pureVarsOrLits (D := D) henv hpure items
    refine ⟨.construct (qualifyName en) nm vs, ?_⟩
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
    rw [map_qualifyExprF]
    exact .construct evArgs
  | call nm targs xs =>
    simp only [isPureCtorOrVar] at hpure
    cases hmc : matchCompactU32 (.call nm targs xs) with
    | none => rw [hmc] at hpure; cases hpure
    | some inner =>
      cases inner with
      | var u =>
        obtain ⟨_, huTy⟩ := hasTy_compactU32_inv' hmc hty
        cases huTy with | var hΓu =>
        obtain ⟨w, hfound, hokW⟩ := henv u u32Ty hΓu
        obtain ⟨n, hn⟩ := (ValOk_u32 ..).mp hokW
        refine ⟨.field (n : F), ?_⟩
        rw [matchCompactU32_inv hmc, qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_call, qualifyExprF_var,
          show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
          show qualifyName "UInt32::compact" = "UInt32::compact" from rfl]
        refine .call hu32D (.cons (.call hu32D (.cons (.var hfound) .nil)
            (by simpa [instanceName, Instance.symbol] using spec.compact_mk_N n w h hn)) .nil)
          (by simpa [instanceName, Instance.symbol] using spec.compact_field_mk_N (n : F) h)
      | _ => rw [hmc] at hpure; cases hpure
  | global _ _ | control _ _ | tuple _ | array _ | constructAs _ _ _ _ | record _ _
  | update _ _ | builtin _ _ | «repeat» _ _ | index _ _ | slice _ _ _ | member _ _
  | project _ _ | store _ | load _ | hint _ _ _ | neg _ | binary _ _ _ | letValue _ _ _
  | matchValue _ _ => simp [isPureCtorOrVar, matchCompactU32] at hpure

private theorem evalArgsN_map_var_inv {world : World F} {D : Nat} {loc : Environment F Nat} :
    ∀ {fvs : List String} {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgsN world D [] loc ((fvs.map Aiur.Generic.Expr.var).map (qualifyExprF F)) h vs h' →
      h' = h ∧ List.Forall₂ (fun fv val => loc.find? (·.1 == fv) = some (fv, val)) fvs vs
  | [], _, _, _, ev => by cases ev; exact ⟨rfl, .nil⟩
  | fv :: fvs, _, _, _, ev => by
    simp only [List.map_cons, qualifyExprF_var] at ev
    cases ev with | cons evH evT =>
      cases evH with | var hl =>
        obtain ⟨rfl, hall⟩ := evalArgsN_map_var_inv evT
        exact ⟨rfl, .cons hl hall⟩

private theorem evalArgsN_map_var_mk {world : World F} {D : Nat} {loc : Environment F Nat} {h : Heap F} :
    ∀ {fvs : List String} {vs : List (SourceValue F)},
      List.Forall₂ (fun fv val => loc.find? (·.1 == fv) = some (fv, val)) fvs vs →
      EvalArgsN world D [] loc ((fvs.map Aiur.Generic.Expr.var).map (qualifyExprF F)) h vs h
  | _, _, .nil => .nil
  | _, _, .cons hl tl => by
    simp only [List.map_cons, qualifyExprF_var]
    exact .cons (.var hl) (evalArgsN_map_var_mk tl)

omit [DecidableEq F] in
private theorem map_qualifyPatF_eq' (ps : List Lower.Pat) :
    List.map (Aiur.Generic.Pattern.map (Nat.cast : Nat → F)) (List.map qualifyPat ps) =
      ps.map (qualifyPatF F) := by
  induction ps with
  | nil => rfl
  | cons p tl ih => simp [qualifyPatF, ih]

private theorem matchListWith_matchCtorPats' {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {h : Heap F} {ΓOpt : TyEnv} {locOpt : Environment F Nat} :
    ∀ {pats : List Lower.Pat} {fts : List Lower.Ty} {Δ : TyEnv} {fvs : List String}
      {vs : List (SourceValue F)} {binds : AliasMap},
      PatListHasTy enums pats fts Δ →
      matchCtorPats pats fvs = some binds →
      List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs vs →
      List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts →
      ∃ bs, matchListWith (fun p v => world.matchPattern [] h p v) (pats.map (qualifyPatF F)) vs =
          .ok (some bs) ∧
        bs.map Prod.fst = binds.map Prod.fst ∧
        Δ.map Prod.fst = binds.map Prod.fst ∧
        (∀ v fv, binds.lookup v = some fv →
          (bs.find? (·.1 == v)).map Prod.snd = (locOpt.find? (·.1 == fv)).map Prod.snd ∧
          Δ.lookup v = ΓOpt.lookup fv)
  | [], _, _, [], _, _, .nil, hm, .nil, .nil => by
    simp only [matchCtorPats, Option.some.injEq] at hm; subst hm
    exact ⟨[], by simp [matchListWith, pure, Except.pure], rfl, rfl, fun _ _ h => by cases h⟩
  | .bind v :: ps, ft :: fts, _, fv :: fvs, val :: vs, binds, .cons .bind tl, hm, .cons hloc hlocs, .cons hty htys => by
    simp only [matchCtorPats] at hm
    cases hr : matchCtorPats ps fvs with
    | none => rw [hr] at hm; cases hm
    | some bs0 =>
      rw [hr] at hm; simp only [Option.map_some, Option.some.injEq] at hm; subst hm
      obtain ⟨bs, hml, hdomBs, hdomΔ, hlook⟩ := matchListWith_matchCtorPats' (world := world) (h := h) tl hr hlocs htys
      refine ⟨(v, val) :: bs, ?_, by simp [hdomBs], by simp [hdomΔ], fun x fx hlk => ?_⟩
      · simp only [List.map_cons, matchListWith, matchPattern_bind_ok', bind, Except.bind, hml,
          pure, Except.pure, List.cons_append, List.nil_append]
      · by_cases hxv : x = v
        · subst hxv
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlk; subst hlk
          exact ⟨by simp [hloc], by simp [hty]⟩
        · simp only [List.lookup, beq_false_of_ne hxv] at hlk ⊢
          obtain ⟨hl1, hl2⟩ := hlook x fx hlk
          exact ⟨by simp [beq_false_of_ne (Ne.symm hxv), hl1],
            by simp only [List.cons_append, List.nil_append, List.lookup, beq_false_of_ne hxv]; exact hl2⟩
  | .wildcard :: ps, ft :: fts, _, fv :: fvs, val :: vs, binds, .cons .wildcard tl, hm, .cons _ hlocs, .cons _ htys => by
    simp only [matchCtorPats] at hm
    obtain ⟨bs, hml, hdomBs, hdomΔ, hlook⟩ := matchListWith_matchCtorPats' (world := world) (h := h) tl hm hlocs htys
    refine ⟨bs, ?_, hdomBs, by simpa using hdomΔ, hlook⟩
    have hwild : world.matchPattern [] h (qualifyPatF F .wildcard) val = .ok (some []) := by
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern, matchPatternWith, pure, Except.pure]
    simp only [List.map_cons, matchListWith, hwild, bind, Except.bind, hml, pure, Except.pure, List.nil_append]
  | .literal _ :: _, _, _, _, _, _, _, hm, _, _ | .tuple _ :: _, _, _, _, _, _, _, hm, _, _
  | .array _ :: _, _, _, _, _, _, _, hm, _, _ | .construct _ _ _ :: _, _, _, _, _, _, _, hm, _, _
  | .global _ _ :: _, _, _, _, _, _, _, hm, _, _ | .load _ :: _, _, _, _, _, _, _, hm, _, _
  | .orElse _ _ _ :: _, _, _, _, _, _, _, hm, _, _ | .repeat _ _ :: _, _, _, _, _, _, _, hm, _, _
  | .record _ _ :: _, _, _, _, _, _, _, hm, _, _ | .constructAs _ _ _ _ :: _, _, _, _, _, _, _, hm, _, _ => by
    simp [matchCtorPats] at hm

private theorem selectArm_of_pickCtorArm' {world : World F} {fns : List Fn}
    {enums : List Aiur.Generic.EnumDecl} {h : Heap F}
    {ΓOrig ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {enumTy nm : String} {fvs : List String} {vs : List (SourceValue F)} {fts : List Lower.Ty}
    {tb : Lower.Ty}
    (hctor : findCtorFields enums enumTy nm = some fts)
    (hlocs : List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs vs)
    (htys : List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts) :
    ∀ {arms : List (Lower.Pat × Lower.Expr)} {binds : AliasMap} {armBody : Lower.Expr},
      HasTyArms (fnSigsOfExt enums extra fns) enums ΓOrig (.named enumTy []) arms tb →
      pickCtorArm enumTy nm fvs arms = some (binds, armBody) →
      ∃ p bs Δ, (p, armBody) ∈ arms ∧
        PatHasTy enums p (.named enumTy []) Δ ∧
        HasTy (fnSigsOfExt enums extra fns) enums (Δ ++ ΓOrig) armBody tb ∧
        SourceSemantics.selectArm world [] h (.construct (qualifyName enumTy) nm vs)
            (arms.map fun arm => (qualifyPatF F arm.1, qualifyExprF F arm.2)) =
          .ok (some (bs, qualifyExprF F armBody)) ∧
        bs.map Prod.fst = binds.map Prod.fst ∧
        Δ.map Prod.fst = binds.map Prod.fst ∧
        (∀ v fv, binds.lookup v = some fv →
          (bs.find? (·.1 == v)).map Prod.snd = (locOpt.find? (·.1 == fv)).map Prod.snd ∧
          Δ.lookup v = ΓOpt.lookup fv)
  | [], _, _, .nil, hp => by simp [pickCtorArm] at hp
  | (p, b) :: rest, binds, armBody, .cons (Δ := Δ) hpPat hb tl, hpick => by
    have hlenVs : fvs.length = vs.length := hlocs.length_eq
    cases hpPat with
    | wildcard =>
      simp only [pickCtorArm, Option.some.injEq, Prod.mk.injEq] at hpick
      obtain ⟨rfl, rfl⟩ := hpick
      refine ⟨.wildcard, [], [], List.mem_cons_self, .wildcard, hb, ?_, rfl, rfl, fun _ _ h => by cases h⟩
      simp [SourceSemantics.selectArm, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
        World.matchPattern, matchPatternWith, bind, Except.bind, pure, Except.pure]
    | bind => simp [pickCtorArm] at hpick
    | @construct _ ctor' pats fts' _ hne4 hctor' pitems =>
      simp only [pickCtorArm, beq_self_eq_true, Bool.true_and] at hpick
      by_cases hcond : (ctor' == nm && pats.length == fvs.length) = true
      · simp only [hcond, ↓reduceIte] at hpick
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, hplen⟩ := hcond
        cases hmp : matchCtorPats pats fvs with
        | none => simp [hmp] at hpick
        | some bs0 =>
          rw [hmp] at hpick; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpick
          obtain ⟨rfl, rfl⟩ := hpick
          rw [hctor] at hctor'; simp only [Option.some.injEq] at hctor'; subst hctor'
          obtain ⟨bs, hml, hdomBs, hdomΔ, hlook⟩ := matchListWith_matchCtorPats' (world := world) (h := h) pitems hmp hlocs htys
          refine ⟨_, bs, Δ, List.mem_cons_self, .construct hne4 hctor pitems, hb, ?_, hdomBs, hdomΔ, hlook⟩
          have hmatch : world.matchPattern [] h (qualifyPatF F (.construct (.named enumTy []) ctor' pats))
              (.construct (qualifyName enumTy) ctor' vs) = .ok (some bs) := by
            simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern]
            rw [matchPatternWith]
            have hcn : constructorName [] (.named (qualifyName enumTy) []) = qualifyName enumTy := by
              simp [constructorName, Aiur.Generic.Ty.toCore, Instance.symbol]
            have hlenEq : pats.length = vs.length := hplen.trans hlenVs
            simp only [qualifyTy, List.map_nil, hcn, List.length_map, hlenEq, bne_self_eq_false,
              Bool.or_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
              pure, Except.pure, matchListWith_attach, map_qualifyPatF_eq']
            exact hml
          simp [SourceSemantics.selectArm, hmatch, bind, Except.bind, pure, Except.pure]
      · have hcondF : (ctor' == nm && pats.length == fvs.length) = false := Bool.eq_false_iff.mpr hcond
        rw [hcondF] at hpick; simp only [Bool.false_eq_true, ↓reduceIte] at hpick
        have hnone : world.matchPattern [] h (qualifyPatF F (.construct (.named enumTy []) ctor' pats))
            (.construct (qualifyName enumTy) nm vs) = .ok none := by
          simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern]
          rw [matchPatternWith]
          have hcn : constructorName [] (.named (qualifyName enumTy) []) = qualifyName enumTy := by
            simp [constructorName, Aiur.Generic.Ty.toCore, Instance.symbol]
          have hne : (qualifyName enumTy != qualifyName enumTy || nm != ctor' ||
              (List.map (Aiur.Generic.Pattern.map (Nat.cast : Nat → F)) (List.map qualifyPat pats)).length != vs.length) = true := by
            simp only [List.length_map, ← hlenVs]
            by_cases hcn' : ctor' = nm
            · subst hcn'
              have hneLen : pats.length ≠ fvs.length := fun heq => hcond (by simp [heq])
              simp [bne_iff_ne, hneLen]
            · simp [bne_iff_ne, Ne.symm hcn']
          simp only [qualifyTy, List.map_nil, hcn, hne, ↓reduceIte, pure, Except.pure]
        obtain ⟨p0, bs, Δ0, hmem, hp0, hb0, hsel, hdomBs, hdomΔ, hlook⟩ :=
          selectArm_of_pickCtorArm' (world := world) (h := h) hctor hlocs htys tl hpick
        refine ⟨p0, bs, Δ0, List.mem_cons_of_mem _ hmem, hp0, hb0, ?_, hdomBs, hdomΔ, hlook⟩
        simp [SourceSemantics.selectArm, hnone, bind, Except.bind, hsel]

private theorem evalExprN_letBind_post_inv {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    {ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {v : String} {x' b' res : Lower.Expr} {tx tb : Lower.Ty} {h h' : Heap F} {r : SourceValue F}
    (hres : res = .letValue (.bind v) x' b' ∨ (res = x' ∧ b' = .var v) ∨
      (res = b' ∧ isPureCtorOrVar x' = true ∧ hasFreeVar v b' = false))
    (hx' : HasTy (fnSigsOfExt enums extra fns) enums ΓOpt x' tx)
    (hb' : HasTy (fnSigsOfExt enums extra fns) enums ((v, tx) :: ΓOpt) b' tb)
    (henv : EnvOk enums h h.length ΓOpt locOpt)
    (ev : EvalExprN world D [] locOpt (qualifyExprF F res) h r h') :
    ∃ vx hm, EvalExprN world D [] locOpt (qualifyExprF F x') h vx hm ∧
      EvalExprN world D [] ((v, vx) :: locOpt) (qualifyExprF F b') hm r h' := by
  rcases hres with rfl | ⟨rfl, rfl⟩ | ⟨hresEq, hpure, hnotFree⟩
  · exact evalExprN_let_bind_qual_inv ev
  · exact ⟨r, h', ev, by rw [qualifyExprF_var]; exact .var (by simp)⟩
  · rw [hresEq] at ev
    obtain ⟨vx, evX'⟩ := evalExprN_isPureCtorOrVar spec hu32D h hpure hx' henv
    have evB' : EvalExprN world D [] ((v, vx) :: locOpt) (qualifyExprF F b') h r h' := by
      refine evalExprN_localsAgree_clean hb'.isClean (fun z hz => ?_) ev
      have hne : z ≠ v := by intro heq; subst heq; rw [hnotFree] at hz; cases hz
      simp [beq_false_of_ne (Ne.symm hne)]
    exact ⟨vx, h, evX', evB'⟩

private theorem evalExpr_compactU32_inv' {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} (spec : U32WorldSpec world)
    {ΓOpt : TyEnv} {locOpt : Environment F Nat}
    {x' : Lower.Expr} {u : String} {tx : Lower.Ty} {h hm : Heap F} {vx : SourceValue F}
    (hmc : matchCompactU32 x' = some (.var u))
    (hx' : HasTy (fnSigsOfExt enums extra fns) enums ΓOpt x' tx)
    (henv : EnvOk enums h h.length ΓOpt locOpt)
    (evX' : EvalExpr world [] locOpt (qualifyExprF F x') h vx hm) :
    ∃ n w, locOpt.find? (·.1 == u) = some (u, w) ∧ isU32Val n w ∧ vx = .field (n : F) := by
  obtain ⟨_, huTy⟩ := hasTy_compactU32_inv' hmc hx'
  cases huTy with | var hΓu =>
  rw [matchCompactU32_inv hmc, qualifyExprF_call] at evX'
  simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_call, qualifyExprF_var,
    show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
    show qualifyName "UInt32::compact" = "UInt32::compact" from rfl] at evX'
  obtain ⟨vc, hc1, evCmp, hfnCf⟩ := evalExpr_call1_inv evX'
  obtain ⟨w, hw1, evU, hfnCmp⟩ := evalExpr_call1_inv evCmp
  cases evU with | var hfound =>
  obtain ⟨w0, hfound0, hokW⟩ := henv u u32Ty hΓu
  rw [hfound0, Option.some.injEq, Prod.mk.injEq] at hfound
  obtain ⟨_, rfl⟩ := hfound
  obtain ⟨n, hn⟩ := (ValOk_u32 ..).mp hokW
  obtain ⟨rfl, rfl⟩ := spec.tg.compact n w0 _ vc hc1 hn hfnCmp
  obtain ⟨rfl, _⟩ := spec.tg.compact_field (.field (n : F)) _ vx hm hfnCf
  exact ⟨n, w0, hfound0, hn, rfl⟩

private theorem simpArms_eq_map' (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
    (arms : List (Lower.Pat × Lower.Expr)) :
    simpArms fuel a c m arms =
      arms.map fun arm =>
        let (a0, c0, m0) := shadowMaps (patBoundVars arm.1) a c m
        (arm.1, simpExpr fuel a0 c0 m0 arm.2) := by
  induction arms with
  | nil => rw [simpArms]; rfl
  | cons hd tl ih => rcases hd with ⟨p, b⟩; simp [simpArms, ih]

private abbrev SimpExprBackward (world : World F) (D : Nat) (enums : List Aiur.Generic.EnumDecl)
    (extra : ExtraSigs) (fns : List Fn) (e : Lower.Expr) : Prop :=
  ∀ (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
      {ΓOrig ΓOpt : TyEnv} {locOrig locOpt : Environment F Nat}
      {t : Lower.Ty} {h h' : Heap F} {r : SourceValue F},
      AliasTyInv a ΓOrig ΓOpt e →
      AliasLocInv a locOrig locOpt e →
      CtorTyInv c enums ΓOpt →
      CtorLocInv c locOpt →
      CompactTyInv m ΓOpt →
      CompactLocInv m locOpt →
      HasTy (fnSigsOfExt enums extra fns) enums ΓOrig e t →
      EnvOk enums h h.length ΓOpt locOpt →
      EvalExprN world D [] locOpt (qualifyExprF F (simpExpr fuel a c m e)) h r h' →
      EvalExprN world D [] locOrig (qualifyExprF F e) h r h'

set_option maxHeartbeats 1600000 in
mutual

private theorem evalExprN_simpExpr_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ {e : Lower.Expr}, SimpExprBackward world D enums extra fns e
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .literal, _, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev; exact .literal
  | .var x, _, a, _, _, _, _, locOrig, locOpt, _, _, _, r, _, hal, _, _, _, _, .var _, _, ev => by
    simp only [simpExpr, qualifyExprF_var] at ev
    rw [qualifyExprF_var]
    cases ev with | var hl =>
      have heq := hal.2 x (by simp [hasFreeVar])
      rw [hl] at heq
      cases ho : locOrig.find? (·.1 == x) with
      | none => rw [ho] at heq; cases heq
      | some kv =>
        rw [ho] at heq; simp only [Option.map_some, Option.some.injEq] at heq
        rcases kv with ⟨k, v⟩; dsimp only at heq; subst heq
        have hk : k = x := by simpa [beq_iff_eq] using List.find?_some ho
        subst hk; exact .var ho
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .tuple items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | tuple evs =>
      exact .tuple (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs)
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .array _ items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | array evs =>
      exact .array (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs)
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .repeat hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | «repeat» item =>
      exact .repeat (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item)
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .index hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | index item hp =>
      exact .index (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hp
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .project hx _, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | project item hp =>
      exact .project (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hp
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .slice _ hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | slice item hs =>
      exact .slice (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hs
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .construct _ _ _ _ _ items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | construct evs =>
      exact .construct (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs)
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .builtin items, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    rw [map_qualifyExprF] at ev ⊢
    cases ev with | builtin evs ha =>
      exact .builtin (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evs) ha
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .store hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | store item =>
      exact .store (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item)
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .load hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | load item hl =>
      exact .load (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hl
  | .hint _ x _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .hint _ hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | hint item ht =>
      exact .hint (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m (e := x) hat hal hct hcl hmt hml hx henv item) ht
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .neg hx, henv, ev => by
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | neg item hop =>
      exact .neg (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml hx henv item) hop
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .binary hl hr, henv, ev => by
    have hatL : AliasTyInv a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hat.2 x (by simp [hasFreeVar, hx])⟩
    have halL : AliasLocInv a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hal.2 x (by simp [hasFreeVar, hx])⟩
    have hatR : AliasTyInv a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hat.2 x (by simp [hasFreeVar, hx])⟩
    have halR : AliasLocInv a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hal.2 x (by simp [hasFreeVar, hx])⟩
    simp only [simpExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with | binary evL evR hop =>
      have evL' := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hatL halL hct hcl hmt hml hl henv evL
      have hext := evL'.heap_extends
      have evR' := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hatR halR hct hcl hmt hml hr (henv.mono hext hext.length_le) evR
      exact .binary evL' evR' hop
  | .call nm (some []) xs, fuel, a, c, m, _, _, _, locOpt, t, h, h', r, hat, hal, hct, hcl, hmt, hml,
      .call hsig items, henv, ev => by
    rcases simpExpr_call_cases fuel a c m nm (some []) xs with
      hres | ⟨hnm, _, ⟨x0, tvar, u, hxs, hx0, hlk, hres⟩ | ⟨x0, arg, inner, hxs, hx0, hmc, hres⟩⟩
    · rw [hres, qualifyExprF_call] at ev
      rw [qualifyExprF_call]
      cases ev with | call hlt evs hfn =>
        exact .call hlt (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel a c m hat hal hct hcl hmt hml items henv evs) hfn
    · rw [hres, qualifyExprF_var] at ev
      cases ev with | var huFound =>
      obtain ⟨n, w, huLoc, hw, htLoc⟩ := hml tvar u (mem_of_lookup_eq_some hlk)
      rw [huLoc, Option.some.injEq, Prod.mk.injEq] at huFound
      obtain ⟨_, rfl⟩ := huFound
      have evArg' : EvalExprN world D [] locOpt (qualifyExprF F (simpExpr fuel a c m x0)) h (.field (n : F)) h := by
        rw [hx0, qualifyExprF_var]; exact .var htLoc
      have evArgs' : EvalArgsN world D [] locOpt ((simpExprList fuel a c m xs).map (qualifyExprF F)) h [.field (n : F)] h := by
        rw [hxs, simpExprList, simpExprList, List.map_cons, List.map_nil]
        exact .cons evArg' .nil
      have evArgs := evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evArgs'
      rw [qualifyExprF_call]
      simp only [Option.map_some, List.map_nil]
      rcases hnm with rfl | rfl
      · refine .call hu32D evArgs ?_
        rw [show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl]
        have hlt := isU32Val_lt hw
        simpa [instanceName, Instance.symbol] using
          spec.u32_of_field_mk_N n w h (lt_trans hlt (by unfold U32.base natLimit; omega)) (by rwa [Nat.mod_eq_of_lt hlt])
      · refine .call hu32D evArgs ?_
        rw [show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl]
        simpa [instanceName, Instance.symbol] using spec.from_field_mk_N n w h hw
    · rw [hres] at ev
      have hxsTy := hasTyList_simpExprList hSigs fuel a c m hat hct hmt items
      rw [hxs, simpExprList] at hxsTy
      cases hxsTy with | cons hargTy _ =>
      rw [hx0] at hargTy
      obtain ⟨_, hinnerTy⟩ := hasTy_compactU32_inv' hmc hargTy
      have hokR := evalExpr_valOk hnd hHas hProv hLib spec.toU32WorldSpec hWT hinnerTy henv ev.toEvalExpr
      obtain ⟨n, hrU32⟩ := (ValOk_u32 ..).mp hokR
      have evArg' : EvalExprN world D [] locOpt (qualifyExprF F (simpExpr fuel a c m x0)) h (.field (n : F)) h' := by
        rw [hx0, matchCompactU32_inv hmc, qualifyExprF_call]
        simp only [Option.map_some, List.map_nil, List.map_cons, qualifyExprF_call,
          show qualifyName "UInt32::compact_field" = "UInt32::compact_field" from rfl,
          show qualifyName "UInt32::compact" = "UInt32::compact" from rfl]
        refine .call hu32D (.cons (.call hu32D (.cons ev .nil)
            (by simpa [instanceName, Instance.symbol] using spec.compact_mk_N n r h' hrU32)) .nil)
          (by simpa [instanceName, Instance.symbol] using spec.compact_field_mk_N (n : F) h')
      have evArgs' : EvalArgsN world D [] locOpt ((simpExprList fuel a c m xs).map (qualifyExprF F)) h [.field (n : F)] h' := by
        rw [hxs, simpExprList, simpExprList, List.map_cons, List.map_nil]
        exact .cons evArg' .nil
      have evArgs := evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hat hal hct hcl hmt hml items henv evArgs'
      rw [qualifyExprF_call]
      simp only [Option.map_some, List.map_nil]
      rcases hnm with rfl | rfl
      · refine .call hu32D evArgs ?_
        rw [show qualifyName "u32_of_field" = qualified "u32_of_field" from rfl]
        have hlt := isU32Val_lt hrU32
        simpa [instanceName, Instance.symbol] using
          spec.u32_of_field_mk_N n r h' (lt_trans hlt (by unfold U32.base natLimit; omega)) (by rwa [Nat.mod_eq_of_lt hlt])
      · refine .call hu32D evArgs ?_
        rw [show qualifyName "UInt32::from_field" = "UInt32::from_field" from rfl]
        simpa [instanceName, Instance.symbol] using spec.from_field_mk_N n r h' hrU32
  | .letValue p x b, fuel, a, c, m, ΓOrig, ΓOpt, locOrig, locOpt, tb, h, h', r,
      hat, hal, hct, hcl, hmt, hml, .letValue (tx := tx) (Δ := Δ) hx hp hb, henv, ev => by
    have hatX : AliasTyInv a ΓOrig ΓOpt x :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1.2,
       fun z hz => hat.2 z (by simp [hasFreeVar, hz])⟩
    have halX : AliasLocInv a locOrig locOpt x :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1.2,
       fun z hz => hal.2 z (by simp [hasFreeVar, hz])⟩
    have hx' := hasTy_simpExpr hSigs fuel a c m hatX hct hmt hx
    have hno2 : ∀ q ∈ a, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false := by
      intro q hq
      have h0 := hat.1 q hq
      simp only [hasBoundVar, Bool.or_eq_false_iff] at h0
      exact ⟨(fun hmem => by have := List.contains_iff_mem.mpr hmem; rw [this] at h0; cases h0.1.1), h0.2⟩
    have hfreeBTy : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
        ΓOrig.lookup z = ΓOpt.lookup (resolveAlias a z) :=
      fun z hnot hfz => hat.2 z (by simp [hasFreeVar, hnot, hfz])
    have hfreeBLoc : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
        (locOrig.find? (·.1 == z)).map Prod.snd = (locOpt.find? (·.1 == resolveAlias a z)).map Prod.snd :=
      fun z hnot hfz => hal.2 z (by simp [hasFreeVar, hnot, hfz])
    have hatB0 := aliasTyInv_shadow' (ctors := c) (compacts := m) hp.dom_eq hno2 hfreeBTy
    have hct0 := ctorTyInv_shadow' (a := a) (m := m) hct hp.dom_eq
    have hmt0 := compactTyInv_shadow' (a := a) (c := c) hmt hp.dom_eq
    cases p with
    | bind v =>
      cases hp
      rcases simpExpr_letValue_bind_cases fuel a c m v x b with
        ⟨y, hy, hbvY, hres⟩ | ⟨c1, m1, hc1, hm1, hres⟩
      · rw [hres] at ev
        rw [hy] at hx'
        cases hx' with | var hΓy =>
        obtain ⟨vy, hyLoc, _⟩ := henv y tx hΓy
        have evX' : EvalExprN world D [] locOpt (qualifyExprF F (simpExpr fuel a c m x)) h vy h := by
          rw [hy, qualifyExprF_var]; exact .var hyLoc
        have evX := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel a c m hatX halX hct hcl hmt hml hx henv evX'
        have hatB1 : AliasTyInv ((v, y) :: a.filter fun q => q.1 != v) ((v, tx) :: ΓOrig) ΓOpt b := by
          refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | htl
            · exact hbvY
            · exact (hno2 q (List.mem_filter.mp htl).1).2
          · rw [resolveAlias_cons_filter]
            by_cases hzv : z = v
            · subst hzv; simp [hΓy]
            · simp only [hzv, ↓reduceIte, List.lookup, beq_false_of_ne hzv]
              exact hfreeBTy z (by simp [patBoundVars, hzv]) hfz
        have halB1 : AliasLocInv ((v, y) :: a.filter fun q => q.1 != v) ((v, vy) :: locOrig) locOpt b := by
          refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | htl
            · exact hbvY
            · exact (hno2 q (List.mem_filter.mp htl).1).2
          · rw [resolveAlias_cons_filter]
            by_cases hzv : z = v
            · subst hzv; simp [hyLoc]
            · simp only [hzv, ↓reduceIte, List.find?_cons, beq_false_of_ne (Ne.symm hzv)]
              exact hfreeBLoc z (by simp [patBoundVars, hzv]) hfz
        have evB := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel _ c m hatB1 halB1 hct hcl hmt hml hb henv ev
        rw [qualifyExprF_letValue']
        exact .letValue evX (matchPattern_bind_ok' v vy) evB
      · have hct1 : CtorTyInv c1 enums ((v, tx) :: ΓOpt) := by
          rcases hc1 with rfl | ⟨ty, nm, args, fvs, hxeq, hav, hvNot, rfl⟩
          · exact hct0
          · intro w en' nm' fvs' hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, hinfo⟩ := Prod.mk.inj heq
              obtain ⟨rfl, rfl, rfl⟩ := hinfo
              rw [hxeq, allVarNames_inv hav] at hx'
              cases hx' with | construct _ _ _ _ hctor items =>
              refine ⟨by simp [List.lookup], _, hctor, ?_⟩
              have hall := hasTyList_map_var_inv' items
              clear items hxeq hav hres hmem heq hctor
              induction hall with
              | nil => exact .nil
              | @cons fv ft fvs1 fts1 hfv _ ih =>
                simp only [List.mem_cons, not_or] at hvNot
                exact .cons (by simp [List.lookup, beq_false_of_ne (Ne.symm hvNot.1), hfv]) (ih hvNot.2)
            · exact hct0 w en' nm' fvs' htl
        have hmt1 : CompactTyInv m1 ((v, tx) :: ΓOpt) := by
          rcases hm1 with rfl | ⟨u, hmc, huv, rfl⟩
          · exact hmt0
          · intro tvar uvar hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              obtain ⟨_, huTy⟩ := hasTy_compactU32_inv' hmc hx'
              cases huTy with | var hΓu =>
              simp [List.lookup, beq_false_of_ne huv, hΓu]
            · exact hmt0 tvar uvar htl
        have hb' := hasTy_simpExpr hSigs fuel _ c1 m1 hatB0 hct1 hmt1 hb
        obtain ⟨vx, hmHeap, evX', evB'⟩ := evalExprN_letBind_post_inv spec hu32D hres hx' hb' henv ev
        have hokVx := evalExpr_valOk hnd hHas hProv hLib spec.toU32WorldSpec hWT hx' henv evX'.toEvalExpr
        have hext := evX'.heap_extends
        have henvB : EnvOk enums hmHeap hmHeap.length ((v, tx) :: ΓOpt) ((v, vx) :: locOpt) :=
          envOk_append (.cons ⟨rfl, hokVx⟩ .nil) (henv.mono hext hext.length_le)
        have evX := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel a c m hatX halX hct hcl hmt hml hx henv evX'
        have halB0 := aliasLocInv_shadow' (ctors := c) (compacts := m) (bsEnv := [(v, vx)]) (p := .bind v)
          rfl hno2 hfreeBLoc
        have hcl0 := ctorLocInv_shadow' (a := a) (m := m) (bsEnv := [(v, vx)]) hcl rfl
        have hml0 := compactLocInv_shadow' (a := a) (c := c) (bsEnv := [(v, vx)]) hml rfl
        have hcl1 : CtorLocInv c1 ((v, vx) :: locOpt) := by
          rcases hc1 with rfl | ⟨ty, nm, args, fvs, hxeq, hav, hvNot, rfl⟩
          · exact hcl0
          · intro w en' nm' fvs' hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, hinfo⟩ := Prod.mk.inj heq
              obtain ⟨rfl, rfl, rfl⟩ := hinfo
              rw [hxeq, allVarNames_inv hav] at evX'
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evX'
              rw [map_qualifyExprF] at evX'
              cases evX' with | construct evArgs =>
                obtain ⟨_, hall⟩ := evalArgsN_map_var_inv evArgs
                refine ⟨_, by simp [instanceName, Instance.symbol]; rfl, ?_⟩
                have go : ∀ {l1 : List String} {l2 : List (SourceValue F)} {v0 : SourceValue F},
                    w ∉ l1 →
                    List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) l1 l2 →
                    List.Forall₂ (fun fv val => ((w, v0) :: locOpt).find? (·.1 == fv) = some (fv, val)) l1 l2 := by
                  intro l1 l2 v0 hnot hl
                  induction hl with
                  | nil => exact .nil
                  | @cons fv val fvs1 vs1 hfv _ ih =>
                    simp only [List.mem_cons, not_or] at hnot
                    exact .cons (by simp [beq_false_of_ne hnot.1, hfv]) (ih hnot.2)
                exact go hvNot hall
            · exact hcl0 w en' nm' fvs' htl
        have hml1 : CompactLocInv m1 ((v, vx) :: locOpt) := by
          rcases hm1 with rfl | ⟨u, hmc, huv, rfl⟩
          · exact hml0
          · intro tvar uvar hmem
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              obtain ⟨n, w, huLoc, hw, rfl⟩ :=
                evalExpr_compactU32_inv' spec.toU32WorldSpec hmc hx' henv evX'.toEvalExpr
              exact ⟨n, w, by simp [beq_false_of_ne (Ne.symm huv), huLoc], hw, by simp⟩
            · exact hml0 tvar uvar htl
        have evB := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel _ c1 m1 hatB0 halB0 hct1 hcl1 hmt1 hml1 hb henvB evB'
        rw [qualifyExprF_letValue']
        exact .letValue evX (matchPattern_bind_ok' v vx) evB
    | wildcard | literal _ | tuple _ | array _ | construct _ _ _ =>
      rw [simpExpr_letValue_nonBind fuel a c m _ x b (fun _ hbad => by cases hbad)] at ev
      rw [qualifyExprF_letValue'] at ev ⊢
      cases ev with | letValue evX' hmPat evB' =>
        rename_i val middle bs
        have hokVal := evalExpr_valOk hnd hHas hProv hLib spec.toU32WorldSpec hWT hx' henv evX'.toEvalExpr
        have hext := evX'.heap_extends
        have hbs := patHasTy_matchPattern hp hokVal hmPat
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomBs := matchPattern_names_of_simple hp.isSimple hmPat
        have halB0 := aliasLocInv_shadow' (ctors := c) (compacts := m) hdomBs hno2 hfreeBLoc
        have hcl0 := ctorLocInv_shadow' (a := a) (m := m) hcl hdomBs
        have hml0 := compactLocInv_shadow' (a := a) (c := c) hml hdomBs
        exact .letValue
          (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
            fuel a c m hatX halX hct hcl hmt hml hx henv evX')
          hmPat
          (evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
            fuel _ _ _ hatB0 halB0 hct0 hcl0 hmt0 hml0 hb henvB evB')
    | global _ _ | load _ | orElse _ _ _ | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => cases hp
  | .matchValue s arms, fuel, a, c, m, ΓOrig, ΓOpt, locOrig, locOpt, tb, h, h', r,
      hat, hal, hct, hcl, hmt, hml, .matchValue (ts := ts) hs harms, henv, ev => by
    have hatS : AliasTyInv a ΓOrig ΓOpt s :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun z hz => hat.2 z (by simp [hasFreeVar, hz])⟩
    have halS : AliasLocInv a locOrig locOpt s :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.1,
       fun z hz => hal.2 z (by simp [hasFreeVar, hz])⟩
    have hatArms : AliasTyInvArms a ΓOrig ΓOpt arms :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun z hz => hat.2 z (by simp [hasFreeVar, hz])⟩
    have halArms : AliasLocInvArms a locOrig locOpt arms :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVar, Bool.or_eq_false_iff] at this; exact this.2,
       fun z hz => hal.2 z (by simp [hasFreeVar, hz])⟩
    have hs' := hasTy_simpExpr hSigs fuel a c m hatS hct hmt hs
    rcases simpExpr_matchValue_cases fuel a c m s arms with
      hres | ⟨fuel', enumTy, nm, fvs, binds, armBody, rfl, hsrc, hpick, _, hbvBinds, hres⟩
    · rw [hres] at ev
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      cases ev with | matchValue evS' hsel evB' =>
        rename_i input middle bindings _
        have hokS := evalExpr_valOk hnd hHas hProv hLib spec.toU32WorldSpec hWT hs' henv evS'.toEvalExpr
        have hext := evS'.heap_extends
        have evS := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel a c m hatS halS hct hcl hmt hml hs henv evS'
        rw [map_qualifyArmsF, simpArms_eq_map', List.map_map] at hsel
        have hsel' : SourceSemantics.selectArm world [] middle input
            (arms.map fun arm => (qualifyPatF F arm.1,
              qualifyExprF F (let (a0, c0, m0) := shadowMaps (patBoundVars arm.1) a c m; simpExpr fuel a0 c0 m0 arm.2))) =
            .ok (some (bindings, _)) := hsel
        obtain ⟨p, b, hmem, rfl, hmPat, hselOrig⟩ :=
          selectArm_mapBody (fun p b => let (a0, c0, m0) := shadowMaps (patBoundVars p) a c m; simpExpr fuel a0 c0 m0 b) hsel'
        obtain ⟨Δ, hp, hb⟩ := harms.mem hmem
        have hbs := patHasTy_matchPattern hp hokS hmPat
        have henvB := envOk_append hbs (henv.mono hext hext.length_le)
        have hdomBs := matchPattern_names_of_simple hp.isSimple hmPat
        have hno2 : ∀ q ∈ a, q.2 ∉ patBoundVars p ∧ hasBoundVar q.2 b = false := by
          intro q hq
          have h0 := hatArms.1 q hq
          clear hselOrig hsel' hsel evB' evS evS' hs' hs hatS halS hat hal harms hatArms halArms hres
          induction arms with
          | nil => cases hmem
          | cons hd tl ih =>
            rcases hd with ⟨p0, b0⟩
            simp only [hasBoundVarArms, Bool.or_eq_false_iff] at h0
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact ⟨(fun hm => by have := List.contains_iff_mem.mpr hm; rw [this] at h0; cases h0.1.1), h0.1.2⟩
            · exact ih htl h0.2
        have harmFree : ∀ z, z ∉ patBoundVars p → hasFreeVar z b = true →
            hasFreeVarArms z arms = true := by
          clear hselOrig hsel' hsel evB' evS evS' hs' hs hatS halS hat hal harms hatArms halArms hres
          intro z hnot hfz
          induction arms with
          | nil => cases hmem
          | cons hd tl ih =>
            rcases hd with ⟨p0, b0⟩
            simp only [hasFreeVarArms, Bool.or_eq_true]
            rcases List.mem_cons.mp hmem with heq | htl
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inl (by simp [hnot, hfz])
            · exact Or.inr (ih htl)
        have hatB0 := aliasTyInv_shadow' (ctors := c) (compacts := m) hp.dom_eq hno2
          (fun z hnot hfz => hatArms.2 z (harmFree z hnot hfz))
        have halB0 := aliasLocInv_shadow' (ctors := c) (compacts := m) hdomBs hno2
          (fun z hnot hfz => halArms.2 z (harmFree z hnot hfz))
        have hct0 := ctorTyInv_shadow' (a := a) (m := m) hct hp.dom_eq
        have hcl0 := ctorLocInv_shadow' (a := a) (m := m) hcl hdomBs
        have hmt0 := compactTyInv_shadow' (a := a) (c := c) hmt hp.dom_eq
        have hml0 := compactLocInv_shadow' (a := a) (c := c) hml hdomBs
        rw [← map_qualifyArmsF] at hselOrig
        exact .matchValue evS hselOrig
          (evalArmN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs arms hmem
            fuel _ _ _ hatB0 halB0 hct0 hcl0 hmt0 hml0 hb henvB evB')
    · rw [hres] at ev
      have hknown : ts = .named enumTy [] ∧
          ∃ vs fts,
            EvalExprN world D [] locOpt (qualifyExprF F (simpExpr (fuel' + 1) a c m s)) h
              (.construct (qualifyName enumTy) nm vs) h ∧
            findCtorFields enums enumTy nm = some fts ∧
            List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs vs ∧
            List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs fts := by
        rcases hsrc with ⟨v, hscEq, hlk⟩ | ⟨args, hscEq, hav⟩
        · rw [hscEq] at hs'; cases hs' with | var hΓv =>
          obtain ⟨hvTy, fts, hctor, hfvTys⟩ := hct v enumTy nm fvs (mem_of_lookup_eq_some hlk)
          obtain ⟨vs, hvLoc, hfvLocs⟩ := hcl v enumTy nm fvs (mem_of_lookup_eq_some hlk)
          rw [hΓv, Option.some.injEq] at hvTy
          refine ⟨hvTy, vs, fts, ?_, hctor, hfvLocs, hfvTys⟩
          rw [hscEq, qualifyExprF_var]; exact .var hvLoc
        · rw [hscEq, allVarNames_inv hav] at hs'
          cases hs' with | construct _ _ _ _ hctor items =>
          have hfvTys := hasTyList_map_var_inv' items
          have mkVs : ∀ {fvs0 : List String} {fts0 : List Lower.Ty},
              List.Forall₂ (fun fv ft => ΓOpt.lookup fv = some ft) fvs0 fts0 →
              ∃ vs0, List.Forall₂ (fun fv val => locOpt.find? (·.1 == fv) = some (fv, val)) fvs0 vs0 := by
            intro fvs0 fts0 hall
            induction hall with
            | nil => exact ⟨[], .nil⟩
            | @cons fv ft fvs1 fts1 hfv _ ih =>
              obtain ⟨val, hfound, _⟩ := henv fv ft hfv
              obtain ⟨vs1, hall1⟩ := ih
              exact ⟨val :: vs1, .cons hfound hall1⟩
          obtain ⟨vs, hfvLocs⟩ := mkVs hfvTys
          refine ⟨rfl, vs, _, ?_, hctor, hfvLocs, hfvTys⟩
          rw [hscEq, allVarNames_inv hav]
          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
          rw [map_qualifyExprF]
          exact .construct (evalArgsN_map_var_mk hfvLocs)
      obtain ⟨rfl, vs, fts, evScrut', hctor, hfvLocs, hfvTys⟩ := hknown
      have evScrut := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        (fuel' + 1) a c m hatS halS hct hcl hmt hml hs henv evScrut'
      obtain ⟨p, bs, Δ, hmem, hpPat, hb, hselOrig, hdomBs, hdomΔ, hlook⟩ :=
        selectArm_of_pickCtorArm' (world := world) (h := h) hctor hfvLocs hfvTys harms hpick
      have harmFree : ∀ z, z ∉ patBoundVars p → hasFreeVar z armBody = true →
          hasFreeVarArms z arms = true := by
        clear hselOrig hpick hfvTys hfvLocs evScrut' evScrut hs' hs hatS halS hat hal harms hatArms halArms hres
        intro z hnot hfz
        induction arms with
        | nil => cases hmem
        | cons hd tl ih =>
          rcases hd with ⟨p0, b0⟩
          simp only [hasFreeVarArms, Bool.or_eq_true]
          rcases List.mem_cons.mp hmem with heq | htl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inl (by simp [hnot, hfz])
          · exact Or.inr (ih htl)
      have harmBound : ∀ q ∈ a, hasBoundVar q.2 armBody = false := by
        intro q hq
        cases hbb : hasBoundVar q.2 armBody with
        | false => rfl
        | true =>
          have h0 := hatArms.1 q hq
          rw [hasBoundVarArms_of_mem' hmem hbb] at h0
          cases h0
      have hnotBindsOfNone : ∀ z, binds.lookup z = none → z ∉ binds.map Prod.fst :=
        fun _ hnone => not_mem_map_fst_of_lookup_none' hnone
      have hatB1 : AliasTyInv (binds ++ a.filter fun q => !(binds.map Prod.fst).contains q.1) (Δ ++ ΓOrig) ΓOpt armBody := by
        refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
        · rcases List.mem_append.mp hq with h1 | h2
          · exact hbvBinds q h1
          · exact harmBound q (List.mem_filter.mp h2).1
        · rw [resolveAlias_append_filter]
          cases hlb : binds.lookup z with
          | some fv =>
            have hzMem : z ∈ Δ.map Prod.fst := by
              rw [hdomΔ]; exact List.mem_map.mpr ⟨(z, fv), mem_of_lookup_eq_some hlb, rfl⟩
            rw [lookup_append_of_mem_poly' hzMem]
            exact (hlook z fv hlb).2
          | none =>
            have hzNotΔ : z ∉ Δ.map Prod.fst := by rw [hdomΔ]; exact hnotBindsOfNone z hlb
            have hzNotP : z ∉ patBoundVars p := by rw [← hpPat.dom_eq]; exact hzNotΔ
            rw [lookup_append_of_not_mem_poly' hzNotΔ]
            exact hatArms.2 z (harmFree z hzNotP hfz)
      have halB1 : AliasLocInv (binds ++ a.filter fun q => !(binds.map Prod.fst).contains q.1) (bs ++ locOrig) locOpt armBody := by
        refine ⟨fun q hq => ?_, fun z hfz => ?_⟩
        · rcases List.mem_append.mp hq with h1 | h2
          · exact hbvBinds q h1
          · exact harmBound q (List.mem_filter.mp h2).1
        · rw [resolveAlias_append_filter]
          cases hlb : binds.lookup z with
          | some fv =>
            have hzMem : z ∈ bs.map Prod.fst := by
              rw [hdomBs]; exact List.mem_map.mpr ⟨(z, fv), mem_of_lookup_eq_some hlb, rfl⟩
            rw [find?_append_of_mem_poly' hzMem]
            exact (hlook z fv hlb).1
          | none =>
            have hzNotBs : z ∉ bs.map Prod.fst := by rw [hdomBs]; exact hnotBindsOfNone z hlb
            have hzNotP : z ∉ patBoundVars p := by
              rw [← hpPat.dom_eq, hdomΔ]; exact hnotBindsOfNone z hlb
            rw [find?_append_of_not_mem_poly' hzNotBs]
            exact halArms.2 z (harmFree z hzNotP hfz)
      have evArm := evalArmN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs arms hmem
        fuel' _ c m hatB1 halB1 hct hcl hmt hml hb henv ev
      simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map]
      rw [← map_qualifyArmsF] at hselOrig
      exact .matchValue evScrut hselOrig evArm
termination_by structural e => e

private theorem evalArgsN_simpExprList_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ {xs : List Lower.Expr} (fuel : Nat) (a : AliasMap) (c : CtorMap) (m : AliasMap)
      {ΓOrig ΓOpt : TyEnv} {locOrig locOpt : Environment F Nat}
      {ts : List Lower.Ty} {h h' : Heap F} {vs : List (SourceValue F)},
      AliasTyInvList a ΓOrig ΓOpt xs →
      AliasLocInvList a locOrig locOpt xs →
      CtorTyInv c enums ΓOpt →
      CtorLocInv c locOpt →
      CompactTyInv m ΓOpt →
      CompactLocInv m locOpt →
      HasTyList (fnSigsOfExt enums extra fns) enums ΓOrig xs ts →
      EnvOk enums h h.length ΓOpt locOpt →
      EvalArgsN world D [] locOpt ((simpExprList fuel a c m xs).map (qualifyExprF F)) h vs h' →
      EvalArgsN world D [] locOrig (xs.map (qualifyExprF F)) h vs h'
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, ev => by
    rw [simpExprList] at ev; cases ev; exact .nil
  | _, fuel, a, c, m, _, _, _, _, _, _, _, _, hat, hal, hct, hcl, hmt, hml, .cons hd tl, henv, ev => by
    have hatH : AliasTyInv a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hat.2 x (by simp [hasFreeVarList, hx])⟩
    have halH : AliasLocInv a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.1,
       fun x hx => hal.2 x (by simp [hasFreeVarList, hx])⟩
    have hatT : AliasTyInvList a _ _ _ :=
      ⟨fun q hq => by have := hat.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hat.2 x (by simp [hasFreeVarList, hx])⟩
    have halT : AliasLocInvList a _ _ _ :=
      ⟨fun q hq => by have := hal.1 q hq; simp only [hasBoundVarList, Bool.or_eq_false_iff] at this; exact this.2,
       fun x hx => hal.2 x (by simp [hasFreeVarList, hx])⟩
    rw [simpExprList, List.map_cons] at ev
    cases ev with | cons evH evT =>
      have evH' := evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
        fuel a c m hatH halH hct hcl hmt hml hd henv evH
      have hext := evH'.heap_extends
      exact .cons evH'
        (evalArgsN_simpExprList_backward hnd hHas hProv hLib spec hu32D hWT hSigs
          fuel a c m hatT halT hct hcl hmt hml tl (henv.mono hext hext.length_le) evT)
termination_by structural xs => xs

/-- A selected arm is a subexpression. Walk the arm list so Lean can see the structural decrease. -/
private theorem evalArmN_simpExpr_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns) :
    ∀ (arms : List (Lower.Pat × Lower.Expr)) {p : Lower.Pat} {b : Lower.Expr},
      (p, b) ∈ arms → SimpExprBackward world D enums extra fns b
  | [], _, _, hm => by cases hm
  | (_, _) :: rest, _, _, hm => by
    rcases List.mem_cons.mp hm with heq | hrest
    · cases heq
      exact evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs
    · exact evalArmN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs rest hrest
termination_by structural arms => arms

end

private theorem evalExprN_simpExpr_empty_backward {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D D : Nat}
    (hnd : (fns.map (·.name)).Nodup)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D) (hu32D : u32D < D)
    (hWT : ProgWellTyped (fnSigsOfExt enums extra fns) enums fns) (hSigs : HasU32HelperSigs fns)
    (fuel : Nat) {Γ : TyEnv} {locals : Environment F Nat} {e : Lower.Expr} {t : Lower.Ty}
    {h h' : Heap F} {r : SourceValue F}
    (hty : HasTy (fnSigsOfExt enums extra fns) enums Γ e t)
    (henv : EnvOk enums h h.length Γ locals)
    (ev : EvalExprN world D [] locals (qualifyExprF F (simpExpr fuel [] [] [] e)) h r h') :
    EvalExprN world D [] locals (qualifyExprF F e) h r h' :=
  evalExprN_simpExpr_backward hnd hHas hProv hLib spec hu32D hWT hSigs fuel [] [] []
    ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
    ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
    (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun _ _ h => by cases h)
    (fun _ _ h => by cases h)
    hty henv ev

/-! ### Part 5H: Depth-Bounded Top-Level `InlineFuse` Composition & Driver Bridges -/

/-- Exact call-depth bound for backward simulation through `pruneUnreachable`, the 5-stage
`postInlineBody` pipeline (`d ↦ d + u32D + 1`), and all 3 rounds of `inlineAndFoldOnce`
(`d ↦ 2 * d + u32D + 2` each): `inlineFuseDepthBound u32D d = 8 * d + 15 * u32D + 22`. -/
def inlineFuseDepthBound (u32D d : Nat) : Nat :=
  8 * d + 15 * u32D + 22

private theorem fixedHelpers_mem_of_rel' {fns fns' : List Fn}
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result ∧
      (IsFixedHelper f → f' = f)) fns fns') :
    ∀ f ∈ fns, IsFixedHelper f → f ∈ fns' := by
  induction hrel with
  | nil => intro _ hf; cases hf
  | cons h1 _ ih =>
    intro f hf hfix
    rcases List.mem_cons.mp hf with rfl | htl
    · rw [← h1.2.2.2 hfix]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih f htl hfix)

private theorem inlineMapValid_filter' {world : World F} {sigs : FnSigs}
    {enums : List Aiur.Generic.EnumDecl} {imap : List (String × Fn)} (p : String × Fn → Bool)
    (h : InlineMapValid world sigs enums imap) (hnd : (imap.map Prod.fst).Nodup) :
    InlineMapValid world sigs enums (imap.filter p) where
  mem nm callee hlook := by
    have hmem := (List.mem_filter.mp (mem_of_lookup_eq_some hlook)).1
    have hlkOrig : imap.lookup nm = some callee := by
      clear h hlook
      induction imap with
      | nil => cases hmem
      | cons hd tl ih =>
        rcases hd with ⟨k, v⟩
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.lookup]
        rcases List.mem_cons.mp hmem with heq | htl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp
        · have hne : nm ≠ k := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(nm, callee), htl, rfl⟩)
          simp only [beq_false_of_ne hne]
          exact ih hnd.2 htl
    exact h.mem nm callee hlkOrig

private theorem filterMap_name_nodup {xs : List Fn} (g : Fn → Option (String × Fn))
    (hg : ∀ f k v, g f = some (k, v) → k = f.name)
    (hnd : (xs.map (·.name)).Nodup) :
    ((xs.filterMap g).map Prod.fst).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons f tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases hgf : g f with
    | none => exact ih hnd.2
    | some kv =>
      rcases kv with ⟨k, v⟩
      have hk := hg f k v hgf
      subst hk
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hnd.2⟩
      obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hmem
      obtain ⟨f', hf', hgf'⟩ := List.mem_filterMap.mp hq
      rcases q with ⟨qk, qv⟩
      dsimp only at hq1
      have hqk := hg f' qk qv hgf'
      have hnm : f'.name = f.name := hqk.symm.trans hq1
      exact hnd.1 (hnm ▸ List.mem_map.mpr ⟨f', hf', rfl⟩)

private theorem buildInlineMap_nodup' {fns : List Fn} {profileRows : Std.HashMap String Nat}
    (hnd : (fns.map (·.name)).Nodup) :
    ((buildInlineMap fns (profileRows := profileRows)).map Prod.fst).Nodup := by
  unfold buildInlineMap
  exact filterMap_name_nodup _ (fun f k v h => by
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    · cases h) hnd

private def inlineFoldStep' (imap : List (String × Fn)) (st : List Fn × Nat) (f : Fn) : List Fn × Nat :=
  let imapHere := imap.filter fun p => p.1 != f.name
  let (inlined, c') := (inlineCallsM imapHere f.body).run st.2
  let folded := simpExpr 32 [] [] [] inlined
  (st.1 ++ [{ f with body := folded }], c')

private theorem foldl_inlineFoldStep_simN {world : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {imap : List (String × Fn)} {c0 u32D : Nat}
    (hok : ProgInlineFuseOk enums fns c0 extra)
    (hHas : WorldHasFns world fns) (hProv : WorldProvidesFns world fns)
    (hLib : LibSelfContained world) (spec : U32WorldSpecBounded world u32D)
    (hvalid : InlineMapValid world (fnSigsOfExt enums extra fns) enums imap)
    (hndImap : (imap.map Prod.fst).Nodup) :
    ∀ (gs acc : List Fn) (c : Nat),
      c0 ≤ c →
      (∀ f ∈ gs, f ∈ fns) →
      let (res, _) := gs.foldl (inlineFoldStep' imap) (acc, c)
      ∃ gs', res = acc ++ gs' ∧
        List.Forall₂ (fun f f' =>
          f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result ∧
          (∀ D args h r h', u32D + 1 ≤ D →
            List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
            EvalExprN world D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
            EvalExprN world (D + 1) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h')) gs gs'
  | [], acc, c, _, _ => ⟨[], by simp, .nil⟩
  | g :: rest, acc, c, hc0, hgs => by
    have hg : g ∈ fns := hgs g List.mem_cons_self
    let imapHere := imap.filter fun p => p.1 != g.name
    have hvHere : InlineMapValid world (fnSigsOfExt enums extra fns) enums imapHere :=
      inlineMapValid_filter' _ hvalid hndImap
    have hclHere := inlineMapValid_closed' hvHere
    have hnpG : ExprNoPrefixGe c g.body := (hok.noPrefix g hg).2.mono hc0
    have hinlVars := inlineCallsM_vars hclHere g.body c
    let inlined := ((inlineCallsM imapHere g.body).run c).1
    let c1 := ((inlineCallsM imapHere g.body).run c).2
    let folded := simpExpr 32 [] [] [] inlined
    let g' : Fn := { g with body := folded }
    have htyInl : HasTy (fnSigsOfExt enums extra fns) enums g.params inlined g.result :=
      hasTy_inlineCallsM hvHere c hnpG (hok.wellTyped g hg)
    have hsimG : ∀ D args h r h', u32D + 1 ≤ D →
        List.Forall₂ (ValOk enums h h.length) (g.params.map Prod.snd) args →
        EvalExprN world D [] ((g.params.map Prod.fst).zip args) (qualifyExprF F folded) h r h' →
        EvalExprN world (D + 1) [] ((g.params.map Prod.fst).zip args) (qualifyExprF F g.body) h r h' := by
      intro D args h r h' hD hargs ev
      have evInl := evalExprN_simpExpr_empty_backward hok.nodup hHas hProv hLib spec
        (by omega) hok.wellTyped hok.u32Sigs 32 htyInl (envOk_zip hargs) ev
      exact evalExprN_inlineCallsM_backward hvHere c hnpG (hok.wellTyped g hg) evInl
    have hstep : inlineFoldStep' imap (acc, c) g = (acc ++ [g'], c1) := rfl
    simp only [List.foldl_cons, hstep]
    have ih := foldl_inlineFoldStep_simN hok hHas hProv hLib spec hvalid hndImap
      rest (acc ++ [g']) c1 (Nat.le_trans hc0 hinlVars.1) (fun f hf => hgs f (List.mem_cons_of_mem _ hf))
    dsimp only at ih ⊢
    obtain ⟨rest', hresEq, hrelRest⟩ := ih
    refine ⟨g' :: rest', by rw [hresEq, List.append_assoc]; rfl, ?_⟩
    exact .cons ⟨rfl, rfl, rfl, hsimG⟩ hrelRest

private theorem inlineAndFoldOnce_backward_N {wOpt wOrig : World F}
    {enums : List Aiur.Generic.EnumDecl} {fns : List Fn} {c u32D d : Nat}
    {profileRows : Std.HashMap String Nat}
    (hok : ProgInlineFuseOk enums fns c extra)
    (haux : SameAuxWorld wOpt wOrig)
    (hOptHas : WorldHasFns wOpt (inlineAndFoldOnce fns c profileRows).1)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wOpt.prepare m a = wOrig.prepare m a)
    (hLibN : LibSelfContainedN wOrig) (spec : U32WorldSpecBounded wOrig u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFnN wOpt d qnm args h r h') :
    EvalFnN wOrig (2 * d + u32D + 2) qnm args h r h' ∧ ValOk enums h' h'.length rty r := by
  have hLib := hLibN.toLibSelfContained
  have hprops := inlineAndFoldOnce_props (profileRows := profileRows) hok hOrigHas hOrigProv hLib spec.toU32WorldSpec
  dsimp only at hprops
  obtain ⟨_, hrel, hsigsEq, hok', _⟩ := hprops
  have hBodySim : ∀ f f', f ∈ fns → f' ∈ (inlineAndFoldOnce fns c profileRows).1 →
      f'.name = f.name → f'.params = f.params → f'.result = f.result →
      ∀ D args h r h', u32D + 1 ≤ D →
        List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args →
        EvalExprN wOrig D [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f'.body) h r h' →
        EvalExprN wOrig (D + 1) [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h' := by
    by_cases hemp : (buildInlineMap fns (profileRows := profileRows)).isEmpty = true
    · have heq : (inlineAndFoldOnce fns c profileRows).1 =
          fns.map fun f => { f with body := simpExpr 16 [] [] [] f.body } := by
        unfold inlineAndFoldOnce; simp only [hemp, ↓reduceIte]
      rw [heq]
      intro f f' hf hf' hnm _ _ D args1 h1 r1 h2 hD hargs1 evF
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
      have hfg : g = f := by
        have h1' := find?_eq_of_nodup' hok.nodup hf
        have h2' := find?_eq_of_nodup' hok.nodup hg
        rw [hnm] at h2'; rw [h1', Option.some.injEq] at h2'; exact h2'.symm
      subst hfg
      exact (evalExprN_simpExpr_empty_backward hok.nodup hOrigHas hOrigProv hLib spec
        (by omega) hok.wellTyped hok.u32Sigs 16 (hok.wellTyped g hg) (envOk_zip hargs1) evF).mono
        (Nat.le_succ D)
    · have heq : inlineAndFoldOnce fns c profileRows =
          fns.foldl (inlineFoldStep' (buildInlineMap fns (profileRows := profileRows))) ([], c) := by
        unfold inlineAndFoldOnce; simp only [hemp]; rfl
      rw [heq]
      have hvalid := buildInlineMap_valid (profileRows := profileRows) hok hOrigProv
      have hndImap := buildInlineMap_nodup' (profileRows := profileRows) hok.nodup
      have hfold := foldl_inlineFoldStep_simN hok hOrigHas hOrigProv hLib spec hvalid hndImap
        fns [] c (Nat.le_refl c) (fun _ h => h)
      dsimp only at hfold
      obtain ⟨fns', hresEq, hrelSim⟩ := hfold
      simp only [List.nil_append] at hresEq
      rw [hresEq]
      intro f f' hf hf' hnm _ _ D args1 h1 r1 h2 hD hargs1 evF
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf'
      have hi' : i < fns.length := hrelSim.length_eq ▸ hi
      have h1' := (List.forall₂_iff_get.mp hrelSim).2 i hi' hi
      simp only [List.get_eq_getElem] at h1'
      have hfg : fns[i] = f := by
        have ha := find?_eq_of_nodup' hok.nodup hf
        have hb := find?_eq_of_nodup' hok.nodup (List.getElem_mem hi')
        rw [← h1'.1, hnm] at hb; rw [ha, Option.some.injEq] at hb; exact hb.symm
      have hsim := h1'.2.2.2
      rw [hfg] at hsim
      exact hsim D args1 h1 r1 h2 hD hargs1 evF
  have hres := world_transformBodies_typed_backward_N (u32D + 1) 1 haux hok.nodup
    (hrel.imp fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    hOptHas hOrigProv hNonProg hLibN spec.toU32WorldSpec
    (hsigsEq ▸ hok'.wellTyped) hBodySim hsig hargs ev
  have hdEq : (1 + 1) * d + (u32D + 1) + 1 = 2 * d + u32D + 2 := by omega
  rw [hdEq] at hres
  exact hres

private def postInlineBody' (body : Lower.Expr) : Lower.Expr :=
  let flat := flattenLets 4096 (simpExpr 32 [] [] [] body)
  foldConstU32OfField (Peephole.rewriteExpr (simpExpr 32 [] [] [] flat))

/-- **Depth-Bounded `optimizeFns` Backward Simulation:**
composes `postInlineBody` (`d ↦ d + u32D + 1`) and all 3 rounds of `inlineAndFoldOnce`
(`d ↦ 2 * d + u32D + 2`) with exact depth bound `inlineFuseDepthBound u32D d = 8 * d + 15 * u32D + 22`. -/
theorem optimizeFns_backward_N {wOpt wOrig : World F} {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hok0 : ProgInlineFuseOk enums fns 0 extra)
    (haux : SameAuxWorld wOpt wOrig)
    (hOptHas : WorldHasFns wOpt (optimizeFns fns profileRows))
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wOpt.prepare m a = wOrig.prepare m a)
    (hLibN : LibSelfContainedN wOrig) (hHelpN : HelpersSelfContainedN wOrig fns)
    (spec0 : U32WorldSpecBounded wOrig u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFnN wOpt d qnm args h r h') :
    EvalFnN wOrig (inlineFuseDepthBound u32D d) qnm args h r h' ∧
      ValOk enums h' h'.length rty r := by
  let p1 := inlineAndFoldOnce fns 0 profileRows
  let p2 := inlineAndFoldOnce p1.1 p1.2 profileRows
  let p3 := inlineAndFoldOnce p2.1 p2.2 profileRows
  have hoptEq : optimizeFns fns profileRows = p3.1.map (fun f => { f with body := postInlineBody' f.body }) := rfl
  rw [hoptEq] at hOptHas
  have hLib := hLibN.toLibSelfContained
  -- Round 1 properties in wOrig
  have hp1 := inlineAndFoldOnce_props (profileRows := profileRows) hok0 hOrigHas hOrigProv hLib spec0.toU32WorldSpec
  dsimp only at hp1
  obtain ⟨_, hrel1, hsigs1, hok1, _⟩ := hp1
  have hfix1 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p1.1 := fixedHelpers_mem_of_rel' hrel1
  -- Intermediate world w1
  let w1 := overlayPreserving wOrig fns p1.1
  have hHas1 : WorldHasFns w1 p1.1 := overlayPreserving_hasFns hok1.nodup hOrigHas
  have hProv1 : WorldProvidesFns w1 p1.1 := overlayPreserving_providesFns hok1.nodup hOrigProv
  have hLibN1 : LibSelfContainedN w1 := overlayPreserving_libSelfContainedN hLibN
  have spec1 : U32WorldSpecBounded w1 u32D := overlayPreserving_u32SpecBounded hok1.nodup spec0 hLibN hHelpN hfix1
  -- Round 2 properties in w1
  have hp2 := inlineAndFoldOnce_props (profileRows := profileRows) hok1 hHas1 hProv1 hLibN1.toLibSelfContained spec1.toU32WorldSpec
  dsimp only at hp2
  obtain ⟨_, hrel2, hsigs2, hok2, _⟩ := hp2
  have hfix2 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p2.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel' hrel2 f (hfix1 f hf hfix) hfix
  -- Intermediate world w2
  let w2 := overlayPreserving wOrig fns p2.1
  have hHas2 : WorldHasFns w2 p2.1 := overlayPreserving_hasFns hok2.nodup hOrigHas
  have hProv2 : WorldProvidesFns w2 p2.1 := overlayPreserving_providesFns hok2.nodup hOrigProv
  have hLibN2 : LibSelfContainedN w2 := overlayPreserving_libSelfContainedN hLibN
  have spec2 : U32WorldSpecBounded w2 u32D := overlayPreserving_u32SpecBounded hok2.nodup spec0 hLibN hHelpN hfix2
  -- Round 3 properties in w2
  have hp3 := inlineAndFoldOnce_props (profileRows := profileRows) hok2 hHas2 hProv2 hLibN2.toLibSelfContained spec2.toU32WorldSpec
  dsimp only at hp3
  obtain ⟨_, hrel3, hsigs3, hok3, _⟩ := hp3
  have hfix3 : ∀ f ∈ fns, IsFixedHelper f → f ∈ p3.1 :=
    fun f hf hfix => fixedHelpers_mem_of_rel' hrel3 f (hfix2 f hf hfix) hfix
  -- Intermediate world w3
  let w3 := overlayPreserving wOrig fns p3.1
  have hHas3 : WorldHasFns w3 p3.1 := overlayPreserving_hasFns hok3.nodup hOrigHas
  have hProv3 : WorldProvidesFns w3 p3.1 := overlayPreserving_providesFns hok3.nodup hOrigProv
  have hLibN3 : LibSelfContainedN w3 := overlayPreserving_libSelfContainedN hLibN
  have hLib3 : LibSelfContained w3 := hLibN3.toLibSelfContained
  have spec3 : U32WorldSpecBounded w3 u32D := overlayPreserving_u32SpecBounded hok3.nodup spec0 hLibN hHelpN hfix3
  -- Step 1 (post-inlining 5-stage map): wOpt → w3 (depth d ↦ d + u32D + 1)
  have hsig3 : fnSigsOfExt enums extra p3.1 qnm = some (ptys, rty) := by rw [hsigs3, hsigs2, hsigs1]; exact hsig
  have hWTopt : ProgWellTyped (fnSigsOfExt enums extra p3.1) enums (p3.1.map fun f => { f with body := postInlineBody' f.body }) := by
    intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    have ht0 := hok3.wellTyped f hf
    have ht1 : HasTy (fnSigsOfExt enums extra p3.1) enums f.params (simpExpr 32 [] [] [] f.body) f.result :=
      hasTy_simpExpr hok3.u32Sigs 32 [] [] []
        ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) ht0
    have ht2 : HasTy (fnSigsOfExt enums extra p3.1) enums f.params (flattenLets 4096 (simpExpr 32 [] [] [] f.body)) f.result :=
      hasTy_flattenLets 4096 ht1
    have ht3 : HasTy (fnSigsOfExt enums extra p3.1) enums f.params
        (simpExpr 32 [] [] [] (flattenLets 4096 (simpExpr 32 [] [] [] f.body))) f.result :=
      hasTy_simpExpr hok3.u32Sigs 32 [] [] []
        ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) ht2
    exact hasTy_foldConst_rewriteExpr hok3.u32Sigs ht3
  have hBodySim3 : ∀ f f', f ∈ p3.1 → f' ∈ (p3.1.map fun g => { g with body := postInlineBody' g.body }) →
      f'.name = f.name → f'.params = f.params → f'.result = f.result →
      ∀ D args1 h1 r1 h2, u32D + 1 ≤ D →
        List.Forall₂ (ValOk enums h1 h1.length) (f.params.map Prod.snd) args1 →
        EvalExprN w3 D [] ((f.params.map Prod.fst).zip args1) (qualifyExprF F f'.body) h1 r1 h2 →
        EvalExprN w3 (D + 0) [] ((f.params.map Prod.fst).zip args1) (qualifyExprF F f.body) h1 r1 h2 := by
    intro f f' hf hf' hnm _ _ D args1 h1 r1 h2 hD hargs1 evF
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hfg : g = f := by
      have h1' := find?_eq_of_nodup' hok3.nodup hf
      have h2' := find?_eq_of_nodup' hok3.nodup hg
      rw [hnm] at h2'; rw [h1', Option.some.injEq] at h2'; exact h2'.symm
    subst hfg
    let e1 := simpExpr 32 [] [] [] g.body
    let e2 := flattenLets 4096 e1
    let e3 := simpExpr 32 [] [] [] e2
    have henv1 := envOk_zip hargs1
    have ht0 := hok3.wellTyped g hg
    have ht1 : HasTy (fnSigsOfExt enums extra p3.1) enums g.params e1 g.result :=
      hasTy_simpExpr hok3.u32Sigs 32 [] [] []
        ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) ht0
    have ht2 : HasTy (fnSigsOfExt enums extra p3.1) enums g.params e2 g.result := hasTy_flattenLets 4096 ht1
    have ht3 : HasTy (fnSigsOfExt enums extra p3.1) enums g.params e3 g.result :=
      hasTy_simpExpr hok3.u32Sigs 32 [] [] []
        ⟨(fun _ h => by cases h), fun _ _ => rfl⟩
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) ht2
    have hlb3 : literalsBounded e3 = true :=
      literalsBounded_simpExpr 32 [] [] [] (literalsBounded_flattenLets 4096
        (literalsBounded_simpExpr 32 [] [] [] (hok3.litBounded g hg)))
    have hns3 : NoLetShadow (g.params.map Prod.fst) e3 :=
      noLetShadow_simpExpr 32 [] [] [] (noLetShadow_flattenLets 4096
        (noLetShadow_simpExpr 32 [] [] [] (hok3.noShadow g hg)))
    have hu32D : u32D < D := by omega
    have evRw := evalExprN_foldConstU32OfField_backward spec3 hu32D evF
    have ev3 := evalExprN_peephole_backward hok3.nodup hHas3 hProv3 hLib3 spec3 hu32D
      hok3.wellTyped hok3.u32Sigs hlb3 hns3 ht3 henv1 evRw
    have ev2 := evalExprN_simpExpr_empty_backward hok3.nodup hHas3 hProv3 hLib3 spec3 hu32D
      hok3.wellTyped hok3.u32Sigs 32 ht2 henv1 ev3
    have ev1 := evalExprN_flattenLets_backward 4096 ht1.isClean ev2
    exact evalExprN_simpExpr_empty_backward hok3.nodup hHas3 hProv3 hLib3 spec3 hu32D
      hok3.wellTyped hok3.u32Sigs 32 ht0 henv1 ev1
  have hrelOpt : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params ∧ f'.result = f.result)
      p3.1 (p3.1.map fun f => { f with body := postInlineBody' f.body }) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, rfl⟩)
  have ⟨evW3, _⟩ := world_transformBodies_typed_backward_N (u32D + 1) 0
    (haux.trans (sameAuxWorld_overlayPreserving wOrig fns p3.1).symm)
    hok3.nodup hrelOpt hOptHas hProv3
    (fun m a hm => (hNonProg m a hm).trans (overlayPreserving_prepare_nonProg wOrig fns p3.1 hm a).symm)
    hLibN3 spec3.toU32WorldSpec hWTopt hBodySim3 hsig3 hargs ev
  -- Step 2 (Round 3): w3 → w2
  have hsig2 : fnSigsOfExt enums extra p2.1 qnm = some (ptys, rty) := by rw [hsigs2, hsigs1]; exact hsig
  have ⟨evW2, _⟩ := inlineAndFoldOnce_backward_N hok2
    ((sameAuxWorld_overlayPreserving wOrig fns p3.1).trans (sameAuxWorld_overlayPreserving wOrig fns p2.1).symm)
    hHas3 hHas2 hProv2
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p3.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p2.1 hm a).symm)
    hLibN2 spec2 hsig2 hargs evW3
  -- Step 3 (Round 2): w2 → w1
  have hsig1 : fnSigsOfExt enums extra p1.1 qnm = some (ptys, rty) := by rw [hsigs1]; exact hsig
  have ⟨evW1, _⟩ := inlineAndFoldOnce_backward_N hok1
    ((sameAuxWorld_overlayPreserving wOrig fns p2.1).trans (sameAuxWorld_overlayPreserving wOrig fns p1.1).symm)
    hHas2 hHas1 hProv1
    (fun m a hm => (overlayPreserving_prepare_nonProg wOrig fns p2.1 hm a).trans
      (overlayPreserving_prepare_nonProg wOrig fns p1.1 hm a).symm)
    hLibN1 spec1 hsig1 hargs evW2
  -- Step 4 (Round 1): w1 → wOrig
  have hfinal := inlineAndFoldOnce_backward_N hok0
    (sameAuxWorld_overlayPreserving wOrig fns p1.1)
    hHas1 hOrigHas hOrigProv
    (fun m a hm => overlayPreserving_prepare_nonProg wOrig fns p1.1 hm a)
    hLibN spec0 hsig hargs evW1
  have hdEq : 2 * (2 * (2 * ((0 + 1) * d + (u32D + 1) + 0) + u32D + 2) + u32D + 2) + u32D + 2 =
      inlineFuseDepthBound u32D d := by
    unfold inlineFuseDepthBound; omega
  rw [hdEq] at hfinal
  exact hfinal

private theorem optimizeFns_nodup' {enums : List Aiur.Generic.EnumDecl}
    {fns : List Fn} {wOrig : World F} {profileRows : Std.HashMap String Nat}
    (hok0 : ProgInlineFuseOk enums fns 0 extra)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hLib : LibSelfContained wOrig) (hHelp : HelpersSelfContained wOrig fns)
    (spec0 : U32WorldSpec wOrig) :
    ((optimizeFns fns profileRows).map (·.name)).Nodup := by
  let p1 := inlineAndFoldOnce fns 0 profileRows
  let p2 := inlineAndFoldOnce p1.1 p1.2 profileRows
  let p3 := inlineAndFoldOnce p2.1 p2.2 profileRows
  have hp1 := inlineAndFoldOnce_props (profileRows := profileRows) hok0 hOrigHas hOrigProv hLib spec0
  dsimp only at hp1
  obtain ⟨_, hrel1, _, hok1, _⟩ := hp1
  have hp2 := inlineAndFoldOnce_props (profileRows := profileRows) hok1 (overlayPreserving_hasFns hok1.nodup hOrigHas)
    (overlayPreserving_providesFns hok1.nodup hOrigProv) (overlayPreserving_libSelfContained hLib)
    (overlayPreserving_u32Spec hok1.nodup spec0 hLib hHelp (fixedHelpers_mem_of_rel' hrel1))
  dsimp only at hp2
  obtain ⟨_, hrel2, _, hok2, _⟩ := hp2
  have hp3 := inlineAndFoldOnce_props (profileRows := profileRows) hok2 (overlayPreserving_hasFns hok2.nodup hOrigHas)
    (overlayPreserving_providesFns hok2.nodup hOrigProv) (overlayPreserving_libSelfContained hLib)
    (overlayPreserving_u32Spec hok2.nodup spec0 hLib hHelp
      (fun f hf hfix => fixedHelpers_mem_of_rel' hrel2 f (fixedHelpers_mem_of_rel' hrel1 f hf hfix) hfix))
  dsimp only at hp3
  obtain ⟨_, _, _, hok3, _⟩ := hp3
  unfold optimizeFns
  dsimp only
  rw [List.map_map]
  exact hok3.nodup

/-- **Depth-Bounded Full `InlineFuse` Backward Simulation (`H4` / `R1-1`):**
any `EvalFnN wPruned d` in the fused & pruned world lifts to `EvalFnN wOrig (inlineFuseDepthBound u32D d)`
with identical arguments, return value, and heap. -/
theorem inlineFuse_backward_N {wPruned wOrig : World F} {enums : List Aiur.Generic.EnumDecl}
    {roots : List String} {fns : List Fn} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hok0 : ProgInlineFuseOk enums fns 0 extra)
    (haux : SameAuxWorld wPruned wOrig)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots (optimizeFns fns profileRows)))
    (hOnlyPruned : ∀ f ∈ optimizeFns fns profileRows, f ∉ pruneUnreachable roots (optimizeFns fns profileRows) →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wPruned.prepare m a = wOrig.prepare m a)
    (hLibN : LibSelfContainedN wOrig) (hHelpN : HelpersSelfContainedN wOrig fns)
    (spec0 : U32WorldSpecBounded wOrig u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hsig : fnSigsOfExt enums extra fns qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk enums h h.length) ptys args)
    (ev : EvalFnN wPruned d qnm args h r h') :
    EvalFnN wOrig (inlineFuseDepthBound u32D d) qnm args h r h' ∧
      ValOk enums h' h'.length rty r := by
  have hndOpt := optimizeFns_nodup' (profileRows := profileRows) hok0 hOrigHas hOrigProv
    hLibN.toLibSelfContained hHelpN.toHelpersSelfContained spec0.toU32WorldSpec
  have evOpt : EvalFnN (overlayWorld wPruned (optimizeFns fns profileRows)) d qnm args h r h' :=
    pruneUnreachable_overlay_backward_N hndOpt hPrunedHas hOnlyPruned ev
  exact optimizeFns_backward_N hok0
    ((sameAuxWorld_overlayWorld wPruned (optimizeFns fns profileRows)).trans haux)
    (overlayWorld_hasFns wPruned hndOpt)
    hOrigHas hOrigProv
    (fun m a hm => (overlayWorld_prepare_nonProg wPruned (optimizeFns fns profileRows) hm a).trans (hNonProg m a hm))
    hLibN hHelpN spec0 hsig hargs evOpt

/-- **Depth-Bounded Entrypoint Specialization (`inlineFuse_entry_backward_N`):**
for any `Field`-only entrypoint `f ∈ fns`, lifts `EvalFnN wPruned d` straight to
`EvalFnN wOrig (inlineFuseDepthBound u32D d)`. -/
theorem inlineFuse_entry_backward_N {wPruned wOrig : World F} {enums : List Aiur.Generic.EnumDecl}
    {roots : List String} {fns : List Fn} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hok0 : ProgInlineFuseOk enums fns 0 extra)
    (haux : SameAuxWorld wPruned wOrig)
    (hPrunedHas : WorldHasFns wPruned (pruneUnreachable roots (optimizeFns fns profileRows)))
    (hOnlyPruned : ∀ f ∈ optimizeFns fns profileRows, f ∉ pruneUnreachable roots (optimizeFns fns profileRows) →
      ∀ args res, wPruned.prepare (qualified f.name) args ≠ .ok res)
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hNonProg : ∀ m a, isProgQName m = false → wPruned.prepare m a = wOrig.prepare m a)
    (hLibN : LibSelfContainedN wOrig) (hHelpN : HelpersSelfContainedN wOrig fns)
    (spec0 : U32WorldSpecBounded wOrig u32D)
    {f : Fn} (hf : f ∈ fns) (hfo : ∀ p ∈ f.params, isFieldOnlyTy p.2 = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalFnN wPruned d (qualified f.name) args h r h') :
    EvalFnN wOrig (inlineFuseDepthBound u32D d) (qualified f.name) args h r h' := by
  have hsig : fnSigsOfExt enums extra fns (qualified f.name) = some (f.params.map Prod.snd, f.result) := by
    unfold fnSigsOfExt; rw [find?_eq_of_nodup' hok0.nodup hf]
  have hargs : List.Forall₂ (ValOk enums h h.length) (f.params.map Prod.snd) args := by
    refine List.forall₂_iff_get.mpr ⟨by simp [hlen], fun i hi1 hi2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact ValOk_of_isFieldOnlyTy args[i] (hfo f.params[i] (List.getElem_mem _))
  exact (inlineFuse_backward_N hok0 haux hPrunedHas hOnlyPruned hOrigHas hOrigProv
    hNonProg hLibN hHelpN spec0 hsig hargs ev).1

end ExtraSigsBridge

/-- **Depth-Bounded Driver Bridge (`inlineFuse_driver_backward_bounded`):**
connects `checkInlineFuseDriver sPruned roots lpOrig = true` to `inlineFuse_backward_N`,
preserving call depth (`d ↦ inlineFuseDepthBound u32D d`). -/
theorem inlineFuse_driver_backward_bounded {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriver sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpecBounded (unfusedWorld sPruned.world lpOrig.program.functions) u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hsig : fnSigsOf lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFnN sPruned.world d qnm args h r h') :
    EvalFnN (unfusedWorld sPruned.world lpOrig.program.functions)
      (inlineFuseDepthBound u32D d) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r := by
  obtain ⟨hchk, _, hpruned, honly, hndCalls, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriver hdrv
  have hok0 := checkInlineFuseSideCond_sound hchk
  have evClean : EvalFnN (stripBogusProgDollar sPruned.world) d qnm args h r h' :=
    evalFnN_to_stripBogusProgDollar hndCalls hng hmaps hqnd ev
  exact inlineFuse_backward_N
    (wPruned := stripBogusProgDollar sPruned.world)
    (wOrig := unfusedWorld sPruned.world lpOrig.program.functions)
    hok0
    ((sameAuxWorld_stripBogusProgDollar sPruned.world).trans
      (sameAuxWorld_unfusedWorld sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollar_worldHasFns sPruned.world (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned honly)
    (overlayWorld_hasFns (stripProgWorld sPruned.world) hok0.nodup)
    (overlayWorld_providesFns (stripProgWorld sPruned.world) hok0.nodup)
    (fun m a hm => stripBogusProgDollar_prepare_nonProg sPruned.world lpOrig.program.functions hm a)
    (libSelfContainedN_unfusedWorld hlib lpOrig.program.functions)
    (helpersSelfContainedN_unfusedWorld hlib hok0.nodup hhelp)
    spec0 hsig hargs evClean

/-- **Depth-Bounded Driver Entrypoint Bridge (`inlineFuse_driver_entry_backward_bounded`):**
for any `Field`-only entrypoint `f ∈ lpOrig.program.functions`, lifts `EvalFnN sPruned.world d`
straight into `EvalFnN (unfusedWorld sPruned.world lpOrig.program.functions) (inlineFuseDepthBound u32D d)`. -/
theorem inlineFuse_driver_entry_backward_bounded {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriver sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpecBounded (unfusedWorld sPruned.world lpOrig.program.functions) u32D)
    {f : Fn} (hf : f ∈ lpOrig.program.functions)
    (hfo : ∀ p ∈ f.params, isFieldOnlyTy p.2 = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalFnN sPruned.world d (qualified f.name) args h r h') :
    EvalFnN (unfusedWorld sPruned.world lpOrig.program.functions)
      (inlineFuseDepthBound u32D d) (qualified f.name) args h r h' := by
  obtain ⟨hchk, _, hpruned, honly, hndCalls, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriver hdrv
  have hok0 := checkInlineFuseSideCond_sound hchk
  have evClean : EvalFnN (stripBogusProgDollar sPruned.world) d (qualified f.name) args h r h' :=
    evalFnN_to_stripBogusProgDollar hndCalls hng hmaps (head?_ne_dollar_of_qualified f.name) ev
  exact inlineFuse_entry_backward_N
    (wPruned := stripBogusProgDollar sPruned.world)
    (wOrig := unfusedWorld sPruned.world lpOrig.program.functions)
    hok0
    ((sameAuxWorld_stripBogusProgDollar sPruned.world).trans
      (sameAuxWorld_unfusedWorld sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollar_worldHasFns sPruned.world (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned honly)
    (overlayWorld_hasFns (stripProgWorld sPruned.world) hok0.nodup)
    (overlayWorld_providesFns (stripProgWorld sPruned.world) hok0.nodup)
    (fun m a hm => stripBogusProgDollar_prepare_nonProg sPruned.world lpOrig.program.functions hm a)
    (libSelfContainedN_unfusedWorld hlib lpOrig.program.functions)
    (helpersSelfContainedN_unfusedWorld hlib hok0.nodup hhelp)
    spec0 hf hfo hlen evClean

private theorem unpack_checkInlineFuseDriverExcept {skip : List String} {sPruned : Generic.Source F}
    {roots : List String} {lpOrig : LoweredProgram} {profileRows : Std.HashMap String Nat}
    (h : checkInlineFuseDriverExcept skip sPruned roots lpOrig profileRows = true) :
    skip.all (fun nm => !isProgQName nm) = true ∧
    checkInlineFuseSideCond lpOrig.program.enums lpOrig.program.functions = true ∧
    checkTypedTier sPruned lpOrig.tier = true ∧
    checkPrunedFunctions sPruned roots lpOrig.program.functions profileRows = true ∧
    checkOnlyPruned sPruned roots lpOrig.program.functions profileRows = true ∧
    checkNoDollarCalls sPruned = true ∧
    checkNoCallsTo skip sPruned = true ∧
    checkProgNonGeneric sPruned = true ∧
    checkNoDollarMaps sPruned = true ∧
    checkLibNoProgCallsExcept skip sPruned = true ∧
    checkHelpersSelfContained lpOrig.program.functions = true := by
  unfold checkInlineFuseDriverExcept at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Depth-Bounded Driver Bridge with Wrapper Exemption (`A1-7` + `H4`):**
same as `inlineFuse_driver_backward_bounded`, exempting outer non-`"Prog::"` wrappers listed
in `skip` (e.g. `skip := ["IxVM::verify_claim"]`). -/
theorem inlineFuse_driver_backward_except_bounded {skip : List String}
    {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriverExcept skip sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpecBounded (unfusedWorldExcept skip sPruned.world lpOrig.program.functions) u32D)
    {qnm : String} {ptys : List Lower.Ty} {rty : Lower.Ty}
    (hqnd : qnm.toList.head? ≠ some '$')
    (hqns : skip.contains qnm = false)
    (hsig : fnSigsOf lpOrig.program.functions qnm = some (ptys, rty))
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hargs : List.Forall₂ (ValOk lpOrig.program.enums h h.length) ptys args)
    (ev : EvalFnN sPruned.world d qnm args h r h') :
    EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
      (inlineFuseDepthBound u32D d) qnm args h r h' ∧
      ValOk lpOrig.program.enums h' h'.length rty r := by
  obtain ⟨hskipNP, hchk, _, hpruned, honly, hndCalls, hnoSkip, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriverExcept hdrv
  have hok0 := checkInlineFuseSideCond_sound hchk
  have evClean : EvalFnN (stripBogusProgDollarAndSkip skip sPruned.world) d qnm args h r h' :=
    evalFnN_to_stripBogusProgDollarAndSkip hndCalls hnoSkip hng hmaps hqnd hqns ev
  exact inlineFuse_backward_N
    (wPruned := stripBogusProgDollarAndSkip skip sPruned.world)
    (wOrig := unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
    hok0
    ((sameAuxWorld_stripBogusProgDollarAndSkip skip sPruned.world).trans
      (sameAuxWorld_unfusedWorldExcept skip sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollarAndSkip_worldHasFns sPruned.world hskipNP
      (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned_skip hskipNP honly)
    (overlayWorld_hasFns (stripProgAndSkipWorld skip sPruned.world) hok0.nodup)
    (overlayWorld_providesFns (stripProgAndSkipWorld skip sPruned.world) hok0.nodup)
    (fun m a hm => stripBogusProgDollarAndSkip_prepare_nonProg skip sPruned.world lpOrig.program.functions hm a)
    (libSelfContainedN_unfusedWorldExcept hlib lpOrig.program.functions)
    (helpersSelfContainedN_unfusedWorldExcept hlib hok0.nodup hhelp)
    spec0 hsig hargs evClean

/-- **Depth-Bounded Driver Entrypoint Bridge with Wrapper Exemption (`A1-7` + `H4`):**
for any `Field`-only entrypoint `f ∈ lpOrig.program.functions`, lifts `EvalFnN sPruned.world d`
straight into `EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions) (inlineFuseDepthBound u32D d)`. -/
theorem inlineFuse_driver_entry_backward_except_bounded {skip : List String}
    {sPruned : Generic.Source F} {roots : List String}
    {lpOrig : LoweredProgram} {u32D d : Nat} {profileRows : Std.HashMap String Nat}
    (hdrv : checkInlineFuseDriverExcept skip sPruned roots lpOrig profileRows = true)
    (spec0 : U32WorldSpecBounded (unfusedWorldExcept skip sPruned.world lpOrig.program.functions) u32D)
    {f : Fn} (hf : f ∈ lpOrig.program.functions)
    (hfo : ∀ p ∈ f.params, isFieldOnlyTy p.2 = true)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalFnN sPruned.world d (qualified f.name) args h r h') :
    EvalFnN (unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
      (inlineFuseDepthBound u32D d) (qualified f.name) args h r h' := by
  obtain ⟨hskipNP, hchk, _, hpruned, honly, hndCalls, hnoSkip, hng, hmaps, hlib, hhelp⟩ :=
    unpack_checkInlineFuseDriverExcept hdrv
  have hok0 := checkInlineFuseSideCond_sound hchk
  have hns : skip.contains (qualified f.name) = false := by
    cases hc : skip.contains (qualified f.name) with
    | false => rfl
    | true =>
      have hm := List.contains_iff_mem.mp hc
      have h1 := List.all_eq_true.mp hskipNP (qualified f.name) hm
      rw [isProgQName_qualified] at h1
      cases h1
  have evClean : EvalFnN (stripBogusProgDollarAndSkip skip sPruned.world) d (qualified f.name) args h r h' :=
    evalFnN_to_stripBogusProgDollarAndSkip hndCalls hnoSkip hng hmaps
      (head?_ne_dollar_of_qualified f.name) hns ev
  exact inlineFuse_entry_backward_N
    (wPruned := stripBogusProgDollarAndSkip skip sPruned.world)
    (wOrig := unfusedWorldExcept skip sPruned.world lpOrig.program.functions)
    hok0
    ((sameAuxWorld_stripBogusProgDollarAndSkip skip sPruned.world).trans
      (sameAuxWorld_unfusedWorldExcept skip sPruned.world lpOrig.program.functions).symm)
    (stripBogusProgDollarAndSkip_worldHasFns sPruned.world hskipNP
      (worldHasFns_of_checkPrunedFunctions hpruned))
    (onlyPruned_of_checkOnlyPruned_skip hskipNP honly)
    (overlayWorld_hasFns (stripProgAndSkipWorld skip sPruned.world) hok0.nodup)
    (overlayWorld_providesFns (stripProgAndSkipWorld skip sPruned.world) hok0.nodup)
    (fun m a hm => stripBogusProgDollarAndSkip_prepare_nonProg skip sPruned.world lpOrig.program.functions hm a)
    (libSelfContainedN_unfusedWorldExcept hlib lpOrig.program.functions)
    (helpersSelfContainedN_unfusedWorldExcept hlib hok0.nodup hhelp)
    spec0 hf hfo hlen evClean

end BoundedInlineFuse

/-! ## Section 6: Constructive `U32WorldSpecBounded` Builders & Non-Vacuity (`S4-05`)

Constructs `U32WorldSpecBounded` at the concrete constant call depth `u32SpecDepth = 16`
directly from computable source checks (`checkU32WorldSpec` on real `Aiur.Generic.Source F`,
plus `unfusedWorld` / `unfusedWorldExcept` variants), and establishes compile-time
non-vacuity on a real concrete `Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F`
with strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/

section U32WorldSpecConstructive

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Part 6A: Concrete Depth Bound & Computable Checkers -/

/-- Uniform concrete call-depth bound covering all 11 constructive `U32WorldSpecBounded`
forward builders (`u32_shr`/`u32_shl` require depth 12; all library builders ≤ 4). -/
def u32SpecDepth : Nat := 16

/-- Core Aiur type of `UInt32::U32 = [Field; 4]`. -/
def u32CoreTy : Aiur.Ty := .tuple [.field, .field, .field, .field]

/-- Expected elaborated body of `UInt32::expand(word)`. -/
def u32ExpandBody : Aiur.Generic.Expr F :=
  .call "UInt32::from_field" (some []) [.var "word"]

/-- Expected elaborated body of `UInt32::compact_from_field(value)`. -/
def u32CompactFromFieldBody : Aiur.Generic.Expr F :=
  .letValue .wildcard (.call "UInt32::from_field" (some []) [.var "value"]) (.var "value")

/-- Computable typed function check on a prepared `Generic.Source F`: verifies non-generic
status, exact core parameter names & types, and exact elaborated body. -/
def checkFnTyped (s : Generic.Source F) (nm : String)
    (params : List (String × Aiur.Ty)) (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? nm with
  | some f =>
    f.typeParams.isEmpty &&
    (f.params.map (fun p => (p.1, (p.2.subst []).toCore)) == params) &&
    (f.body == body)
  | none => false

omit [Field F] in
theorem worldHasFn_of_checkFnTyped {s : Generic.Source F} {nm : String}
    {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F}
    (hnoDollar : nm.toList.head? ≠ some '$')
    (h : checkFnTyped s nm params body = true) :
    WorldHasFn s.world nm (params.map Prod.fst) body := by
  unfold checkFnTyped at h
  cases hf : s.program.findFunction? nm with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    have hw := worldHasFn_of_findFunction? s hnoDollar hf h.1.1
    have hnames : f.params.map Prod.fst = params.map Prod.fst := by
      have := congrArg (List.map Prod.fst) h.1.2
      simpa [List.map_map, Function.comp_def] using this
    rw [hnames, h.2] at hw
    exact hw

omit [Field F] in
theorem worldProvidesFnTyped_of_checkFnTyped {s : Generic.Source F} {nm : String}
    {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F}
    (hnoDollar : nm.toList.head? ≠ some '$')
    (hef : params.all (fun p => isEnumFreeCoreTy p.2) = true)
    (h : checkFnTyped s nm params body = true) :
    WorldProvidesFnTyped s.world nm params body := by
  unfold checkFnTyped at h
  cases hf : s.program.findFunction? nm with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    have hef' : ∀ p ∈ f.params, isEnumFreeCoreTy (p.2.subst []).toCore = true := by
      intro p hp
      have hmem : (p.1, (p.2.subst []).toCore) ∈ params := by
        rw [← h.1.2]
        exact List.mem_map.mpr ⟨p, hp, rfl⟩
      exact List.all_eq_true.mp hef _ hmem
    have hw := worldProvidesFnTyped_of_findFunction s hnoDollar hf h.1.1 hef'
    rw [h.1.2, h.2] at hw
    exact hw

/-- Expected 65,536-row `pair_inputs` domain pairs `(a, b)` for `a, b < 256`. -/
def u8PairDomain : List (Nat × Nat) :=
  (List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)

/-- Computable check for the two split-XOR static maps & tables (`raw_xor_split4`,
`raw_xor_split7`, `pair_xor_parts4`, `pair_xor_parts7`) needed for `xor_rotr12` / `xor_rotr7`. -/
def checkU32ExtraTables (s : Generic.Source F) : Bool :=
  checkNoFunction s "UInt8::raw_xor_split4" &&
  checkNoFunction s "UInt8::raw_xor_split7" &&
  checkMap s "UInt8::raw_xor_split4" "UInt8::pair_inputs" "UInt8::pair_xor_parts4" &&
  checkMap s "UInt8::raw_xor_split7" "UInt8::pair_inputs" "UInt8::pair_xor_parts7" &&
  checkTable s "UInt8::pair_xor_parts4"
    (u8PairDomain.map fun (a, b) =>
      .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
              .field (((Nat.xor a b % 16) * 16 : Nat) : F)]) &&
  checkTable s "UInt8::pair_xor_parts7"
    (u8PairDomain.map fun (a, b) =>
      .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
              .field (((Nat.xor a b % 128) * 2 : Nat) : F)])

/-- Computable typed check for the 17 `UInt8`/`UInt32` library functions whose exact
parameter core types and bodies are required by `U32WorldSpecBounded`. -/
def checkU32LibTyped (s : Generic.Source F) : Bool :=
  checkFnTyped s "UInt8::to_field" [("byte", .field)] u8ToFieldExpr &&
  checkFnTyped s "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr &&
  checkFnTyped s "UInt8::raw_or" [("a", .field), ("b", .field)] u8RawOrExpr &&
  checkFnTyped s "UInt8::or" [("a", .field), ("b", .field)] u8OrExpr &&
  checkFnTyped s "UInt8::xor" [("a", .field), ("b", .field)] u8XorExpr &&
  checkFnTyped s "UInt32::to_bytes" [("word", u32CoreTy)] u32ToBytesBody &&
  checkFnTyped s "UInt32::compact_field" [("word", .field)] u32CompactFieldBody &&
  checkFnTyped s "UInt32::compact" [("word", u32CoreTy)] u32CompactBody &&
  checkFnTyped s "UInt32::from_fields" [("raw", u32CoreTy)] u32FromFieldsBody &&
  checkFnTyped s "UInt32::from_field" [("value", .field)] u32FromFieldBody &&
  checkFnTyped s "UInt32::add" [("a", u32CoreTy), ("b", u32CoreTy)] u32AddBody &&
  checkFnTyped s "UInt32::sub_borrow" [("a", .field), ("b", .field)] u32SubBorrowBody &&
  checkFnTyped s "UInt32::sub" [("a", u32CoreTy), ("b", u32CoreTy)] u32SubBody &&
  checkFnTyped s "UInt32::xor" [("a", u32CoreTy), ("b", u32CoreTy)] (u32BitwiseBody "UInt8::xor") &&
  checkFnTyped s "UInt32::or" [("a", u32CoreTy), ("b", u32CoreTy)] (u32BitwiseBody "UInt8::or") &&
  checkFnTyped s "UInt32::expand" [("word", .field)] u32ExpandBody &&
  checkFnTyped s "UInt32::compact_from_field" [("value", .field)] u32CompactFromFieldBody

/-- Computable typed check for the 12 `Prog::` arithmetic & `UInt32` helper functions
in `s.program` (with `usePair := true`). -/
def checkU32ProgHelpers (s : Generic.Source F) : Bool :=
  checkFnTyped s (qualified "check_u24") [("x", .field)] (qualifyExprF F (checkU24Fn true).body) &&
  checkFnTyped s (qualified "check_u56") [("x", .field)] (qualifyExprF F (checkU56Fn true).body) &&
  checkFnTyped s (qualified "split_32_24") [("x", .field)] (qualifyExprF F (split32_24Fn true).body) &&
  checkFnTyped s (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
    (qualifyExprF F (subBorrow56Fn true).body) &&
  checkFnTyped s (qualified "mul_56") [("x", .field), ("y", .field)] (qualifyExprF F mul56Fn.body) &&
  checkFnTyped s (qualified "divmod_56") [("x", .field), ("y", .field)] (qualifyExprF F divmod56Fn.body) &&
  checkFnTyped s (qualified "pow_56_loop") [("base", .field), ("exp", .field), ("acc", .field)]
    (qualifyExprF F pow56LoopFn.body) &&
  checkFnTyped s (qualified "pow_56") [("base", .field), ("exp", .field)] (qualifyExprF F pow56Fn.body) &&
  checkFnTyped s (qualified "u32_mul") [("a", u32CoreTy), ("b", u32CoreTy)] (qualifyExprF F u32MulFn.body) &&
  checkFnTyped s (qualified "u32_of_field") [("x", .field)] (qualifyExprF F u32OfFieldFn.body) &&
  checkFnTyped s (qualified "u32_shr") [("a", u32CoreTy), ("b", u32CoreTy)] (qualifyExprF F u32ShrFn.body) &&
  checkFnTyped s (qualified "u32_shl") [("a", u32CoreTy), ("b", u32CoreTy)] (qualifyExprF F u32ShlFn.body)

/-- Complete computable check on a prepared `Generic.Source F` guaranteeing
`U32WorldSpecBounded s.world u32SpecDepth` under `FieldCompatible64 F`. -/
def checkU32WorldSpec (s : Generic.Source F) : Bool :=
  checkTypedTier s .u32 &&
  checkU32ExtraTables s &&
  checkU32LibTyped s &&
  checkU32ProgHelpers s

/-- Check that a lowered function list `fns` contains an exact definition matching `h`. -/
def checkHelperFnInList (fns : List Fn) (h : Fn) : Bool :=
  match fns.find? (fun g => g.name == h.name) with
  | some g => (g.params.map Prod.fst == h.params.map Prod.fst) && (g.body == h.body)
  | none => false

/-- Computable check that `fns` contains all 12 `Prog::` arithmetic & `UInt32` helpers
with exact bodies (used to construct `U32WorldSpecBounded` on `unfusedWorld s.world fns`). -/
def checkU32HelpersInFns (fns : List Fn) : Bool :=
  checkHelperFnInList fns (checkU24Fn true) &&
  checkHelperFnInList fns (checkU56Fn true) &&
  checkHelperFnInList fns (split32_24Fn true) &&
  checkHelperFnInList fns (subBorrow56Fn true) &&
  checkHelperFnInList fns mul56Fn &&
  checkHelperFnInList fns divmod56Fn &&
  checkHelperFnInList fns pow56LoopFn &&
  checkHelperFnInList fns pow56Fn &&
  checkHelperFnInList fns u32MulFn &&
  checkHelperFnInList fns u32OfFieldFn &&
  checkHelperFnInList fns u32ShrFn &&
  checkHelperFnInList fns u32ShlFn

/-! ### Part 6B: Hint Typing & Forward/Backward Static Map Lemmas -/

omit [Field F] in
theorem source_typed_array4 (s : Generic.Source F) (b0 b1 b2 b3 : F) :
    s.world.typed ((Aiur.Generic.Ty.array .field 4).subst []).toCore
      (.tuple [.field b0, .field b1, .field b2, .field b3]) = true := by
  simp [Generic.Source.world, sourceWorld, Generic.hasType, Generic.wellFormed,
    Aiur.Generic.Ty.toCore, Value.type]

omit [Field F] in
theorem source_typed_array8 (s : Generic.Source F) (b0 b1 b2 b3 b4 b5 b6 b7 : F) :
    s.world.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore
      (.tuple [.field b0, .field b1, .field b2, .field b3,
               .field b4, .field b5, .field b6, .field b7]) = true := by
  simp [Generic.Source.world, sourceWorld, Generic.hasType, Generic.wellFormed,
    Aiur.Generic.Ty.toCore, Value.type]

omit [Field F] in
theorem source_typed_tuple2 (s : Generic.Source F) (a b : F) :
    s.world.typed ((Aiur.Generic.Ty.tuple [.field, .field]).subst []).toCore
      (.tuple [.field a, .field b]) = true := by
  simp [Generic.Source.world, sourceWorld, Generic.hasType, Generic.wellFormed,
    Aiur.Generic.Ty.toCore, Value.type]

private theorem mem_u8PairDomain {a b : Nat} (ha : a < 256) (hb : b < 256) :
    (a, b) ∈ u8PairDomain := by
  simp only [u8PairDomain, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨a, ha, b, hb, rfl⟩

private theorem mem_zip_map_iff' {α β γ : Type*} {xs : List α} {f : α → β} {g : α → γ}
    {p : β × γ} : p ∈ (xs.map f).zip (xs.map g) ↔ ∃ x ∈ xs, f x = p.1 ∧ g x = p.2 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, hx, h1, h2⟩)
      · exact ⟨a, Or.inl rfl, rfl, rfl⟩
      · exact ⟨x, Or.inr hx, h1, h2⟩
    · rintro ⟨x, rfl | hx, h1, h2⟩
      · left; cases p; simp_all
      · exact Or.inr ⟨x, hx, h1, h2⟩

/-- Forward `prepare` for `UInt8::range_pair(a, b)` (`a, b < 256`) from `U8TablesMatch s`. -/
theorem prepare_u8_range_pair_source {s : Generic.Source F} (tables : U8TablesMatch s)
    {a b : Nat} (ha : a < 256) (hb : b < 256) :
    s.world.prepare "UInt8::range_pair" [.field (a : F), .field (b : F)] =
      .ok ([], [], .tuple []) := by
  obtain ⟨m, hm, hmIn, hmOut⟩ := tables.map_range_pair
  obtain ⟨tIn, htIn, htInRows⟩ := tables.tbl_pair_inputs
  obtain ⟨tOut, htOut, htOutRows⟩ := tables.tbl_pair_units
  have hmemMap : m ∈ s.tables.maps := List.mem_of_find?_eq_some hm
  have hnameMap : m.name = "UInt8::range_pair" := by simpa using List.find?_some hm
  let entry : MapEntry F := ⟨[.field (a : F), .field (b : F)], .tuple []⟩
  have hrow : entry ∈ s.tables.mapEntries m := by
    rw [Aiur.mapEntry_mem_iff]
    simp only [Aiur.Program.mapRows, hmIn, hmOut, htIn, htOut, htInRows, htOutRows]
    exact mem_zip_map_iff'.mpr ⟨(a, b), mem_u8PairDomain ha hb, rfl, rfl⟩
  have hlook := Aiur.lookupMap_of_entry (A := Nat) s.tablesChecked hmemMap hrow
  rw [hnameMap] at hlook
  have hlook' : lookupMap s.tables "UInt8::range_pair"
      ([.field (a : F), .field (b : F)] : List (SourceValue F)) =
      .ok (.tuple []) := by
    simpa [entry, Constant.toValue, Value.mapAddress] using hlook
  simp [Generic.Source.world, sourceWorld, tables.noFn_range_pair, hlook',
    Generic.constantExpr, bind, Except.bind, pure, Except.pure]

/-- Forward depth-0 derivation of `UInt8::range_pair(a, b)` for `a, b < 256` from
`U8TablesMatch s` and `s.tablesChecked`. -/
theorem evalFnN_u8_range_pair_source {s : Generic.Source F} (tables : U8TablesMatch s)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN s.world 0 "UInt8::range_pair" [.field (a : F), .field (b : F)] h (.tuple []) h :=
  .intro (prepare_u8_range_pair_source tables ha hb) (.tuple .nil)

/-- Forward `prepare` for `UInt8::raw_xor(a, b)` (`a, b < 256`) from `U8TablesMatch s`. -/
theorem prepare_u8_raw_xor_source {s : Generic.Source F} (tables : U8TablesMatch s)
    {a b : Nat} (ha : a < 256) (hb : b < 256) :
    s.world.prepare "UInt8::raw_xor" [.field (a : F), .field (b : F)] =
      .ok ([], [], .literal ((Nat.xor a b : Nat) : F)) := by
  obtain ⟨m, hm, hmIn, hmOut⟩ := tables.map_raw_xor
  obtain ⟨tIn, htIn, htInRows⟩ := tables.tbl_pair_inputs
  obtain ⟨tOut, htOut, htOutRows⟩ := tables.tbl_pair_xors
  have hmemMap : m ∈ s.tables.maps := List.mem_of_find?_eq_some hm
  have hnameMap : m.name = "UInt8::raw_xor" := by simpa using List.find?_some hm
  let entry : MapEntry F := ⟨[.field (a : F), .field (b : F)], .field ((Nat.xor a b : Nat) : F)⟩
  have hrow : entry ∈ s.tables.mapEntries m := by
    rw [Aiur.mapEntry_mem_iff]
    simp only [Aiur.Program.mapRows, hmIn, hmOut, htIn, htOut, htInRows, htOutRows]
    exact mem_zip_map_iff'.mpr ⟨(a, b), mem_u8PairDomain ha hb, rfl, rfl⟩
  have hlook := Aiur.lookupMap_of_entry (A := Nat) s.tablesChecked hmemMap hrow
  rw [hnameMap] at hlook
  have hlook' : lookupMap s.tables "UInt8::raw_xor"
      ([.field (a : F), .field (b : F)] : List (SourceValue F)) =
      .ok (.field ((Nat.xor a b : Nat) : F)) := by
    simpa [entry, Constant.toValue, Value.mapAddress] using hlook
  simp [Generic.Source.world, sourceWorld, tables.noFn_raw_xor, hlook',
    Generic.constantExpr, bind, Except.bind, pure, Except.pure]

/-- Forward depth-0 derivation of `UInt8::raw_xor(a, b)` for `a, b < 256` from
`U8TablesMatch s` and `s.tablesChecked`. -/
theorem evalFnN_u8_raw_xor_source {s : Generic.Source F} (tables : U8TablesMatch s)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN s.world 0 "UInt8::raw_xor" [.field (a : F), .field (b : F)] h
      (.field ((Nat.xor a b : Nat) : F)) h :=
  .intro (prepare_u8_raw_xor_source tables ha hb) .literal

omit [Field F] [DecidableEq F] in
private theorem isPlainExpr_constantExpr' :
    ∀ (c : Constant F), isPlainExpr (Generic.constantExpr c) = true
  | .field _ => by simp [Generic.constantExpr, isPlainExpr]
  | .tuple xs => by
    simp only [Generic.constantExpr, isPlainExpr, Lower.isPlainList_iff, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    have : sizeOf y < sizeOf (Value.tuple xs) := by
      have := List.sizeOf_lt_of_mem hy
      simp [Value.tuple.sizeOf_spec]; omega
    exact isPlainExpr_constantExpr' y
  | .construct n ctor xs => by
    simp only [Generic.constantExpr, isPlainExpr, Lower.isPlainList_iff, List.mem_map]
    rintro _ ⟨y, hy, rfl⟩
    have : sizeOf y < sizeOf (Value.construct n ctor xs) := by
      have := List.sizeOf_lt_of_mem hy
      simp [Value.construct.sizeOf_spec]; omega
    exact isPlainExpr_constantExpr' y
  | .ptr _ a => Empty.elim a
termination_by c => sizeOf c

/-- Backward soundness of `UInt8::raw_xor_split4` from `U8TablesMatch` and `checkU32ExtraTables`. -/
theorem eval_u8_raw_xor_split4_source (fc : FieldCompatible64 F) {s : Generic.Source F}
    (tables : U8TablesMatch s) (hextra : checkU32ExtraTables s = true)
    {a b : Nat} (ha : a < 256) (hb : b < 256) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world "UInt8::raw_xor_split4" [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ r = .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                         .field (((Nat.xor a b % 16) * 16 : Nat) : F)] := by
  simp only [checkU32ExtraTables, Bool.and_eq_true, and_assoc] at hextra
  obtain ⟨hNo4, _, hMap4, _, hTbl4, _⟩ := hextra
  have hNoFn := checkNoFunction_sound hNo4
  obtain ⟨m, hm, hmIn, hmOut⟩ := checkMap_sound hMap4
  obtain ⟨tIn, htIn, htInRows⟩ := tables.tbl_pair_inputs
  obtain ⟨tOut, htOut, htOutRows⟩ := checkTable_sound hTbl4
  cases ev with
  | intro prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn, bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_xor_split4"
        ([.field (a : F), .field (b : F)] : List (SourceValue F)) with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hmIn, hmOut, htIn, htOut, htInRows, htOutRows] at hmem
      obtain ⟨⟨a', b'⟩, hab', hkeq, hreq⟩ := mem_zip_map_iff'.mp hmem
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hab'
      obtain ⟨a'', ha'', b'', hb'', hpair⟩ := hab'
      cases hpair
      subst hkeq hreq
      have hv := Aiur.Value.toConstant_spec hkey
      simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
        List.cons.injEq, Value.field.injEq, and_true] at hv
      have haEq : a' = a :=
        fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hv.1
      have hbEq : b' = b :=
        fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hv.2
      subst haEq hbEq
      simp only [Generic.constantExpr, List.map] at body
      obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExpr_tuple2_inv body
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
      exact ⟨rfl, rfl⟩
  | returned prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn, bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_xor_split4"
        ([.field (a : F), .field (b : F)] : List (SourceValue F)) with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      exact False.elim (no_evalExit_of_plain (isPlainExpr_constantExpr' row) body)

/-- Backward soundness of `UInt8::raw_xor_split7` from `U8TablesMatch` and `checkU32ExtraTables`. -/
theorem eval_u8_raw_xor_split7_source (fc : FieldCompatible64 F) {s : Generic.Source F}
    (tables : U8TablesMatch s) (hextra : checkU32ExtraTables s = true)
    {a b : Nat} (ha : a < 256) (hb : b < 256) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world "UInt8::raw_xor_split7" [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ r = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                         .field (((Nat.xor a b % 128) * 2 : Nat) : F)] := by
  simp only [checkU32ExtraTables, Bool.and_eq_true, and_assoc] at hextra
  obtain ⟨_, hNo7, _, hMap7, _, hTbl7⟩ := hextra
  have hNoFn := checkNoFunction_sound hNo7
  obtain ⟨m, hm, hmIn, hmOut⟩ := checkMap_sound hMap7
  obtain ⟨tIn, htIn, htInRows⟩ := tables.tbl_pair_inputs
  obtain ⟨tOut, htOut, htOutRows⟩ := checkTable_sound hTbl7
  cases ev with
  | intro prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn, bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_xor_split7"
        ([.field (a : F), .field (b : F)] : List (SourceValue F)) with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      obtain ⟨map, key, hfm, _, _, hkey, hmem, _⟩ := Aiur.lookupMap_spec hlook
      rw [hm, Option.some.injEq] at hfm; subst hfm
      simp only [Aiur.Program.mapRows, hmIn, hmOut, htIn, htOut, htInRows, htOutRows] at hmem
      obtain ⟨⟨a', b'⟩, hab', hkeq, hreq⟩ := mem_zip_map_iff'.mp hmem
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hab'
      obtain ⟨a'', ha'', b'', hb'', hpair⟩ := hab'
      cases hpair
      subst hkeq hreq
      have hv := Aiur.Value.toConstant_spec hkey
      simp only [Constant.toValue, Value.mapAddress, List.map, Value.tuple.injEq,
        List.cons.injEq, Value.field.injEq, and_true] at hv
      have haEq : a' = a :=
        fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hv.1
      have hbEq : b' = b :=
        fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hv.2
      subst haEq hbEq
      simp only [Generic.constantExpr, List.map] at body
      obtain ⟨v0, v1, _, ev0, ev1, rfl⟩ := evalExpr_tuple2_inv body
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
      exact ⟨rfl, rfl⟩
  | returned prep body =>
    simp only [Generic.Source.world, sourceWorld, hNoFn, bind, Except.bind, pure, Except.pure] at prep
    cases hlook : lookupMap s.tables "UInt8::raw_xor_split7"
        ([.field (a : F), .field (b : F)] : List (SourceValue F)) with
    | error _ => simp [hlook] at prep
    | ok row =>
      simp only [hlook, Except.ok.injEq, Prod.mk.injEq] at prep
      obtain ⟨rfl, rfl, rfl⟩ := prep
      exact False.elim (no_evalExit_of_plain (isPlainExpr_constantExpr' row) body)

/-! ### Part 6C: Abstract Constructive World & All 11 Bounded `EvalFnN` Builders -/

/-- Minimal typed constructive world interface needed to build all 11 depth-bounded
`EvalFnN` builders of `U32WorldSpecBounded`. Satisfied directly by both `s.world`
and `unfusedWorld` / `unfusedWorldExcept`. -/
structure U32ConstructiveWorld (world : World F) : Prop where
  fc : FieldCompatible64 F
  typed_arr4 : ∀ b0 b1 b2 b3 : F,
    world.typed ((Aiur.Generic.Ty.array .field 4).subst []).toCore
      (.tuple [.field b0, .field b1, .field b2, .field b3]) = true
  typed_arr8 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : F,
    world.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore
      (.tuple [.field b0, .field b1, .field b2, .field b3,
               .field b4, .field b5, .field b6, .field b7]) = true
  typed_tup2 : ∀ a b : F,
    world.typed ((Aiur.Generic.Ty.tuple [.field, .field]).subst []).toCore
      (.tuple [.field a, .field b]) = true
  range_pair_mk : ∀ a b : Nat, a < 256 → b < 256 → ∀ h : Heap F,
    EvalFnN world 0 "UInt8::range_pair" [.field (a : F), .field (b : F)] h (.tuple []) h
  raw_xor_mk : ∀ a b : Nat, a < 256 → b < 256 → ∀ h : Heap F,
    EvalFnN world 0 "UInt8::raw_xor" [.field (a : F), .field (b : F)] h
      (.field ((Nat.xor a b : Nat) : F)) h
  p_u8_to_field : WorldProvidesFnTyped world "UInt8::to_field" [("byte", .field)] u8ToFieldExpr
  p_u8_from_fields : WorldProvidesFnTyped world "UInt8::from_fields" [("a", .field), ("b", .field)] u8FromFieldsExpr
  p_u8_raw_or : WorldProvidesFnTyped world "UInt8::raw_or" [("a", .field), ("b", .field)] u8RawOrExpr
  p_u8_or : WorldProvidesFnTyped world "UInt8::or" [("a", .field), ("b", .field)] u8OrExpr
  p_u8_xor : WorldProvidesFnTyped world "UInt8::xor" [("a", .field), ("b", .field)] u8XorExpr
  p_u32_to_bytes : WorldProvidesFnTyped world "UInt32::to_bytes" [("word", u32CoreTy)] u32ToBytesBody
  p_u32_compact_field : WorldProvidesFnTyped world "UInt32::compact_field" [("word", .field)] u32CompactFieldBody
  p_u32_compact : WorldProvidesFnTyped world "UInt32::compact" [("word", u32CoreTy)] u32CompactBody
  p_u32_from_fields : WorldProvidesFnTyped world "UInt32::from_fields" [("raw", u32CoreTy)] u32FromFieldsBody
  p_u32_from_field : WorldProvidesFnTyped world "UInt32::from_field" [("value", .field)] u32FromFieldBody
  p_u32_add : WorldProvidesFnTyped world "UInt32::add" [("a", u32CoreTy), ("b", u32CoreTy)] u32AddBody
  p_u32_sub_borrow : WorldProvidesFnTyped world "UInt32::sub_borrow" [("a", .field), ("b", .field)] u32SubBorrowBody
  p_u32_sub : WorldProvidesFnTyped world "UInt32::sub" [("a", u32CoreTy), ("b", u32CoreTy)] u32SubBody
  p_u32_xor : WorldProvidesFnTyped world "UInt32::xor" [("a", u32CoreTy), ("b", u32CoreTy)] (u32BitwiseBody "UInt8::xor")
  p_u32_or : WorldProvidesFnTyped world "UInt32::or" [("a", u32CoreTy), ("b", u32CoreTy)] (u32BitwiseBody "UInt8::or")
  p_check_u24 : WorldProvidesFnTyped world (qualified "check_u24") [("x", .field)]
    (qualifyExprF F (checkU24Fn true).body)
  p_check_u56 : WorldProvidesFnTyped world (qualified "check_u56") [("x", .field)]
    (qualifyExprF F (checkU56Fn true).body)
  p_split_32_24 : WorldProvidesFnTyped world (qualified "split_32_24") [("x", .field)]
    (qualifyExprF F (split32_24Fn true).body)
  p_sub_borrow_56 : WorldProvidesFnTyped world (qualified "sub_borrow_56") [("x", .field), ("y", .field)]
    (qualifyExprF F (subBorrow56Fn true).body)
  p_mul_56 : WorldProvidesFnTyped world (qualified "mul_56") [("x", .field), ("y", .field)]
    (qualifyExprF F mul56Fn.body)
  p_divmod_56 : WorldProvidesFnTyped world (qualified "divmod_56") [("x", .field), ("y", .field)]
    (qualifyExprF F divmod56Fn.body)
  p_pow_56_loop : WorldProvidesFnTyped world (qualified "pow_56_loop")
    [("base", .field), ("exp", .field), ("acc", .field)] (qualifyExprF F pow56LoopFn.body)
  p_pow_56 : WorldProvidesFnTyped world (qualified "pow_56") [("base", .field), ("exp", .field)]
    (qualifyExprF F pow56Fn.body)
  p_u32_mul : WorldProvidesFnTyped world (qualified "u32_mul") [("a", u32CoreTy), ("b", u32CoreTy)]
    (qualifyExprF F u32MulFn.body)
  p_u32_of_field : WorldProvidesFnTyped world (qualified "u32_of_field") [("x", .field)]
    (qualifyExprF F u32OfFieldFn.body)
  p_u32_shr : WorldProvidesFnTyped world (qualified "u32_shr") [("a", u32CoreTy), ("b", u32CoreTy)]
    (qualifyExprF F u32ShrFn.body)
  p_u32_shl : WorldProvidesFnTyped world (qualified "u32_shl") [("a", u32CoreTy), ("b", u32CoreTy)]
    (qualifyExprF F u32ShlFn.body)

section ConstructiveBuilders

private def byteAtN (k i : Nat) : Nat := (k / 256 ^ i) % 256

private theorem byteAtN_lt (k i : Nat) : byteAtN k i < 256 :=
  Nat.mod_lt _ (by omega)

private theorem byteAtN_eq_zero {k i : Nat} (h : k < 256 ^ i) : byteAtN k i = 0 := by
  unfold byteAtN
  rw [Nat.div_eq_of_lt h]

private def bytes8EnvN (F : Type) [NatCast F] (k : Nat) : Environment F Nat :=
  [("b0", .field (byteAtN k 0 : F)), ("b1", .field (byteAtN k 1 : F)),
   ("b2", .field (byteAtN k 2 : F)), ("b3", .field (byteAtN k 3 : F)),
   ("b4", .field (byteAtN k 4 : F)), ("b5", .field (byteAtN k 5 : F)),
   ("b6", .field (byteAtN k 6 : F)), ("b7", .field (byteAtN k 7 : F))]

private def bytes8ConstN (F : Type) [NatCast F] (k : Nat) : Constant F :=
  .tuple [.field (byteAtN k 0 : F), .field (byteAtN k 1 : F),
          .field (byteAtN k 2 : F), .field (byteAtN k 3 : F),
          .field (byteAtN k 4 : F), .field (byteAtN k 5 : F),
          .field (byteAtN k 6 : F), .field (byteAtN k 7 : F)]

private def u32WordOfNat (F : Type) [NatCast F] (n : Nat) : SourceValue F :=
  .tuple [.field (byteAtN n 0 : F), .field (byteAtN n 1 : F),
          .field (byteAtN n 2 : F), .field (byteAtN n 3 : F)]

omit [DecidableEq F] in
private theorem isU32Val_u32WordOfNat {n : Nat} (hn : n < U32.base) :
    isU32Val n (u32WordOfNat F n) := by
  refine ⟨byteAtN n 0, byteAtN n 1, byteAtN n 2, byteAtN n 3,
    byteAtN_lt n 0, byteAtN_lt n 1, byteAtN_lt n 2, byteAtN_lt n 3, ?_, rfl⟩
  unfold byteAtN U32.pack U32.base at *; omega

private theorem or_pack {a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256) (_ha3 : a3 < 256)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (_hb3 : b3 < 256) :
    (U32.pack a0 a1 a2 a3 ||| U32.pack b0 b1 b2 b3) =
      U32.pack (a0 ||| b0) (a1 ||| b1) (a2 ||| b2) (a3 ||| b3) := by
  have step : ∀ {x0 y0 x1 y1 : Nat}, x0 < 256 → y0 < 256 →
      ((x0 + 256 * x1) ||| (y0 + 256 * y1)) = (x0 ||| y0) + 256 * (x1 ||| y1) := by
    intro x0 y0 x1 y1 hx0 hy0
    have hlt : (x0 ||| y0) < 2 ^ 8 := TypedWorld.lor_lt_256 hx0 hy0
    apply Nat.eq_of_testBit_eq
    intro i
    have h256 : ∀ z : Nat, 256 * z = z * 2 ^ 8 := fun z => by omega
    rw [Nat.testBit_or, h256 x1, h256 y1, h256 (x1 ||| y1),
      Peephole.testBit_add_mul_two_pow (m := 8) hx0,
      Peephole.testBit_add_mul_two_pow (m := 8) hy0,
      Peephole.testBit_add_mul_two_pow (m := 8) hlt]
    by_cases hi : i < 8
    · simp only [hi, ↓reduceIte]; exact (Nat.testBit_or x0 y0 i).symm
    · simp only [hi, ↓reduceIte]; exact (Nat.testBit_or x1 y1 (i - 8)).symm
  have hrw : ∀ x0 x1 x2 x3 : Nat,
      U32.pack x0 x1 x2 x3 = x0 + 256 * (x1 + 256 * (x2 + 256 * x3)) := by
    intro x0 x1 x2 x3; unfold U32.pack; ring
  rw [hrw a0 a1 a2 a3, hrw b0 b1 b2 b3, hrw, step ha0 hb0, step ha1 hb1, step ha2 hb2]

omit [Field F] in
private theorem matchPat_tuple2 {w : World F} {h : Heap F}
    (x y : String) (vx vy : SourceValue F) :
    w.matchPattern [] h (.tuple [.bind x, .bind y]) (.tuple [vx, vy]) =
      .ok (some [(x, vx), (y, vy)]) := by
  simp only [World.matchPattern]
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure, List.cons_append, List.nil_append]

omit [Field F] in
private theorem matchPat_tuple2_wild1 {w : World F} {h : Heap F}
    (y : String) (vx vy : SourceValue F) :
    w.matchPattern [] h (.tuple [.wildcard, .bind y]) (.tuple [vx, vy]) =
      .ok (some [(y, vy)]) := by
  simp only [World.matchPattern]
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure, List.nil_append, List.append_nil]

omit [Field F] in
private theorem matchPat_tuple2_wild2 {w : World F} {h : Heap F}
    (x : String) (vx vy : SourceValue F) :
    w.matchPattern [] h (.tuple [.bind x, .wildcard]) (.tuple [vx, vy]) =
      .ok (some [(x, vx)]) := by
  simp only [World.matchPattern]
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure]
  rw [matchPatternWith]; simp only [pure, Except.pure, List.append_nil]

omit [Field F] in
private theorem matchPat_array8 {w : World F} {h : Heap F}
    (n0 n1 n2 n3 n4 n5 n6 n7 : String) (v0 v1 v2 v3 v4 v5 v6 v7 : SourceValue F) :
    w.matchPattern [] h
      (.array [.bind n0, .bind n1, .bind n2, .bind n3, .bind n4, .bind n5, .bind n6, .bind n7])
      (.tuple [v0, v1, v2, v3, v4, v5, v6, v7]) =
      .ok (some [(n0, v0), (n1, v1), (n2, v2), (n3, v3), (n4, v4), (n5, v5), (n6, v6), (n7, v7)]) := by
  simp only [World.matchPattern]
  rw [matchPatternWith]
  simp only [List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    matchListWith_attach, matchListWith, bind, Except.bind, pure, Except.pure]
  repeat (rw [matchPatternWith]; simp only [pure, Except.pure, List.cons_append, List.nil_append])

private theorem mkN_let_wild {w : World F} {d : Nat} {loc : Environment F Nat}
    {e b : Aiur.Generic.Expr F} {h : Heap F} {v r : SourceValue F}
    (he : EvalExprN w d [] loc e h v h) (hb : EvalExprN w d [] loc b h r h) :
    EvalExprN w d [] loc (.letValue .wildcard e b) h r h :=
  .letValue (bindings := []) he (by simp [World.matchPattern, matchPatternWith]) hb

private theorem mkN_let_bind {w : World F} {d : Nat} {loc : Environment F Nat}
    {x : String} {e b : Aiur.Generic.Expr F} {h : Heap F} {v r : SourceValue F}
    (he : EvalExprN w d [] loc e h v h) (hb : EvalExprN w d [] ((x, v) :: loc) b h r h) :
    EvalExprN w d [] loc (.letValue (.bind x) e b) h r h :=
  .letValue (bindings := [(x, v)]) he (by simp [World.matchPattern, matchPatternWith]) hb

private theorem mkN_let_tuple2 {w : World F} {d : Nat} {loc : Environment F Nat}
    {x y : String} {e b : Aiur.Generic.Expr F} {h : Heap F} {vx vy r : SourceValue F}
    (he : EvalExprN w d [] loc e h (.tuple [vx, vy]) h)
    (hb : EvalExprN w d [] ([(x, vx), (y, vy)] ++ loc) b h r h) :
    EvalExprN w d [] loc (.letValue (.tuple [.bind x, .bind y]) e b) h r h :=
  .letValue (bindings := [(x, vx), (y, vy)]) he (matchPat_tuple2 x y vx vy) hb

private theorem mkN_let_tuple2_wild1 {w : World F} {d : Nat} {loc : Environment F Nat}
    {y : String} {e b : Aiur.Generic.Expr F} {h : Heap F} {vx vy r : SourceValue F}
    (he : EvalExprN w d [] loc e h (.tuple [vx, vy]) h)
    (hb : EvalExprN w d [] ((y, vy) :: loc) b h r h) :
    EvalExprN w d [] loc (.letValue (.tuple [.wildcard, .bind y]) e b) h r h :=
  .letValue (bindings := [(y, vy)]) he (matchPat_tuple2_wild1 y vx vy) hb

private theorem mkN_let_tuple2_wild2 {w : World F} {d : Nat} {loc : Environment F Nat}
    {x : String} {e b : Aiur.Generic.Expr F} {h : Heap F} {vx vy r : SourceValue F}
    (he : EvalExprN w d [] loc e h (.tuple [vx, vy]) h)
    (hb : EvalExprN w d [] ((x, vx) :: loc) b h r h) :
    EvalExprN w d [] loc (.letValue (.tuple [.bind x, .wildcard]) e b) h r h :=
  .letValue (bindings := [(x, vx)]) he (matchPat_tuple2_wild2 x vx vy) hb

private theorem mkN_add {w : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {a b : F}
    (h1 : EvalExprN w d [] loc e1 h (.field a) h)
    (h2 : EvalExprN w d [] loc e2 h (.field b) h) :
    EvalExprN w d [] loc (.binary .add e1 e2) h (.field (a + b)) h :=
  .binary h1 h2 rfl

private theorem mkN_sub {w : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {a b : F}
    (h1 : EvalExprN w d [] loc e1 h (.field a) h)
    (h2 : EvalExprN w d [] loc e2 h (.field b) h) :
    EvalExprN w d [] loc (.binary .sub e1 e2) h (.field (a - b)) h :=
  .binary h1 h2 rfl

private theorem mkN_mul {w : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {a b : F}
    (h1 : EvalExprN w d [] loc e1 h (.field a) h)
    (h2 : EvalExprN w d [] loc e2 h (.field b) h) :
    EvalExprN w d [] loc (.binary .mul e1 e2) h (.field (a * b)) h :=
  .binary h1 h2 rfl

private theorem mkN_div {w : World F} {d : Nat} {loc : Environment F Nat}
    {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {a b : F} (hb : b ≠ 0)
    (h1 : EvalExprN w d [] loc e1 h (.field a) h)
    (h2 : EvalExprN w d [] loc e2 h (.field b) h) :
    EvalExprN w d [] loc (.binary .div e1 e2) h (.field (a / b)) h :=
  .binary h1 h2 (by simp [evalBinOp, hb])

private theorem mkN_assertEq_field {w : World F} {d : Nat} {loc : Environment F Nat}
    {a : Aiur.Assertion} {e1 e2 : Aiur.Generic.Expr F} {h : Heap F} {x y : F}
    (h1 : EvalExprN w d [] loc e1 h (.field x) h)
    (h2 : EvalExprN w d [] loc e2 h (.field y) h)
    (heq : x = y) :
    EvalExprN w d [] loc (.builtin (.assertEq a) [e1, e2]) h (.tuple []) h :=
  .builtin (.cons h1 (.cons h2 .nil))
    (by subst heq; simp [Aiur.Generic.Builtin.apply, Aiur.evalAssertEq, Value.pointerFree])

private theorem mkN_let_bytes8 {w : World F} {d : Nat} {loc : Environment F Nat}
    {keyExpr body : Aiur.Generic.Expr F} {h : Heap F} {kv r : SourceValue F} {n : Nat}
    (htyped : w.typed ((Aiur.Generic.Ty.array .field 8).subst []).toCore (bytes8ConstN F n) = true)
    (hkey : EvalExprN w d [] loc keyExpr h kv h)
    (hb : EvalExprN w d [] (bytes8EnvN F n ++ loc) body h r h) :
    EvalExprN w d [] loc
      (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                          .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) keyExpr "bytes_le") body) h r h := by
  have hvalEq : ((bytes8ConstN F n).toValue : SourceValue F) =
      .tuple [.field (byteAtN n 0 : F), .field (byteAtN n 1 : F),
              .field (byteAtN n 2 : F), .field (byteAtN n 3 : F),
              .field (byteAtN n 4 : F), .field (byteAtN n 5 : F),
              .field (byteAtN n 6 : F), .field (byteAtN n 7 : F)] := by
    simp [bytes8ConstN, Constant.toValue, Value.mapAddress]
  exact .letValue (hvalEq ▸ EvalExprN.hint hkey htyped)
    (matchPat_array8 "b0" "b1" "b2" "b3" "b4" "b5" "b6" "b7" _ _ _ _ _ _ _ _) hb

private theorem mkN_match_lit_hit {w : World F} {d : Nat} {loc : Environment F Nat}
    {scrut e1 e2 : Aiur.Generic.Expr F} {c : F} {h : Heap F} {r : SourceValue F}
    (hs : EvalExprN w d [] loc scrut h (.field c) h)
    (hb : EvalExprN w d [] loc e1 h r h) :
    EvalExprN w d [] loc (.matchValue scrut [(.literal c, e1), (.wildcard, e2)]) h r h := by
  refine .matchValue (bindings := []) hs ?_ hb
  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]

private theorem mkN_match_lit_miss {w : World F} {d : Nat} {loc : Environment F Nat}
    {scrut e1 e2 : Aiur.Generic.Expr F} {x c : F} {h : Heap F} {r : SourceValue F}
    (hne : x ≠ c)
    (hs : EvalExprN w d [] loc scrut h (.field x) h)
    (hb : EvalExprN w d [] loc e2 h r h) :
    EvalExprN w d [] loc (.matchValue scrut [(.literal c, e1), (.wildcard, e2)]) h r h := by
  refine .matchValue (bindings := []) hs ?_ hb
  have hne' : c ≠ x := Ne.symm hne
  simp [SourceSemantics.selectArm, World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, hne']

private theorem mkN_call {w : World F} {d d' : Nat} {loc : Environment F Nat}
    {nm : String} {args : List (Aiur.Generic.Expr F)} {vs : List (SourceValue F)}
    {h : Heap F} {r : SourceValue F}
    (hcal : EvalFnN w d' nm vs h r h)
    (hargs : EvalArgsN w d [] loc args h vs h)
    (hlt : d' < d := by omega) :
    EvalExprN w d [] loc (.call nm (some []) args) h r h :=
  .call hlt hargs (by simpa [instanceName, Instance.symbol] using hcal)

variable {world : World F}

private theorem cw_u8_to_field (cw : U32ConstructiveWorld world) (x : F) (h : Heap F) :
    EvalFnN world 0 "UInt8::to_field" [.field x] h (.field x) h :=
  .intro (cw.p_u8_to_field [.field x] (by simp [Value.type])) (.var (by simp))

private theorem cw_u8_from_fields (cw : U32ConstructiveWorld world)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN world 1 "UInt8::from_fields" [.field (a : F), .field (b : F)] h
      (.tuple [.field (a : F), .field (b : F)]) h := by
  refine .intro (cw.p_u8_from_fields _ (by simp [Value.type])) ?_
  refine mkN_let_wild
    (mkN_call (cw.range_pair_mk a b ha hb h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
  exact .tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

private theorem cw_u8_xor (cw : U32ConstructiveWorld world)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN world 1 "UInt8::xor" [.field (a : F), .field (b : F)] h
      (.field ((Nat.xor a b : Nat) : F)) h := by
  refine .intro (cw.p_u8_xor _ (by simp [Value.type])) ?_
  exact mkN_call (cw.raw_xor_mk a b ha hb h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

private theorem cw_u8_raw_or (cw : U32ConstructiveWorld world)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN world 1 "UInt8::raw_or" [.field (a : F), .field (b : F)] h
      (.field ((Nat.lor a b : Nat) : F)) h := by
  refine .intro (cw.p_u8_raw_or _ (by simp [Value.type])) ?_
  refine mkN_let_bind
    (mkN_call (cw.raw_xor_mk a b ha hb h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
  have h2ne : (2 : F) ≠ 0 := cw.fc.toFieldCompatible.two_ne_zero
  have hDivEq : ((a : F) + (b : F) + ((Nat.xor a b : Nat) : F)) / (2 : F) =
      ((Nat.lor a b : Nat) : F) := by
    have hId := congrArg (fun n : Nat => (n : F)) (U8Facts.xor_or_identity a b)
    push_cast at hId
    apply (div_eq_iff h2ne).mpr
    linear_combination -hId
  rw [← hDivEq]
  exact mkN_div h2ne (mkN_add (mkN_add (.var (by simp)) (.var (by simp))) (.var (by simp))) .literal

private theorem cw_u8_or (cw : U32ConstructiveWorld world)
    {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Heap F) :
    EvalFnN world 2 "UInt8::or" [.field (a : F), .field (b : F)] h
      (.field ((Nat.lor a b : Nat) : F)) h := by
  refine .intro (cw.p_u8_or _ (by simp [Value.type])) ?_
  exact mkN_call (cw_u8_raw_or cw ha hb h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

private theorem cw_u32_to_bytes (cw : U32ConstructiveWorld world)
    {n : Nat} {w : SourceValue F} (hw : isU32Val n w) (h : Heap F) :
    EvalFnN world 0 "UInt32::to_bytes" [w] h w h := by
  obtain ⟨b0, b1, b2, b3, _, _, _, _, rfl, rfl⟩ := hw
  exact .intro (cw.p_u32_to_bytes _ (by simp [Value.type, u32CoreTy])) (.var (by simp))

/-- Constructive depth-0 builder for `UInt32::compact_field` (`Field -> Field`). -/
theorem cw_compact_field_mkN (cw : U32ConstructiveWorld world) (x : F) (h : Heap F) :
    EvalFnN world 0 "UInt32::compact_field" [.field x] h (.field x) h :=
  .intro (cw.p_u32_compact_field [.field x] (by simp [Value.type])) (.var (by simp))

/-- Constructive depth-1 builder for `UInt32::compact`. -/
theorem cw_compact_mkN (cw : U32ConstructiveWorld world)
    {n : Nat} {w : SourceValue F} (hw : isU32Val n w) (h : Heap F) :
    EvalFnN world 1 "UInt32::compact" [w] h (.field (n : F)) h := by
  obtain ⟨b0, b1, b2, b3, _, _, _, _, rfl, rfl⟩ := hw
  refine .intro (cw.p_u32_compact _ (by simp [Value.type, u32CoreTy])) ?_
  let tup : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  have hvar : EvalExprN world 1 [] [("word", tup)] (.var "word") h tup h := .var (by simp)
  have mkB : ∀ (idx bi : Nat),
      ([.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] :
        List (SourceValue F))[idx]? = some (.field (bi : F)) →
      EvalExprN world 1 [] [("word", tup)]
        (.call "UInt8::to_field" (some []) [.index (.var "word") idx]) h (.field (bi : F)) h := by
    intro idx bi hget
    exact mkN_call (cw_u8_to_field cw (bi : F) h)
      (.cons (.index hvar (by simp [tup, projectValue, hget])) .nil)
  refine .binary (.binary (.binary (mkB 0 b0 (by simp))
    (.binary .literal (mkB 1 b1 (by simp)) rfl) rfl)
    (.binary .literal (mkB 2 b2 (by simp)) rfl) rfl)
    (.binary .literal (mkB 3 b3 (by simp)) rfl) ?_
  simp only [evalBinOp, U32.pack, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- Constructive depth-2 builder for `UInt32::from_fields`. -/
theorem cw_from_fields_mkN (cw : U32ConstructiveWorld world)
    {n : Nat} {w : SourceValue F} (hw : isU32Val n w) (h : Heap F) :
    EvalFnN world 2 "UInt32::from_fields" [w] h w h := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩ := hw
  refine .intro (cw.p_u32_from_fields _ (by simp [Value.type, u32CoreTy])) ?_
  let tup : SourceValue F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  have hraw0 : EvalExprN world 2 [] [("raw", tup)] (.var "raw") h tup h := .var (by simp)
  refine mkN_let_tuple2
    (mkN_call (cw_u8_from_fields cw h0 h1 h)
      (.cons (.index hraw0 (by simp [tup, projectValue]))
        (.cons (.index hraw0 (by simp [tup, projectValue])) .nil))) ?_
  have hraw1 : EvalExprN world 2 []
      ([("b0", .field (b0 : F)), ("b1", .field (b1 : F))] ++ [("raw", tup)])
      (.var "raw") h tup h := .var (by simp)
  refine mkN_let_tuple2
    (mkN_call (cw_u8_from_fields cw h2 h3 h)
      (.cons (.index hraw1 (by simp [tup, projectValue]))
        (.cons (.index hraw1 (by simp [tup, projectValue])) .nil))) ?_
  exact .array (.cons (.var (by simp)) (.cons (.var (by simp))
    (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))

/-- Constructive depth-3 builder for `UInt32::from_field`. -/
theorem cw_from_field_mkN (cw : U32ConstructiveWorld world)
    {n : Nat} {w : SourceValue F} (hw : isU32Val n w) (h : Heap F) :
    EvalFnN world 3 "UInt32::from_field" [.field (n : F)] h w h := by
  obtain ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩ := hw
  have hw' : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩
  refine .intro (cw.p_u32_from_field _ (by simp [Value.type])) ?_
  let wit : Constant F := .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]
  have hvalEq : (wit.toValue : SourceValue F) =
      .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  refine mkN_let_bind (hvalEq ▸ EvalExprN.hint (.var (by simp; rfl)) (cw.typed_arr4 _ _ _ _)) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hw' h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_wild
    (mkN_assertEq_field
      (mkN_call (cw_compact_mkN cw hw' h) (.cons (.var (by simp)) .nil))
      (.var (by simp)) rfl) ?_
  exact .var (by simp)

/-- Constructive depth-3 builder for `UInt32::add`. -/
theorem cw_add_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb) (hr : isU32Val ((a + b) % U32.base) wr)
    (h : Heap F) :
    EvalFnN world 3 "UInt32::add" [wa, wb] h wr h := by
  have haLt := isU32Val_lt ha
  have hbLt := isU32Val_lt hb
  have hrLt := isU32Val_lt hr
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  obtain ⟨r0, r1, r2, r3, hr0, hr1, hr2, hr3, hrEq, rfl⟩ := hr
  have haW : isU32Val (U32.pack a0 a1 a2 a3)
      (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]) :=
    ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩
  have hbW : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  have hrW : isU32Val (U32.pack r0 r1 r2 r3)
      (.tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)]) :=
    ⟨r0, r1, r2, r3, hr0, hr1, hr2, hr3, rfl, rfl⟩
  refine .intro (cw.p_u32_add _ (by simp [Value.type, u32CoreTy])) ?_
  have mkWF : ∀ (vnm : String) (x0 x1 x2 x3 : Nat),
      ([("a", .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]),
        ("b", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])] :
          Environment F Nat).find? (·.1 == vnm) =
        some (vnm, .tuple [.field (x0 : F), .field (x1 : F), .field (x2 : F), .field (x3 : F)]) →
      EvalExprN world 3 []
        [("a", .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]),
         ("b", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])]
        (.array [.call "UInt8::to_field" (some []) [.index (.var vnm) 0],
                 .call "UInt8::to_field" (some []) [.index (.var vnm) 1],
                 .call "UInt8::to_field" (some []) [.index (.var vnm) 2],
                 .call "UInt8::to_field" (some []) [.index (.var vnm) 3]]) h
        (.tuple [.field (x0 : F), .field (x1 : F), .field (x2 : F), .field (x3 : F)]) h := by
    intro vnm x0 x1 x2 x3 hlook
    have mkOne : ∀ (idx xi : Nat),
        ([.field (x0 : F), .field (x1 : F), .field (x2 : F), .field (x3 : F)] :
          List (SourceValue F))[idx]? = some (.field (xi : F)) →
        EvalExprN world 3 []
          [("a", .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]),
           ("b", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])]
          (.call "UInt8::to_field" (some []) [.index (.var vnm) idx]) h (.field (xi : F)) h := by
      intro idx xi hget
      exact mkN_call (cw_u8_to_field cw (xi : F) h)
        (.cons (.index (.var hlook) (by simp [projectValue, hget])) .nil)
    exact .array (.cons (mkOne 0 x0 (by simp)) (.cons (mkOne 1 x1 (by simp))
      (.cons (mkOne 2 x2 (by simp)) (.cons (mkOne 3 x3 (by simp)) .nil))))
  let wit : Constant F := .tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)]
  have hvalEq : (wit.toValue : SourceValue F) =
      .tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  refine mkN_let_bind
    (hvalEq ▸ EvalExprN.hint
      (.tuple (.cons (mkWF "a" a0 a1 a2 a3 (by simp)) (.cons (mkWF "b" b0 b1 b2 b3 (by simp)) .nil)))
      (cw.typed_arr4 _ _ _ _)) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hrW h) (.cons (.var (by simp)) .nil)) ?_
  have hbase : (4294967296 : F) ≠ 0 := by simpa [U32.base] using U32.base_ne_zero cw.fc.toU32Compatible
  let carryF : F :=
    (((U32.pack a0 a1 a2 a3 : Nat) : F) + ((U32.pack b0 b1 b2 b3 : Nat) : F) -
      ((U32.pack r0 r1 r2 r3 : Nat) : F)) / (4294967296 : F)
  refine mkN_let_bind (v := .field carryF)
    (mkN_div hbase
      (mkN_sub
        (mkN_add
          (mkN_call (cw_compact_mkN cw haW h) (.cons (.var (by simp)) .nil))
          (mkN_call (cw_compact_mkN cw hbW h) (.cons (.var (by simp)) .nil)))
        (mkN_call (cw_compact_mkN cw hrW h) (.cons (.var (by simp)) .nil)))
      .literal) ?_
  have hcarry0 : carryF * (carryF - (1 : F)) = (0 : F) := by
    have hchk := (U32.add_words_check_iff cw.fc.toU32Compatible haLt hbLt (hrEq ▸ hrLt)).mpr hrEq.symm
    simpa [carryF, U32.base] using hchk
  refine mkN_let_wild
    (mkN_assertEq_field (mkN_mul (.var (by simp)) (mkN_sub (.var (by simp)) .literal))
      .literal hcarry0) ?_
  exact .var (by simp)

/-- Constructive depth-3 builder for `UInt32::sub_borrow`. -/
theorem cw_sub_borrow_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wr : SourceValue F}
    (haLt : a < U32.base) (hbLt : b < U32.base)
    (hr : isU32Val ((U32.base + a - b) % U32.base) wr) (h : Heap F) :
    ∃ bor : F,
      EvalFnN world 3 "UInt32::sub_borrow" [.field (a : F), .field (b : F)] h
        (.tuple [wr, .field bor]) h := by
  obtain ⟨r0, r1, r2, r3, hr0, hr1, hr2, hr3, hrEq, rfl⟩ := hr
  have hrW : isU32Val (U32.pack r0 r1 r2 r3)
      (.tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)]) :=
    ⟨r0, r1, r2, r3, hr0, hr1, hr2, hr3, rfl, rfl⟩
  have hbase : (4294967296 : F) ≠ 0 := by simpa [U32.base] using U32.base_ne_zero cw.fc.toU32Compatible
  let borF : F := (((U32.pack r0 r1 r2 r3 : Nat) : F) + (b : F) - (a : F)) / (4294967296 : F)
  refine ⟨borF, .intro (cw.p_u32_sub_borrow _ (by simp [Value.type])) ?_⟩
  let wit : Constant F := .tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)]
  have hvalEq : (wit.toValue : SourceValue F) =
      .tuple [.field (r0 : F), .field (r1 : F), .field (r2 : F), .field (r3 : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  refine mkN_let_bind
    (hvalEq ▸ EvalExprN.hint
      (.tuple
        (.cons (mkN_call (cw_compact_field_mkN cw (a : F) h) (.cons (.var (by simp)) .nil))
        (.cons (mkN_call (cw_compact_field_mkN cw (b : F) h) (.cons (.var (by simp)) .nil)) .nil)))
      (cw.typed_arr4 _ _ _ _)) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hrW h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_bind (v := .field borF)
    (mkN_div hbase
      (mkN_sub
        (mkN_add
          (mkN_call (cw_compact_mkN cw hrW h) (.cons (.var (by simp)) .nil))
          (.var (by simp)))
        (.var (by simp)))
      .literal) ?_
  have hbor0 : borF * (borF - (1 : F)) = (0 : F) := by
    dsimp only [borF]
    by_cases hle : b ≤ a
    · have hnat : U32.pack r0 r1 r2 r3 + b = a := by
        rw [← hrEq]; unfold U32.base at *; omega
      have hcast : ((U32.pack r0 r1 r2 r3 : Nat) : F) + (b : F) = (a : F) := by
        have := congrArg (Nat.cast : Nat → F) hnat
        simpa [Nat.cast_add] using this
      rw [hcast, sub_self, zero_div, zero_mul]
    · have hnat : U32.pack r0 r1 r2 r3 + b = a + 4294967296 := by
        rw [← hrEq]; unfold U32.base at *; omega
      have hcast : ((U32.pack r0 r1 r2 r3 : Nat) : F) + (b : F) - (a : F) = (4294967296 : F) := by
        have := congrArg (Nat.cast : Nat → F) hnat
        push_cast at this
        linear_combination this
      rw [hcast, div_self hbase, sub_self, mul_zero]
  refine mkN_let_wild
    (mkN_assertEq_field (mkN_mul (.var (by simp)) (mkN_sub (.var (by simp)) .literal))
      .literal hbor0) ?_
  exact .tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

/-- Constructive depth-4 builder for `UInt32::sub`. -/
theorem cw_sub_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb)
    (hr : isU32Val ((U32.base + a - b) % U32.base) wr) (h : Heap F) :
    EvalFnN world 4 "UInt32::sub" [wa, wb] h wr h := by
  have haLt := isU32Val_lt ha
  have hbLt := isU32Val_lt hb
  obtain ⟨bor, hsb⟩ := cw_sub_borrow_mkN cw haLt hbLt hr h
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have haW : isU32Val (U32.pack a0 a1 a2 a3)
      (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]) :=
    ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩
  have hbW : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  refine .intro (cw.p_u32_sub _ (by simp [Value.type, u32CoreTy])) ?_
  refine .project
    (mkN_call hsb
      (.cons (mkN_call (cw_compact_mkN cw haW h) (.cons (.var (by simp)) .nil))
      (.cons (mkN_call (cw_compact_mkN cw hbW h) (.cons (.var (by simp)) .nil)) .nil)))
    (by simp [projectValue])

/-- Constructive depth-2 builder for `UInt32::xor`. -/
theorem cw_xor_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb) (hr : isU32Val (Nat.xor a b) wr) (h : Heap F) :
    EvalFnN world 2 "UInt32::xor" [wa, wb] h wr h := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have hresW : isU32Val (Nat.xor (U32.pack a0 a1 a2 a3) (U32.pack b0 b1 b2 b3))
      (.tuple [.field ((Nat.xor a0 b0 : Nat) : F), .field ((Nat.xor a1 b1 : Nat) : F),
               .field ((Nat.xor a2 b2 : Nat) : F), .field ((Nat.xor a3 b3 : Nat) : F)]) :=
    ⟨_, _, _, _, U8Facts.xor_lt_256 ha0 hb0, U8Facts.xor_lt_256 ha1 hb1,
      U8Facts.xor_lt_256 ha2 hb2, U8Facts.xor_lt_256 ha3 hb3,
      Peephole.xor_pack ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3, rfl⟩
  have hwr : wr = .tuple [.field ((Nat.xor a0 b0 : Nat) : F), .field ((Nat.xor a1 b1 : Nat) : F),
      .field ((Nat.xor a2 b2 : Nat) : F), .field ((Nat.xor a3 b3 : Nat) : F)] :=
    Peephole.isU32Val_val_unique hr hresW
  rw [hwr]
  refine .intro (cw.p_u32_xor _ (by simp [Value.type, u32CoreTy])) ?_
  let env : Environment F Nat :=
    [("a", .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]),
     ("b", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])]
  have mkB : ∀ (idx ai bi : Nat), ai < 256 → bi < 256 →
      ([.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)] :
        List (SourceValue F))[idx]? = some (.field (ai : F)) →
      ([.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] :
        List (SourceValue F))[idx]? = some (.field (bi : F)) →
      EvalExprN world 2 [] env
        (.call "UInt8::xor" (some []) [.index (.var "a") idx, .index (.var "b") idx]) h
        (.field ((Nat.xor ai bi : Nat) : F)) h := by
    intro idx ai bi hai hbi hga hgb
    exact mkN_call (cw_u8_xor cw hai hbi h)
      (.cons (.index (.var (by simp [env]; rfl)) (by simp [projectValue, hga]))
        (.cons (.index (.var (by simp [env]; rfl)) (by simp [projectValue, hgb])) .nil))
  exact .array (.cons (mkB 0 a0 b0 ha0 hb0 (by simp) (by simp))
    (.cons (mkB 1 a1 b1 ha1 hb1 (by simp) (by simp))
    (.cons (mkB 2 a2 b2 ha2 hb2 (by simp) (by simp))
    (.cons (mkB 3 a3 b3 ha3 hb3 (by simp) (by simp)) .nil))))

/-- Constructive depth-3 builder for `UInt32::or`. -/
theorem cw_or_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb) (hr : isU32Val (a ||| b) wr) (h : Heap F) :
    EvalFnN world 3 "UInt32::or" [wa, wb] h wr h := by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have hresW : isU32Val (U32.pack a0 a1 a2 a3 ||| U32.pack b0 b1 b2 b3)
      (.tuple [.field ((Nat.lor a0 b0 : Nat) : F), .field ((Nat.lor a1 b1 : Nat) : F),
               .field ((Nat.lor a2 b2 : Nat) : F), .field ((Nat.lor a3 b3 : Nat) : F)]) :=
    ⟨_, _, _, _, TypedWorld.lor_lt_256 ha0 hb0, TypedWorld.lor_lt_256 ha1 hb1,
      TypedWorld.lor_lt_256 ha2 hb2, TypedWorld.lor_lt_256 ha3 hb3,
      or_pack ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3, rfl⟩
  have hwr : wr = .tuple [.field ((Nat.lor a0 b0 : Nat) : F), .field ((Nat.lor a1 b1 : Nat) : F),
      .field ((Nat.lor a2 b2 : Nat) : F), .field ((Nat.lor a3 b3 : Nat) : F)] :=
    Peephole.isU32Val_val_unique hr hresW
  rw [hwr]
  refine .intro (cw.p_u32_or _ (by simp [Value.type, u32CoreTy])) ?_
  let env : Environment F Nat :=
    [("a", .tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]),
     ("b", .tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)])]
  have mkB : ∀ (idx ai bi : Nat), ai < 256 → bi < 256 →
      ([.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)] :
        List (SourceValue F))[idx]? = some (.field (ai : F)) →
      ([.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)] :
        List (SourceValue F))[idx]? = some (.field (bi : F)) →
      EvalExprN world 3 [] env
        (.call "UInt8::or" (some []) [.index (.var "a") idx, .index (.var "b") idx]) h
        (.field ((Nat.lor ai bi : Nat) : F)) h := by
    intro idx ai bi hai hbi hga hgb
    exact mkN_call (cw_u8_or cw hai hbi h)
      (.cons (.index (.var (by simp [env]; rfl)) (by simp [projectValue, hga]))
        (.cons (.index (.var (by simp [env]; rfl)) (by simp [projectValue, hgb])) .nil))
  exact .array (.cons (mkB 0 a0 b0 ha0 hb0 (by simp) (by simp))
    (.cons (mkB 1 a1 b1 ha1 hb1 (by simp) (by simp))
    (.cons (mkB 2 a2 b2 ha2 hb2 (by simp) (by simp))
    (.cons (mkB 3 a3 b3 ha3 hb3 (by simp) (by simp)) .nil))))

private theorem mkN_check_pair {cw : U32ConstructiveWorld world}
    {k : Nat} {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    {nm1 nm2 : String} {i j : Nat}
    (hl1 : loc.find? (·.1 == nm1) = some (nm1, .field (byteAtN k i : F)))
    (hl2 : loc.find? (·.1 == nm2) = some (nm2, .field (byteAtN k j : F)))
    {body : Aiur.Generic.Expr F} (evb : EvalExprN world 2 [] loc body h v h) :
    EvalExprN world 2 [] loc
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var nm1, .var nm2]) body) h v h :=
  mkN_let_wild
    (mkN_call (cw_u8_from_fields cw (byteAtN_lt k i) (byteAtN_lt k j) h)
      (.cons (.var hl1) (.cons (.var hl2) .nil)))
    evb

private theorem mkN_check_single {cw : U32ConstructiveWorld world}
    {k : Nat} {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    {nm : String} {i : Nat}
    (hl : loc.find? (·.1 == nm) = some (nm, .field (byteAtN k i : F)))
    {body : Aiur.Generic.Expr F} (evb : EvalExprN world 2 [] loc body h v h) :
    EvalExprN world 2 [] loc
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var nm, .literal (0 : F)]) body) h v h :=
  mkN_let_wild
    (mkN_call (by simpa using cw_u8_from_fields cw (byteAtN_lt k i) (by omega : 0 < 256) h)
      (.cons (.var hl) (.cons .literal .nil)))
    evb

private theorem mkN_check_7bytes (cw : U32ConstructiveWorld world)
    {k : Nat} {loc : Environment F Nat} {h : Heap F} {v : SourceValue F}
    {tail : Aiur.Generic.Expr F}
    (evTail : EvalExprN world 2 [] (bytes8EnvN F k ++ loc) tail h v h) :
    EvalExprN world 2 [] (bytes8EnvN F k ++ loc)
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal (0 : F)])
              tail)))) h v h := by
  refine mkN_check_pair (cw := cw) (k := k) (i := 0) (j := 1) (by simp [bytes8EnvN]) (by simp [bytes8EnvN]) ?_
  refine mkN_check_pair (cw := cw) (k := k) (i := 2) (j := 3) (by simp [bytes8EnvN]) (by simp [bytes8EnvN]) ?_
  refine mkN_check_pair (cw := cw) (k := k) (i := 4) (j := 5) (by simp [bytes8EnvN]) (by simp [bytes8EnvN]) ?_
  exact mkN_check_single (cw := cw) (k := k) (i := 6) (by simp [bytes8EnvN]) evTail

private def recompose7ExprFN (F : Type) [NatCast F] : Aiur.Generic.Expr F :=
  .binary .add (.var "b0")
    (.binary .add (.binary .mul (.literal ((256 : Nat) : F)) (.var "b1"))
      (.binary .add (.binary .mul (.literal ((65536 : Nat) : F)) (.var "b2"))
        (.binary .add (.binary .mul (.literal ((16777216 : Nat) : F)) (.var "b3"))
          (.binary .add (.binary .mul (.literal ((4294967296 : Nat) : F)) (.var "b4"))
            (.binary .add (.binary .mul (.literal ((1099511627776 : Nat) : F)) (.var "b5"))
              (.binary .mul (.literal ((281474976710656 : Nat) : F)) (.var "b6")))))))

private def recompose7ExprNatN : Expr :=
  .binary .add (.var "b0")
    (.binary .add (.binary .mul (.literal 256) (.var "b1"))
      (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
        (.binary .add (.binary .mul (.literal 16777216) (.var "b3"))
          (.binary .add (.binary .mul (.literal 4294967296) (.var "b4"))
            (.binary .add (.binary .mul (.literal 1099511627776) (.var "b5"))
              (.binary .mul (.literal 281474976710656) (.var "b6")))))))

private theorem evalN_recompose7 {d k : Nat} {loc : Environment F Nat} {h : Heap F} :
    EvalExprN world d [] (bytes8EnvN F k ++ loc) (recompose7ExprFN F) h
      (.field ((k % natLimit : Nat) : F)) h := by
  have hnat :
      byteAtN k 0 + (256 * byteAtN k 1 + (65536 * byteAtN k 2 + (16777216 * byteAtN k 3 +
        (4294967296 * byteAtN k 4 + (1099511627776 * byteAtN k 5 + 281474976710656 * byteAtN k 6))))) =
      k % natLimit := by unfold byteAtN natLimit; omega
  have hF :
      (byteAtN k 0 : F) + (((256 : Nat) : F) * (byteAtN k 1 : F) +
        (((65536 : Nat) : F) * (byteAtN k 2 : F) +
          (((16777216 : Nat) : F) * (byteAtN k 3 : F) +
            (((4294967296 : Nat) : F) * (byteAtN k 4 : F) +
              (((1099511627776 : Nat) : F) * (byteAtN k 5 : F) +
                ((281474976710656 : Nat) : F) * (byteAtN k 6 : F)))))) =
      ((k % natLimit : Nat) : F) := by
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  rw [← hF]; unfold recompose7ExprFN
  exact mkN_add (.var (by simp [bytes8EnvN]))
    (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
      (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
        (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
          (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
            (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
              (mkN_mul .literal (.var (by simp [bytes8EnvN]))))))))

private theorem cw_check_u24_mkN (cw : U32ConstructiveWorld world)
    (k : Nat) (hk : k < 16777216) (h : Heap F) :
    EvalFnN world 2 (qualified "check_u24") [.field (k : F)] h (.tuple []) h := by
  refine .intro (cw.p_check_u24 _ (by simp [Value.type])) ?_
  have hb3 : byteAtN k 3 = 0 := byteAtN_eq_zero (by omega)
  have hb4 : byteAtN k 4 = 0 := byteAtN_eq_zero (by omega)
  have hb5 : byteAtN k 5 = 0 := byteAtN_eq_zero (by omega)
  have hb6 : byteAtN k 6 = 0 := byteAtN_eq_zero (by omega)
  have hb7 : byteAtN k 7 = 0 := byteAtN_eq_zero (by omega)
  have hrec : (byteAtN k 0 : F) + (((256 : Nat) : F) * (byteAtN k 1 : F) +
      ((65536 : Nat) : F) * (byteAtN k 2 : F)) = (k : F) := by
    have hnat : byteAtN k 0 + (256 * byteAtN k 1 + 65536 * byteAtN k 2) = k := by
      unfold byteAtN; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  rw [show (checkU24Fn true).body =
    .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                       .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
      (.hint (.array .field 8) (.var "x") "bytes_le")
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .literal 0])
          (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b3", .literal 0])
            (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b4", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b5", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b6", .literal 0])
                  (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u24: high bytes must be zero")) [.var "b7", .literal 0])
                    (.letValue .wildcard
                      (.builtin (.assertEq (Lower.assertion "u24: bytes do not recompose"))
                        [.binary .add (.var "b0")
                          (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                            (.binary .mul (.literal 65536) (.var "b2"))), .var "x"])
                      (.tuple []))))))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    TypedGadgets.qualifyName_u8_from_fields, List.zip, List.zipWith]
  refine mkN_let_bytes8 (n := k) (cw.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
  refine mkN_check_pair (cw := cw) (k := k) (i := 0) (j := 1) (by simp [bytes8EnvN]) (by simp [bytes8EnvN]) ?_
  refine mkN_check_single (cw := cw) (k := k) (i := 2) (by simp [bytes8EnvN]) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb3])) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb4])) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb5])) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb6])) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb7])) ?_
  refine mkN_let_wild (mkN_assertEq_field
    (mkN_add (.var (by simp [bytes8EnvN]))
      (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
        (mkN_mul .literal (.var (by simp [bytes8EnvN])))))
    (.var (by simp [bytes8EnvN])) hrec) (.tuple .nil)

private theorem cw_check_u56_mkN (cw : U32ConstructiveWorld world)
    (k : Nat) (hk : k < natLimit) (h : Heap F) :
    EvalFnN world 2 (qualified "check_u56") [.field (k : F)] h (.tuple []) h := by
  refine .intro (cw.p_check_u56 _ (by simp [Value.type])) ?_
  have hb7 : byteAtN k 7 = 0 := byteAtN_eq_zero (by unfold natLimit at hk; omega)
  have hmod : k % natLimit = k := Nat.mod_eq_of_lt hk
  rw [show (checkU56Fn true).body =
    .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                       .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
      (.hint (.array .field 8) (.var "x") "bytes_le")
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u56: top byte must be zero")) [.var "b7", .literal 0])
                (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "u56: bytes do not recompose"))
                  [recompose7ExprNatN, .var "x"]) (.tuple []))))))) from rfl]
  simp only [recompose7ExprNatN, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    TypedGadgets.qualifyName_u8_from_fields, List.zip, List.zipWith]
  refine mkN_let_bytes8 (n := k) (cw.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
  refine mkN_check_7bytes cw ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb7])) ?_
  refine mkN_let_wild (mkN_assertEq_field (evalN_recompose7 (world := world) (d := 2))
    (.var (by simp [bytes8EnvN]; rfl)) (by simp [hmod])) (.tuple .nil)

private theorem cw_split_32_24_mkN (cw : U32ConstructiveWorld world)
    (k : Nat) (hk : k < natLimit) (h : Heap F) :
    EvalFnN world 2 (qualified "split_32_24") [.field (k : F)] h
      (.tuple [.field ((k % 4294967296 : Nat) : F), .field ((k / 4294967296 : Nat) : F)]) h := by
  refine .intro (cw.p_split_32_24 _ (by simp [Value.type])) ?_
  have hb7 : byteAtN k 7 = 0 := byteAtN_eq_zero (by unfold natLimit at hk; omega)
  have hloF :
      (byteAtN k 0 : F) + (((256 : Nat) : F) * (byteAtN k 1 : F) +
        (((65536 : Nat) : F) * (byteAtN k 2 : F) + ((16777216 : Nat) : F) * (byteAtN k 3 : F))) =
      ((k % 4294967296 : Nat) : F) := by
    have hnat : byteAtN k 0 + (256 * byteAtN k 1 + (65536 * byteAtN k 2 + 16777216 * byteAtN k 3)) =
        k % 4294967296 := by unfold byteAtN; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hhiF :
      (byteAtN k 4 : F) + (((256 : Nat) : F) * (byteAtN k 5 : F) + ((65536 : Nat) : F) * (byteAtN k 6 : F)) =
      ((k / 4294967296 : Nat) : F) := by
    have hnat : byteAtN k 4 + (256 * byteAtN k 5 + 65536 * byteAtN k 6) = k / 4294967296 := by
      unfold byteAtN natLimit at *; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hrecomp :
      ((k % 4294967296 : Nat) : F) + ((2 ^ 32 : Nat) : F) * ((k / 4294967296 : Nat) : F) = (k : F) := by
    have hnat : k % 4294967296 + 2 ^ 32 * (k / 4294967296) = k := by omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  rw [show (split32_24Fn true).body =
    .letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                       .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
      (.hint (.array .field 8) (.var "x") "bytes_le")
      (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "split_32_24: top byte must be zero"))
                [.var "b7", .literal 0])
                (.letValue (.bind "lo")
                  (.binary .add (.var "b0")
                    (.binary .add (.binary .mul (.literal 256) (.var "b1"))
                      (.binary .add (.binary .mul (.literal 65536) (.var "b2"))
                        (.binary .mul (.literal 16777216) (.var "b3")))))
                  (.letValue (.bind "hi")
                    (.binary .add (.var "b4")
                      (.binary .add (.binary .mul (.literal 256) (.var "b5"))
                        (.binary .mul (.literal 65536) (.var "b6"))))
                    (.letValue .wildcard
                      (.builtin (.assertEq (Lower.assertion "split_32_24: recomposition failed"))
                        [.binary .add (.var "lo") (.binary .mul (.literal (2 ^ 32)) (.var "hi")), .var "x"])
                      (.tuple [.var "lo", .var "hi"]))))))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    TypedGadgets.qualifyName_u8_from_fields, List.zip, List.zipWith]
  refine mkN_let_bytes8 (n := k) (cw.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
  refine mkN_check_7bytes cw ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp [bytes8EnvN]; rfl)) .literal (by simp [hb7])) ?_
  refine mkN_let_bind (v := .field ((k % 4294967296 : Nat) : F)) ?_ ?_
  · rw [← hloF]
    exact mkN_add (.var (by simp [bytes8EnvN]))
      (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
        (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
          (mkN_mul .literal (.var (by simp [bytes8EnvN])))))
  · refine mkN_let_bind (v := .field ((k / 4294967296 : Nat) : F)) ?_ ?_
    · rw [← hhiF]
      exact mkN_add (.var (by simp [bytes8EnvN]))
        (mkN_add (mkN_mul .literal (.var (by simp [bytes8EnvN])))
          (mkN_mul .literal (.var (by simp [bytes8EnvN]))))
    · refine mkN_let_wild (mkN_assertEq_field
        (mkN_add (.var (by simp)) (mkN_mul .literal (.var (by simp))))
        (.var (by simp [bytes8EnvN])) hrecomp) ?_
      exact .tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))

private theorem cw_sub_borrow_56_mkN (cw : U32ConstructiveWorld world)
    (a b : Nat) (ha : a < natLimit) (hb : b < natLimit) (h : Heap F) :
    EvalFnN world 2 (qualified "sub_borrow_56") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a - b : Nat) : F), .field ((if b ≤ a then 1 else 0 : Nat) : F)]) h := by
  refine .intro (cw.p_sub_borrow_56 _ (by simp [Value.type])) ?_
  let zNat : Nat := a + natLimit - b
  have hzF : (a : F) - (b : F) + (natLimit : F) = (zNat : F) := by
    have hle : b ≤ a + natLimit := by omega
    have hadd : zNat + b = a + natLimit := Nat.sub_add_cancel hle
    have hcast : (zNat : F) + (b : F) = (a : F) + (natLimit : F) := by
      have := congrArg (Nat.cast : Nat → F) hadd; simpa [Nat.cast_add] using this
    linear_combination -hcast
  have hb7_eq : byteAtN zNat 7 = if b ≤ a then 1 else 0 := by
    dsimp only [zNat, byteAtN]; unfold natLimit at *; split <;> omega
  have hb7_bool : (byteAtN zNat 7 : F) * ((byteAtN zNat 7 : F) - (1 : F)) = (0 : F) := by
    rw [hb7_eq]; split <;> simp
  have hrecomp :
      ((zNat % natLimit : Nat) : F) + (natLimit : F) * (byteAtN zNat 7 : F) = (zNat : F) := by
    have hnat : zNat % natLimit + natLimit * byteAtN zNat 7 = zNat := by
      dsimp only [zNat, byteAtN]; unfold natLimit at *; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  have hres0 : (byteAtN zNat 7 : F) * ((zNat % natLimit : Nat) : F) = ((a - b : Nat) : F) := by
    rw [hb7_eq]
    by_cases hba : b ≤ a
    · simp only [hba, ↓reduceIte, Nat.cast_one, one_mul]
      have hmod : zNat % natLimit = a - b := by dsimp only [zNat]; unfold natLimit at *; omega
      rw [hmod]
    · simp only [hba, ↓reduceIte, Nat.cast_zero, zero_mul]
      have hsub : a - b = 0 := by omega
      simp [hsub]
  rw [show (subBorrow56Fn true).body =
    .letValue (.bind "z") (.binary .add (.binary .sub (.var "x") (.var "y")) (.literal natLimit))
      (.letValue (.array [.bind "b0", .bind "b1", .bind "b2", .bind "b3",
                          .bind "b4", .bind "b5", .bind "b6", .bind "b7"])
        (.hint (.array .field 8) (.var "z") "bytes_le")
        (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b0", .var "b1"])
          (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b2", .var "b3"])
            (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b4", .var "b5"])
              (.letValue .wildcard (.call "UInt8::from_fields" (some []) [.var "b6", .literal 0])
                (.letValue .wildcard
                  (.builtin (.assertEq (Lower.assertion "sub_borrow_56: b7 not boolean"))
                    [.binary .mul (.var "b7") (.binary .sub (.var "b7") (.literal 1)), .literal 0])
                  (.letValue (.bind "lo") recompose7ExprNatN
                    (.letValue .wildcard
                      (.builtin (.assertEq (Lower.assertion "sub_borrow_56: recomposition failed"))
                        [.binary .add (.var "lo") (.binary .mul (.literal natLimit) (.var "b7")), .var "z"])
                      (.tuple [.binary .mul (.var "b7") (.var "lo"), .var "b7"]))))))))) from rfl]
  simp only [recompose7ExprNatN, qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    Nat.cast_one, TypedGadgets.qualifyName_u8_from_fields, List.zip, List.zipWith]
  refine mkN_let_bind (v := .field (zNat : F))
    (by rw [← hzF]; exact mkN_add (mkN_sub (.var (by simp)) (.var (by simp))) .literal) ?_
  refine mkN_let_bytes8 (n := zNat) (cw.typed_arr8 _ _ _ _ _ _ _ _) (.var (by simp; rfl)) ?_
  refine mkN_check_7bytes cw ?_
  refine mkN_let_wild
    (mkN_assertEq_field
      (mkN_mul (.var (by simp [bytes8EnvN])) (mkN_sub (.var (by simp [bytes8EnvN])) .literal))
      .literal hb7_bool) ?_
  refine mkN_let_bind (evalN_recompose7 (world := world) (d := 2)) ?_
  refine mkN_let_wild
    (mkN_assertEq_field
      (mkN_add (.var (by simp)) (mkN_mul .literal (.var (by simp [bytes8EnvN]))))
      (.var (by simp [bytes8EnvN])) hrecomp) ?_
  refine .tuple (.cons (middle := h) ?_ (.cons ?_ .nil))
  · rw [← hres0]; exact mkN_mul (.var (by simp [bytes8EnvN])) (.var (by simp))
  · rw [← hb7_eq]; exact .var (by simp [bytes8EnvN])

private theorem cw_mul_56_mkN (cw : U32ConstructiveWorld world)
    (a b : Nat) (ha : a < natLimit) (hb : b < natLimit) (hab : a * b < natLimit) (h : Heap F) :
    EvalFnN world 3 (qualified "mul_56") [.field (a : F), .field (b : F)] h
      (.field ((a * b : Nat) : F)) h := by
  refine .intro (cw.p_mul_56 _ (by simp [Value.type])) ?_
  rw [show mul56Fn.body =
    .letValue (.tuple [.bind "xlo", .bind "xhi"]) (.call "split_32_24" (some []) [.var "x"])
      (.letValue (.tuple [.bind "ylo", .bind "yhi"]) (.call "split_32_24" (some []) [.var "y"])
        (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "mul_56: high product overflow"))
          [.binary .mul (.var "xhi") (.var "yhi"), .literal 0])
          (.letValue (.bind "mid")
            (.binary .add (.binary .mul (.var "xlo") (.var "yhi")) (.binary .mul (.var "xhi") (.var "ylo")))
            (.letValue .wildcard (.call "check_u24" (some []) [.var "mid"])
              (.letValue (.bind "lo") (.binary .mul (.var "xlo") (.var "ylo"))
                (.letValue .wildcard (.call "check_u56" (some []) [.var "lo"])
                  (.letValue (.bind "prod")
                    (.binary .add (.var "lo") (.binary .mul (.literal (2 ^ 32)) (.var "mid")))
                    (.letValue .wildcard (.call "check_u56" (some []) [.var "prod"]) (.var "prod"))))))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map,
    Option.map_some, List.map, Nat.cast_zero, TypedGadgets.qualifyName_split_32_24,
    TypedGadgets.qualifyName_check_u24, TypedGadgets.qualifyName_check_u56, List.zip, List.zipWith]
  let alo : Nat := a % 4294967296
  let ahi : Nat := a / 4294967296
  let blo : Nat := b % 4294967296
  let bhi : Nat := b / 4294967296
  have ha_eq : a = alo + 4294967296 * ahi := by dsimp only [alo, ahi]; omega
  have hb_eq : b = blo + 4294967296 * bhi := by dsimp only [blo, bhi]; omega
  have hprod_eq : a * b = alo * blo + 4294967296 * (alo * bhi + ahi * blo) +
      4294967296 * 4294967296 * (ahi * bhi) := by rw [ha_eq, hb_eq]; ring
  have hhi0 : ahi * bhi = 0 := by
    by_contra hne
    have hge1 : 1 ≤ ahi * bhi := Nat.pos_of_ne_zero hne
    have hbig : 4294967296 * 4294967296 ≤ a * b := by
      have h1 := Nat.mul_le_mul_left (4294967296 * 4294967296) hge1
      omega
    unfold natLimit at hab; omega
  let mid : Nat := alo * bhi + ahi * blo
  let lo : Nat := alo * blo
  have hprod_ab : lo + 4294967296 * mid = a * b := by
    dsimp only [lo, mid]; rw [hprod_eq, hhi0]; ring
  have hmid_lt : mid < 16777216 := by unfold natLimit at hab; omega
  have hlo_lt : lo < natLimit := by omega
  have hhi0F : (ahi : F) * (bhi : F) = (0 : F) := by
    have := congrArg (Nat.cast : Nat → F) hhi0; simpa [Nat.cast_mul] using this
  have hmidF : (alo : F) * (bhi : F) + (ahi : F) * (blo : F) = (mid : F) := by
    simp [mid, Nat.cast_add, Nat.cast_mul]
  have hloF : (alo : F) * (blo : F) = (lo : F) := by simp [lo, Nat.cast_mul]
  have hprodF : (lo : F) + ((2 ^ 32 : Nat) : F) * (mid : F) = ((a * b : Nat) : F) := by
    have := congrArg (Nat.cast : Nat → F) hprod_ab
    simpa [Nat.cast_add, Nat.cast_mul] using this
  refine mkN_let_tuple2
    (mkN_call (cw_split_32_24_mkN cw a ha h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_tuple2
    (mkN_call (cw_split_32_24_mkN cw b hb h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_wild
    (mkN_assertEq_field (mkN_mul (.var (by simp [ahi])) (.var (by simp [bhi])))
      .literal hhi0F) ?_
  refine mkN_let_bind (v := .field (mid : F)) ?_ ?_
  · rw [← hmidF]
    exact mkN_add (mkN_mul (.var (by simp [alo])) (.var (by simp [bhi])))
      (mkN_mul (.var (by simp [ahi])) (.var (by simp [blo])))
  refine mkN_let_wild
    (mkN_call (cw_check_u24_mkN cw mid hmid_lt h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_bind (v := .field (lo : F)) ?_ ?_
  · rw [← hloF]
    exact mkN_mul (.var (by simp [alo])) (.var (by simp [blo]))
  refine mkN_let_wild
    (mkN_call (cw_check_u56_mkN cw lo hlo_lt h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_bind (v := .field ((a * b : Nat) : F)) ?_ ?_
  · rw [← hprodF]
    exact mkN_add (.var (by simp)) (mkN_mul .literal (.var (by simp)))
  refine mkN_let_wild
    (mkN_call (cw_check_u56_mkN cw (a * b) hab h) (.cons (.var (by simp)) .nil)) ?_
  exact .var (by simp)

private theorem cw_divmod_56_mkN (cw : U32ConstructiveWorld world)
    (a b : Nat) (ha : a < natLimit) (hbPos : 0 < b) (hb : b < natLimit) (h : Heap F) :
    EvalFnN world 4 (qualified "divmod_56") [.field (a : F), .field (b : F)] h
      (.tuple [.field ((a / b : Nat) : F), .field ((a % b : Nat) : F)]) h := by
  refine .intro (cw.p_divmod_56 _ (by simp [Value.type])) ?_
  rw [show divmod56Fn.body =
    .letValue (.tuple [.bind "q", .bind "r"])
      (.hint (.tuple [.field, .field]) (.tuple [.var "x", .var "y"]) "ixcc.divmod")
      (.letValue (.bind "p") (.call "mul_56" (some []) [.var "q", .var "y"])
        (.letValue .wildcard (.call "check_u56" (some []) [.var "r"])
          (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "divmod_56: q*y + r = x"))
            [.binary .add (.var "p") (.var "r"), .var "x"])
            (.letValue (.tuple [.wildcard, .bind "ge"]) (.call "sub_borrow_56" (some []) [.var "r", .var "y"])
              (.letValue .wildcard (.builtin (.assertEq (Lower.assertion "divmod_56: r < y")) [.var "ge", .literal 0])
                (.tuple [.var "q", .var "r"])))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
    TypedGadgets.qualifyName_mul_56, TypedGadgets.qualifyName_check_u56,
    TypedGadgets.qualifyName_sub_borrow_56, List.zip, List.zipWith]
  let q : Nat := a / b
  let r : Nat := a % b
  have hqLt : q < natLimit := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  have hrLtB : r < b := Nat.mod_lt a hbPos
  have hrLt : r < natLimit := Nat.lt_trans hrLtB hb
  have hdiv : q * b + r = a := by dsimp only [q, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod a b
  have hqbLt : q * b < natLimit := by omega
  have hdivF : ((q * b : Nat) : F) + (r : F) = (a : F) := by
    have := congrArg (Nat.cast : Nat → F) hdiv; simpa [Nat.cast_add, Nat.cast_mul] using this
  have hsubR : EvalFnN world 2 (qualified "sub_borrow_56") [.field (r : F), .field (b : F)] h
      (.tuple [.field ((r - b : Nat) : F), .field (0 : F)]) h := by
    have hnot : ¬ (b ≤ r) := by omega
    simpa [hnot] using cw_sub_borrow_56_mkN cw r b hrLt hb h
  let wit : Constant F := .tuple [.field (q : F), .field (r : F)]
  have hvalEq : (wit.toValue : SourceValue F) = .tuple [.field (q : F), .field (r : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  refine mkN_let_tuple2
    (hvalEq ▸ EvalExprN.hint (.tuple (.cons (.var (by simp; rfl)) (.cons (.var (by simp; rfl)) .nil)))
      (cw.typed_tup2 _ _)) ?_
  refine mkN_let_bind
    (mkN_call (cw_mul_56_mkN cw q b hqLt hb hqbLt h) (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
  refine mkN_let_wild
    (mkN_call (cw_check_u56_mkN cw r hrLt h) (.cons (.var (by simp)) .nil)) ?_
  refine mkN_let_wild (mkN_assertEq_field (mkN_add (.var (by simp)) (.var (by simp))) (.var (by simp)) hdivF) ?_
  refine mkN_let_tuple2_wild1
    (mkN_call hsubR (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
  refine mkN_let_wild (mkN_assertEq_field (.var (by simp)) .literal rfl) ?_
  exact .tuple (.cons (.var (by simp [q])) (.cons (.var (by simp [r])) .nil))

private theorem cw_pow_56_loop_mkN (cw : U32ConstructiveWorld world) :
    ∀ (m : Nat) (base exp acc : Nat) (h : Heap F),
      exp < 2 ^ m → exp < natLimit → 0 < base → 0 < acc → acc * base ^ exp < natLimit →
      EvalFnN world (5 + m) (qualified "pow_56_loop")
        [.field (base : F), .field (exp : F), .field (acc : F)] h
        (.field ((acc * base ^ exp : Nat) : F)) h := by
  intro m
  induction m with
  | zero =>
    intro base exp acc h hexp _ _ _ _
    have he0 : exp = 0 := by omega
    subst he0
    refine .intro (cw.p_pow_56_loop _ (by simp [Value.type])) ?_
    rw [show pow56LoopFn.body =
      .matchValue (.var "exp")
        [(.literal 0, .var "acc"),
         (.wildcard,
          .letValue (.tuple [.bind "half", .bind "bit"])
            (.call "divmod_56" (some []) [.var "exp", .literal 2])
            (.letValue (.bind "acc2")
              (.matchValue (.var "bit")
                [(.literal 0, .var "acc"),
                 (.wildcard, .call "mul_56" (some []) [.var "acc", .var "base"])])
              (.matchValue (.var "half")
                [(.literal 0, .var "acc2"),
                 (.wildcard,
                  .letValue (.bind "b2") (.call "mul_56" (some []) [.var "base", .var "base"])
                    (.call "pow_56_loop" (some []) [.var "b2", .var "half", .var "acc2"]))])))] from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_divmod_56, TypedGadgets.qualifyName_mul_56,
      TypedGadgets.qualifyName_pow_56_loop, List.zip, List.zipWith, Nat.pow_zero, Nat.mul_one]
    exact mkN_match_lit_hit (.var (by simp)) (.var (by simp))
  | succ m ih =>
    intro base exp acc h hexp hexpLt hbasePos haccPos hbound
    refine .intro (cw.p_pow_56_loop _ (by simp [Value.type])) ?_
    rw [show pow56LoopFn.body =
      .matchValue (.var "exp")
        [(.literal 0, .var "acc"),
         (.wildcard,
          .letValue (.tuple [.bind "half", .bind "bit"])
            (.call "divmod_56" (some []) [.var "exp", .literal 2])
            (.letValue (.bind "acc2")
              (.matchValue (.var "bit")
                [(.literal 0, .var "acc"),
                 (.wildcard, .call "mul_56" (some []) [.var "acc", .var "base"])])
              (.matchValue (.var "half")
                [(.literal 0, .var "acc2"),
                 (.wildcard,
                  .letValue (.bind "b2") (.call "mul_56" (some []) [.var "base", .var "base"])
                    (.call "pow_56_loop" (some []) [.var "b2", .var "half", .var "acc2"]))])))] from rfl]
    simp only [qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, Option.map_some, List.map, Nat.cast_zero,
      TypedGadgets.qualifyName_divmod_56, TypedGadgets.qualifyName_mul_56,
      TypedGadgets.qualifyName_pow_56_loop, List.zip, List.zipWith]
    by_cases he0 : exp = 0
    · subst he0
      simp only [Nat.pow_zero, Nat.mul_one]
      exact mkN_match_lit_hit (.var (by simp)) (.var (by simp))
    · have hexpPos : 0 < exp := Nat.pos_of_ne_zero he0
      have hexpNeF : (exp : F) ≠ (0 : F) := cw.fc.ne_zero_of_pos56 hexpPos hexpLt
      refine mkN_match_lit_miss hexpNeF (.var (by simp)) ?_
      refine mkN_let_tuple2
        (mkN_call (cw_divmod_56_mkN cw exp 2 hexpLt (by omega) (by unfold natLimit; omega) h)
          (.cons (.var (by simp)) (.cons .literal .nil))) ?_
      let half : Nat := exp / 2
      let bit : Nat := exp % 2
      let acc2 : Nat := if bit = 0 then acc else acc * base
      have haccLt : acc < natLimit := by
        have h1 : 1 ≤ base ^ exp := Nat.one_le_pow exp base hbasePos
        have h2 : acc ≤ acc * base ^ exp := Nat.le_mul_of_pos_right acc h1
        omega
      have hbaseLt : base < natLimit := by
        have h1 : base ≤ base ^ exp := Nat.le_self_pow he0 base
        have h2 : base ^ exp ≤ acc * base ^ exp := Nat.le_mul_of_pos_left _ haccPos
        omega
      have haccBaseLt : acc * base < natLimit := by
        have h1 : base ≤ base ^ exp := Nat.le_self_pow he0 base
        have h2 : acc * base ≤ acc * base ^ exp := Nat.mul_le_mul_left acc h1
        omega
      have hacc2Pos : 0 < acc2 := by
        dsimp only [acc2]; split
        · exact haccPos
        · exact Nat.mul_pos haccPos hbasePos
      have evAcc2 : EvalExprN world (5 + (m + 1)) []
          ([("half", .field (half : F)), ("bit", .field (bit : F))] ++
            [("base", .field (base : F)), ("exp", .field (exp : F)), ("acc", .field (acc : F))])
          (.matchValue (.var "bit")
            [(.literal (0 : F), .var "acc"),
             (.wildcard, .call (qualified "mul_56") (some []) [.var "acc", .var "base"])])
          h (.field (acc2 : F)) h := by
        by_cases hbit : bit = 0
        · have hacc2Eq : acc2 = acc := by simp [acc2, hbit]
          rw [hacc2Eq]
          exact mkN_match_lit_hit (by rw [show (0 : F) = (bit : F) by simp [hbit]]; exact .var (by simp))
            (.var (by simp))
        · have hbit1 : bit = 1 := by dsimp only [bit] at *; omega
          have hacc2Eq : acc2 = acc * base := by simp [acc2, hbit]
          rw [hacc2Eq]
          refine mkN_match_lit_miss (x := (bit : F)) (by rw [hbit1]; simp)
            (.var (by simp)) ?_
          exact mkN_call (cw_mul_56_mkN cw acc base haccLt hbaseLt haccBaseLt h)
            (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))
      refine mkN_let_bind evAcc2 ?_
      by_cases hhalf0 : half = 0
      · have hexp1 : exp = 1 := by dsimp only [half] at hhalf0; omega
        have hbit1 : bit = 1 := by dsimp only [bit]; omega
        have hresEq : acc2 = acc * base ^ exp := by simp [acc2, hbit1, hexp1]
        rw [← hresEq]
        exact mkN_match_lit_hit (by rw [show (0 : F) = (half : F) by simp [hhalf0]]; exact .var (by simp [half]))
          (.var (by simp))
      · have hhalfPos : 0 < half := Nat.pos_of_ne_zero hhalf0
        have hhalfLtM : half < 2 ^ m := by
          dsimp only [half]; rw [Nat.pow_succ] at hexp; omega
        have hhalfLt : half < natLimit := lt_of_le_of_lt (Nat.div_le_self exp 2) hexpLt
        have hhalfNeF : (half : F) ≠ (0 : F) := cw.fc.ne_zero_of_pos56 hhalfPos hhalfLt
        have hexpGe2 : 2 ≤ exp := by dsimp only [half] at hhalfPos; omega
        have hbbLt : base * base < natLimit := by
          have h1 : base * base = base ^ 2 := by ring
          have h2 : base ^ 2 ≤ base ^ exp := Nat.pow_le_pow_right hbasePos hexpGe2
          have h3 : base ^ exp ≤ acc * base ^ exp := Nat.le_mul_of_pos_left _ haccPos
          omega
        have hinv : acc2 * (base * base) ^ half = acc * base ^ exp := by
          have hpow2 : (base * base) ^ half = base ^ (2 * half) := by
            rw [Nat.pow_mul, Nat.pow_two]
          rw [hpow2]
          by_cases hbit : bit = 0
          · have h2h : 2 * half = exp := by dsimp only [half, bit] at *; omega
            simp [acc2, hbit, h2h]
          · have hbit1 : bit = 1 := by dsimp only [bit] at *; omega
            have h2h : 2 * half + 1 = exp := by dsimp only [half, bit] at *; omega
            simp only [acc2, hbit, ↓reduceIte]
            calc acc * base * base ^ (2 * half)
                = acc * (base ^ (2 * half) * base) := by ring
              _ = acc * base ^ (2 * half + 1) := by rw [← Nat.pow_succ]
              _ = acc * base ^ exp := by rw [h2h]
        refine mkN_match_lit_miss hhalfNeF (.var (by simp [half])) ?_
        refine mkN_let_bind
          (mkN_call (cw_mul_56_mkN cw base base hbaseLt hbaseLt hbbLt h)
            (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) ?_
        rw [← hinv]
        have hrecCall := ih (base * base) half acc2 h hhalfLtM hhalfLt
          (Nat.mul_pos hbasePos hbasePos) hacc2Pos (by rw [hinv]; exact hbound)
        exact mkN_call hrecCall
          (.cons (.var (by simp)) (.cons (.var (by simp [half])) (.cons (.var (by simp)) .nil)))

private theorem cw_pow_56_two_mkN (cw : U32ConstructiveWorld world)
    (k : Nat) (hk : k < 32) (h : Heap F) :
    EvalFnN world 11 (qualified "pow_56") [.field (2 : F), .field (k : F)] h
      (.field ((2 ^ k : Nat) : F)) h := by
  refine .intro (cw.p_pow_56 _ (by simp [Value.type])) ?_
  rw [show pow56Fn.body = .call "pow_56_loop" (some []) [.var "base", .var "exp", .literal 1] from rfl]
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, Option.map_some, List.map,
    Nat.cast_one, TypedGadgets.qualifyName_pow_56_loop, List.zip, List.zipWith]
  have hpowLt : 1 * 2 ^ k < natLimit := by
    have h1 : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold natLimit; omega
  have hloop := cw_pow_56_loop_mkN cw 5 2 k 1 h (by omega) (by unfold natLimit; omega)
    (by omega) (by omega) hpowLt
  exact mkN_call (by simpa [Nat.one_mul] using hloop)
    (.cons (.var (by simp)) (.cons (.var (by simp)) (.cons .literal .nil)))

private theorem cw_u32_mul_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb) (hr : isU32Val ((a * b) % U32.base) wr)
    (h : Heap F) :
    EvalFnN world 3 (qualified "u32_mul") [wa, wb] h wr h := by
  have haLt := isU32Val_lt ha
  have hbLt := isU32Val_lt hb
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩ := ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have haW : isU32Val (U32.pack a0 a1 a2 a3)
      (.tuple [.field (a0 : F), .field (a1 : F), .field (a2 : F), .field (a3 : F)]) :=
    ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, rfl, rfl⟩
  have hbW : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  set p : Nat := U32.pack a0 a1 a2 a3 * U32.pack b0 b1 b2 b3
  set lo : Nat := p % U32.base
  set hi : Nat := p / U32.base
  have hpBound : p ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    have h1 : U32.pack a0 a1 a2 a3 ≤ 2 ^ 32 - 1 := by unfold U32.base at haLt; omega
    have h2 : U32.pack b0 b1 b2 b3 ≤ 2 ^ 32 - 1 := by unfold U32.base at hbLt; omega
    exact Nat.mul_le_mul h1 h2
  have hloPack : lo = U32.pack (byteAtN p 0) (byteAtN p 1) (byteAtN p 2) (byteAtN p 3) := by
    unfold lo byteAtN U32.pack U32.base; omega
  have hhiPack : hi = U32.pack (byteAtN p 4) (byteAtN p 5) (byteAtN p 6) (byteAtN p 7) := by
    have hpLt64 : p < 2 ^ 64 := lt_of_le_of_lt hpBound (by decide)
    unfold hi byteAtN U32.pack U32.base; omega
  have hhiLt : hi < 2 ^ 32 - 1 := by
    have : p < (2 ^ 32 - 1) * U32.base := lt_of_le_of_lt hpBound (by unfold U32.base; decide)
    unfold hi U32.base at *; omega
  have hloW : isU32Val lo
      (.tuple [.field (byteAtN p 0 : F), .field (byteAtN p 1 : F),
               .field (byteAtN p 2 : F), .field (byteAtN p 3 : F)]) :=
    ⟨byteAtN p 0, byteAtN p 1, byteAtN p 2, byteAtN p 3,
      byteAtN_lt p 0, byteAtN_lt p 1, byteAtN_lt p 2, byteAtN_lt p 3, hloPack, rfl⟩
  have hhiW : isU32Val hi
      (.tuple [.field (byteAtN p 4 : F), .field (byteAtN p 5 : F),
               .field (byteAtN p 6 : F), .field (byteAtN p 7 : F)]) :=
    ⟨byteAtN p 4, byteAtN p 5, byteAtN p 6, byteAtN p 7,
      byteAtN_lt p 4, byteAtN_lt p 5, byteAtN_lt p 6, byteAtN_lt p 7, hhiPack, rfl⟩
  have hwrEq : wr = .tuple [.field (byteAtN p 0 : F), .field (byteAtN p 1 : F),
      .field (byteAtN p 2 : F), .field (byteAtN p 3 : F)] :=
    Peephole.isU32Val_val_unique hr hloW
  rw [hwrEq]
  refine .intro (cw.p_u32_mul _ (by simp [Value.type, u32CoreTy])) ?_
  rw [show u32MulFn.body =
    .letValue (.bind "p")
      (.binary .mul
        (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "a"]])
        (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "b"]]))
      (.letValue (.array [.bind "h0", .bind "h1", .bind "h2", .bind "h3",
                          .bind "h4", .bind "h5", .bind "h6", .bind "h7"])
        (.hint (.array .field 8) (.var "p") "bytes_le")
        (.letValue (.bind "lo")
          (.call "UInt32::from_fields" (some []) [.array [.var "h0", .var "h1", .var "h2", .var "h3"]])
          (.letValue (.bind "hi")
            (.call "UInt32::from_fields" (some []) [.array [.var "h4", .var "h5", .var "h6", .var "h7"]])
            (.letValue (.bind "hif")
              (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "hi"]])
              (.letValue .wildcard
                (.builtin (.assertEq (Lower.assertion "u32_mul: recomposition failed"))
                  [.binary .add
                    (.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "lo"]])
                    (.binary .mul (.literal (2 ^ 32)) (.var "hif")),
                   .var "p"])
                (.matchValue (.var "hif")
                  [(.literal (2 ^ 32 - 1),
                    .letValue .wildcard
                      (.builtin (.assertEq (Lower.assertion "u32_mul: hi = 2^32 - 1 overflow"))
                        [.literal 0, .literal 1])
                      (.var "lo")),
                   (.wildcard, .var "lo")])))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    TypedGadgets.qualifyName_u32_compact_field, TypedGadgets.qualifyName_u32_compact,
    TypedGadgets.qualifyName_u32_from_fields, Option.map_some,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, List.zip, List.zipWith]
  have hpCast : ((U32.pack a0 a1 a2 a3 : Nat) : F) * ((U32.pack b0 b1 b2 b3 : Nat) : F) = (p : F) := by
    simp [p, Nat.cast_mul]
  refine mkN_let_bind (v := .field (p : F))
    (by
      rw [← hpCast]
      exact mkN_mul
        (mkN_call (cw_compact_field_mkN cw _ h)
          (.cons (mkN_call (cw_compact_mkN cw haW h) (.cons (.var (by simp)) .nil)) .nil))
        (mkN_call (cw_compact_field_mkN cw _ h)
          (.cons (mkN_call (cw_compact_mkN cw hbW h) (.cons (.var (by simp)) .nil)) .nil))) ?_
  have hvalEq : ((bytes8ConstN F p).toValue : SourceValue F) =
      .tuple [.field (byteAtN p 0 : F), .field (byteAtN p 1 : F),
              .field (byteAtN p 2 : F), .field (byteAtN p 3 : F),
              .field (byteAtN p 4 : F), .field (byteAtN p 5 : F),
              .field (byteAtN p 6 : F), .field (byteAtN p 7 : F)] := by
    simp [bytes8ConstN, Constant.toValue, Value.mapAddress]
  refine .letValue (bindings :=
      [("h0", .field (byteAtN p 0 : F)), ("h1", .field (byteAtN p 1 : F)),
       ("h2", .field (byteAtN p 2 : F)), ("h3", .field (byteAtN p 3 : F)),
       ("h4", .field (byteAtN p 4 : F)), ("h5", .field (byteAtN p 5 : F)),
       ("h6", .field (byteAtN p 6 : F)), ("h7", .field (byteAtN p 7 : F))])
    (hvalEq ▸ EvalExprN.hint (.var (by simp; rfl)) (cw.typed_arr8 _ _ _ _ _ _ _ _))
    (matchPat_array8 "h0" "h1" "h2" "h3" "h4" "h5" "h6" "h7" _ _ _ _ _ _ _ _) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hloW h)
      (.cons (.array (.cons (.var (by simp)) (.cons (.var (by simp))
        (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))) .nil)) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hhiW h)
      (.cons (.array (.cons (.var (by simp)) (.cons (.var (by simp))
        (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))) .nil)) ?_
  refine mkN_let_bind
    (mkN_call (cw_compact_field_mkN cw _ h)
      (.cons (mkN_call (cw_compact_mkN cw hhiW h) (.cons (.var (by simp)) .nil)) .nil)) ?_
  have hrec : (lo : F) + ((2 ^ 32 : Nat) : F) * (hi : F) = (p : F) := by
    have hnat : lo + 2 ^ 32 * hi = p := by unfold lo hi U32.base; omega
    have := congrArg (Nat.cast : Nat → F) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  refine mkN_let_wild
    (mkN_assertEq_field
      (mkN_add
        (mkN_call (cw_compact_field_mkN cw _ h)
          (.cons (mkN_call (cw_compact_mkN cw hloW h) (.cons (.var (by simp)) .nil)) .nil))
        (mkN_mul .literal (.var (by simp))))
      (.var (by simp)) hrec) ?_
  have hhiNeF : (hi : F) ≠ ((2 ^ 32 - 1 : Nat) : F) := by
    intro heq
    have hEqNat : hi = 2 ^ 32 - 1 :=
      cw.fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) heq
    omega
  exact mkN_match_lit_miss hhiNeF (.var (by simp)) (.var (by simp))

/-- Constructive depth-3 builder for `Prog::u32_of_field`. -/
theorem cw_u32_of_field_mkN (cw : U32ConstructiveWorld world)
    {n : Nat} (hn : n < natLimit) {w : SourceValue F} (hw : isU32Val (n % U32.base) w)
    (h : Heap F) :
    EvalFnN world 3 (qualified "u32_of_field") [.field (n : F)] h w h := by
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
    have h6eq : b6 = hi / 65536 := Nat.mod_eq_of_lt (by omega)
    unfold b4 b5 U32.pack; omega
  have hrecomp : U32.pack b0 b1 b2 b3 + 2 ^ 32 * U32.pack b4 b5 b6 0 = n := by
    rw [← hloPack, ← hhiPack]; unfold hi U32.base; omega
  have hloVal : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, h0, h1, h2, h3, rfl, rfl⟩
  have hhiVal : isU32Val (U32.pack b4 b5 b6 0)
      (.tuple [.field (b4 : F), .field (b5 : F), .field (b6 : F), .field ((0 : Nat) : F)]) :=
    ⟨b4, b5, b6, 0, h4, h5, h6, by omega, rfl, rfl⟩
  refine .intro (cw.p_u32_of_field _ (by simp [Value.type])) ?_
  rw [show u32OfFieldFn.body =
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
              (.var "lo"))))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    TypedGadgets.qualifyName_u32_from_fields, TypedGadgets.qualifyName_u32_compact_field,
    TypedGadgets.qualifyName_u32_compact, Option.map_some,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, List.zip, List.zipWith]
  let wit : Constant F := Value.tuple
    [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
     .field (b4 : F), .field (b5 : F), .field (b6 : F), .field ((0 : Nat) : F)]
  have hvalEq : (wit.toValue : SourceValue F) =
      Value.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F),
                   .field (b4 : F), .field (b5 : F), .field (b6 : F), .field ((0 : Nat) : F)] := by
    simp [wit, Constant.toValue, Value.mapAddress]
  refine .letValue (bindings :=
      [("h0", .field (b0 : F)), ("h1", .field (b1 : F)), ("h2", .field (b2 : F)), ("h3", .field (b3 : F)),
       ("h4", .field (b4 : F)), ("h5", .field (b5 : F)), ("h6", .field (b6 : F)), ("h7", .field ((0 : Nat) : F))])
    (hvalEq ▸ EvalExprN.hint (.var (by simp; rfl)) (cw.typed_arr8 _ _ _ _ _ _ _ _))
    (matchPat_array8 "h0" "h1" "h2" "h3" "h4" "h5" "h6" "h7" _ _ _ _ _ _ _ _) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hloVal h)
      (.cons (.array (.cons (.var (by simp)) (.cons (.var (by simp))
        (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))) .nil)) ?_
  refine mkN_let_bind
    (mkN_call (cw_from_fields_mkN cw hhiVal h)
      (.cons (.array (.cons (.var (by simp)) (.cons (.var (by simp))
        (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))) .nil)) ?_
  refine mkN_let_wild
    (mkN_assertEq_field (.var (by simp; rfl)) .literal (by simp)) ?_
  have hcast : ((U32.pack b0 b1 b2 b3 : Nat) : F) +
      ((4294967296 : Nat) : F) * ((U32.pack b4 b5 b6 0 : Nat) : F) = (n : F) := by
    rw [← Nat.cast_mul, ← Nat.cast_add]; exact congrArg Nat.cast hrecomp
  have hcast' : ((U32.pack b0 b1 b2 b3 : Nat) : F) +
      (4294967296 : F) * ((U32.pack b4 b5 b6 0 : Nat) : F) = (n : F) := by
    simpa only [Nat.cast_ofNat] using hcast
  refine mkN_let_wild
    (mkN_assertEq_field
      (mkN_add
        (mkN_call (cw_compact_field_mkN cw _ h)
          (.cons (mkN_call (cw_compact_mkN cw hloVal h) (.cons (.var (by simp)) .nil)) .nil))
        (mkN_mul .literal
          (mkN_call (cw_compact_field_mkN cw _ h)
            (.cons (mkN_call (cw_compact_mkN cw hhiVal h) (.cons (.var (by simp)) .nil)) .nil))))
      (.var (by simp)) hcast') ?_
  exact .var (by simp)

/-- Constructive depth-12 builder for `Prog::u32_shr`. -/
theorem cw_shr_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb) (hr : isU32Val (a >>> (b % 32)) wr) (h : Heap F) :
    EvalFnN world 12 (qualified "u32_shr") [wa, wb] h wr h := by
  have haLt := isU32Val_lt ha
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have hbW : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  have haTy : wa.type = u32CoreTy := by
    obtain ⟨a0, a1, a2, a3, _, _, _, _, _, rfl⟩ := ha
    simp [Value.type, u32CoreTy]
  refine .intro (cw.p_u32_shr _ (by simp [Value.type, u32CoreTy, haTy])) ?_
  rw [show u32ShrFn.body =
    .letValue (.bind "s")
      (.call "UInt8::to_field" (some [])
        [.index (.call "UInt32::to_bytes" (some []) [.var "b"]) 0])
      (.letValue (.tuple [.wildcard, .bind "k"])
        (.call "divmod_56" (some []) [.var "s", .literal 32])
        (.letValue (.bind "p")
          (.call "pow_56" (some []) [.literal 2, .var "k"])
          (.letValue (.tuple [.bind "q", .wildcard])
            (.call "divmod_56" (some [])
              [.call "UInt32::compact_field" (some []) [.call "UInt32::compact" (some []) [.var "a"]],
               .var "p"])
            (.call "UInt32::from_field" (some []) [.var "q"])))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, TypedGadgets.qualifyName_u8_to_field,
    TypedGadgets.qualifyName_u32_to_bytes, TypedGadgets.qualifyName_divmod_56,
    TypedGadgets.qualifyName_pow_56, TypedGadgets.qualifyName_u32_compact_field,
    TypedGadgets.qualifyName_u32_compact, TypedGadgets.qualifyName_u32_from_field,
    Option.map_some, Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map,
    List.zip, List.zipWith]
  refine mkN_let_bind (v := .field (b0 : F))
    (mkN_call (cw_u8_to_field cw (b0 : F) h)
      (.cons (.index
        (mkN_call (cw_u32_to_bytes cw hbW h) (.cons (.var (by simp)) .nil))
        (by simp [projectValue])) .nil)) ?_
  refine mkN_let_tuple2_wild1
    (mkN_call (cw_divmod_56_mkN cw b0 32 (by unfold natLimit; omega) (by omega) (by unfold natLimit; omega) h)
      (.cons (.var (by simp)) (.cons .literal .nil))) ?_
  have hkLt : b0 % 32 < 32 := Nat.mod_lt b0 (by omega)
  have hkMod : b0 % 32 = U32.pack b0 b1 b2 b3 % 32 := by unfold U32.pack; omega
  refine mkN_let_bind
    (mkN_call (cw_pow_56_two_mkN cw (b0 % 32) hkLt h)
      (.cons .literal (.cons (.var (by simp)) .nil))) ?_
  have hpowPos : 0 < 2 ^ (b0 % 32) := Nat.two_pow_pos _
  have hpowLt : 2 ^ (b0 % 32) < natLimit := by
    have h1 : 2 ^ (b0 % 32) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold natLimit; omega
  have haLt56 : a < natLimit := lt_trans haLt (by unfold U32.base natLimit; omega)
  refine mkN_let_tuple2_wild2
    (mkN_call (cw_divmod_56_mkN cw a (2 ^ (b0 % 32)) haLt56 hpowPos hpowLt h)
      (.cons (mkN_call (cw_compact_field_mkN cw _ h)
        (.cons (mkN_call (cw_compact_mkN cw ha h) (.cons (.var (by simp)) .nil)) .nil))
      (.cons (.var (by simp)) .nil))) ?_
  have hqEq : a / 2 ^ (b0 % 32) = a >>> (U32.pack b0 b1 b2 b3 % 32) := by
    rw [Nat.shiftRight_eq_div_pow, hkMod]
  exact mkN_call (by rw [← hqEq] at hr; exact cw_from_field_mkN cw hr h) (.cons (.var (by simp)) .nil)

/-- Constructive depth-12 builder for `Prog::u32_shl`. -/
theorem cw_shl_mkN (cw : U32ConstructiveWorld world)
    {a b : Nat} {wa wb wr : SourceValue F}
    (ha : isU32Val a wa) (hb : isU32Val b wb)
    (hr : isU32Val ((a <<< (b % 32)) % U32.base) wr) (h : Heap F) :
    EvalFnN world 12 (qualified "u32_shl") [wa, wb] h wr h := by
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩ := hb
  have hbW : isU32Val (U32.pack b0 b1 b2 b3)
      (.tuple [.field (b0 : F), .field (b1 : F), .field (b2 : F), .field (b3 : F)]) :=
    ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩
  have haTy : wa.type = u32CoreTy := by
    obtain ⟨a0, a1, a2, a3, _, _, _, _, _, rfl⟩ := ha
    simp [Value.type, u32CoreTy]
  refine .intro (cw.p_u32_shl _ (by simp [Value.type, u32CoreTy, haTy])) ?_
  rw [show u32ShlFn.body =
    .letValue (.bind "s")
      (.call "UInt8::to_field" (some [])
        [.index (.call "UInt32::to_bytes" (some []) [.var "b"]) 0])
      (.letValue (.tuple [.wildcard, .bind "k"])
        (.call "divmod_56" (some []) [.var "s", .literal 32])
        (.letValue (.bind "p")
          (.call "pow_56" (some []) [.literal 2, .var "k"])
          (.call "u32_mul" (some [])
            [.var "a", .call "UInt32::from_field" (some []) [.var "p"]]))) from rfl]
  simp only [qualifyExprF, qualifyExpr, qualifyPat, TypedGadgets.qualifyName_u8_to_field,
    TypedGadgets.qualifyName_u32_to_bytes, TypedGadgets.qualifyName_divmod_56,
    TypedGadgets.qualifyName_pow_56, TypedGadgets.qualifyName_u32_mul,
    TypedGadgets.qualifyName_u32_from_field, Option.map_some,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, List.zip, List.zipWith]
  refine mkN_let_bind (v := .field (b0 : F))
    (mkN_call (cw_u8_to_field cw (b0 : F) h)
      (.cons (.index
        (mkN_call (cw_u32_to_bytes cw hbW h) (.cons (.var (by simp)) .nil))
        (by simp [projectValue])) .nil)) ?_
  refine mkN_let_tuple2_wild1
    (mkN_call (cw_divmod_56_mkN cw b0 32 (by unfold natLimit; omega) (by omega) (by unfold natLimit; omega) h)
      (.cons (.var (by simp)) (.cons .literal .nil))) ?_
  have hkLt : b0 % 32 < 32 := Nat.mod_lt b0 (by omega)
  have hkMod : b0 % 32 = U32.pack b0 b1 b2 b3 % 32 := by unfold U32.pack; omega
  refine mkN_let_bind
    (mkN_call (cw_pow_56_two_mkN cw (b0 % 32) hkLt h)
      (.cons .literal (.cons (.var (by simp)) .nil))) ?_
  have hpowLt32 : 2 ^ (b0 % 32) < U32.base := by
    have h1 : 2 ^ (b0 % 32) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold U32.base; omega
  have hpW : isU32Val (2 ^ (b0 % 32)) (u32WordOfNat F (2 ^ (b0 % 32))) :=
    isU32Val_u32WordOfNat hpowLt32
  have hshlEq : (a * 2 ^ (b0 % 32)) % U32.base = (a <<< (U32.pack b0 b1 b2 b3 % 32)) % U32.base := by
    rw [Nat.shiftLeft_eq, hkMod]
  exact mkN_call (cw_u32_mul_mkN cw ha hpW (hshlEq ▸ hr) h)
    (.cons (.var (by simp))
      (.cons (mkN_call (cw_from_field_mkN cw hpW h) (.cons (.var (by simp)) .nil)) .nil))

end ConstructiveBuilders

/-! ### Part 6D: Remaining Soundness Specs & `u32WorldSpecBounded_of_check` -/

section SoundnessAssembly

variable {world : World F}

private theorem eval_u32_from_fields_any_of_lib (lib : U32LibraryWorld world)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::from_fields" [v] h r h') :
    (∃ n, isU32Val n r) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv lib.u32_from_fields rfl ev
  obtain ⟨vb0, vb1, _, ev1, k1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨vr0, vr1, _, _, evr0, evr1, cal1⟩ := evalExpr_call2_inv ev1
  obtain ⟨_, evx0, _⟩ := evalExpr_index_inv evr0
  obtain ⟨hl0, rfl⟩ := evalExpr_var_inv evx0; simp at hl0; subst hl0
  obtain ⟨_, evx1, _⟩ := evalExpr_index_inv evr1
  obtain ⟨hl1, rfl⟩ := evalExpr_var_inv evx1; simp at hl1; subst hl1
  have hu8 : ∀ v1 v2 h1 r1 h2, EvalFn world "UInt8::from_fields" [v1, v2] h1 r1 h2 →
      r1 = .tuple [v1, v2] ∧ h2 = h1 ∧ ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F) := by
    intro v1 v2 h1 r1 h2 e
    obtain ⟨_, b⟩ := evalFn_plain_inv lib.u8_from_fields rfl e
    obtain ⟨_, _, hcall, hret⟩ := evalExpr_let_wildcard_inv b
    obtain ⟨va, vb, _, _, eva, evb, hcal⟩ := evalExpr_call2_inv hcall
    obtain ⟨hla, rfl⟩ := evalExpr_var_inv eva; simp at hla; subst hla
    obtain ⟨hlb, rfl⟩ := evalExpr_var_inv evb; simp at hlb; subst hlb
    obtain ⟨_, rfl, a, b', ha, hb, rfl, rfl⟩ := lib.maps.range_pair _ _ _ _ _ hcal
    obtain ⟨va', vb', _, eva', evb', rfl⟩ := evalExpr_tuple2_inv hret
    obtain ⟨hla', rfl⟩ := evalExpr_var_inv eva'; simp at hla'; subst hla'
    obtain ⟨hlb', rfl⟩ := evalExpr_var_inv evb'; simp at hlb'; subst hlb'
    exact ⟨rfl, rfl, a, b', ha, hb, rfl, rfl⟩
  obtain ⟨heq1, rfl, b0, b1, hb0, hb1, rfl, rfl⟩ := hu8 _ _ _ _ _ cal1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq1
  obtain ⟨rfl, rfl⟩ := heq1
  obtain ⟨vb2, vb3, _, ev2, k2⟩ := evalExpr_let_tuple2_inv k1
  obtain ⟨vr2, vr3, _, _, evr2, evr3, cal2⟩ := evalExpr_call2_inv ev2
  obtain ⟨_, evx2, _⟩ := evalExpr_index_inv evr2
  obtain ⟨hl2, rfl⟩ := evalExpr_var_inv evx2; simp at hl2; subst hl2
  obtain ⟨_, evx3, _⟩ := evalExpr_index_inv evr3
  obtain ⟨hl3, rfl⟩ := evalExpr_var_inv evx3; simp at hl3; subst hl3
  obtain ⟨heq2, rfl, b2, b3, hb2, hb3, rfl, rfl⟩ := hu8 _ _ _ _ _ cal2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq2
  obtain ⟨rfl, rfl⟩ := heq2
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv k2
  obtain ⟨hlu0, rfl⟩ := evalExpr_var_inv e0; simp at hlu0; subst hlu0
  obtain ⟨hlu1, rfl⟩ := evalExpr_var_inv e1; simp at hlu1; subst hlu1
  obtain ⟨hlu2, rfl⟩ := evalExpr_var_inv e2; simp at hlu2; subst hlu2
  obtain ⟨hlu3, rfl⟩ := evalExpr_var_inv e3; simp at hlu3; subst hlu3
  exact ⟨⟨U32.pack b0 b1 b2 b3, b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl⟩, rfl⟩

private theorem eval_u32_of_field_any (fc : FieldCompatible64 F)
    (u32 : TypedGadgets.U32Contracts world)
    (hfn : WorldHasFn world (qualified "u32_of_field") ["x"] (qualifyExprF F u32OfFieldFn.body))
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world (qualified "u32_of_field") [v] h r h') :
    (∃ k : Nat, k < natLimit ∧ v = .field (k : F) ∧ isU32Val (k % U32.base) r) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn
    (by rw [isPlainExpr_qualifyExprF]; exact isPlainExpr_u32OfFieldFn) ev
  rw [show u32OfFieldFn.body =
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
              (.var "lo"))))) from rfl] at body
  simp only [qualifyExprF, qualifyExpr, qualifyPat, qualifyTy,
    TypedGadgets.qualifyName_u32_from_fields, TypedGadgets.qualifyName_u32_compact_field,
    TypedGadgets.qualifyName_u32_compact, Option.map_some,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, Nat.cast_zero] at body
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, _, evh, k1⟩ := evalExpr_let_array8_inv body
  obtain ⟨_, evx⟩ := evalExpr_hint_inv evh
  obtain ⟨_, rfl⟩ := evalExpr_var_inv evx
  obtain ⟨vlo, _, evlo, k2⟩ := evalExpr_let_bind_inv k1
  obtain ⟨va1, _, eva1, cff1⟩ := evalExpr_call1_inv evlo
  obtain ⟨u0, u1, u2, u3, _, _, _, e0, e1, e2, e3, rfl⟩ := TypedGadgets.evalExpr_array4_inv eva1
  obtain ⟨hl0, rfl⟩ := evalExpr_var_inv e0; simp at hl0; subst hl0
  obtain ⟨hl1, rfl⟩ := evalExpr_var_inv e1; simp at hl1; subst hl1
  obtain ⟨hl2, rfl⟩ := evalExpr_var_inv e2; simp at hl2; subst hl2
  obtain ⟨hl3, rfl⟩ := evalExpr_var_inv e3; simp at hl3; subst hl3
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, rfl, rfl, rfl, rfl, hloVal, rfl⟩ :=
    u32.from_fields _ _ _ _ _ _ _ cff1
  obtain ⟨vhi, _, evhi, k3⟩ := evalExpr_let_bind_inv k2
  obtain ⟨va2, _, eva2, cff2⟩ := evalExpr_call1_inv evhi
  obtain ⟨u4, u5, u6, u7, _, _, _, e4, e5, e6, e7, rfl⟩ := TypedGadgets.evalExpr_array4_inv eva2
  obtain ⟨hl4, rfl⟩ := evalExpr_var_inv e4; simp at hl4; subst hl4
  obtain ⟨hl5, rfl⟩ := evalExpr_var_inv e5; simp at hl5; subst hl5
  obtain ⟨hl6, rfl⟩ := evalExpr_var_inv e6; simp at hl6; subst hl6
  obtain ⟨hl7, rfl⟩ := evalExpr_var_inv e7; simp at hl7; subst hl7
  obtain ⟨b4, b5, b6, b7, hb4, hb5, hb6, hb7, rfl, rfl, rfl, rfl, hhiVal, rfl⟩ :=
    u32.from_fields _ _ _ _ _ _ _ cff2
  obtain ⟨_, _, hass0, k4⟩ := evalExpr_let_wildcard_inv k3
  obtain ⟨vh7, vz0, _, evh7, evz0, hh7Eq, _⟩ := evalExpr_assertEq_inv hass0
  obtain ⟨hlh7, rfl⟩ := evalExpr_var_inv evh7; simp at hlh7; subst hlh7
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evz0
  have hb7_0 : b7 = 0 :=
    fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega)
      (by simpa using Value.field.inj hh7Eq)
  obtain ⟨_, _, hass, k5⟩ := evalExpr_let_wildcard_inv k4
  obtain ⟨vl, vr, _, evl, evr, hrecEq, _⟩ := evalExpr_assertEq_inv hass
  obtain ⟨va, vb, _, eva, evb, hadd⟩ := evalExpr_binary_inv evl
  obtain ⟨vc1, _, evc1, ccf1⟩ := evalExpr_call1_inv eva
  obtain ⟨vw1, _, evw1, cc1⟩ := evalExpr_call1_inv evc1
  obtain ⟨hlw1, rfl⟩ := evalExpr_var_inv evw1; simp at hlw1; subst hlw1
  obtain ⟨rfl, rfl⟩ := u32.compact _ _ _ _ _ hloVal cc1
  obtain ⟨rfl, rfl⟩ := u32.compact_field _ _ _ _ ccf1
  obtain ⟨vm1, vm2, _, evm1, evm2, hmul⟩ := evalExpr_binary_inv evb
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evm1
  obtain ⟨vc2, _, evc2, ccf2⟩ := evalExpr_call1_inv evm2
  obtain ⟨vw2, _, evw2, cc2⟩ := evalExpr_call1_inv evc2
  obtain ⟨hlw2, rfl⟩ := evalExpr_var_inv evw2; simp at hlw2; subst hlw2
  obtain ⟨rfl, rfl⟩ := u32.compact _ _ _ _ _ hhiVal cc2
  obtain ⟨rfl, rfl⟩ := u32.compact_field _ _ _ _ ccf2
  simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
  simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
  obtain ⟨hlr, rfl⟩ := evalExpr_var_inv evr; simp at hlr; subst hlr
  obtain ⟨hlret, rfl⟩ := evalExpr_var_inv k5; simp at hlret; subst hlret
  set k : Nat := U32.pack b0 b1 b2 b3 + 2 ^ 32 * U32.pack b4 b5 b6 b7
  have hloLt : U32.pack b0 b1 b2 b3 < U32.base := U32.pack_lt hb0 hb1 hb2 hb3
  have hhiLt : U32.pack b4 b5 b6 b7 < 2 ^ 24 := by unfold U32.pack; subst hb7_0; omega
  have hkLt : k < natLimit := by unfold k U32.base natLimit at *; omega
  have hvEq : v = .field (k : F) := by
    rw [← hrecEq]; simp [k, Nat.cast_add, Nat.cast_mul]
  have hmod : k % U32.base = U32.pack b0 b1 b2 b3 := by
    unfold k U32.base at *; omega
  exact ⟨⟨k, hkLt, hvEq, hmod ▸ hloVal⟩, rfl⟩

private theorem eval_u32_expand_of_fn (fc : FieldCompatible64 F)
    (u32 : TypedGadgets.U32Contracts world)
    (hfn : WorldHasFn world "UInt32::expand" ["word"] u32ExpandBody)
    {a : Nat} (ha : a < U32.base) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "UInt32::expand" [.field (a : F)] h r h') :
    isU32Val a r ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨vw, _, evw, cff⟩ := evalExpr_call1_inv body
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv evw; simp at hl; subst hl
  obtain ⟨n, hn, heq, hnW, rfl⟩ := u32.from_field _ _ _ _ cff
  have hna : a = n :=
    fc.natCast_inj (by unfold U32.base fieldBound64 at *; omega)
      (by unfold U32.base fieldBound64 at *; omega) (Value.field.inj heq)
  subst hna
  exact ⟨hnW, rfl⟩

private theorem eval_u32_compact_from_field_of_fn
    (u32 : TypedGadgets.U32Contracts world)
    (hfn : WorldHasFn world "UInt32::compact_from_field" ["value"] u32CompactFromFieldBody)
    {v r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "UInt32::compact_from_field" [v] h r h') :
    (∃ n : Nat, n < U32.base ∧ r = .field (n : F)) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨_, _, evff, evret⟩ := evalExpr_let_wildcard_inv body
  obtain ⟨vv, _, evv, cff⟩ := evalExpr_call1_inv evff
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv evv; simp at hl; subst hl
  obtain ⟨n, hn, hvEq, _, rfl⟩ := u32.from_field _ _ _ _ cff
  obtain ⟨hlr, rfl⟩ := evalExpr_var_inv evret; simp at hlr; subst hlr
  exact ⟨⟨n, hn, hvEq⟩, rfl⟩

private theorem eval_u8_join_of_fn {nm : String}
    (hfn : WorldHasFn world nm ["high", "low"] u8JoinBody)
    {x0 x1 y0 y1 : F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world nm [.tuple [.field x0, .field x1], .tuple [.field y0, .field y1]] h r h') :
    h' = h ∧ r = .field (x0 + y1) := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨vl, vr, _, evl, evr, hadd⟩ := evalExpr_binary_inv body
  cases evl with
  | project evh hph =>
    obtain ⟨hlh, rfl⟩ := evalExpr_var_inv evh; simp at hlh; subst hlh
    simp [projectValue] at hph; subst hph
    cases evr with
    | project evl2 hpl =>
      obtain ⟨hll, rfl⟩ := evalExpr_var_inv evl2; simp at hll; subst hll
      simp [projectValue] at hpl; subst hpl
      simp only [evalBinOp, Except.ok.injEq] at hadd; subst hadd
      exact ⟨rfl, rfl⟩

private theorem eval_u8_xor_split4_of_raw
    (hfn : WorldHasFn world "UInt8::xor_split4" ["a", "b"] u8XorSplit4Body)
    (hraw : ∀ a b : Nat, a < 256 → b < 256 → ∀ h r h',
      EvalFn world "UInt8::raw_xor_split4" [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                           .field (((Nat.xor a b % 16) * 16 : Nat) : F)])
    {a b : Nat} (ha : a < 256) (hb : b < 256) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "UInt8::xor_split4" [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ r = .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                         .field (((Nat.xor a b % 16) * 16 : Nat) : F)] := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv body
  obtain ⟨hla, rfl⟩ := evalExpr_var_inv eva; simp at hla; subst hla
  obtain ⟨hlb, rfl⟩ := evalExpr_var_inv evb; simp at hlb; subst hlb
  exact hraw a b ha hb _ _ _ cal

private theorem eval_u8_xor_split7_of_raw
    (hfn : WorldHasFn world "UInt8::xor_split7" ["a", "b"] u8XorSplit7Body)
    (hraw : ∀ a b : Nat, a < 256 → b < 256 → ∀ h r h',
      EvalFn world "UInt8::raw_xor_split7" [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                           .field (((Nat.xor a b % 128) * 2 : Nat) : F)])
    {a b : Nat} (ha : a < 256) (hb : b < 256) {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn world "UInt8::xor_split7" [.field (a : F), .field (b : F)] h r h') :
    h' = h ∧ r = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                         .field (((Nat.xor a b % 128) * 2 : Nat) : F)] := by
  obtain ⟨_, body⟩ := evalFn_plain_inv hfn rfl ev
  obtain ⟨va, vb, _, _, eva, evb, cal⟩ := evalExpr_call2_inv body
  obtain ⟨hla, rfl⟩ := evalExpr_var_inv eva; simp at hla; subst hla
  obtain ⟨hlb, rfl⟩ := evalExpr_var_inv evb; simp at hlb; subst hlb
  exact hraw a b ha hb _ _ _ cal

/-- General assembly of `U32WorldSpecBounded world u32SpecDepth` from library/helper
soundness worlds + `U32ConstructiveWorld world`. -/
theorem u32WorldSpecBounded_of_worlds
    (lib : U32LibraryWorld world)
    (cw : U32ConstructiveWorld world)
    (hsplit4Raw : ∀ a b : Nat, a < 256 → b < 256 → ∀ h r h',
      EvalFn world "UInt8::raw_xor_split4" [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                           .field (((Nat.xor a b % 16) * 16 : Nat) : F)])
    (hsplit7Raw : ∀ a b : Nat, a < 256 → b < 256 → ∀ h r h',
      EvalFn world "UInt8::raw_xor_split7" [.field (a : F), .field (b : F)] h r h' →
      h' = h ∧ r = .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                           .field (((Nat.xor a b % 128) * 2 : Nat) : F)])
    (hexpand : WorldHasFn world "UInt32::expand" ["word"] u32ExpandBody)
    (hcompFromField : WorldHasFn world "UInt32::compact_from_field" ["value"] u32CompactFromFieldBody)
    (hsplit32 : WorldHasFn world (qualified "split_32_24") ["x"] (qualifyExprF F (split32_24Fn true).body))
    (hu24 : WorldHasFn world (qualified "check_u24") ["x"] (qualifyExprF F (checkU24Fn true).body))
    (hu56 : WorldHasFn world (qualified "check_u56") ["x"] (qualifyExprF F (checkU56Fn true).body))
    (hsub56 : WorldHasFn world (qualified "sub_borrow_56") ["x", "y"] (qualifyExprF F (subBorrow56Fn true).body))
    (hmul56 : WorldHasFn world (qualified "mul_56") ["x", "y"] (qualifyExprF F mul56Fn.body))
    (hdm56 : WorldHasFn world (qualified "divmod_56") ["x", "y"] (qualifyExprF F divmod56Fn.body))
    (hpowL : WorldHasFn world (qualified "pow_56_loop") ["base", "exp", "acc"] (qualifyExprF F pow56LoopFn.body))
    (hpow : WorldHasFn world (qualified "pow_56") ["base", "exp"] (qualifyExprF F pow56Fn.body))
    (hu32Mul : WorldHasFn world (qualified "u32_mul") ["a", "b"] (qualifyExprF F u32MulFn.body))
    (hu32Of : WorldHasFn world (qualified "u32_of_field") ["x"] (qualifyExprF F u32OfFieldFn.body))
    (hu32Shr : WorldHasFn world (qualified "u32_shr") ["a", "b"] (qualifyExprF F u32ShrFn.body))
    (hu32Shl : WorldHasFn world (qualified "u32_shl") ["a", "b"] (qualifyExprF F u32ShlFn.body)) :
    U32WorldSpecBounded world u32SpecDepth := by
  have c : U32LibraryContracts world := U32LibraryContracts.ofLibraryWorld lib cw.fc.toU32Compatible
  have tg : TypedGadgets.U32Contracts world :=
    { u8_to_field := c.u8_to_field
      to_bytes := c.to_bytes
      compact := c.compact
      compact_field := c.compact_field
      from_fields := c.from_fields
      from_field := c.from_field }
  have hbc : ByteCheckSpec world true := c.u8_from_fields
  have hcompactN : ∀ n w h, isU32Val n w → EvalFnN world u32SpecDepth "UInt32::compact" [w] h (.field (n : F)) h :=
    fun _ _ h hw => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_compact_mkN cw hw h)
  have hcfN : ∀ (x : F) h, EvalFnN world u32SpecDepth "UInt32::compact_field" [.field x] h (.field x) h :=
    fun x h => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_compact_field_mkN cw x h)
  have hffsN : ∀ n w h, isU32Val n w → EvalFnN world u32SpecDepth "UInt32::from_fields" [w] h w h :=
    fun _ _ h hw => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_from_fields_mkN cw hw h)
  have hffN : ∀ n w h, isU32Val n w → EvalFnN world u32SpecDepth "UInt32::from_field" [.field (n : F)] h w h :=
    fun _ _ h hw => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_from_field_mkN cw hw h)
  have hofN : ∀ n w h, n < natLimit → isU32Val (n % U32.base) w →
      EvalFnN world u32SpecDepth (qualified "u32_of_field") [.field (n : F)] h w h :=
    fun _ _ h hn hw => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_u32_of_field_mkN cw hn hw h)
  have haddN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val ((a + b) % U32.base) wr →
      EvalFnN world u32SpecDepth "UInt32::add" [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_add_mkN cw ha hb hr h)
  have hsubN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
      isU32Val ((U32.base + a - b) % U32.base) wr →
      EvalFnN world u32SpecDepth "UInt32::sub" [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_sub_mkN cw ha hb hr h)
  have hxorN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (Nat.xor a b) wr →
      EvalFnN world u32SpecDepth "UInt32::xor" [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_xor_mkN cw ha hb hr h)
  have horN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a ||| b) wr →
      EvalFnN world u32SpecDepth "UInt32::or" [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_or_mkN cw ha hb hr h)
  have hshrN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb → isU32Val (a >>> (b % 32)) wr →
      EvalFnN world u32SpecDepth (qualified "u32_shr") [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_shr_mkN cw ha hb hr h)
  have hshlN : ∀ a b wa wb wr h, isU32Val a wa → isU32Val b wb →
      isU32Val ((a <<< (b % 32)) % U32.base) wr →
      EvalFnN world u32SpecDepth (qualified "u32_shl") [wa, wb] h wr h :=
    fun _ _ _ _ _ h ha hb hr => Backward.EvalFnN.mono (by unfold u32SpecDepth; omega) (cw_shl_mkN cw ha hb hr h)
  refine
    { toU32WorldSpec :=
        { fc := cw.fc
          peep :=
            { add := c.add
              add3 := c.add3
              xor := c.xor
              or := c.or
              rotr8 := fun _ _ _ _ _ ha ev => Peephole.u32Rotr8_contract_of_body lib.u32_rotr8 ha ev
              rotr16 := fun _ _ _ _ _ ha ev => Peephole.u32Rotr16_contract_of_body lib.u32_rotr16 ha ev
              xor_rotr7 := fun _ _ _ _ _ _ _ ha hb ev =>
                Peephole.u32XorRotr7_contract_of_body lib.u32_xor_rotr7
                  (fun a b _ _ _ ha' hb' e => eval_u8_xor_split7_of_raw lib.u8_xor_split7 hsplit7Raw ha' hb' e)
                  (fun x y _ _ _ _ _ e => by
                    obtain ⟨rfl, rfl⟩ := eval_u8_join_of_fn lib.u8_join7 e
                    exact ⟨rfl, by simp [Nat.cast_add]⟩)
                  ha hb ev
              xor_rotr12 := fun _ _ _ _ _ _ _ ha hb ev =>
                Peephole.u32XorRotr12_contract_of_body lib.u32_xor_rotr12
                  (fun a b _ _ _ ha' hb' e => eval_u8_xor_split4_of_raw lib.u8_xor_split4 hsplit4Raw ha' hb' e)
                  (fun x y _ _ _ _ _ e => by
                    obtain ⟨rfl, rfl⟩ := eval_u8_join_of_fn lib.u8_join4 e
                    exact ⟨rfl, by simp [Nat.cast_add]⟩)
                  ha hb ev
              to_bytes := c.to_bytes
              from_bytes := c.from_bytes
              u8_from_fields := fun v1 v2 h r h' ev => by
                obtain ⟨hr, rfl, a, b, ha, hb, hv1, hv2⟩ := c.u8_from_fields v1 v2 h r h' ev
                exact ⟨rfl, a, b, ha, hb, hv1, hv2, hr⟩
              shr := fun _ _ _ _ _ _ _ ha hb ev =>
                (eval_u32_shr cw.fc hbc tg hsplit32 hu24 hu56 hsub56 hmul56 hdm56 hpowL hpow hu32Shr ha hb ev).symm
              shl := fun _ _ _ _ _ _ _ ha hb ev =>
                (eval_u32_shl cw.fc hbc tg hsplit32 hu24 hu56 hsub56 hmul56 hdm56 hpowL hpow hu32Mul hu32Shl ha hb ev).symm }
          tg := tg
          from_fields_any := fun _ _ _ _ ev => eval_u32_from_fields_any_of_lib lib ev
          sub := fun a b wa wb h r h' ha hb ev => by
            have h1 := c.sub a b wa wb h r h' ha hb ev
            exact ⟨by rw [Nat.add_comm U32.base a]; exact h1.1, h1.2⟩
          and := c.and
          u32_of_field := fun _ _ _ _ ev => eval_u32_of_field_any cw.fc tg hu32Of ev
          u32_mul := fun _ _ _ _ _ _ _ ha hb ev =>
            (eval_u32_mul cw.fc tg hu32Mul ha hb ev).symm
          u32_sub_borrow := fun a b h r h' ha hb ev => by
            obtain ⟨wd, hwd, rfl, rfl⟩ := c.sub_borrow a b h r h' ha hb ev
            exact ⟨⟨wd, _, rfl, _, hwd⟩, rfl⟩
          u32_expand := fun _ _ _ _ ha ev => eval_u32_expand_of_fn cw.fc tg hexpand ha ev
          u32_compact_from_field := fun _ _ _ _ ev =>
            eval_u32_compact_from_field_of_fn tg hcompFromField ev
          u8_xor := fun a b h r h' ha hb ev => by
            obtain ⟨rfl, rfl⟩ := c.u8_xor a b h r h' ha hb ev
            exact ⟨⟨Nat.xor a b, U8Facts.xor_lt_256 ha hb, rfl⟩, rfl⟩
          u8_and := fun a b h r h' ha hb ev => by
            obtain ⟨rfl, rfl⟩ := c.u8_and a b h r h' ha hb ev
            exact ⟨⟨Nat.land a b, TypedWorld.land_lt_256 ha hb, rfl⟩, rfl⟩
          u8_or := fun a b h r h' ha hb ev => by
            obtain ⟨rfl, rfl⟩ := c.u8_or a b h r h' ha hb ev
            exact ⟨⟨Nat.lor a b, TypedWorld.lor_lt_256 ha hb, rfl⟩, rfl⟩
          compact_mk := fun n w h hw => (hcompactN n w h hw).toEvalFn
          compact_field_mk := fun x h => (hcfN x h).toEvalFn
          from_fields_mk := fun n w h hw => (hffsN n w h hw).toEvalFn
          from_field_mk := fun n w h hw => (hffN n w h hw).toEvalFn
          u32_of_field_mk := fun n w h hn hw => (hofN n w h hn hw).toEvalFn
          add_mk := fun a b wa wb wr h ha hb hr => (haddN a b wa wb wr h ha hb hr).toEvalFn
          sub_mk := fun a b wa wb wr h ha hb hr => (hsubN a b wa wb wr h ha hb hr).toEvalFn
          xor_mk := fun a b wa wb wr h ha hb hr => (hxorN a b wa wb wr h ha hb hr).toEvalFn
          or_mk := fun a b wa wb wr h ha hb hr => (horN a b wa wb wr h ha hb hr).toEvalFn
          shr_mk := fun a b wa wb wr h ha hb hr => (hshrN a b wa wb wr h ha hb hr).toEvalFn
          shl_mk := fun a b wa wb wr h ha hb hr => (hshlN a b wa wb wr h ha hb hr).toEvalFn }
      compact_mk_N := hcompactN
      compact_field_mk_N := hcfN
      from_fields_mk_N := hffsN
      from_field_mk_N := hffN
      u32_of_field_mk_N := hofN
      add_mk_N := haddN
      sub_mk_N := hsubN
      xor_mk_N := hxorN
      or_mk_N := horN
      shr_mk_N := hshrN
      shl_mk_N := hshlN }

end SoundnessAssembly

local macro "u32_spec_name" : tactic => `(tactic| first | decide | simp)

/-- **Base Constructor for `U32WorldSpecBounded` on Real `Aiur.Generic.Source F` (`S4-05`):**
any prepared `Generic.Source F` over a `FieldCompatible64 F` field passing
`checkU32WorldSpec s = true` (comprising `checkTypedTier s .u32`, `checkU32ExtraTables s`,
`checkU32LibTyped s`, and `checkU32ProgHelpers s`) constructively satisfies
`U32WorldSpecBounded s.world u32SpecDepth` at concrete call depth `u32SpecDepth = 16`. -/
theorem u32WorldSpecBounded_of_check (fc : FieldCompatible64 F) {s : Generic.Source F}
    (hchk : checkU32WorldSpec s = true) :
    U32WorldSpecBounded s.world u32SpecDepth := by
  simp only [checkU32WorldSpec, checkTypedTier, Bool.and_eq_true, and_assoc] at hchk
  obtain ⟨htables, hu32Fns, hextra, hlibT, hprog⟩ := hchk
  have tables := u8TablesMatch_of_check htables
  have lib := u32LibraryWorld_of_check s tables hu32Fns
  simp only [checkU32LibTyped, Bool.and_eq_true, and_assoc] at hlibT
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17⟩ := hlibT
  simp only [checkU32ProgHelpers, Bool.and_eq_true, and_assoc] at hprog
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := hprog
  have cw : U32ConstructiveWorld s.world :=
    { fc := fc
      typed_arr4 := source_typed_array4 s
      typed_arr8 := source_typed_array8 s
      typed_tup2 := source_typed_tuple2 s
      range_pair_mk := fun _ _ ha hb h => evalFnN_u8_range_pair_source tables ha hb h
      raw_xor_mk := fun _ _ ha hb h => evalFnN_u8_raw_xor_source tables ha hb h
      p_u8_to_field := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l1
      p_u8_from_fields := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l2
      p_u8_raw_or := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l3
      p_u8_or := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l4
      p_u8_xor := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l5
      p_u32_to_bytes := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l6
      p_u32_compact_field := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l7
      p_u32_compact := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l8
      p_u32_from_fields := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l9
      p_u32_from_field := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l10
      p_u32_add := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l11
      p_u32_sub_borrow := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l12
      p_u32_sub := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l13
      p_u32_xor := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l14
      p_u32_or := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) l15
      p_check_u24 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p1
      p_check_u56 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p2
      p_split_32_24 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p3
      p_sub_borrow_56 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p4
      p_mul_56 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p5
      p_divmod_56 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p6
      p_pow_56_loop := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p7
      p_pow_56 := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p8
      p_u32_mul := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p9
      p_u32_of_field := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p10
      p_u32_shr := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p11
      p_u32_shl := worldProvidesFnTyped_of_checkFnTyped (by u32_spec_name) (by decide) p12 }
  exact u32WorldSpecBounded_of_worlds lib cw
    (fun _ _ ha hb _ _ _ ev => eval_u8_raw_xor_split4_source fc tables hextra ha hb ev)
    (fun _ _ ha hb _ _ _ ev => eval_u8_raw_xor_split7_source fc tables hextra ha hb ev)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) l16)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) l17)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p3)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p1)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p2)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p4)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p5)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p6)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p7)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p8)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p9)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p10)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p11)
    (worldHasFn_of_checkFnTyped (by u32_spec_name) p12)

private theorem checkHelperFnInList_sound {fns : List Fn} {h : Fn}
    (hc : checkHelperFnInList fns h = true) :
    ∃ g ∈ fns, g.name = h.name ∧ g.params.map Prod.fst = h.params.map Prod.fst ∧ g.body = h.body := by
  unfold checkHelperFnInList at hc
  cases hf : fns.find? (fun g => g.name == h.name) with
  | none => rw [hf] at hc; cases hc
  | some g =>
    rw [hf] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨g, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, hc.1, hc.2⟩

omit [Field F] [DecidableEq F] in
private theorem worldHasFn_of_prepare_eq {w1 w2 : World F} {nm : String}
    {ps : List String} {body : Aiur.Generic.Expr F}
    (heq : ∀ a, w2.prepare nm a = w1.prepare nm a)
    (h : WorldHasFn w1 nm ps body) : WorldHasFn w2 nm ps body :=
  fun a ts locs e hp => h a ts locs e (by rw [← heq a]; exact hp)

omit [Field F] [DecidableEq F] in
private theorem worldProvidesFnTyped_of_prepare_eq {w1 w2 : World F} {nm : String}
    {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F}
    (heq : ∀ a, w2.prepare nm a = w1.prepare nm a)
    (h : WorldProvidesFnTyped w1 nm params body) : WorldProvidesFnTyped w2 nm params body :=
  fun a hty => by rw [heq a]; exact h a hty

omit [Field F] [DecidableEq F] in
private theorem stripProgWorld_prepare_plain_nonProg (w : World F) {nm : String}
    (hnd : nm.toList.head? ≠ some '$') (hnp : isProgQName nm = false)
    (a : List (SourceValue F)) :
    (stripProgWorld w).prepare nm a = w.prepare nm a := by
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c cs => rw [hl] at hnd; simp [show c ≠ '$' by simpa using hnd]
  simp [stripProgWorld, hsym, Except.toOption, hnp]

omit [Field F] [DecidableEq F] in
private theorem stripProgAndSkipWorld_prepare_plain_nonProg (skip : List String) (w : World F)
    {nm : String} (hnd : nm.toList.head? ≠ some '$') (hnp : isProgQName nm = false)
    (hns : skip.contains nm = false) (a : List (SourceValue F)) :
    (stripProgAndSkipWorld skip w).prepare nm a = w.prepare nm a := by
  have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
    unfold Instance.ofSymbol
    cases hl : nm.toList with
    | nil => rfl
    | cons c cs => rw [hl] at hnd; simp [show c ≠ '$' by simpa using hnd]
  simp only [stripProgAndSkipWorld, hsym, Except.toOption, hnp, hns,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- Pure `List Char` check for `"UInt8::"` or `"UInt32::"` library names
(reduces definitionally by `rfl`/`decide`). -/
def isU32LibQName (nm : String) : Bool :=
  nm.toList.take 7 == "UInt8::".toList || nm.toList.take 8 == "UInt32::".toList

private theorem head?_ne_dollar_of_u32Lib {nm : String} (h : isU32LibQName nm = true) :
    nm.toList.head? ≠ some '$' := by
  unfold isU32LibQName at h
  cases hl : nm.toList with
  | nil => simp
  | cons c cs =>
    rw [hl] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have hc : c = 'U' := by
      rcases h with h8 | h32
      · have := congrArg List.head? h8; simpa [List.take] using this
      · have := congrArg List.head? h32; simpa [List.take] using this
    simp [hc]

private theorem isProgQName_false_of_u32Lib {nm : String} (h : isU32LibQName nm = true) :
    isProgQName nm = false := by
  unfold isU32LibQName at h
  unfold isProgQName
  cases hl : nm.toList with
  | nil => decide
  | cons c cs =>
    rw [hl] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have hc : c = 'U' := by
      rcases h with h8 | h32
      · have := congrArg List.head? h8; simpa [List.take] using this
      · have := congrArg List.head? h32; simpa [List.take] using this
    subst hc
    simp [List.take]

private theorem u32LibraryWorld_map_prepare {w1 w2 : World F}
    (hprep : ∀ nm, isU32LibQName nm = true → ∀ a, w2.prepare nm a = w1.prepare nm a)
    (hback : ∀ nm args h r h', isU32LibQName nm = true →
      EvalFn w2 nm args h r h' → EvalFn w1 nm args h r h')
    (lib0 : U32LibraryWorld w1) : U32LibraryWorld w2 :=
  { maps :=
      { range_pair := fun v1 v2 h r h' ev => lib0.maps.range_pair v1 v2 h r h' (hback _ _ _ _ _ rfl ev)
        raw_xor := fun v1 v2 h r h' ev => lib0.maps.raw_xor v1 v2 h r h' (hback _ _ _ _ _ rfl ev)
        raw_sum_byte := fun v h r h' ev => lib0.maps.raw_sum_byte v h r h' (hback _ _ _ _ _ rfl ev) }
    u8_to_field := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_to_field
    u8_from_fields := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_from_fields
    u8_raw_and := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_raw_and
    u8_raw_or := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_raw_or
    u8_and := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_and
    u8_or := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_or
    u8_xor := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_xor
    u8_xor_split4 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_xor_split4
    u8_xor_split7 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_xor_split7
    u8_join4 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_join4
    u8_join7 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u8_join7
    u32_from_bytes := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_from_bytes
    u32_to_bytes := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_to_bytes
    u32_compact_field := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_compact_field
    u32_compact := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_compact
    u32_from_fields := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_from_fields
    u32_from_field := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_from_field
    u32_add := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_add
    u32_add3 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_add3
    u32_sub_borrow := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_sub_borrow
    u32_sub := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_sub
    u32_compact_less_than := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_compact_less_than
    u32_less_than := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_less_than
    u32_xor := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_xor
    u32_and := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_and
    u32_or := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_or
    u32_rotr8 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_rotr8
    u32_rotr16 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_rotr16
    u32_xor_rotr7 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_xor_rotr7
    u32_xor_rotr12 := worldHasFn_of_prepare_eq (hprep _ rfl) lib0.u32_xor_rotr12 }

private theorem u32ConstructiveWorld_overlay (fc : FieldCompatible64 F)
    {base : World F} {s : Generic.Source F} {fns : List Fn}
    (tables : U8TablesMatch s)
    (haux : SameAuxWorld (overlayWorld base fns) s.world)
    (hprep : ∀ nm, isU32LibQName nm = true → ∀ a, (overlayWorld base fns).prepare nm a = s.world.prepare nm a)
    (hlibT : checkU32LibTyped s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelpers : checkU32HelpersInFns fns = true) :
    U32ConstructiveWorld (overlayWorld base fns) := by
  simp only [checkU32LibTyped, Bool.and_eq_true, and_assoc] at hlibT
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, _, _⟩ := hlibT
  simp only [checkU32HelpersInFns, Bool.and_eq_true, and_assoc] at hhelpers
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := hhelpers
  have hProvAll := overlayWorld_providesFns base hnd
  have mkProv : ∀ {h : Fn} {params : List (String × Aiur.Ty)},
      params.map Prod.fst = h.params.map Prod.fst →
      checkHelperFnInList fns h = true →
      WorldProvidesFnTyped (overlayWorld base fns) (qualified h.name) params
        (qualifyExprF F h.body) := by
    intro h params hpm hc
    obtain ⟨g, hg, hn, hp, hb⟩ := checkHelperFnInList_sound hc
    have hw := hProvAll g hg
    rw [hn, hp, ← hpm, hb] at hw
    exact hw.toTyped
  have mkLibP : ∀ {nm : String} {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F},
      isU32LibQName nm = true →
      (params.all fun p => isEnumFreeCoreTy p.2) = true →
      checkFnTyped s nm params body = true →
      WorldProvidesFnTyped (overlayWorld base fns) nm params body :=
    fun hnm hef hc =>
      worldProvidesFnTyped_of_prepare_eq (hprep _ hnm)
        (worldProvidesFnTyped_of_checkFnTyped (head?_ne_dollar_of_u32Lib hnm) hef hc)
  exact
    { fc := fc
      typed_arr4 := fun b0 b1 b2 b3 => by rw [haux.typed_eq]; exact source_typed_array4 s b0 b1 b2 b3
      typed_arr8 := fun b0 b1 b2 b3 b4 b5 b6 b7 => by
        rw [haux.typed_eq]; exact source_typed_array8 s b0 b1 b2 b3 b4 b5 b6 b7
      typed_tup2 := fun a b => by rw [haux.typed_eq]; exact source_typed_tuple2 s a b
      range_pair_mk := fun _ _ ha hb _ =>
        .intro (by rw [hprep _ rfl]; exact prepare_u8_range_pair_source tables ha hb) (.tuple .nil)
      raw_xor_mk := fun _ _ ha hb _ =>
        .intro (by rw [hprep _ rfl]; exact prepare_u8_raw_xor_source tables ha hb) .literal
      p_u8_to_field := mkLibP rfl (by decide) l1
      p_u8_from_fields := mkLibP rfl (by decide) l2
      p_u8_raw_or := mkLibP rfl (by decide) l3
      p_u8_or := mkLibP rfl (by decide) l4
      p_u8_xor := mkLibP rfl (by decide) l5
      p_u32_to_bytes := mkLibP rfl (by decide) l6
      p_u32_compact_field := mkLibP rfl (by decide) l7
      p_u32_compact := mkLibP rfl (by decide) l8
      p_u32_from_fields := mkLibP rfl (by decide) l9
      p_u32_from_field := mkLibP rfl (by decide) l10
      p_u32_add := mkLibP rfl (by decide) l11
      p_u32_sub_borrow := mkLibP rfl (by decide) l12
      p_u32_sub := mkLibP rfl (by decide) l13
      p_u32_xor := mkLibP rfl (by decide) l14
      p_u32_or := mkLibP rfl (by decide) l15
      p_check_u24 := mkProv rfl q1
      p_check_u56 := mkProv rfl q2
      p_split_32_24 := mkProv rfl q3
      p_sub_borrow_56 := mkProv rfl q4
      p_mul_56 := mkProv rfl q5
      p_divmod_56 := mkProv rfl q6
      p_pow_56_loop := mkProv rfl q7
      p_pow_56 := mkProv rfl q8
      p_u32_mul := mkProv rfl q9
      p_u32_of_field := mkProv rfl q10
      p_u32_shr := mkProv rfl q11
      p_u32_shl := mkProv rfl q12 }

private theorem u32WorldSpecBounded_overlay_of_check (fc : FieldCompatible64 F)
    {base : World F} {s : Generic.Source F} {fns : List Fn}
    (haux : SameAuxWorld (overlayWorld base fns) s.world)
    (hprep : ∀ nm, isU32LibQName nm = true → ∀ a, (overlayWorld base fns).prepare nm a = s.world.prepare nm a)
    (hback : ∀ nm args h r h', isU32LibQName nm = true →
      EvalFn (overlayWorld base fns) nm args h r h' → EvalFn s.world nm args h r h')
    (htier : checkTypedTier s .u32 = true)
    (hextra : checkU32ExtraTables s = true)
    (hlibT : checkU32LibTyped s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelpers : checkU32HelpersInFns fns = true) :
    U32WorldSpecBounded (overlayWorld base fns) u32SpecDepth := by
  simp only [checkTypedTier, Bool.and_eq_true] at htier
  obtain ⟨htables, hu32Fns⟩ := htier
  have tables := u8TablesMatch_of_check htables
  have libU := u32LibraryWorld_map_prepare hprep hback (u32LibraryWorld_of_check s tables hu32Fns)
  have cw := u32ConstructiveWorld_overlay fc tables haux hprep hlibT hnd hhelpers
  simp only [checkU32LibTyped, Bool.and_eq_true, and_assoc] at hlibT
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, l16, l17⟩ := hlibT
  simp only [checkU32HelpersInFns, Bool.and_eq_true, and_assoc] at hhelpers
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := hhelpers
  have hHasAll := overlayWorld_hasFns base hnd
  have mkHas : ∀ {h : Fn}, checkHelperFnInList fns h = true →
      WorldHasFn (overlayWorld base fns) (qualified h.name) (h.params.map Prod.fst)
        (qualifyExprF F h.body) := by
    intro h hc
    obtain ⟨g, hg, hn, hp, hb⟩ := checkHelperFnInList_sound hc
    have hw := hHasAll g hg
    rw [hn, hp, hb] at hw
    exact hw
  exact u32WorldSpecBounded_of_worlds libU cw
    (fun _ _ ha hb _ _ _ ev => eval_u8_raw_xor_split4_source fc tables hextra ha hb (hback _ _ _ _ _ rfl ev))
    (fun _ _ ha hb _ _ _ ev => eval_u8_raw_xor_split7_source fc tables hextra ha hb (hback _ _ _ _ _ rfl ev))
    (worldHasFn_of_prepare_eq (hprep _ rfl) (worldHasFn_of_checkFnTyped (head?_ne_dollar_of_u32Lib rfl) l16))
    (worldHasFn_of_prepare_eq (hprep _ rfl) (worldHasFn_of_checkFnTyped (head?_ne_dollar_of_u32Lib rfl) l17))
    (mkHas q3) (mkHas q1) (mkHas q2) (mkHas q4) (mkHas q5) (mkHas q6)
    (mkHas q7) (mkHas q8) (mkHas q9) (mkHas q10) (mkHas q11) (mkHas q12)

/-- **Constructive `U32WorldSpecBounded` on `unfusedWorld s.world fns`:**
discharges `spec0 : U32WorldSpecBounded (unfusedWorld s.world fns) u32SpecDepth`
directly from library checks on `s` (`checkTypedTier s .u32`, `checkU32ExtraTables s`,
`checkU32LibTyped s`, `checkLibNoProgCalls s`) plus `checkU32HelpersInFns fns`. -/
theorem u32WorldSpecBounded_unfusedWorld_of_check (fc : FieldCompatible64 F)
    {s : Generic.Source F} {fns : List Fn}
    (htier : checkTypedTier s .u32 = true)
    (hextra : checkU32ExtraTables s = true)
    (hlibT : checkU32LibTyped s = true)
    (hlibNoProg : checkLibNoProgCalls s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelpers : checkU32HelpersInFns fns = true) :
    U32WorldSpecBounded (unfusedWorld s.world fns) u32SpecDepth :=
  u32WorldSpecBounded_overlay_of_check fc (sameAuxWorld_unfusedWorld s.world fns)
    (fun nm hnm a => by
      rw [overlayWorld_prepare_nonProg _ _ (isProgQName_false_of_u32Lib hnm) a,
        stripProgWorld_prepare_plain_nonProg s.world (head?_ne_dollar_of_u32Lib hnm)
          (isProgQName_false_of_u32Lib hnm) a])
    (fun _ _ _ _ _ hnm ev =>
      evalFn_unfusedWorld_to_source hlibNoProg fns (isProgQName_false_of_u32Lib hnm) ev)
    htier hextra hlibT hnd hhelpers

/-- **Constructive `U32WorldSpecBounded` on `unfusedWorldExcept skip s.world fns`:**
discharges `spec0 : U32WorldSpecBounded (unfusedWorldExcept skip s.world fns) u32SpecDepth`
whenever `skip` contains no `"UInt8::"` or `"UInt32::"` names (`!isU32LibQName nm`). -/
theorem u32WorldSpecBounded_unfusedWorldExcept_of_check (fc : FieldCompatible64 F)
    {skip : List String} {s : Generic.Source F} {fns : List Fn}
    (hskipU32 : skip.all (fun nm => !isU32LibQName nm) = true)
    (htier : checkTypedTier s .u32 = true)
    (hextra : checkU32ExtraTables s = true)
    (hlibT : checkU32LibTyped s = true)
    (hlibNoProg : checkLibNoProgCallsExcept skip s = true)
    (hnd : (fns.map (·.name)).Nodup)
    (hhelpers : checkU32HelpersInFns fns = true) :
    U32WorldSpecBounded (unfusedWorldExcept skip s.world fns) u32SpecDepth :=
  u32WorldSpecBounded_overlay_of_check fc (sameAuxWorld_unfusedWorldExcept skip s.world fns)
    (fun nm hnm a => by
      have hnotSkip : skip.contains nm = false := by
        cases hc : skip.contains nm with
        | false => rfl
        | true =>
          have h1 := List.all_eq_true.mp hskipU32 nm (List.contains_iff_mem.mp hc)
          simp [hnm] at h1
      rw [overlayWorld_prepare_nonProg _ _ (isProgQName_false_of_u32Lib hnm) a,
        stripProgAndSkipWorld_prepare_plain_nonProg skip s.world (head?_ne_dollar_of_u32Lib hnm)
          (isProgQName_false_of_u32Lib hnm) hnotSkip a])
    (fun _ _ _ _ _ hnm ev =>
      evalFn_unfusedWorldExcept_to_source hlibNoProg fns (isProgQName_false_of_u32Lib hnm) ev)
    htier hextra hlibT hnd hhelpers

/-! ### Part 6E: Concrete Real `Generic.Source Goldilocks.F` Non-Vacuity Witness (`S4-05`) -/

section NonVacuityWitness

private def tblPairInputs (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::pair_inputs"
    rowType := .tuple [.field, .field]
    rows := u8PairDomain.map fun (a, b) => .tuple [.field (a : F), .field (b : F)] }

private def tblPairUnits (F : Type) : Aiur.Table F :=
  { name := "UInt8::pair_units"
    rowType := .tuple []
    rows := u8PairDomain.map fun _ => .tuple [] }

private def tblPairXors (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::pair_xors"
    rowType := .field
    rows := u8PairDomain.map fun (a, b) => .field ((Nat.xor a b : Nat) : F) }

private def tblPairXorParts4 (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::pair_xor_parts4"
    rowType := .tuple [.field, .field]
    rows := u8PairDomain.map fun (a, b) =>
      .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
              .field (((Nat.xor a b % 16) * 16 : Nat) : F)] }

private def tblPairXorParts7 (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::pair_xor_parts7"
    rowType := .tuple [.field, .field]
    rows := u8PairDomain.map fun (a, b) =>
      .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
              .field (((Nat.xor a b % 128) * 2 : Nat) : F)] }

private def tblSumInputs (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::sum_inputs"
    rowType := .tuple [.field]
    rows := (Carry.rows 256 768).map fun (n, _) => .tuple [.field (n : F)] }

private def tblSumBytes (F : Type) [NatCast F] : Aiur.Table F :=
  { name := "UInt8::sum_bytes"
    rowType := .field
    rows := (Carry.rows 256 768).map fun (_, b) => .field (b : F) }

/-- Static tables and maps for the concrete `U32WorldSpecBounded` witness source over `F`. -/
def u32SpecWitnessTables (F : Type) [Field F] [DecidableEq F] : Aiur.Program F :=
  { functions := []
    enums := []
    tables :=
      [ tblPairInputs F, tblPairUnits F, tblPairXors F,
        tblPairXorParts4 F, tblPairXorParts7 F,
        tblSumInputs F, tblSumBytes F ]
    maps :=
      [ { name := "UInt8::range_pair"
          params := [("a", .field), ("b", .field)]
          result := .tuple []
          input := "UInt8::pair_inputs"
          output := "UInt8::pair_units" }
      , { name := "UInt8::raw_xor"
          params := [("a", .field), ("b", .field)]
          result := .field
          input := "UInt8::pair_inputs"
          output := "UInt8::pair_xors" }
      , { name := "UInt8::raw_xor_split4"
          params := [("a", .field), ("b", .field)]
          result := .tuple [.field, .field]
          input := "UInt8::pair_inputs"
          output := "UInt8::pair_xor_parts4" }
      , { name := "UInt8::raw_xor_split7"
          params := [("a", .field), ("b", .field)]
          result := .tuple [.field, .field]
          input := "UInt8::pair_inputs"
          output := "UInt8::pair_xor_parts7" }
      , { name := "UInt8::raw_sum_byte"
          params := [("sum", .field)]
          result := .field
          input := "UInt8::sum_inputs"
          output := "UInt8::sum_bytes" } ] }

private theorem fst_mem_of_mem_zipIdx {α : Type} :
    ∀ {xs : List α} {k : Nat} {e : α × Nat}, e ∈ xs.zipIdx k → e.1 ∈ xs
  | [], _, _, h => by simp [List.zipIdx] at h
  | x :: xs, k, e, h => by
    simp only [List.zipIdx, List.mem_cons] at h
    rcases h with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fst_mem_of_mem_zipIdx htl)

private theorem forIn_list_ok {α ε : Type} (xs : List α) (f : α → Except ε Unit)
    (hall : ∀ x ∈ xs, f x = Except.ok ()) :
    forIn xs PUnit.unit (fun x _ => do f x; pure (ForInStep.yield PUnit.unit)) =
      Except.ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.forIn_cons, hall hd List.mem_cons_self]
    simp only [bind, Except.bind, pure, Except.pure]
    exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem u8PairDomain_nodup : u8PairDomain.Nodup := by
  unfold u8PairDomain
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij p hp1 hp2
  simp only [List.mem_map, List.mem_range] at hp1 hp2
  obtain ⟨b1, _, rfl⟩ := hp1
  obtain ⟨b2, _, hEq⟩ := hp2
  have h1 := (Prod.mk.inj hEq).1
  simp only [List.getElem_range] at h1
  omega

omit [DecidableEq F] in
private theorem pairInputs_nodup (fc : FieldCompatible64 F) :
    (tblPairInputs F).rows.Nodup := by
  simp only [tblPairInputs]
  rw [List.nodup_map_iff_inj_on u8PairDomain_nodup]
  intro p1 hp1 p2 hp2 hEq
  rcases p1 with ⟨a1, b1⟩
  rcases p2 with ⟨a2, b2⟩
  simp only [u8PairDomain, List.mem_flatMap, List.mem_map, List.mem_range] at hp1 hp2
  obtain ⟨a1', ha1, b1', hb1, h1⟩ := hp1; cases h1
  obtain ⟨a2', ha2, b2', hb2, h2⟩ := hp2; cases h2
  simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at hEq
  have ea : a1 = a2 := fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hEq.1
  have eb : b1 = b2 := fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hEq.2
  subst ea eb; rfl

omit [DecidableEq F] in
private theorem sumInputs_nodup (fc : FieldCompatible64 F) :
    (tblSumInputs F).rows.Nodup := by
  have hrw : (tblSumInputs F).rows =
      (List.range 768).map (fun n : Nat => (Value.tuple [.field (n : F)] : Constant F)) := by
    simp only [tblSumInputs, Carry.rows, List.map_map]
    exact List.map_congr_left fun _ _ => rfl
  rw [hrw, List.nodup_map_iff_inj_on List.nodup_range]
  intro n1 hn1 n2 hn2 hEq
  have h1 := List.mem_range.mp hn1
  have h2 := List.mem_range.mp hn2
  simp only [Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at hEq
  exact fc.natCast_inj (by unfold fieldBound64; omega) (by unfold fieldBound64; omega) hEq

private theorem list_find?_cons_false {α : Type} {p : α → Bool} {a : α} {xs : List α}
    (h : p a = false) : (a :: xs).find? p = xs.find? p := by
  simp [List.find?, h]

private theorem list_find?_cons_true {α : Type} {p : α → Bool} {a : α} {xs : List α}
    (h : p a = true) : (a :: xs).find? p = some a := by
  simp [List.find?, h]

private theorem map_eq_of_eq {α β : Type} {xs ys : List α} {f g : α → β}
    (hxs : xs = ys) (hfg : ∀ x, f x = g x) : xs.map f = ys.map g := by
  subst hxs; exact List.map_congr_left fun x _ => hfg x

omit [Field F] in
private theorem checkTable_of_find {s : Generic.Source F} {nm : String} {t : Aiur.Table F}
    {rows : List (Constant F)}
    (hf : s.tables.findTable? nm = some t) (hr : t.rows = rows) :
    World.checkTable s nm rows = true := by
  simp only [World.checkTable, hf, hr, decide_true]

private theorem u32SpecWitnessTables_findTable?_0 :
    (u32SpecWitnessTables F).findTable? "UInt8::pair_inputs" = some (tblPairInputs F) :=
  list_find?_cons_true (by simp only [tblPairInputs]; decide)

private theorem u32SpecWitnessTables_findTable?_1 :
    (u32SpecWitnessTables F).findTable? "UInt8::pair_units" = some (tblPairUnits F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans
  (list_find?_cons_true (by simp only [tblPairUnits]; decide))

private theorem u32SpecWitnessTables_findTable?_2 :
    (u32SpecWitnessTables F).findTable? "UInt8::pair_xors" = some (tblPairXors F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairUnits]; decide)).trans
  (list_find?_cons_true (by simp only [tblPairXors]; decide))

private theorem u32SpecWitnessTables_findTable?_3 :
    (u32SpecWitnessTables F).findTable? "UInt8::pair_xor_parts4" = some (tblPairXorParts4 F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairUnits]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXors]; decide)).trans
  (list_find?_cons_true (by simp only [tblPairXorParts4]; decide))

private theorem u32SpecWitnessTables_findTable?_4 :
    (u32SpecWitnessTables F).findTable? "UInt8::pair_xor_parts7" = some (tblPairXorParts7 F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairUnits]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXors]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXorParts4]; decide)).trans
  (list_find?_cons_true (by simp only [tblPairXorParts7]; decide))

private theorem u32SpecWitnessTables_findTable?_5 :
    (u32SpecWitnessTables F).findTable? "UInt8::sum_inputs" = some (tblSumInputs F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairUnits]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXors]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXorParts4]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXorParts7]; decide)).trans
  (list_find?_cons_true (by simp only [tblSumInputs]; decide))

private theorem u32SpecWitnessTables_findTable?_6 :
    (u32SpecWitnessTables F).findTable? "UInt8::sum_bytes" = some (tblSumBytes F) :=
  (list_find?_cons_false (by simp only [tblPairInputs]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairUnits]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXors]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXorParts4]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblPairXorParts7]; decide)).trans <|
  (list_find?_cons_false (by simp only [tblSumInputs]; decide)).trans
  (list_find?_cons_true (by simp only [tblSumBytes]; decide))

private theorem witness_checkNames_field : Aiur.Ty.checkNames [] .field = .ok () := by
  simp [Aiur.Ty.checkNames]

private theorem witness_checkNames_tup0 : Aiur.Ty.checkNames [] (.tuple []) = .ok () := by
  simp [Aiur.Ty.checkNames, forIn, bind, Except.bind, pure, Except.pure]

private theorem witness_checkNames_tup1 : Aiur.Ty.checkNames [] (.tuple [.field]) = .ok () := by
  simp [Aiur.Ty.checkNames, forIn, bind, Except.bind, pure, Except.pure]

private theorem witness_checkNames_tup2 :
    Aiur.Ty.checkNames [] (.tuple [.field, .field]) = .ok () := by
  simp [Aiur.Ty.checkNames, forIn, bind, Except.bind, pure, Except.pure]

private theorem witness_pointerFree_field : Aiur.Ty.pointerFree [] .field = true := by
  simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
    Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, witness_checkNames_field,
    bind, Except.bind, pure, Except.pure]

private theorem witness_pointerFree_tup0 : Aiur.Ty.pointerFree [] (.tuple []) = true := by
  simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
    Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, witness_checkNames_tup0,
    List.mapM, List.mapM.loop, bind, Except.bind, pure, Except.pure]

private theorem witness_pointerFree_tup1 : Aiur.Ty.pointerFree [] (.tuple [.field]) = true := by
  simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
    Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, witness_checkNames_tup1,
    List.mapM, List.mapM.loop, bind, Except.bind, pure, Except.pure]

private theorem witness_pointerFree_tup2 :
    Aiur.Ty.pointerFree [] (.tuple [.field, .field]) = true := by
  simp [Aiur.Ty.pointerFree, Aiur.Declarations.layout, Aiur.Declarations.expand,
    Aiur.Ty.layoutWith, Aiur.Layout.pointerFree, witness_checkNames_tup2,
    List.mapM, List.mapM.loop, bind, Except.bind, pure, Except.pure]

private theorem witness_checkTable_ok (t : Aiur.Table F)
    (ht : t ∈ (u32SpecWitnessTables F).tables)
    (hall : ∀ r ∈ t.rows, r.type = t.rowType ∧ r.wellFormed [] = true) :
    Aiur.checkTable (u32SpecWitnessTables F) t = .ok () := by
  let P := u32SpecWitnessTables F
  have hPE : P.enums = [] := rfl
  have hbasic : (t.rowType.checkNames P.enums).mapError Aiur.CheckError.invalidDeclarations = .ok () ∧
      Aiur.requirePointerFree P.enums s!"table '{t.name}'" t.rowType = .ok () := by
    rw [hPE]
    simp only [u32SpecWitnessTables, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [tblPairInputs, tblPairUnits, tblPairXors, tblPairXorParts4, tblPairXorParts7,
        tblSumInputs, tblSumBytes, Aiur.requirePointerFree, Except.mapError,
        witness_checkNames_field, witness_checkNames_tup0, witness_checkNames_tup1, witness_checkNames_tup2,
        witness_pointerFree_field, witness_pointerFree_tup0, witness_pointerFree_tup1, witness_pointerFree_tup2,
        ↓reduceIte, and_self]
  unfold Aiur.checkTable
  rw [hbasic.1, hbasic.2]
  have hrows := forIn_list_ok (t.rows.zipIdx) (Aiur.checkTableRow P t) fun e he => by
    have h1 := hall e.1 (fst_mem_of_mem_zipIdx he)
    simp [Aiur.checkTableRow, hPE, h1.1, h1.2]
  show (do
    Except.ok ()
    Except.ok ()
    forIn (t.rows.zipIdx) PUnit.unit (fun entry _ => do Aiur.checkTableRow P t entry; pure (ForInStep.yield PUnit.unit))
    pure PUnit.unit) = Except.ok ()
  rw [hrows]; rfl

private theorem witness_forIn_tables_ok :
    forIn (u32SpecWitnessTables F).tables PUnit.unit
      (fun table _ => do Aiur.checkTable (u32SpecWitnessTables F) table; pure (ForInStep.yield PUnit.unit)) =
      Except.ok PUnit.unit := by
  refine forIn_list_ok (u32SpecWitnessTables F).tables (Aiur.checkTable (u32SpecWitnessTables F)) fun t ht => ?_
  refine witness_checkTable_ok t ht ?_
  simp only [u32SpecWitnessTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · intro r hr
      simp only [tblPairInputs, tblPairUnits, tblPairXors, tblPairXorParts4, tblPairXorParts7,
        tblSumInputs, tblSumBytes, List.mem_map] at hr ⊢
      obtain ⟨⟨_, _⟩, _, rfl⟩ := hr
      simp [Value.type, Value.wellFormed]

omit [Field F] in
private theorem checkMap_ok_generic (P : Aiur.Program F) (m : Aiur.MapDecl)
    (tIn tOut : Aiur.Table F)
    (hPE : P.enums = [])
    (hParams : ∀ p ∈ m.params, p.2.checkNames [] = .ok ())
    (hRes : m.result.checkNames [] = .ok ())
    (hPfIn : Aiur.Ty.pointerFree [] (.tuple (m.params.map Prod.snd)) = true)
    (hPfOut : Aiur.Ty.pointerFree [] m.result = true)
    (hDup : Aiur.findDuplicate (m.params.map Prod.fst) [] = none)
    (hIn : P.findTable? m.input = some tIn)
    (hOut : P.findTable? m.output = some tOut)
    (hRtIn : tIn.rowType = .tuple (m.params.map Prod.snd))
    (hRtOut : tOut.rowType = m.result)
    (hLen : tIn.rows.length = tOut.rows.length)
    (hNd : Aiur.tableRowsNodup tIn.rows = true) :
    Aiur.checkMap P m = .ok () := by
  unfold Aiur.checkMap
  rw [hPE]
  have hfor := forIn_list_ok m.params
    (fun p => (p.2.checkNames []).mapError Aiur.CheckError.invalidDeclarations)
    (fun p hp => by rw [hParams p hp]; rfl)
  simp only [bind, Except.bind, pure, Except.pure] at hfor ⊢
  rw [hfor, hRes, hDup, hIn, hOut]
  dsimp only
  rw [hRtIn, hRtOut, hLen, hNd]
  simp only [Aiur.requireType, Aiur.requirePointerFree, hPfIn, hPfOut,
    Except.mapError, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem witness_forIn_maps_ok (fc : FieldCompatible64 F) :
    forIn (u32SpecWitnessTables F).maps PUnit.unit
      (fun map _ => do Aiur.checkMap (u32SpecWitnessTables F) map; pure (ForInStep.yield PUnit.unit)) =
      Except.ok PUnit.unit := by
  let P := u32SpecWitnessTables F
  have hPE : P.enums = [] := rfl
  have hpnd : Aiur.tableRowsNodup (tblPairInputs F).rows = true := by
    rw [Aiur.tableRowsNodup_eq]; exact decide_eq_true (pairInputs_nodup fc)
  have hsnd : Aiur.tableRowsNodup (tblSumInputs F).rows = true := by
    rw [Aiur.tableRowsNodup_eq]; exact decide_eq_true (sumInputs_nodup fc)
  have hlen01 : (tblPairInputs F).rows.length = (tblPairUnits F).rows.length := by
    simp only [tblPairInputs, tblPairUnits, List.length_map]
  have hlen02 : (tblPairInputs F).rows.length = (tblPairXors F).rows.length := by
    simp only [tblPairInputs, tblPairXors, List.length_map]
  have hlen03 : (tblPairInputs F).rows.length = (tblPairXorParts4 F).rows.length := by
    simp only [tblPairInputs, tblPairXorParts4, List.length_map]
  have hlen04 : (tblPairInputs F).rows.length = (tblPairXorParts7 F).rows.length := by
    simp only [tblPairInputs, tblPairXorParts7, List.length_map]
  have hlen56 : (tblSumInputs F).rows.length = (tblSumBytes F).rows.length := by
    simp only [tblSumInputs, tblSumBytes, List.length_map]
  have hdup2 : Aiur.findDuplicate ["a", "b"] [] = none := by decide
  have hdup1 : Aiur.findDuplicate ["sum"] [] = none := by decide
  refine forIn_list_ok P.maps (Aiur.checkMap P) fun m hm => ?_
  simp only [P, u32SpecWitnessTables, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact checkMap_ok_generic P _ (tblPairInputs F) (tblPairUnits F) hPE
      (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> exact witness_checkNames_field)
      witness_checkNames_tup0 witness_pointerFree_tup2 witness_pointerFree_tup0 hdup2
      u32SpecWitnessTables_findTable?_0 u32SpecWitnessTables_findTable?_1 rfl rfl hlen01 hpnd
  · exact checkMap_ok_generic P _ (tblPairInputs F) (tblPairXors F) hPE
      (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> exact witness_checkNames_field)
      witness_checkNames_field witness_pointerFree_tup2 witness_pointerFree_field hdup2
      u32SpecWitnessTables_findTable?_0 u32SpecWitnessTables_findTable?_2 rfl rfl hlen02 hpnd
  · exact checkMap_ok_generic P _ (tblPairInputs F) (tblPairXorParts4 F) hPE
      (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> exact witness_checkNames_field)
      witness_checkNames_tup2 witness_pointerFree_tup2 witness_pointerFree_tup2 hdup2
      u32SpecWitnessTables_findTable?_0 u32SpecWitnessTables_findTable?_3 rfl rfl hlen03 hpnd
  · exact checkMap_ok_generic P _ (tblPairInputs F) (tblPairXorParts7 F) hPE
      (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> exact witness_checkNames_field)
      witness_checkNames_tup2 witness_pointerFree_tup2 witness_pointerFree_tup2 hdup2
      u32SpecWitnessTables_findTable?_0 u32SpecWitnessTables_findTable?_4 rfl rfl hlen04 hpnd
  · exact checkMap_ok_generic P _ (tblSumInputs F) (tblSumBytes F) hPE
      (fun p hp => by simp at hp; rcases hp with rfl; exact witness_checkNames_field)
      witness_checkNames_field witness_pointerFree_tup1 witness_pointerFree_field hdup1
      u32SpecWitnessTables_findTable?_5 u32SpecWitnessTables_findTable?_6 rfl rfl hlen56 hsnd

omit [Field F] in
private theorem checkTables_ok_generic (P : Aiur.Program F)
    (hnd : Aiur.findDuplicate (P.tables.map (·.name)) [] = none)
    (hT : forIn P.tables PUnit.unit (fun t _ => do Aiur.checkTable P t; pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit)
    (hM : forIn P.maps PUnit.unit (fun m _ => do Aiur.checkMap P m; pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit) :
    Aiur.checkTables P = .ok () := by
  unfold Aiur.checkTables
  rw [hnd]
  simp only [bind, Except.bind, pure, Except.pure] at hT hM ⊢
  rw [hT, hM]

omit [Field F] in
private theorem typecheck_noFns_ok_generic (P : Aiur.Program F)
    (hPE : P.enums = [])
    (hPF : P.functions = [])
    (hnd : Aiur.findDuplicate (P.functions.map (·.name) ++ P.maps.map (·.name)) [] = none)
    (hts : Aiur.checkTables P = .ok ()) :
    Aiur.typecheck P = .ok () := by
  unfold Aiur.typecheck
  have hdecls : (Aiur.checkDeclarations ([] : Aiur.Declarations)).mapError
      Aiur.CheckError.invalidDeclarations = .ok () := by
    simp [Aiur.checkDeclarations, Aiur.duplicateName, Except.mapError, forIn, bind, Except.bind, pure, Except.pure]
  rw [hPE, hdecls, hnd, hts, hPF]
  simp [forIn, bind, Except.bind, pure, Except.pure]

/-- Symbolic kernel proof that `Aiur.typecheck (u32SpecWitnessTables F) = .ok ()` over
any `FieldCompatible64 F` field (no 65,536-row kernel expansion!). -/
theorem u32SpecWitnessTables_typecheck (fc : FieldCompatible64 F) :
    Aiur.typecheck (u32SpecWitnessTables F) = .ok () := by
  have hTnames : (u32SpecWitnessTables F).tables.map (·.name) =
      ["UInt8::pair_inputs", "UInt8::pair_units", "UInt8::pair_xors",
       "UInt8::pair_xor_parts4", "UInt8::pair_xor_parts7",
       "UInt8::sum_inputs", "UInt8::sum_bytes"] := by
    simp only [u32SpecWitnessTables, List.map, tblPairInputs, tblPairUnits, tblPairXors,
      tblPairXorParts4, tblPairXorParts7, tblSumInputs, tblSumBytes]
  have hndT : Aiur.findDuplicate ((u32SpecWitnessTables F).tables.map (·.name)) [] = none := by
    rw [hTnames]; decide
  have hMnames : (u32SpecWitnessTables F).functions.map (·.name) ++ (u32SpecWitnessTables F).maps.map (·.name) =
      ["UInt8::range_pair", "UInt8::raw_xor", "UInt8::raw_xor_split4",
       "UInt8::raw_xor_split7", "UInt8::raw_sum_byte"] := rfl
  have hndF : Aiur.findDuplicate ((u32SpecWitnessTables F).functions.map (·.name) ++
      (u32SpecWitnessTables F).maps.map (·.name)) [] = none := by
    rw [hMnames]; decide
  exact typecheck_noFns_ok_generic (u32SpecWitnessTables F) rfl rfl hndF
    (checkTables_ok_generic (u32SpecWitnessTables F) hndT witness_forIn_tables_ok (witness_forIn_maps_ok fc))

private def u32ArrTy : Aiur.Generic.Ty := .array .field 4
private def pairFieldTy : Aiur.Generic.Ty := .tuple [.field, .field]

private def mkWitnessProgFn (F : Type) [NatCast F] (f : Fn) : Aiur.Generic.Function F :=
  { name := qualified f.name
    params := f.params.map fun (n, t) => (n, if t == u32Ty then u32ArrTy else t)
    result := if f.result == u32Ty then u32ArrTy else f.result
    body := qualifyExprF F f.body
    isInline := f.isInline }

/-- Concrete `Generic.Program F` containing all 32 elaborated `UInt8`/`UInt32` library
functions plus the 12 elaborated `Prog::` arithmetic & `UInt32` helpers. -/
def u32SpecWitnessProgram (F : Type) [Field F] : Aiur.Generic.Program F :=
  { functions :=
      [ { name := "UInt8::to_field", params := [("byte", .field)], result := .field, body := u8ToFieldExpr }
      , { name := "UInt8::from_fields", params := [("a", .field), ("b", .field)], result := pairFieldTy, body := u8FromFieldsExpr }
      , { name := "UInt8::raw_and", params := [("a", .field), ("b", .field)], result := .field, body := u8RawAndExpr }
      , { name := "UInt8::raw_or", params := [("a", .field), ("b", .field)], result := .field, body := u8RawOrExpr }
      , { name := "UInt8::and", params := [("a", .field), ("b", .field)], result := .field, body := u8AndExpr }
      , { name := "UInt8::or", params := [("a", .field), ("b", .field)], result := .field, body := u8OrExpr }
      , { name := "UInt8::xor", params := [("a", .field), ("b", .field)], result := .field, body := u8XorExpr }
      , { name := "UInt8::xor_split4", params := [("a", .field), ("b", .field)], result := pairFieldTy, body := u8XorSplit4Body }
      , { name := "UInt8::xor_split7", params := [("a", .field), ("b", .field)], result := pairFieldTy, body := u8XorSplit7Body }
      , { name := "UInt8::join4", params := [("high", pairFieldTy), ("low", pairFieldTy)], result := .field, body := u8JoinBody }
      , { name := "UInt8::join7", params := [("high", pairFieldTy), ("low", pairFieldTy)], result := .field, body := u8JoinBody }
      , { name := "UInt32::from_bytes", params := [("bytes", u32ArrTy)], result := u32ArrTy, body := u32FromBytesBody }
      , { name := "UInt32::to_bytes", params := [("word", u32ArrTy)], result := u32ArrTy, body := u32ToBytesBody }
      , { name := "UInt32::compact_field", params := [("word", .field)], result := .field, body := u32CompactFieldBody }
      , { name := "UInt32::compact", params := [("word", u32ArrTy)], result := .field, body := u32CompactBody }
      , { name := "UInt32::from_fields", params := [("raw", u32ArrTy)], result := u32ArrTy, body := u32FromFieldsBody }
      , { name := "UInt32::from_field", params := [("value", .field)], result := u32ArrTy, body := u32FromFieldBody }
      , { name := "UInt32::add", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := u32AddBody }
      , { name := "UInt32::add3", params := [("a", u32ArrTy), ("b", u32ArrTy), ("c", u32ArrTy)], result := u32ArrTy, body := u32Add3Body }
      , { name := "UInt32::sub_borrow", params := [("a", .field), ("b", .field)], result := .tuple [u32ArrTy, .field], body := u32SubBorrowBody }
      , { name := "UInt32::sub", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := u32SubBody }
      , { name := "UInt32::compact_less_than", params := [("a", .field), ("b", .field)], result := .field, body := u32CompactLessThanBody }
      , { name := "UInt32::less_than", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := .field, body := u32LessThanBody }
      , { name := "UInt32::xor", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := u32BitwiseBody "UInt8::xor" }
      , { name := "UInt32::and", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := u32BitwiseBody "UInt8::and" }
      , { name := "UInt32::or", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := u32BitwiseBody "UInt8::or" }
      , { name := "UInt32::rotr8", params := [("a", u32ArrTy)], result := u32ArrTy, body := TypedWorld.u32Rotr8Body }
      , { name := "UInt32::rotr16", params := [("a", u32ArrTy)], result := u32ArrTy, body := TypedWorld.u32Rotr16Body }
      , { name := "UInt32::xor_rotr7", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := TypedWorld.u32XorRotr7Body }
      , { name := "UInt32::xor_rotr12", params := [("a", u32ArrTy), ("b", u32ArrTy)], result := u32ArrTy, body := TypedWorld.u32XorRotr12Body }
      , { name := "UInt32::expand", params := [("word", .field)], result := u32ArrTy, body := u32ExpandBody }
      , { name := "UInt32::compact_from_field", params := [("value", .field)], result := .field, body := u32CompactFromFieldBody }
      , mkWitnessProgFn F (checkU24Fn true)
      , mkWitnessProgFn F (checkU56Fn true)
      , mkWitnessProgFn F (split32_24Fn true)
      , mkWitnessProgFn F (subBorrow56Fn true)
      , mkWitnessProgFn F mul56Fn
      , mkWitnessProgFn F divmod56Fn
      , mkWitnessProgFn F pow56LoopFn
      , mkWitnessProgFn F pow56Fn
      , mkWitnessProgFn F u32MulFn
      , mkWitnessProgFn F u32OfFieldFn
      , mkWitnessProgFn F u32ShrFn
      , mkWitnessProgFn F u32ShlFn ] }

/-- Real concrete `Aiur.Generic.Source F` inhabiting `U32WorldSpecBounded` over any
`FieldCompatible64 F` field (including `Aiur.Library.U32.Goldilocks.F`). -/
def u32SpecWitnessSource (F : Type) [Field F] [DecidableEq F] (fc : FieldCompatible64 F) :
    Generic.Source F :=
  ⟨u32SpecWitnessProgram F, u32SpecWitnessTables F, u32SpecWitnessTables_typecheck fc⟩

omit [Field F] [DecidableEq F] in
private theorem findFunction?_none_of_not_mem_names {p : Aiur.Generic.Program F} {nm : String}
    (h : nm ∉ p.functions.map (·.name)) : p.findFunction? nm = none := by
  unfold Generic.Program.findFunction?
  cases hf : p.functions.find? (fun f => f.name == nm) with
  | none => rfl
  | some f =>
    exfalso
    apply h
    have hm := List.mem_of_find?_eq_some hf
    have hnm : f.name = nm := by simpa using List.find?_some hf
    exact hnm ▸ List.mem_map_of_mem hm

theorem u32SpecWitnessSource_check (fc : FieldCompatible64 F) :
    checkU32WorldSpec (u32SpecWitnessSource F fc) = true := by
  have hFnNames : (u32SpecWitnessProgram F).functions.map (·.name) =
      ["UInt8::to_field", "UInt8::from_fields", "UInt8::raw_and", "UInt8::raw_or",
       "UInt8::and", "UInt8::or", "UInt8::xor", "UInt8::xor_split4", "UInt8::xor_split7",
       "UInt8::join4", "UInt8::join7", "UInt32::from_bytes", "UInt32::to_bytes",
       "UInt32::compact_field", "UInt32::compact", "UInt32::from_fields", "UInt32::from_field",
       "UInt32::add", "UInt32::add3", "UInt32::sub_borrow", "UInt32::sub",
       "UInt32::compact_less_than", "UInt32::less_than", "UInt32::xor", "UInt32::and",
       "UInt32::or", "UInt32::rotr8", "UInt32::rotr16", "UInt32::xor_rotr7", "UInt32::xor_rotr12",
       "UInt32::expand", "UInt32::compact_from_field",
       "Prog::check_u24", "Prog::check_u56", "Prog::split_32_24", "Prog::sub_borrow_56",
       "Prog::mul_56", "Prog::divmod_56", "Prog::pow_56_loop", "Prog::pow_56",
       "Prog::u32_mul", "Prog::u32_of_field", "Prog::u32_shr", "Prog::u32_shl"] := rfl
  have hNoFn : ∀ nm : String, nm.toList.head? ≠ some '$' →
      nm ∉ (u32SpecWitnessProgram F).functions.map (·.name) →
      World.checkNoFunction (u32SpecWitnessSource F fc) nm = true := by
    intro nm hnd hnot
    have hsym : Instance.ofSymbol nm = .ok ⟨nm, []⟩ := by
      unfold Instance.ofSymbol
      cases hl : nm.toList with
      | nil => rfl
      | cons c cs => rw [hl] at hnd; simp [show c ≠ '$' by simpa using hnd]
    have hff := findFunction?_none_of_not_mem_names hnot
    unfold World.checkNoFunction u32SpecWitnessSource Program.sourceFunction?
    dsimp only
    rw [hsym]
    simp only [Except.toOption, bind, Option.bind, hff, Option.isNone]
  have h1 : World.checkTables (u32SpecWitnessSource F fc) = true := by
    unfold World.checkTables
    have nf1 := hNoFn "UInt8::range_pair" (by u32_spec_name) (by rw [hFnNames]; decide)
    have nf2 := hNoFn "UInt8::raw_xor" (by u32_spec_name) (by rw [hFnNames]; decide)
    have nf3 := hNoFn "UInt8::raw_sum_byte" (by u32_spec_name) (by rw [hFnNames]; decide)
    have m1 : World.checkMap (u32SpecWitnessSource F fc) "UInt8::range_pair" "UInt8::pair_inputs" "UInt8::pair_units" = true := by
      unfold World.checkMap u32SpecWitnessSource u32SpecWitnessTables Aiur.Program.findMap?
      dsimp only; decide
    have m2 : World.checkMap (u32SpecWitnessSource F fc) "UInt8::raw_xor" "UInt8::pair_inputs" "UInt8::pair_xors" = true := by
      unfold World.checkMap u32SpecWitnessSource u32SpecWitnessTables Aiur.Program.findMap?
      dsimp only; decide
    have m3 : World.checkMap (u32SpecWitnessSource F fc) "UInt8::raw_sum_byte" "UInt8::sum_inputs" "UInt8::sum_bytes" = true := by
      unfold World.checkMap u32SpecWitnessSource u32SpecWitnessTables Aiur.Program.findMap?
      dsimp only; decide
    have hdom : u8PairDomain = ((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)) := rfl
    have t1 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::pair_inputs"
        (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
          fun (a, b) => .tuple [.field (a : F), .field (b : F)]) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_0
        (by simp only [tblPairInputs]; exact map_eq_of_eq hdom fun ⟨_, _⟩ => rfl)
    have t2 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::pair_units"
        (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
          fun _ => .tuple []) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_1
        (by simp only [tblPairUnits]; exact map_eq_of_eq hdom fun _ => rfl)
    have t3 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::pair_xors"
        (((List.range 256).flatMap fun a => (List.range 256).map fun b => (a, b)).map
          fun (a, b) => .field ((Nat.xor a b : Nat) : F)) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_2
        (by simp only [tblPairXors]; exact map_eq_of_eq hdom fun ⟨_, _⟩ => rfl)
    have t4 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::sum_inputs"
        ((Carry.rows 256 768).map fun (n, _) => .tuple [.field (n : F)]) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_5 (by simp only [tblSumInputs])
    have t5 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::sum_bytes"
        ((Carry.rows 256 768).map fun (_, b) => .field (b : F)) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_6 (by simp only [tblSumBytes])
    simp only [nf1, nf2, nf3, m1, m2, m3, t1, t2, t3, t4, t5, Bool.and_self]
  have h2 : TypedWorld.checkU32Functions (u32SpecWitnessSource F fc) = true := by
    simp [TypedWorld.checkU32Functions, u32SpecWitnessSource, u32SpecWitnessProgram,
      Generic.Program.findFunction?]
  have h3 : checkU32ExtraTables (u32SpecWitnessSource F fc) = true := by
    unfold checkU32ExtraTables
    have nf4 := hNoFn "UInt8::raw_xor_split4" (by u32_spec_name) (by rw [hFnNames]; decide)
    have nf7 := hNoFn "UInt8::raw_xor_split7" (by u32_spec_name) (by rw [hFnNames]; decide)
    have m4 : World.checkMap (u32SpecWitnessSource F fc) "UInt8::raw_xor_split4" "UInt8::pair_inputs" "UInt8::pair_xor_parts4" = true := by
      unfold World.checkMap u32SpecWitnessSource u32SpecWitnessTables Aiur.Program.findMap?
      dsimp only; decide
    have m7 : World.checkMap (u32SpecWitnessSource F fc) "UInt8::raw_xor_split7" "UInt8::pair_inputs" "UInt8::pair_xor_parts7" = true := by
      unfold World.checkMap u32SpecWitnessSource u32SpecWitnessTables Aiur.Program.findMap?
      dsimp only; decide
    have t4 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::pair_xor_parts4"
        (u8PairDomain.map fun (a, b) =>
          .tuple [.field ((Nat.xor a b / 16 : Nat) : F),
                  .field (((Nat.xor a b % 16) * 16 : Nat) : F)]) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_3 (by simp only [tblPairXorParts4])
    have t7 : World.checkTable (u32SpecWitnessSource F fc) "UInt8::pair_xor_parts7"
        (u8PairDomain.map fun (a, b) =>
          .tuple [.field ((Nat.xor a b / 128 : Nat) : F),
                  .field (((Nat.xor a b % 128) * 2 : Nat) : F)]) = true :=
      checkTable_of_find u32SpecWitnessTables_findTable?_4 (by simp only [tblPairXorParts7])
    simp only [nf4, nf7, m4, m7, t4, t7, Bool.and_self]
  have h4 : checkU32LibTyped (u32SpecWitnessSource F fc) = true := by
    simp [checkU32LibTyped, checkFnTyped, u32SpecWitnessSource, u32SpecWitnessProgram,
      Generic.Program.findFunction?, u32ArrTy, u32CoreTy, Aiur.Generic.Ty.toCore]
  have h5 : checkU32ProgHelpers (u32SpecWitnessSource F fc) = true := by
    simp [checkU32ProgHelpers, checkFnTyped, u32SpecWitnessSource, u32SpecWitnessProgram,
      Generic.Program.findFunction?, mkWitnessProgFn, u32ArrTy, u32CoreTy, u32Ty,
      checkU24Fn, checkU56Fn, split32_24Fn, subBorrow56Fn, mul56Fn, divmod56Fn,
      pow56LoopFn, pow56Fn, u32MulFn, u32OfFieldFn, u32ShrFn, u32ShlFn,
      qualified, moduleName, Aiur.Generic.Ty.toCore]
  simp [checkU32WorldSpec, checkTypedTier, h1, h2, h3, h4, h5]

/-- **Generic Non-Vacuity Theorem (`S4-05` + `S5-03`):**
over ANY `FieldCompatible64 F` field, there exists a real prepared `Generic.Source F`
passing `checkU32WorldSpec` and constructively inhabiting `U32WorldSpecBounded s.world u32SpecDepth`. -/
theorem u32WorldSpecBounded_nonvacuous (fc : FieldCompatible64 F) :
    ∃ s : Generic.Source F,
      checkU32WorldSpec s = true ∧ U32WorldSpecBounded s.world u32SpecDepth :=
  ⟨u32SpecWitnessSource F fc, u32SpecWitnessSource_check fc,
   u32WorldSpecBounded_of_check fc (u32SpecWitnessSource_check fc)⟩

/-- **Goldilocks Compile-Time Non-Vacuity Theorem (`S4-05` + `S5-03`):**
constructively inhabits `U32WorldSpecBounded` on a real concrete
`Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F` at depth `u32SpecDepth = 16`,
with strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem u32WorldSpecBounded_nonvacuous_goldilocks :
    ∃ s : Generic.Source U32.Goldilocks.F,
      checkU32WorldSpec s = true ∧ U32WorldSpecBounded s.world u32SpecDepth :=
  u32WorldSpecBounded_nonvacuous fieldCompatible64_goldilocks

/-- Compile-time non-vacuity `example` directly inhabiting `U32WorldSpecBounded`
on `u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks`. -/
example : U32WorldSpecBounded
    (u32SpecWitnessSource U32.Goldilocks.F fieldCompatible64_goldilocks).world u32SpecDepth :=
  u32WorldSpecBounded_of_check fieldCompatible64_goldilocks
    (u32SpecWitnessSource_check fieldCompatible64_goldilocks)

/-- End-to-end elaboration check via real `Aiur.Modules.prepare` on `Aiur.Library.U32.declarations`
+ all 12 `Prog::` arithmetic & `UInt32` helpers, confirming that every elaborated parameter core
type and body checked by `checkU32Functions`, `checkU32LibTyped`, and `checkU32ProgHelpers`
matches `Aiur.Modules.prepare` verbatim. -/
private def smokeCheckU32SpecPrepare : String :=
  let dummyEntry : Fn :=
    { name := "main0"
      params := [("x", .field)]
      result := .field
      isInline := false
      body :=
        letE "w" (callE "u32_of_field" [vE "x"]) <|
        letE "s1" (callE "u32_shr" [vE "w", vE "w"]) <|
        letE "s2" (callE "u32_shl" [vE "s1", vE "w"]) <|
        callE "UInt32::compact_field" [callE "UInt32::compact" [vE "s2"]] }
  let progFns : List Fn :=
    [dummyEntry, checkU24Fn true, checkU56Fn true, split32_24Fn true, subBorrow56Fn true,
     mul56Fn, divmod56Fn, pow56LoopFn, pow56Fn, u32MulFn, u32OfFieldFn, u32ShrFn, u32ShlFn]
  let progMod : Aiur.Modules.Program Nat :=
    { modules := [{ name := moduleName, body := .definitions { program := { functions := progFns } } }] }
  let u8Lite : Aiur.Modules.Program Nat :=
    { Aiur.Library.U8.templates with
      modules := Aiur.Library.U8.templates.modules.map fun m =>
        { m with
          body := match m.body with
            | .definitions d =>
              .definitions { d with
                program.tables :=
                  [ ⟨"byte_inputs", .tuple [.field], [.tuple [.literal 0]]⟩
                  , ⟨"byte_values", .named "U8" [], [.literal 0]⟩
                  , ⟨"byte_bits", .array .field 8, [.array (List.replicate 8 (.literal 0))]⟩
                  , ⟨"pair_inputs", .tuple [.field, .field], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"pair_units", .tuple [], [.tuple []]⟩
                  , ⟨"pair_xors", .named "U8" [], [.literal 0]⟩
                  , ⟨"pair_adds", .tuple [.named "U8" [], .named "U8" []], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"pair_subs", .tuple [.named "U8" [], .named "U8" []], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"pair_muls", .tuple [.named "U8" [], .named "U8" []], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"pair_xor_parts4", .named "Parts4" [], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"pair_xor_parts7", .named "Parts7" [], [.tuple [.literal 0, .literal 0]]⟩
                  , ⟨"sum_inputs", .tuple [.field], [.tuple [.literal 0]]⟩
                  , ⟨"sum_bytes", .named "U8" [], [.literal 0]⟩ ] }
            | b => b } }
  let modProg : Aiur.Modules.Program U32.Goldilocks.F :=
    ((u8Lite.append Aiur.Library.U32.declarations).append progMod).toField _
  match Aiur.Modules.prepare modProg ["Prog::main0"] with
  | .error e => s!"prepare_error: {e}"
  | .ok prep =>
    let s := prep.environment.source
    if !TypedWorld.checkU32Functions s then "fail: checkU32Functions"
    else if !checkU32LibTyped s then "fail: checkU32LibTyped"
    else if !checkU32ProgHelpers s then "fail: checkU32ProgHelpers"
    else if !checkHelpersSelfContained progFns then "fail: checkHelpersSelfContained"
    else "ok"

#guard smokeCheckU32SpecPrepare == "ok"

end NonVacuityWitness

end U32WorldSpecConstructive

/-! ## Axiom Fences -/

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_backward

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_entry_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_entry_backward

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_typed_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_typed_backward

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_twoSource_driver_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_twoSource_driver_backward

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_backward_N

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_entry_backward_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_entry_backward_N

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_backward_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_backward_bounded

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_entry_backward_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_entry_backward_bounded

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_backward_except_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_backward_except_bounded

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuse_driver_entry_backward_except_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuse_driver_entry_backward_except_bounded

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.u32WorldSpecBounded_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms u32WorldSpecBounded_of_check

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.u32WorldSpecBounded_unfusedWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms u32WorldSpecBounded_unfusedWorld_of_check

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.u32WorldSpecBounded_unfusedWorldExcept_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms u32WorldSpecBounded_unfusedWorldExcept_of_check

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.u32WorldSpecBounded_nonvacuous_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms u32WorldSpecBounded_nonvacuous_goldilocks

end IxCC.AiurBackend.InlineFuseDriverBridge
