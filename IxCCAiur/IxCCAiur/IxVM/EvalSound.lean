import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.Soundness
import Ix.DynamicLink.Soundness
import IxCK.Kernel.Verify.CoreFinal
import IxCK.Kernel.Verify.FinalCheck
import IxCK.Kernel.Verify.FinalEnv
import IxCK.Kernel.Verify.IndexedEnv
import IxCK.Kernel.Verify.EqFast
import IxCK.Kernel.Verify.SubstFast
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Leaves
import IxCK.Kernel.Verify.PropWhen
import IxCK.Kernel.Verify.Cached.NormalizeRef
import IxCK.Kernel.Verify.Cached.SilentRef
import IxCK.Kernel.Verify.Cached.FinalRef
import IxCK.Kernel.Rules.Derived
import IxCK.Kernel.Model.Rules.Sound
import IxCK.Kernel.Model.Rules.DefEqSoundKit
import IxCK.Kernel.Model.CtxOkKit
import IxCK.Kernel.Model.Annot.BitLemmas
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Model.Iota
import IxCK.Kernel.Model.StoreCompanions

/-! # Standalone Semantic Soundness for Compiled `Eval` Claims (`IxCCAiur.IxVM.EvalSound`)

Proves the semantic soundness of the compiled `Eval` normalizer (`ClaimVerify.evalNfFuel`),
environment pair checker (`ClaimVerify.checkEvalEnvPair`), and `Eval` verifiers
(`PureVerify.verifyEvalStore`, `ClaimVerify.verifyEvalCircuit`, `ClaimVerify.verifyEvalPure`).

## Structure
1. **Erasure, Strict Structural Equality, and Binder Metadata Boundary:**
   - `eraseMeta_eq_of_erasePw_eq` / `eraseMeta_eq_of_exprErasePwEqFO`:
     `exprErasePwEqFO a b = true → a.eraseMeta = b.eraseMeta`.
   - `eq_of_erasePw_eq_of_noBinders`: on binder-free (ground) expressions,
     `a.erasePw = b.erasePw → a = b` holds unconditionally.
   - `eq_of_erasePw_eq_of_pwAgree`: whenever binder `PropWhen` annotations agree,
     `a.erasePw = b.erasePw → a = b`.
   - `erasePw_eq_not_implies_exprSemEqStrict`: formal counterexample certifying that
     `a.erasePw = b.erasePw` alone does not imply `ExprSemEqStrict a b` when binder
     `PropWhen` annotations differ.
   - Pure-`IxCK` `ExprSemEqStrict`, `defEq_of_exprSemEqStrict`, `eq_of_exprEqFO`,
     `defEq_of_exprEqFO`, and `levelParamsRange_eq_of_length_eq`.
2. **`evalNfFuel` Congruence Induction (`evalNfFuel_sound_aux`):**
   - Composes `Ix.Kernel.whnfFinal_sound`, `Ix.Kernel.Model.Rules.red_sound`,
     `Ix.Kernel.abstract1_instantiate1`, and `Ix.Kernel.Rules.DefEq` congruence rules
     over all 10 `Expr` constructors, yielding `Ix.Kernel.Rules.DefEq env d e nf`,
     resolution, scoping (`Frame`), and leaf inclusion (`LeavesSub`).
3. **Semantic Model Equality & Monomorphic `GroundedEval`:**
   - `model_eval_eq_of_defEq`: from `EnvModelT V .verified env` and
     `Ix.Kernel.Rules.DefEq env 0 vIn vOut`, constructs `M : Ix.Kernel.Model V env`
     with `∀ φ, M.cval kIn φ = M.cval kOut φ` (for both `defnInfo` and `thmInfo` inputs,
     via `mp.defn_reads` and `ThmValOk.reads`), plus `Denotes` clauses for definition inputs.
   - `groundedEval_of_eval_defn` & `groundedEval_of_eval_thm`: monomorphic
     `Ix.Kernel.Rules.DefEq env 0 (.const kIn []) (.const kOut [])` and
     `Ix.DynamicLink.GroundedEval`.
4. **Full `FinalEnv` Agreement & `ThmTyped` Preservation:**
   - `runCertifiedKernelTrie_full` (including `ThmTyped env` via `StoreCompanions.thmTyped_declRunJ`
     and exact bi-directional `∀ k, finalFind? ctx.trie k = env.find? k`) and
     `runInterleavedCircuit_full`.
5. **End-to-End `checkEvalEnvPair`, `verifyEvalStore`, `verifyEvalCircuit`, and `verifyEvalPure` Semantic Soundness:**
   - `checkEvalEnvPair` compares types and normal forms with exact `exprEqFO` (`D6`), yielding
     unconditional `EvalPairSemantic` (`typeEq : cvIn.type = cvOut.type`, `nfEq : nf = vOut`),
     `Ix.Kernel.Rules.DefEq env 0 vIn vOut`, equal values `M.cval kIn φ = M.cval kOut φ` in
     every set theory `V`, and monomorphic `Ix.DynamicLink.GroundedEval` directly on the shipped
     pure `Store` verifier `PureVerify.verifyEvalStore` (used by `IxCCAiur.IxVM.verify`) as well
     as `ClaimVerify.verifyEvalCircuit` and `ClaimVerify.verifyEvalPure`.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.EvalSound

open Ix.Kernel
open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.Model.Rules (Frame Graded LeavesSub)
open Ix.Kernel.SetModel
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Soundness

universe w

/-! ## Section 1: Erasure, `ExprSemEqStrict`, Binder-`pw` Boundary & Level Parameters -/

/-- `eraseMeta` absorbs `erasePw` (setting all binder and let metadata to `default`). -/
theorem Expr.eraseMeta_erasePw {md : Mode} :
    ∀ (e : Expr md), e.erasePw.eraseMeta = e.eraseMeta
  | .bvar _ => rfl
  | .fvar _ ty => by
    simp only [Expr.erasePw, Expr.eraseMeta, Expr.eraseMeta_erasePw ty]
  | .sort _ => rfl
  | .const _ _ => rfl
  | .app f a => by
    simp only [Expr.erasePw, Expr.eraseMeta, Expr.eraseMeta_erasePw f, Expr.eraseMeta_erasePw a]
  | .lam t b _ => by
    simp only [Expr.erasePw, Expr.eraseMeta, Expr.eraseMeta_erasePw t, Expr.eraseMeta_erasePw b]
  | .forallE t b _ => by
    simp only [Expr.erasePw, Expr.eraseMeta, Expr.eraseMeta_erasePw t, Expr.eraseMeta_erasePw b]
  | .letE t v b _ => by
    simp only [Expr.erasePw, Expr.eraseMeta, Expr.eraseMeta_erasePw t,
      Expr.eraseMeta_erasePw v, Expr.eraseMeta_erasePw b]
  | .lit _ => rfl
  | .proj _ _ e => by
    simp only [Expr.erasePw, Expr.eraseMeta, Expr.eraseMeta_erasePw e]

/-- Equal `erasePw` implies equal `eraseMeta`. -/
theorem eraseMeta_eq_of_erasePw_eq {md : Mode} {a b : Expr md} (h : a.erasePw = b.erasePw) :
    a.eraseMeta = b.eraseMeta := by
  rw [← Expr.eraseMeta_erasePw a, ← Expr.eraseMeta_erasePw b, h]

/-- `exprErasePwEqFO a b = true` implies `a.erasePw = b.erasePw`. -/
theorem erasePw_eq_of_exprErasePwEqFO {md : Mode} {a b : Expr md}
    (h : exprErasePwEqFO a b = true) : a.erasePw = b.erasePw := by
  rw [exprErasePwEqFO_eq] at h
  exact (Expr.erasePwEq_iff a b).mp h

/-- `exprErasePwEqFO a b = true` implies `a.eraseMeta = b.eraseMeta`. -/
theorem eraseMeta_eq_of_exprErasePwEqFO {md : Mode} {a b : Expr md}
    (h : exprErasePwEqFO a b = true) : a.eraseMeta = b.eraseMeta :=
  eraseMeta_eq_of_erasePw_eq (erasePw_eq_of_exprErasePwEqFO h)

/-- Two `BinderMeta` records with equal `pw` are propositionally equal (their `display`
component lives in `Squash`). -/
theorem binderMeta_eq_of_pw_eq {m₁ m₂ : BinderMeta} (h : m₁.pw = m₂.pw) : m₁ = m₂ := by
  cases m₁ with
  | mk pw₁ d₁ =>
    cases m₂ with
    | mk pw₂ d₂ =>
      dsimp only at h
      subst h
      exact congrArg (BinderMeta.mk pw₁) (Subsingleton.elim d₁ d₂)

/-- An expression containing no λ or ∀ binders (e.g. ground literals, constructors,
and applications of constructors/projections). -/
def exprNoBinders {md : Mode} : Expr md → Prop
  | .bvar _ => True
  | .fvar _ ty => exprNoBinders ty
  | .sort _ => True
  | .const _ _ => True
  | .app f a => exprNoBinders f ∧ exprNoBinders a
  | .lam _ _ _ => False
  | .forallE _ _ _ => False
  | .letE t v b _ => exprNoBinders t ∧ exprNoBinders v ∧ exprNoBinders b
  | .lit _ => True
  | .proj _ _ e => exprNoBinders e

/-- On binder-free expressions, `erasePw` is the identity. -/
theorem exprErasePw_eq_self_of_noBinders {md : Mode} :
    ∀ {e : Expr md}, exprNoBinders e → e.erasePw = e
  | .bvar _, _ => rfl
  | .fvar _ ty, h => by
    simp only [Expr.erasePw, exprErasePw_eq_self_of_noBinders (e := ty) h]
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, ⟨hf, ha⟩ => by
    simp only [Expr.erasePw, exprErasePw_eq_self_of_noBinders hf,
      exprErasePw_eq_self_of_noBinders ha]
  | .lam _ _ _, h => False.elim h
  | .forallE _ _ _, h => False.elim h
  | .letE t v b _, ⟨ht, hv, hb⟩ => by
    simp only [Expr.erasePw, exprErasePw_eq_self_of_noBinders ht,
      exprErasePw_eq_self_of_noBinders hv, exprErasePw_eq_self_of_noBinders hb]
  | .lit _, _ => rfl
  | .proj _ _ e, h => by
    simp only [Expr.erasePw, exprErasePw_eq_self_of_noBinders (e := e) h]

/-- If `a.erasePw = b.erasePw` and `b` has no binders, then `a = b`. -/
theorem eq_of_erasePw_eq_of_noBinders {md : Mode} {a b : Expr md}
    (hb : exprNoBinders b) (h : a.erasePw = b.erasePw) : a = b := by
  induction a generalizing b with
  | bvar i =>
    cases b with
    | bvar j => simp only [Expr.erasePw, Expr.bvar.injEq] at h; rw [h]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | fvar i t ih =>
    cases b with
    | fvar j t' =>
      simp only [Expr.erasePw, Expr.fvar.injEq] at h
      rw [h.1, ih (b := t') hb h.2]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | sort u =>
    cases b with
    | sort v => simp only [Expr.erasePw, Expr.sort.injEq] at h; rw [h]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | const n us =>
    cases b with
    | const n' us' => simp only [Expr.erasePw, Expr.const.injEq] at h; rw [h.1, h.2]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | app f a ihf iha =>
    cases b with
    | app f' a' =>
      simp only [Expr.erasePw, Expr.app.injEq] at h
      rw [ihf hb.1 h.1, iha hb.2 h.2]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | lam _ _ _ _ _ =>
    cases b with
    | lam _ _ _ => exact False.elim hb
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | forallE _ _ _ _ _ =>
    cases b with
    | forallE _ _ _ => exact False.elim hb
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | letE t v bd lm iht ihv ihb =>
    cases b with
    | letE t' v' bd' lm' =>
      simp only [Expr.erasePw, Expr.letE.injEq] at h
      rw [iht hb.1 h.1, ihv hb.2.1 h.2.1, ihb hb.2.2 h.2.2.1, h.2.2.2]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | lit l =>
    cases b with
    | lit l' => simp only [Expr.erasePw, Expr.lit.injEq] at h; rw [h]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | proj s i e ihe =>
    cases b with
    | proj s' i' e' =>
      simp only [Expr.erasePw, Expr.proj.injEq] at h
      rw [h.1, h.2.1, ihe (b := e') hb h.2.2]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h

/-- Pointwise agreement of binder `PropWhen` annotations on two structurally matching
expressions (trivially satisfied whenever `a = b`, or whenever `b.noBinders`). -/
def BinderPwAgree {md : Mode} : Expr md → Expr md → Prop
  | .fvar _ t, .fvar _ t' => BinderPwAgree t t'
  | .app f a, .app f' a' => BinderPwAgree f f' ∧ BinderPwAgree a a'
  | .lam t b m, .lam t' b' m' => m.pw = m'.pw ∧ BinderPwAgree t t' ∧ BinderPwAgree b b'
  | .forallE t b m, .forallE t' b' m' => m.pw = m'.pw ∧ BinderPwAgree t t' ∧ BinderPwAgree b b'
  | .letE t v b _, .letE t' v' b' _ =>
      BinderPwAgree t t' ∧ BinderPwAgree v v' ∧ BinderPwAgree b b'
  | .proj _ _ e, .proj _ _ e' => BinderPwAgree e e'
  | _, _ => True

/-- Equal `erasePw` plus `BinderPwAgree` recovers exact syntactic equality `a = b`. -/
theorem eq_of_erasePw_eq_of_pwAgree {md : Mode} {a b : Expr md}
    (h : a.erasePw = b.erasePw) (hpw : BinderPwAgree a b) : a = b := by
  induction a generalizing b with
  | bvar i =>
    cases b with
    | bvar j => simp only [Expr.erasePw, Expr.bvar.injEq] at h; rw [h]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | fvar i t ih =>
    cases b with
    | fvar j t' =>
      simp only [Expr.erasePw, Expr.fvar.injEq] at h
      rw [h.1, ih h.2 hpw]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | sort u =>
    cases b with
    | sort v => simp only [Expr.erasePw, Expr.sort.injEq] at h; rw [h]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | const n us =>
    cases b with
    | const n' us' => simp only [Expr.erasePw, Expr.const.injEq] at h; rw [h.1, h.2]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | app f a ihf iha =>
    cases b with
    | app f' a' =>
      simp only [Expr.erasePw, Expr.app.injEq] at h
      rw [ihf h.1 hpw.1, iha h.2 hpw.2]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | lam t bd m iht ihb =>
    cases b with
    | lam t' bd' m' =>
      simp only [Expr.erasePw, Expr.lam.injEq] at h
      rw [iht h.1 hpw.2.1, ihb h.2.1 hpw.2.2, binderMeta_eq_of_pw_eq hpw.1]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | forallE t bd m iht ihb =>
    cases b with
    | forallE t' bd' m' =>
      simp only [Expr.erasePw, Expr.forallE.injEq] at h
      rw [iht h.1 hpw.2.1, ihb h.2.1 hpw.2.2, binderMeta_eq_of_pw_eq hpw.1]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | letE t v bd lm iht ihv ihb =>
    cases b with
    | letE t' v' bd' lm' =>
      simp only [Expr.erasePw, Expr.letE.injEq] at h
      rw [iht h.1 hpw.1, ihv h.2.1 hpw.2.1, ihb h.2.2.1 hpw.2.2, h.2.2.2]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | lit l =>
    cases b with
    | lit l' => simp only [Expr.erasePw, Expr.lit.injEq] at h; rw [h]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h
  | proj s i e ihe =>
    cases b with
    | proj s' i' e' =>
      simp only [Expr.erasePw, Expr.proj.injEq] at h
      rw [h.1, h.2.1, ihe h.2.2 hpw]
    | _ => simp only [Expr.erasePw] at h; exact nomatch h

/-- Semantic level equivalence (pointwise equal under every valuation `φ`). -/
def LvEq (u v : Level) : Prop :=
  ∀ φ : LevelParam → Nat, Level.eval φ u = Level.eval φ v

/-- Pointwise semantic level-list equivalence matching `Ix.Kernel.Rules.DefEq.const`. -/
def LvEqList (us vs : List Level) : Prop :=
  ∀ φ : LevelParam → Nat, Level.EvalEqList φ us vs

theorem LvEq.refl (u : Level) : LvEq u u := fun _ => rfl

theorem LvEq.symm {u v : Level} (h : LvEq u v) : LvEq v u := fun φ => (h φ).symm

theorem LvEqList.refl : ∀ (us : List Level), LvEqList us us
  | [] => fun _ => trivial
  | _ :: us => fun φ => ⟨rfl, LvEqList.refl us φ⟩

theorem LvEqList.symm : ∀ {us vs : List Level}, LvEqList us vs → LvEqList vs us
  | [], [], _ => fun _ => trivial
  | _ :: _, _ :: _, h => fun φ => ⟨(h φ).1.symm, LvEqList.symm (fun ψ => (h ψ).2) φ⟩
  | [], _ :: _, h => False.elim (h (fun _ => 0))
  | _ :: _, [], h => False.elim (h (fun _ => 0))

/-- Predicate: an expression contains no `.letE` nodes. -/
def ExprNoLet {md : Mode} : Expr md → Prop
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => True
  | .app f a => ExprNoLet f ∧ ExprNoLet a
  | .lam t b _ | .forallE t b _ => ExprNoLet t ∧ ExprNoLet b
  | .letE _ _ _ _ => False
  | .proj _ _ e => ExprNoLet e

/-- Strict structural semantic equality on `let`-free kernel expressions (pure `IxCK`,
re-homed from `IxVMRefinement/Endpoint/EvalSound.lean`): identical `fvar` types,
levels up to `LvEq`/`LvEqList`, and matching binder `pw` annotations. Implies
`Ix.Kernel.Rules.DefEq` directly at every depth. -/
inductive ExprSemEqStrict {md : Mode} : Expr md → Expr md → Prop
  | bvar (i : Nat) : ExprSemEqStrict (.bvar i) (.bvar i)
  | fvar (i : Nat) (t : Expr md) : ExprSemEqStrict (.fvar i t) (.fvar i t)
  | sort {u u' : Level} : LvEq u u' → ExprSemEqStrict (.sort u) (.sort u')
  | const {n : Key md} {us us' : List Level} :
      LvEqList us us' → ExprSemEqStrict (.const n us) (.const n us')
  | lit (l : Literal) : ExprSemEqStrict (.lit l) (.lit l)
  | app {f a f' a' : Expr md} :
      ExprSemEqStrict f f' → ExprSemEqStrict a a' → ExprSemEqStrict (.app f a) (.app f' a')
  | lam {t b t' b' : Expr md} {m m' : BinderMeta} :
      m.pw = m'.pw → ExprSemEqStrict t t' → ExprSemEqStrict b b' →
      ExprSemEqStrict (.lam t b m) (.lam t' b' m')
  | forallE {t b t' b' : Expr md} {m m' : BinderMeta} :
      m.pw = m'.pw → ExprSemEqStrict t t' → ExprSemEqStrict b b' →
      ExprSemEqStrict (.forallE t b m) (.forallE t' b' m')
  | proj {s : Key md} {i : Nat} {e e' : Expr md} :
      ExprSemEqStrict e e' → ExprSemEqStrict (.proj s i e) (.proj s i e')

theorem ExprSemEqStrict.refl {md : Mode} {e : Expr md} (hnl : ExprNoLet e) :
    ExprSemEqStrict e e := by
  induction e with
  | bvar i => exact .bvar i
  | fvar i t => exact .fvar i t
  | sort u => exact .sort (LvEq.refl u)
  | const _ us => exact .const (LvEqList.refl us)
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app (ihf hnl.1) (iha hnl.2)
  | lam _ _ _ iht ihb => exact .lam rfl (iht hnl.1) (ihb hnl.2)
  | forallE _ _ _ iht ihb => exact .forallE rfl (iht hnl.1) (ihb hnl.2)
  | letE _ _ _ _ => exact False.elim hnl
  | proj _ _ _ ihe => exact .proj (ihe hnl)

theorem ExprSemEqStrict.symm {md : Mode} {e₁ e₂ : Expr md} (h : ExprSemEqStrict e₁ e₂) :
    ExprSemEqStrict e₂ e₁ := by
  induction h with
  | bvar i => exact .bvar i
  | fvar i t => exact .fvar i t
  | sort hu => exact .sort hu.symm
  | const hus => exact .const hus.symm
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app ihf iha
  | lam hpw _ _ iht ihb => exact .lam hpw.symm iht ihb
  | forallE hpw _ _ iht ihb => exact .forallE hpw.symm iht ihb
  | proj _ ihe => exact .proj ihe

/-- Formal counterexample certifying that `a.erasePw = b.erasePw` alone does **not**
imply `ExprSemEqStrict a b` when binder `PropWhen` annotations differ: `erasePw`
resets `pw := .never`, whereas `ExprSemEqStrict` (and `Ix.Kernel.Rules.DefEq.lam`/`forallE`
and set-theoretic `interp`) distinguish `PropWhen.never` from `PropWhen.ifAllZero []`. -/
theorem erasePw_eq_not_implies_exprSemEqStrict {md : Mode} :
    ∃ a b : Expr md, a.erasePw = b.erasePw ∧ ¬ ExprSemEqStrict a b := by
  refine ⟨.lam (.sort .zero) (.bvar 0) { pw := .never },
          .lam (.sort .zero) (.bvar 0) { pw := .ifAllZero [] }, rfl, fun h => ?_⟩
  cases h with
  | lam hpw _ _ =>
    have h0 := congrArg (PropWhen.holds (fun _ => 0)) hpw
    simp only [PropWhen.holds_never, PropWhen.holds_ifAllZero, List.all_nil] at h0
    exact Bool.false_ne_true h0

theorem ExprSemEqStrict.instantiate1_fvar {md : Mode} {e₁ e₂ : Expr md}
    (h : ExprSemEqStrict e₁ e₂) (idx : Nat) (ty : Expr md) :
    ∀ k, ExprSemEqStrict (e₁.instantiate1 (.fvar idx ty) k) (e₂.instantiate1 (.fvar idx ty) k) := by
  induction h with
  | bvar _ =>
    intro k
    simp only [Expr.instantiate1]
    split
    · exact .fvar idx ty
    · split <;> exact .bvar _
  | fvar i t => intro _; exact .fvar i t
  | sort hu => intro _; exact .sort hu
  | const hus => intro _; exact .const hus
  | lit l => intro _; exact .lit l
  | app _ _ ihf iha => intro k; exact .app (ihf k) (iha k)
  | lam hpw _ _ iht ihb => intro k; exact .lam hpw (iht k) (ihb (k + 1))
  | forallE hpw _ _ iht ihb => intro k; exact .forallE hpw (iht k) (ihb (k + 1))
  | proj _ ihe => intro k; exact .proj (ihe k)

/-- Spine size counting `bvar` and `fvar` as `0`, invariant under opening a binder with an `fvar`. -/
def exprSpineSize {md : Mode} : Expr md → Nat
  | .bvar _ => 0
  | .fvar _ _ => 0
  | .sort _ => 0
  | .const _ _ => 0
  | .lit _ => 0
  | .app f a => 1 + exprSpineSize f + exprSpineSize a
  | .lam t b _ => 1 + exprSpineSize t + exprSpineSize b
  | .forallE t b _ => 1 + exprSpineSize t + exprSpineSize b
  | .letE t v b _ => 1 + exprSpineSize t + exprSpineSize v + exprSpineSize b
  | .proj _ _ e => 1 + exprSpineSize e

theorem exprSpineSize_instantiate1_fvar {md : Mode} (e : Expr md) (idx : Nat) (ty : Expr md) :
    ∀ k, exprSpineSize (e.instantiate1 (.fvar idx ty) k) = exprSpineSize e := by
  induction e with
  | bvar _ =>
    intro k
    simp only [Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _; rfl
  | app _ _ ihf iha => intro k; simp only [Expr.instantiate1, exprSpineSize, ihf, iha]
  | lam _ _ _ iht ihb => intro k; simp only [Expr.instantiate1, exprSpineSize, iht, ihb]
  | forallE _ _ _ iht ihb => intro k; simp only [Expr.instantiate1, exprSpineSize, iht, ihb]
  | letE _ _ _ _ iht ihv ihb =>
    intro k; simp only [Expr.instantiate1, exprSpineSize, iht, ihv, ihb]
  | proj _ _ _ ihe => intro k; simp only [Expr.instantiate1, exprSpineSize, ihe]

private theorem defEq_of_exprSemEqStrict_aux {md : Mode} (env : Env md) :
    ∀ (n d : Nat) (e₁ e₂ : Expr md),
      exprSpineSize e₁ ≤ n → ExprSemEqStrict e₁ e₂ → Ix.Kernel.Rules.DefEq env d e₁ e₂
  | n, d, e₁, e₂, hsz, h => by
    cases h with
    | bvar _ => exact .refl
    | fvar _ _ => exact .fvar
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | lit _ => exact .refl
    | app hf ha =>
      cases n with
      | zero => simp only [exprSpineSize] at hsz; omega
      | succ m =>
        simp only [exprSpineSize] at hsz
        exact .app
          (defEq_of_exprSemEqStrict_aux env m d _ _ (by omega) hf)
          (defEq_of_exprSemEqStrict_aux env m d _ _ (by omega) ha)
    | @lam t b t' b' _ _ hpw ht hb =>
      cases n with
      | zero => simp only [exprSpineSize] at hsz; omega
      | succ m =>
        simp only [exprSpineSize] at hsz
        refine .lam
          (defEq_of_exprSemEqStrict_aux env m d t t' (by omega) ht)
          (defEq_of_exprSemEqStrict_aux env m (d + 1) _ _ ?_ (hb.instantiate1_fvar d t' 0))
          hpw
        rw [exprSpineSize_instantiate1_fvar]
        omega
    | @forallE t b t' b' _ _ hpw ht hb =>
      cases n with
      | zero => simp only [exprSpineSize] at hsz; omega
      | succ m =>
        simp only [exprSpineSize] at hsz
        refine .forallE
          (defEq_of_exprSemEqStrict_aux env m d t t' (by omega) ht)
          (defEq_of_exprSemEqStrict_aux env m (d + 1) _ _ ?_ (hb.instantiate1_fvar d t' 0))
          hpw
        rw [exprSpineSize_instantiate1_fvar]
        omega
    | proj he =>
      cases n with
      | zero => simp only [exprSpineSize] at hsz; omega
      | succ m =>
        simp only [exprSpineSize] at hsz
        exact .proj (defEq_of_exprSemEqStrict_aux env m d _ _ (by omega) he)

/-- Strict structural semantic equality implies `Ix.Kernel.Rules.DefEq` at every depth. -/
theorem defEq_of_exprSemEqStrict {md : Mode} {env : Env md} {d : Nat} {e₁ e₂ : Expr md}
    (h : ExprSemEqStrict e₁ e₂) : Ix.Kernel.Rules.DefEq env d e₁ e₂ :=
  defEq_of_exprSemEqStrict_aux env (exprSpineSize e₁) d e₁ e₂ (Nat.le_refl _) h

/-- Strict equality via `exprEqFO` directly implies `a = b` and `Ix.Kernel.Rules.DefEq env d a b`
(ready for the `exprEqFO` comparison upgrade in `checkEvalEnvPair`). -/
theorem eq_of_exprEqFO {md : Mode} {a b : Expr md} (h : exprEqFO a b = true) : a = b := by
  rw [exprEqFO_eq, beq_iff_eq] at h
  exact h

theorem defEq_of_exprEqFO {md : Mode} {env : Env md} {d : Nat} {a b : Expr md}
    (h : exprEqFO a b = true) : Ix.Kernel.Rules.DefEq env d a b := by
  rw [eq_of_exprEqFO h]
  exact .refl

/-- Length of `IxonWire.levelParamsRangeAux`. -/
theorem levelParamsRangeAux_length : ∀ (i n : Nat),
    (IxonWire.levelParamsRangeAux i n).length = n
  | _, 0 => rfl
  | i, n + 1 => by
    simp only [IxonWire.levelParamsRangeAux, List.length_cons, levelParamsRangeAux_length (i + 1) n]

/-- Length of `IxonWire.levelParamsRange`. -/
theorem levelParamsRange_length (n : Nat) :
    (IxonWire.levelParamsRange n).length = n :=
  levelParamsRangeAux_length 0 n

/-- For anonymous constants built by `IxonWire.levelParamsRange`, equal level-parameter
counts imply equal level-parameter lists. -/
theorem levelParamsRange_eq_of_length_eq {lps₁ lps₂ : List LevelParam} {n₁ n₂ : Nat}
    (h₁ : lps₁ = IxonWire.levelParamsRange n₁)
    (h₂ : lps₂ = IxonWire.levelParamsRange n₂)
    (hlen : lps₁.length = lps₂.length) :
    lps₁ = lps₂ := by
  subst h₁
  subst h₂
  rw [levelParamsRange_length, levelParamsRange_length] at hlen
  rw [hlen]

/-! ## Section 2: `evalNfFuel` Congruence Induction & Soundness into `Ix.Kernel.Rules.DefEq` -/

private theorem fvarConsistent_of_forall_leaves {md : Mode} {d : Nat} {ty : Expr md} :
    ∀ (e : Expr md), (∀ l ∈ e.fvarLeaves, l.1 = d → l.2 = ty) → Expr.fvarConsistent d ty e
  | .bvar _, _ => trivial
  | .sort _, _ => trivial
  | .const _ _, _ => trivial
  | .lit _, _ => trivial
  | .fvar idx ty', h =>
    h (idx, ty') (by simp only [Expr.fvarLeaves, List.mem_cons, true_or])
  | .app f a, h =>
    ⟨fvarConsistent_of_forall_leaves f (fun l hl =>
        h l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl hl)),
     fvarConsistent_of_forall_leaves a (fun l hl =>
        h l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr hl))⟩
  | .lam t b _, h =>
    ⟨fvarConsistent_of_forall_leaves t (fun l hl =>
        h l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl hl)),
     fvarConsistent_of_forall_leaves b (fun l hl =>
        h l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr hl))⟩
  | .forallE t b _, h =>
    ⟨fvarConsistent_of_forall_leaves t (fun l hl =>
        h l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl hl)),
     fvarConsistent_of_forall_leaves b (fun l hl =>
        h l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr hl))⟩
  | .letE t v b _, h =>
    ⟨fvarConsistent_of_forall_leaves t (fun l hl =>
        h l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl (Or.inl hl))),
     fvarConsistent_of_forall_leaves v (fun l hl =>
        h l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl (Or.inr hl))),
     fvarConsistent_of_forall_leaves b (fun l hl =>
        h l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr hl))⟩
  | .proj _ _ e, h =>
    fvarConsistent_of_forall_leaves e (fun l hl =>
      h l (by simp only [Expr.fvarLeaves]; exact hl))

/-- Any expression `nb` whose free-variable leaves lie within `b.instantiate1 (.fvar d t)`
(for `d`-scoped `b` and `t`) has `Expr.fvarConsistent d t nb`: every `.fvar d` leaf in
`nb` carries type `t`. -/
private theorem fvarConsistent_of_leavesSub_open {md : Mode} {d : Nat} {t b nb : Expr md}
    (hwt : Expr.WScoped d t) (hwb : Expr.WScoped d b)
    (hsub : LeavesSub nb (b.instantiate1 (.fvar d t))) :
    Expr.fvarConsistent d t nb := by
  refine fvarConsistent_of_forall_leaves nb (fun l hl hld => ?_)
  have hmem := hsub l hl
  rcases Expr.fvarLeaves_instantiate1 b 0 hmem with hlb | hlt
  · have hltD := (Expr.WScoped_leaves b hwb l hlb).1
    omega
  · simp only [Expr.fvarLeaves, List.mem_cons] at hlt
    rcases hlt with rfl | hlt'
    · rfl
    · have hltD := (Expr.WScoped_leaves t hwt l hlt').1
      omega

private theorem hasFvar_eq_false_of_fvarLeaves_nil {md : Mode} :
    ∀ {e : Expr md}, e.fvarLeaves = [] → e.hasFvar = false
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, _ => rfl
  | .fvar _ _, h => by simp only [Expr.fvarLeaves] at h; exact nomatch h
  | .app f a, h => by
    simp only [Expr.fvarLeaves, List.append_eq_nil_iff] at h
    simp only [Expr.hasFvar, hasFvar_eq_false_of_fvarLeaves_nil h.1,
      hasFvar_eq_false_of_fvarLeaves_nil h.2, Bool.or_false]
  | .lam t b _, h => by
    simp only [Expr.fvarLeaves, List.append_eq_nil_iff] at h
    simp only [Expr.hasFvar, hasFvar_eq_false_of_fvarLeaves_nil h.1,
      hasFvar_eq_false_of_fvarLeaves_nil h.2, Bool.or_false]
  | .forallE t b _, h => by
    simp only [Expr.fvarLeaves, List.append_eq_nil_iff] at h
    simp only [Expr.hasFvar, hasFvar_eq_false_of_fvarLeaves_nil h.1,
      hasFvar_eq_false_of_fvarLeaves_nil h.2, Bool.or_false]
  | .letE t v b _, h => by
    simp only [Expr.fvarLeaves, List.append_eq_nil_iff] at h
    simp only [Expr.hasFvar, hasFvar_eq_false_of_fvarLeaves_nil h.1.1,
      hasFvar_eq_false_of_fvarLeaves_nil h.1.2, hasFvar_eq_false_of_fvarLeaves_nil h.2,
      Bool.or_false]
  | .proj _ _ e, h => by
    simp only [Expr.fvarLeaves] at h
    simp only [Expr.hasFvar]
    exact hasFvar_eq_false_of_fvarLeaves_nil h

/-- Binder congruence for λ matching `evalNfFuel`: normalizing the domain `t ↦ nt` and the
body opened at `.fvar d t` (`b.instantiate1 (.fvar d t) ↦ nb`) and re-abstracting `d`
preserves `Ix.Kernel.Rules.DefEq`, using `DefEq.symm (DefEq.lam ...)` so the right-hand
domain is `t` and `abstract1_instantiate1` closes the roundtrip. -/
theorem defEq_lam_open_close {md : Mode} {env : Env md} {d : Nat}
    {t nt b nb : Expr md} {m : BinderMeta}
    (hDT : Ix.Kernel.Rules.DefEq env d t nt)
    (hDB : Ix.Kernel.Rules.DefEq env (d + 1) (b.instantiate1 (.fvar d t)) nb)
    (hcons : Expr.fvarConsistent d t nb)
    (hbb : nb.looseBVarsBounded 0 = true) :
    Ix.Kernel.Rules.DefEq env d (.lam t b m) (.lam nt (nb.abstract1 d) m) := by
  have hround : (nb.abstract1 d 0).instantiate1 (.fvar d t) 0 = nb :=
    abstract1_instantiate1 nb 0 hcons hbb
  have hDB' : Ix.Kernel.Rules.DefEq env (d + 1)
      ((nb.abstract1 d).instantiate1 (.fvar d t)) (b.instantiate1 (.fvar d t)) := by
    rw [hround]
    exact hDB.symm
  exact Ix.Kernel.Rules.DefEq.symm (Ix.Kernel.Rules.DefEq.lam hDT.symm hDB' rfl)

/-- Binder congruence for ∀ matching `evalNfFuel`. -/
theorem defEq_forallE_open_close {md : Mode} {env : Env md} {d : Nat}
    {t nt b nb : Expr md} {m : BinderMeta}
    (hDT : Ix.Kernel.Rules.DefEq env d t nt)
    (hDB : Ix.Kernel.Rules.DefEq env (d + 1) (b.instantiate1 (.fvar d t)) nb)
    (hcons : Expr.fvarConsistent d t nb)
    (hbb : nb.looseBVarsBounded 0 = true) :
    Ix.Kernel.Rules.DefEq env d (.forallE t b m) (.forallE nt (nb.abstract1 d) m) := by
  have hround : (nb.abstract1 d 0).instantiate1 (.fvar d t) 0 = nb :=
    abstract1_instantiate1 nb 0 hcons hbb
  have hDB' : Ix.Kernel.Rules.DefEq env (d + 1)
      ((nb.abstract1 d).instantiate1 (.fvar d t)) (b.instantiate1 (.fvar d t)) := by
    rw [hround]
    exact hDB.symm
  exact Ix.Kernel.Rules.DefEq.symm (Ix.Kernel.Rules.DefEq.forallE hDT.symm hDB' rfl)

/-- **Master congruence induction for `ClaimVerify.evalNfFuel`:**
any accepted normalization `evalNfFuel ctx fuel d e = some nf` on a framed, context-well-formed,
graded, resolving expression produces an `Ix.Kernel.Rules.DefEq env d e nf` derivation while
preserving constant resolution, syntactic frame (`WScoped`, `looseBVarsBounded`, `LeavesBounded`),
and free-variable leaf inclusion (`LeavesSub`). -/
theorem evalNfFuel_sound_aux {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon}
    (mp : EnvModelM V .verified env)
    (hfa : FinalEnvAgree env ctx) (hrc : RecCtorsResolved env)
    (hprim : PrimEnableValid ctx.prim env)
    (φ : LevelParam → Nat) :
    ∀ (fuel d : Nat) {e nf : Expr .anon} {Δa : List AnnotTerm} {ea : AnnotTerm},
      e.constsResolve env = true →
      Frame d e →
      CtxOk mp.base2 φ d Δa e →
      denoteMeta mp.base2.acval env φ d e = some ea →
      Graded V Δa ea →
      ClaimVerify.evalNfFuel ctx fuel d e = some nf →
      Ix.Kernel.Rules.DefEq env d e nf ∧
      nf.constsResolve env = true ∧
      Frame d nf ∧
      LeavesSub nf e
  | 0, _, _, _, _, _, _, _, _, _, _, h => by
    unfold ClaimVerify.evalNfFuel at h
    exact nomatch h
  | fuel + 1, d, e, nf, Δa, ea, hres, hfr, hC, hden, hgr, h => by
    unfold ClaimVerify.evalNfFuel at h
    cases hw : whnfFinal ClaimVerify.claimKernelFuel ctx d e with
    | error _ => rw [hw] at h; exact nomatch h
    | ok w =>
      rw [hw] at h
      dsimp only at h
      obtain ⟨hred, hresW⟩ :=
        whnfFinal_sound hfa mp.base2.wf hrc mp.toEnvFacts.nat_op_guard hprim hres hw
      obtain ⟨hfrW, hsubW, wa, hdenW, hgrW, _⟩ :=
        Ix.Kernel.Model.Rules.red_sound (Ix.Kernel.Model.Rules.RulesInputs.ofSem mp)
          (φ := φ) hred hfr hC hden hgr
      have hCW : CtxOk mp.base2 φ d Δa w := hC.of_subset hsubW
      cases w with
      | bvar _ =>
        obtain rfl := Option.some.inj h
        exact ⟨Ix.Kernel.Rules.DefEq.ofRed hred, hresW, hfrW, hsubW⟩
      | fvar _ _ =>
        obtain rfl := Option.some.inj h
        exact ⟨Ix.Kernel.Rules.DefEq.ofRed hred, hresW, hfrW, hsubW⟩
      | sort _ =>
        obtain rfl := Option.some.inj h
        exact ⟨Ix.Kernel.Rules.DefEq.ofRed hred, hresW, hfrW, hsubW⟩
      | const _ _ =>
        obtain rfl := Option.some.inj h
        exact ⟨Ix.Kernel.Rules.DefEq.ofRed hred, hresW, hfrW, hsubW⟩
      | letE _ _ _ _ =>
        obtain rfl := Option.some.inj h
        exact ⟨Ix.Kernel.Rules.DefEq.ofRed hred, hresW, hfrW, hsubW⟩
      | lit _ =>
        obtain rfl := Option.some.inj h
        exact ⟨Ix.Kernel.Rules.DefEq.ofRed hred, hresW, hfrW, hsubW⟩
      | app f a =>
        dsimp only at h
        simp only [Expr.constsResolve, Bool.and_eq_true] at hresW
        obtain ⟨fa, aa, hdenF, hdenA, rfl⟩ := denoteMeta_app_inv hdenW
        obtain ⟨hgrF, hgrA⟩ := Graded.app hgrW
        cases hnf : ClaimVerify.evalNfFuel ctx fuel d f with
        | none => rw [hnf] at h; dsimp only at h; exact nomatch h
        | some nf' =>
          rw [hnf] at h; dsimp only at h
          cases hna : ClaimVerify.evalNfFuel ctx fuel d a with
          | none => rw [hna] at h; dsimp only at h; exact nomatch h
          | some na' =>
            rw [hna] at h; dsimp only at h
            obtain rfl := Option.some.inj h
            obtain ⟨hDF, hresNf, hfrNf, hsubNf⟩ :=
              evalNfFuel_sound_aux mp hfa hrc hprim φ fuel d hresW.1 hfrW.app_fn hCW.app_fn hdenF hgrF hnf
            obtain ⟨hDA, hresNa, hfrNa, hsubNa⟩ :=
              evalNfFuel_sound_aux mp hfa hrc hprim φ fuel d hresW.2 hfrW.app_arg hCW.app_arg hdenA hgrA hna
            refine ⟨Ix.Kernel.Rules.DefEq.redL hred (.app hDF hDA),
              by simp only [Expr.constsResolve, hresNf, hresNa, Bool.and_self],
              ⟨by rw [Expr.WScoped]; exact ⟨hfrNf.1, hfrNa.1⟩,
               by simp only [Expr.looseBVarsBounded, hfrNf.2.1, hfrNa.2.1, Bool.and_self],
               fun l hl => by
                 simp only [Expr.fvarLeaves, List.mem_append] at hl
                 rcases hl with hl | hl
                 · exact hfrNf.2.2 l hl
                 · exact hfrNa.2.2 l hl⟩,
              fun l hl => hsubW l (by
                simp only [Expr.fvarLeaves, List.mem_append] at hl ⊢
                rcases hl with hl | hl
                · exact Or.inl (hsubNf l hl)
                · exact Or.inr (hsubNa l hl))⟩
      | proj s i x =>
        dsimp only at h
        simp only [Expr.constsResolve, Bool.and_eq_true] at hresW
        obtain ⟨xa, hdenX, hproj⟩ := denoteMeta_proj_inv hdenW
        have hgrX : Graded V Δa xa := by
          rcases hproj with ⟨_, _, hnode⟩ | ⟨_, hpair⟩
          · obtain ⟨_, rfl⟩ := projNodeAV?_eq_some_iff.mp hnode
            exact Graded.projNodeAV hgrW
          · rcases AnnotTerm.projPair?_cases hpair with rfl | rfl
            · exact Graded.fst hgrW
            · exact Graded.snd hgrW
        cases hnx : ClaimVerify.evalNfFuel ctx fuel d x with
        | none => rw [hnx] at h; dsimp only at h; exact nomatch h
        | some nx =>
          rw [hnx] at h; dsimp only at h
          obtain rfl := Option.some.inj h
          obtain ⟨hDX, hresNx, hfrNx, hsubNx⟩ :=
            evalNfFuel_sound_aux mp hfa hrc hprim φ fuel d hresW.2 hfrW.proj_arg hCW.proj_arg hdenX hgrX hnx
          refine ⟨Ix.Kernel.Rules.DefEq.redL hred (.proj hDX),
            by simp only [Expr.constsResolve, hresW.1, hresNx, Bool.and_self],
            ⟨by rw [Expr.WScoped]; exact hfrNx.1,
             by simp only [Expr.looseBVarsBounded]; exact hfrNx.2.1,
             fun l hl => by
               simp only [Expr.fvarLeaves] at hl
               exact hfrNx.2.2 l hl⟩,
            fun l hl => hsubW l (by
              simp only [Expr.fvarLeaves] at hl ⊢
              exact hsubNx l hl)⟩
      | lam t b m =>
        dsimp only at h
        simp only [Expr.constsResolve, Bool.and_eq_true] at hresW
        obtain ⟨ta, ba, hdenT, hdenB, rfl⟩ := denoteMeta_lam_inv hdenW
        obtain ⟨hgrT, hgrB⟩ := Graded.lam hgrW
        have hfrT : Frame d t := hfrW.lam_ty
        have hCT : CtxOk mp.base2 φ d Δa t := hCW.lam_ty
        have hfrB : Frame (d + 1) (b.instantiate1 (.fvar d t)) := hfrW.lam_open hfrT
        have hCB : CtxOk mp.base2 φ (d + 1) (ta :: Δa) (b.instantiate1 (.fvar d t)) :=
          CtxOk.openS hCT hCW.lam_body hdenT hgrT
        have hresB : (b.instantiate1 (.fvar d t)).constsResolve env = true :=
          Expr.constsResolve_instantiate1 hresW.1 0 hresW.2
        have hwW : Expr.WScoped d t ∧ Expr.WScoped d b := by
          simpa only [Expr.WScoped] using hfrW.1
        cases hnt : ClaimVerify.evalNfFuel ctx fuel d t with
        | none => rw [hnt] at h; dsimp only at h; exact nomatch h
        | some nt =>
          rw [hnt] at h; dsimp only at h
          rw [instantiate1FO_eq] at h
          cases hnb : ClaimVerify.evalNfFuel ctx fuel (Nat.succ d) (b.instantiate1 (.fvar d t)) with
          | none => rw [hnb] at h; dsimp only at h; exact nomatch h
          | some nb =>
            rw [hnb] at h; dsimp only at h
            rw [abstract1FO_eq] at h
            obtain rfl := Option.some.inj h
            obtain ⟨hDT, hresNt, hfrNt, hsubNt⟩ :=
              evalNfFuel_sound_aux mp hfa hrc hprim φ fuel d hresW.1 hfrT hCT hdenT hgrT hnt
            obtain ⟨hDB, hresNb, hfrNb, hsubNb⟩ :=
              evalNfFuel_sound_aux mp hfa hrc hprim φ fuel (d + 1) hresB hfrB hCB hdenB hgrB hnb
            have hcons : Expr.fvarConsistent d t nb :=
              fvarConsistent_of_leavesSub_open hwW.1 hwW.2 hsubNb
            have hDef : Ix.Kernel.Rules.DefEq env d e (.lam nt (nb.abstract1 d) m) :=
              Ix.Kernel.Rules.DefEq.redL hred (defEq_lam_open_close hDT hDB hcons hfrNb.2.1)
            refine ⟨hDef,
              by simp only [Expr.constsResolve, hresNt,
                   constsResolve_abstract1 d nb 0 hresNb, Bool.and_self],
              ⟨by rw [Expr.WScoped]; exact ⟨hfrNt.1, Ix.Kernel.WScoped.abstract1 0 hfrNb.1⟩,
               by simp only [Expr.looseBVarsBounded, hfrNt.2.1,
                    looseBVarsBounded_abstract1 nb 0 hfrNb.2.1, Bool.and_self],
               fun l hl => by
                 simp only [Expr.fvarLeaves, List.mem_append] at hl
                 rcases hl with hl | hl
                 · exact hfrNt.2.2 l hl
                 · exact hfrNb.2.2 l (Expr.fvarLeaves_abstract1_lt nb 0 hfrNb.1 l hl).1⟩,
              fun l hl => hsubW l (by
                simp only [Expr.fvarLeaves, List.mem_append] at hl ⊢
                rcases hl with hl | hl
                · exact Or.inl (hsubNt l hl)
                · obtain ⟨hlNb, hltD⟩ := Expr.fvarLeaves_abstract1_lt nb 0 hfrNb.1 l hl
                  rcases Expr.fvarLeaves_instantiate1 b 0 (hsubNb l hlNb) with hlb | hlt
                  · exact Or.inr hlb
                  · simp only [Expr.fvarLeaves, List.mem_cons] at hlt
                    rcases hlt with rfl | hlt'
                    · exact absurd hltD (Nat.lt_irrefl d)
                    · exact Or.inl hlt')⟩
      | forallE t b m =>
        dsimp only at h
        simp only [Expr.constsResolve, Bool.and_eq_true] at hresW
        obtain ⟨ta, ba, hdenT, hdenB, rfl⟩ := denoteMeta_forallE_inv hdenW
        obtain ⟨hgrT, hgrB⟩ := Graded.pi hgrW
        have hfrT : Frame d t := hfrW.forallE_ty
        have hCT : CtxOk mp.base2 φ d Δa t := hCW.forallE_ty
        have hfrB : Frame (d + 1) (b.instantiate1 (.fvar d t)) := hfrW.forallE_open hfrT
        have hCB : CtxOk mp.base2 φ (d + 1) (ta :: Δa) (b.instantiate1 (.fvar d t)) :=
          CtxOk.openS hCT hCW.forallE_body hdenT hgrT
        have hresB : (b.instantiate1 (.fvar d t)).constsResolve env = true :=
          Expr.constsResolve_instantiate1 hresW.1 0 hresW.2
        have hwW : Expr.WScoped d t ∧ Expr.WScoped d b := by
          simpa only [Expr.WScoped] using hfrW.1
        cases hnt : ClaimVerify.evalNfFuel ctx fuel d t with
        | none => rw [hnt] at h; dsimp only at h; exact nomatch h
        | some nt =>
          rw [hnt] at h; dsimp only at h
          rw [instantiate1FO_eq] at h
          cases hnb : ClaimVerify.evalNfFuel ctx fuel (Nat.succ d) (b.instantiate1 (.fvar d t)) with
          | none => rw [hnb] at h; dsimp only at h; exact nomatch h
          | some nb =>
            rw [hnb] at h; dsimp only at h
            rw [abstract1FO_eq] at h
            obtain rfl := Option.some.inj h
            obtain ⟨hDT, hresNt, hfrNt, hsubNt⟩ :=
              evalNfFuel_sound_aux mp hfa hrc hprim φ fuel d hresW.1 hfrT hCT hdenT hgrT hnt
            obtain ⟨hDB, hresNb, hfrNb, hsubNb⟩ :=
              evalNfFuel_sound_aux mp hfa hrc hprim φ fuel (d + 1) hresB hfrB hCB hdenB hgrB hnb
            have hcons : Expr.fvarConsistent d t nb :=
              fvarConsistent_of_leavesSub_open hwW.1 hwW.2 hsubNb
            have hDef : Ix.Kernel.Rules.DefEq env d e (.forallE nt (nb.abstract1 d) m) :=
              Ix.Kernel.Rules.DefEq.redL hred (defEq_forallE_open_close hDT hDB hcons hfrNb.2.1)
            refine ⟨hDef,
              by simp only [Expr.constsResolve, hresNt,
                   constsResolve_abstract1 d nb 0 hresNb, Bool.and_self],
              ⟨by rw [Expr.WScoped]; exact ⟨hfrNt.1, Ix.Kernel.WScoped.abstract1 0 hfrNb.1⟩,
               by simp only [Expr.looseBVarsBounded, hfrNt.2.1,
                    looseBVarsBounded_abstract1 nb 0 hfrNb.2.1, Bool.and_self],
               fun l hl => by
                 simp only [Expr.fvarLeaves, List.mem_append] at hl
                 rcases hl with hl | hl
                 · exact hfrNt.2.2 l hl
                 · exact hfrNb.2.2 l (Expr.fvarLeaves_abstract1_lt nb 0 hfrNb.1 l hl).1⟩,
              fun l hl => hsubW l (by
                simp only [Expr.fvarLeaves, List.mem_append] at hl ⊢
                rcases hl with hl | hl
                · exact Or.inl (hsubNt l hl)
                · obtain ⟨hlNb, hltD⟩ := Expr.fvarLeaves_abstract1_lt nb 0 hfrNb.1 l hl
                  rcases Expr.fvarLeaves_instantiate1 b 0 (hsubNb l hlNb) with hlb | hlt
                  · exact Or.inr hlb
                  · simp only [Expr.fvarLeaves, List.mem_cons] at hlt
                    rcases hlt with rfl | hlt'
                    · exact absurd hltD (Nat.lt_irrefl d)
                    · exact Or.inl hlt')⟩

/-- Depth-`0` closed specialization of `evalNfFuel_sound_aux`. -/
theorem evalNfFuel_sound_closed {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon}
    (mp : EnvModelM V .verified env)
    (hfa : FinalEnvAgree env ctx) (hrc : RecCtorsResolved env)
    (hprim : PrimEnableValid ctx.prim env)
    (φ : LevelParam → Nat) {fuel : Nat} {e nf : Expr .anon} {ea : AnnotTerm}
    (hres : e.constsResolve env = true)
    (hfv : e.hasFvar = false) (hlb : e.looseBVarsBounded 0 = true)
    (hden : denoteMeta mp.base2.acval env φ 0 e = some ea)
    (hgr : Graded V [] ea)
    (h : ClaimVerify.evalNfFuel ctx fuel 0 e = some nf) :
    Ix.Kernel.Rules.DefEq env 0 e nf ∧
    nf.hasFvar = false ∧
    nf.looseBVarsBounded 0 = true ∧
    nf.constsResolve env = true := by
  have hleavesE : e.fvarLeaves = [] := Expr.fvarLeaves_eq_nil_of_not_hasFvar hfv
  obtain ⟨hdef, hresNf, hfrNf, hsubNf⟩ :=
    evalNfFuel_sound_aux mp hfa hrc hprim φ fuel 0 hres
      (Frame.of_not_hasFvar hfv hlb) (CtxOk.nil hleavesE) hden hgr h
  have hleavesNf : nf.fvarLeaves = [] := by
    cases hln : nf.fvarLeaves with
    | nil => rfl
    | cons l _ =>
      have hlE := hsubNf l (by rw [hln]; exact List.mem_cons_self)
      rw [hleavesE] at hlE
      exact nomatch hlE
  exact ⟨hdef, hasFvar_eq_false_of_fvarLeaves_nil hleavesNf, hfrNf.2.1, hresNf⟩

/-- `evalNfFuel` soundness for any stored `defnInfo` value (zero extra premises beyond
`EnvModelM`, `FinalEnvAgree`, `RecCtorsResolved`, `PrimEnableValid`). -/
theorem evalNfFuel_defEq_defn {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon}
    (mp : EnvModelM V .verified env)
    (hfa : FinalEnvAgree env ctx) (hrc : RecCtorsResolved env)
    (hprim : PrimEnableValid ctx.prim env)
    {k : Key .anon} {cv : ConstantVal .anon} {v nf : Expr .anon} {hint : ReducibilityHint}
    {fuel : Nat}
    (hf : env.find? k = some (.defnInfo cv v hint))
    (h : ClaimVerify.evalNfFuel ctx fuel 0 v = some nf) :
    Ix.Kernel.Rules.DefEq env 0 v nf ∧
    nf.hasFvar = false ∧
    nf.looseBVarsBounded 0 = true ∧
    nf.constsResolve env = true := by
  have hmem : ConstantInfo.defnInfo cv v hint ∈ env.consts :=
    Ix.Kernel.Semantics.Env.find?_mem hf
  have hwfV := (mp.base2.wf _ hmem).2.2.2.2.1 cv v hint rfl
  have hden := mp.defn_reads (fun _ => 0) cv v ⟨hint, hmem⟩
  have hgr : Graded V [] (mp.base2.acval cv.name (fun _ => 0)) :=
    fun ρ _ => ⟨mp.base2.acval_wellDenoted cv.name (fun _ => 0) ρ,
      mp.acval_validV cv.name (fun _ => 0) ρ⟩
  exact evalNfFuel_sound_closed mp hfa hrc hprim (fun _ => 0)
    hwfV.2.2.1 hwfV.1 hwfV.2.2.2 hden hgr h

/-- `evalNfFuel` soundness for any stored `thmInfo` value (via `ThmValOk` + closedness). -/
theorem evalNfFuel_defEq_thm {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon}
    (mp : EnvModelM V .verified env) (hT : ThmValOk mp)
    (hfa : FinalEnvAgree env ctx) (hrc : RecCtorsResolved env)
    (hprim : PrimEnableValid ctx.prim env)
    {k : Key .anon} {cv : ConstantVal .anon} {v nf : Expr .anon} {fuel : Nat}
    (hf : env.find? k = some (.thmInfo cv v))
    (hfv : v.hasFvar = false) (hlb : v.looseBVarsBounded 0 = true)
    (h : ClaimVerify.evalNfFuel ctx fuel 0 v = some nf) :
    Ix.Kernel.Rules.DefEq env 0 v nf ∧
    nf.hasFvar = false ∧
    nf.looseBVarsBounded 0 = true ∧
    nf.constsResolve env = true := by
  have hmem : ConstantInfo.thmInfo cv v ∈ env.consts :=
    Ix.Kernel.Semantics.Env.find?_mem hf
  have hres := hT.resolve cv v hmem
  have hden := hT.reads (fun _ => 0) cv v hmem
  have hgr : Graded V [] (mp.base2.acval cv.name (fun _ => 0)) :=
    fun ρ _ => ⟨mp.base2.acval_wellDenoted cv.name (fun _ => 0) ρ,
      mp.acval_validV cv.name (fun _ => 0) ρ⟩
  exact evalNfFuel_sound_closed mp hfa hrc hprim (fun _ => 0) hres hfv hlb hden hgr h

/-! ## Section 3: Semantic Model Equality & Monomorphic `GroundedEval` -/

private theorem levelSubst_nil : ∀ (l : Level), Level.subst [] [] l = l
  | .zero => rfl
  | .succ l => by simp only [Level.subst, levelSubst_nil l]
  | .max a b => by simp only [Level.subst, levelSubst_nil a, levelSubst_nil b]
  | .imax a b => by simp only [Level.subst, levelSubst_nil a, levelSubst_nil b]
  | .param _ => rfl

private theorem exprInstantiateLevelParams_nil {md : Mode} :
    ∀ (e : Expr md), e.instantiateLevelParams [] [] = e
  | .bvar _ => rfl
  | .fvar _ ty => by
    simp only [Expr.instantiateLevelParams, exprInstantiateLevelParams_nil ty]
  | .sort u => by
    simp only [Expr.instantiateLevelParams, levelSubst_nil u]
  | .const _ us => by
    simp only [Expr.instantiateLevelParams]
    congr 1
    induction us with
    | nil => rfl
    | cons u rest ih => simp only [List.map_cons, levelSubst_nil u, ih]
  | .app f a => by
    simp only [Expr.instantiateLevelParams, exprInstantiateLevelParams_nil f,
      exprInstantiateLevelParams_nil a]
  | .lam t b m => by
    simp only [Expr.instantiateLevelParams, exprInstantiateLevelParams_nil t,
      exprInstantiateLevelParams_nil b]
    have hpw : Level.substPW [] [] m.pw = m.pw := Level.substPW_self [] m.pw
    rw [hpw]
  | .forallE t b m => by
    simp only [Expr.instantiateLevelParams, exprInstantiateLevelParams_nil t,
      exprInstantiateLevelParams_nil b]
    have hpw : Level.substPW [] [] m.pw = m.pw := Level.substPW_self [] m.pw
    rw [hpw]
  | .letE t v b _ => by
    simp only [Expr.instantiateLevelParams, exprInstantiateLevelParams_nil t,
      exprInstantiateLevelParams_nil v, exprInstantiateLevelParams_nil b]
  | .lit _ => rfl
  | .proj _ _ e => by
    simp only [Expr.instantiateLevelParams, exprInstantiateLevelParams_nil e]

/-- **Semantic model equality from `EnvModelT` + `DefEq`:**
given `EnvModelT V .verified env`, a stored output `defnInfo cvOut vOut hintOut`, a stored
input `defnInfo` or closed `thmInfo`, and `Ix.Kernel.Rules.DefEq env 0 vIn vOut`, the
canonical model `M := Model.ofEnvModelM mp : Ix.Kernel.Model V env` assigns the **exact
same set** to `kIn` and `kOut` at every level assignment `φ` (`M.cval kIn φ = M.cval kOut φ`),
and when `kIn` is a definition, both `vIn` and `vOut` denote that shared set under every `φ, ρ`. -/
theorem model_eval_eq_of_defEq {V : Type w} [SetTheory V] {env : Env .anon}
    (hEnv : EnvModelT V .verified env)
    {kIn kOut : Key .anon} {cvIn cvOut : ConstantVal .anon} {vIn vOut : Expr .anon}
    {hintOut : ReducibilityHint}
    (hfOut : env.find? kOut = some (.defnInfo cvOut vOut hintOut))
    (hfIn : (∃ hintIn, env.find? kIn = some (.defnInfo cvIn vIn hintIn)) ∨
            (env.find? kIn = some (.thmInfo cvIn vIn) ∧
             vIn.hasFvar = false ∧ vIn.looseBVarsBounded 0 = true))
    (hdef : Ix.Kernel.Rules.DefEq env 0 vIn vOut) :
    ∃ M : Ix.Kernel.Model V env,
      (∀ φ : LevelParam → Nat, M.cval kIn φ = M.cval kOut φ) ∧
      (∀ (hintIn : ReducibilityHint),
        env.find? kIn = some (.defnInfo cvIn vIn hintIn) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
          Denotes M.cval env φ ρ vIn (M.cval kIn φ) ∧
          Denotes M.cval env φ ρ vOut (M.cval kIn φ)) := by
  obtain ⟨⟨mp, hT⟩, _⟩ := hEnv
  let M : Ix.Kernel.Model V env := Model.ofEnvModelM mp
  have hM_cval : M.cval = cvalOf mp.base2.acval := rfl
  have hnameOut : cvOut.name = kOut := Ix.Kernel.Semantics.Env.find?_name hfOut
  have hmemOut : ConstantInfo.defnInfo cvOut vOut hintOut ∈ env.consts :=
    Ix.Kernel.Semantics.Env.find?_mem hfOut
  have hwfOutV := (mp.base2.wf _ hmemOut).2.2.2.2.1 cvOut vOut hintOut rfl
  have hfrOut : Frame 0 vOut := Frame.of_not_hasFvar hwfOutV.1 hwfOutV.2.2.2
  have hcvalEq : ∀ φ : LevelParam → Nat, M.cval kIn φ = M.cval kOut φ := by
    intro φ
    have hdenOut := mp.defn_reads φ cvOut vOut ⟨hintOut, hmemOut⟩
    have hgrOut : Graded V [] (mp.base2.acval cvOut.name φ) :=
      fun ρ' _ => ⟨mp.base2.acval_wellDenoted cvOut.name φ ρ', mp.acval_validV cvOut.name φ ρ'⟩
    have hCOutφ : CtxOk mp.base2 φ 0 [] vOut :=
      CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hwfOutV.1)
    have hInData : cvIn.name = kIn ∧ vIn.hasFvar = false ∧ vIn.looseBVarsBounded 0 = true ∧
        denoteMeta mp.base2.acval env φ 0 vIn = some (mp.base2.acval cvIn.name φ) := by
      rcases hfIn with ⟨hintIn, hfInD⟩ | ⟨hfInT, hfvIn, hlbIn⟩
      · have hmemIn : ConstantInfo.defnInfo cvIn vIn hintIn ∈ env.consts :=
          Ix.Kernel.Semantics.Env.find?_mem hfInD
        have hwfInV := (mp.base2.wf _ hmemIn).2.2.2.2.1 cvIn vIn hintIn rfl
        exact ⟨Ix.Kernel.Semantics.Env.find?_name hfInD, hwfInV.1, hwfInV.2.2.2,
          mp.defn_reads φ cvIn vIn ⟨hintIn, hmemIn⟩⟩
      · have hmemIn : ConstantInfo.thmInfo cvIn vIn ∈ env.consts :=
          Ix.Kernel.Semantics.Env.find?_mem hfInT
        exact ⟨Ix.Kernel.Semantics.Env.find?_name hfInT, hfvIn, hlbIn, hT.reads φ cvIn vIn hmemIn⟩
    obtain ⟨hnameIn, hfvIn, hlbIn, hdenIn⟩ := hInData
    have hfrIn : Frame 0 vIn := Frame.of_not_hasFvar hfvIn hlbIn
    have hCInφ : CtxOk mp.base2 φ 0 [] vIn :=
      CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hfvIn)
    have hgrIn : Graded V [] (mp.base2.acval cvIn.name φ) :=
      fun ρ' _ => ⟨mp.base2.acval_wellDenoted cvIn.name φ ρ', mp.acval_validV cvIn.name φ ρ'⟩
    have hsem := Ix.Kernel.Model.Rules.defeq_sound (Ix.Kernel.Model.Rules.RulesInputs.ofSem mp)
      (φ := φ) hdef hfrIn hfrOut hCInφ hCOutφ hdenIn hdenOut hgrIn hgrOut
      (fun _ => SetTheory.empty) (Sat_nil V _)
    rw [hM_cval, ← hnameIn, ← hnameOut]
    exact hsem
  refine ⟨M, hcvalEq, ?_⟩
  intro hintIn hfInD φ ρ
  have hnameIn : cvIn.name = kIn := Ix.Kernel.Semantics.Env.find?_name hfInD
  have hmemIn : ConstantInfo.defnInfo cvIn vIn hintIn ∈ env.consts :=
    Ix.Kernel.Semantics.Env.find?_mem hfInD
  refine ⟨?_, ?_⟩
  · have h1 := M.defn_value cvIn vIn hintIn hmemIn φ ρ
    rwa [hnameIn] at h1
  · have h2 := M.defn_value cvOut vOut hintOut hmemOut φ ρ
    rw [hnameOut, ← hcvalEq φ] at h2
    exact h2

/-- **Monomorphic `Defn` → `GroundedEval`** (re-homed pure `IxCK` + `Ix.DynamicLink`):
given monomorphic stored definitions `kIn`, `kOut` with `DefEq env 0 cvOut.type cvIn.type`
and `DefEq env 0 vIn vOut`, both `DefEq env 0 (.const kIn []) (.const kOut [])` and
`Ix.DynamicLink.GroundedEval env (.const kIn []) (.const kOut []) cvIn.type` hold. -/
theorem groundedEval_of_eval_defn {env : Env .anon} {kIn kOut : Key .anon}
    {cvIn cvOut : ConstantVal .anon} {vIn vOut : Expr .anon}
    {hintIn hintOut : ReducibilityHint}
    (hfIn : env.find? kIn = some (.defnInfo cvIn vIn hintIn))
    (hfOut : env.find? kOut = some (.defnInfo cvOut vOut hintOut))
    (hlpsIn : cvIn.levelParams = []) (hlpsOut : cvOut.levelParams = [])
    (hty : Ix.Kernel.Rules.DefEq env 0 cvOut.type cvIn.type)
    (hdef : Ix.Kernel.Rules.DefEq env 0 vIn vOut) :
    Ix.Kernel.Rules.DefEq env 0 (.const kIn []) (.const kOut []) ∧
    Ix.DynamicLink.GroundedEval env (.const kIn []) (.const kOut []) cvIn.type := by
  have hunfIn : unfoldDefinition env (.const kIn []) = some vIn := by
    unfold unfoldDefinition
    rw [show (Expr.const kIn []).getAppFn = .const kIn [] from rfl,
        show (Expr.const kIn []).getAppArgs = [] from rfl]
    dsimp only
    rw [hfIn]
    dsimp only
    have hlen : ([] : List Level).length = cvIn.levelParams.length := by rw [hlpsIn]; rfl
    simp only [hlen, ↓reduceIte, hlpsIn, exprInstantiateLevelParams_nil, Expr.mkAppN]
  have hunfOut : unfoldDefinition env (.const kOut []) = some vOut := by
    unfold unfoldDefinition
    rw [show (Expr.const kOut []).getAppFn = .const kOut [] from rfl,
        show (Expr.const kOut []).getAppArgs = [] from rfl]
    dsimp only
    rw [hfOut]
    dsimp only
    have hlen : ([] : List Level).length = cvOut.levelParams.length := by rw [hlpsOut]; rfl
    simp only [hlen, ↓reduceIte, hlpsOut, exprInstantiateLevelParams_nil, Expr.mkAppN]
  have hdefC : Ix.Kernel.Rules.DefEq env 0 (.const kIn []) (.const kOut []) :=
    Ix.Kernel.Rules.DefEq.redL (Ix.Kernel.Rules.Red.delta hunfIn)
      (Ix.Kernel.Rules.DefEq.symm (Ix.Kernel.Rules.DefEq.redL (Ix.Kernel.Rules.Red.delta hunfOut) hdef.symm))
  have hinfIn : Ix.Kernel.Rules.Infer env .full 0 (.const kIn []) cvIn.type := by
    have h := Ix.Kernel.Rules.Infer.const (env := env) (g := .full) (d := 0) (us := []) hfIn rfl
      (by rw [ConstantInfo.toConstantVal, hlpsIn]; rfl)
    simpa only [ConstantInfo.toConstantVal, hlpsIn, exprInstantiateLevelParams_nil] using h
  have hinfOut : Ix.Kernel.Rules.Infer env .full 0 (.const kOut []) cvOut.type := by
    have h := Ix.Kernel.Rules.Infer.const (env := env) (g := .full) (d := 0) (us := []) hfOut rfl
      (by rw [ConstantInfo.toConstantVal, hlpsOut]; rfl)
    simpa only [ConstantInfo.toConstantVal, hlpsOut, exprInstantiateLevelParams_nil] using h
  refine ⟨hdefC, Ix.DynamicLink.groundedEval_of_closedDefEq
    rfl rfl rfl rfl rfl rfl rfl rfl
    hinfIn Ix.Kernel.Rules.DefEq.refl hinfOut hty hdefC⟩

/-- **Monomorphic `Thm` → `GroundedEval`** (re-homed pure `IxCK` + `Ix.DynamicLink`):
given a monomorphic stored theorem `kIn` (carrying `ThmTyped env`) and a monomorphic
stored definition `kOut` with `DefEq env 0 cvOut.type cvIn.type` and `DefEq env 0 vIn vOut`,
both `DefEq env 0 (.const kIn []) (.const kOut [])` and `Ix.DynamicLink.GroundedEval` hold. -/
theorem groundedEval_of_eval_thm {env : Env .anon} {kIn kOut : Key .anon}
    {cvIn cvOut : ConstantVal .anon} {vIn vOut : Expr .anon}
    {hintOut : ReducibilityHint}
    (hfIn : env.find? kIn = some (.thmInfo cvIn vIn))
    (hfOut : env.find? kOut = some (.defnInfo cvOut vOut hintOut))
    (hlpsIn : cvIn.levelParams = []) (hlpsOut : cvOut.levelParams = [])
    (hTT : ThmTyped env)
    (hty : Ix.Kernel.Rules.DefEq env 0 cvOut.type cvIn.type)
    (hdef : Ix.Kernel.Rules.DefEq env 0 vIn vOut) :
    Ix.Kernel.Rules.DefEq env 0 (.const kIn []) (.const kOut []) ∧
    Ix.DynamicLink.GroundedEval env (.const kIn []) (.const kOut []) cvIn.type := by
  obtain ⟨hvf, hvb, vt, s, u, hinfV, hdeV, hinfT, hredT, hu0⟩ := hTT kIn cvIn vIn hfIn
  have hredIn : Ix.Kernel.Rules.Red env 0 (.const kIn []) vIn := by
    have h := Ix.Kernel.Rules.Red.deltaThm (env := env) (d := 0) (us := []) hfIn
      (by rw [hlpsIn]; rfl) hvf hvb hinfV hdeV hinfT hredT hu0
    simpa only [hlpsIn, exprInstantiateLevelParams_nil] using h
  have hunfOut : unfoldDefinition env (.const kOut []) = some vOut := by
    unfold unfoldDefinition
    rw [show (Expr.const kOut []).getAppFn = .const kOut [] from rfl,
        show (Expr.const kOut []).getAppArgs = [] from rfl]
    dsimp only
    rw [hfOut]
    dsimp only
    have hlen : ([] : List Level).length = cvOut.levelParams.length := by rw [hlpsOut]; rfl
    simp only [hlen, ↓reduceIte, hlpsOut, exprInstantiateLevelParams_nil, Expr.mkAppN]
  have hdefC : Ix.Kernel.Rules.DefEq env 0 (.const kIn []) (.const kOut []) :=
    Ix.Kernel.Rules.DefEq.redL hredIn
      (Ix.Kernel.Rules.DefEq.symm (Ix.Kernel.Rules.DefEq.redL (Ix.Kernel.Rules.Red.delta hunfOut) hdef.symm))
  have hinfIn : Ix.Kernel.Rules.Infer env .full 0 (.const kIn []) cvIn.type := by
    have h := Ix.Kernel.Rules.Infer.const (env := env) (g := .full) (d := 0) (us := []) hfIn rfl
      (by rw [ConstantInfo.toConstantVal, hlpsIn]; rfl)
    simpa only [ConstantInfo.toConstantVal, hlpsIn, exprInstantiateLevelParams_nil] using h
  have hinfOut : Ix.Kernel.Rules.Infer env .full 0 (.const kOut []) cvOut.type := by
    have h := Ix.Kernel.Rules.Infer.const (env := env) (g := .full) (d := 0) (us := []) hfOut rfl
      (by rw [ConstantInfo.toConstantVal, hlpsOut]; rfl)
    simpa only [ConstantInfo.toConstantVal, hlpsOut, exprInstantiateLevelParams_nil] using h
  refine ⟨hdefC, Ix.DynamicLink.groundedEval_of_closedDefEq
    rfl rfl rfl rfl rfl rfl rfl rfl
    hinfIn Ix.Kernel.Rules.DefEq.refl hinfOut hty hdefC⟩

/-! ## Section 4: Full `FinalEnv` Lookup Agreement & `ThmTyped` Preservation -/

/-- When `ctx.trie` agrees with `env` at ceiling `limit` and every slot in `ctx.trie`
is bounded by `limit`, `finalFind? ctx.trie k` equals `env.find? k` at every key `k`. -/
theorem finalFind?_eq_env_find? {md : Mode} {ctx : FinalEnv md} {limit : Nat} {env : Env md}
    (hag : EnvAgree ctx.trie limit env)
    (hbound : ∀ k c ci, ctx.trie.find? k = some (c, ci) → c ≤ limit)
    (k : Key md) :
    finalFind? ctx.trie k = env.find? k := by
  rw [← hag k]
  unfold finalFind? indexedFind?
  cases hf : ctx.trie.find? k with
  | none => rfl
  | some p =>
    obtain ⟨c, ci⟩ := p
    have hle := hbound k c ci hf
    simp only [hle, ↓reduceIte]

private theorem declRunJ_liftRoutes {md : Mode} {J : Judgements md}
    {env env₂ : Env md} {d : Declaration md}
    (h : DeclRunJ J
      (fun b nP e₂ =>
        (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ J env p₀ e₂) ∨
        DeclIndRunJ J env b e₂)
      env d env₂) :
    DeclRunJ J (IndRoutesJ J env) env d env₂ := by
  cases d with
  | indDecl block nP =>
    simp only [DeclRunJ] at h ⊢
    split at h
    · exact h
    · rcases h with hN | hM
      · exact Or.inl hN
      · exact Or.inr (Or.inl hM)
  | _ => exact h

/-- Single-declaration preservation of `ThmTyped` for `checkDeclTrieFinal`. -/
theorem checkDeclTrieFinal_thmTyped {V : Type w} [SetTheory V] {md : Mode}
    {ctx ctx' : FinalEnv md} (hinv : FinalTrieInv ctx.trie)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' : Env md} {d : Declaration md}
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hrc : RecCtorsResolved env)
    (hprim : PrimEnableValid ctx.prim env)
    (h0 : EnvModelT V .verified env) (hTT : ThmTyped env)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ThmTyped env' := by
  obtain ⟨⟨mp, _⟩, _⟩ := h0
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnla hcaps mp.base2.wf hrc
      mp.toEnvFacts.nat_op_guard hprim h
  rcases hstep with rfl | hrun
  · exact hTT
  · exact thmTyped_declRunJ hTT (declRunJ_liftRoutes hrun)

/-- Loop preservation of `EnvAgree`, `FinalEnvAgree`, `RecCtorsResolved`, `PrimEnableValid`,
`EnvModelT`, and `ThmTyped` across `checkDeclsTrieFinalLoop`. -/
theorem checkDeclsTrieFinalLoop_full {V : Type w} [SetTheory V] {md : Mode}
    {fuel : Nat} {pre : Bool} {ev : Evidences md} :
    ∀ {ds : List (Declaration md)} {ctx ctx' : FinalEnv md} {limit limit' : Nat}
      {env env' : Env md},
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx env →
      RecCtorsResolved env →
      PrimEnableValid ctx.prim env →
      EnvModelT V .verified env →
      ThmTyped env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧
      ctx'.prim = ctx.prim ∧
      limit ≤ limit' ∧
      EnvAgree ctx.trie limit' env' ∧
      FinalCapsMatch ctx' env' ∧
      RecCtorsResolved env' ∧
      FinalEnvAgree env' ctx' ∧
      PrimEnableValid ctx'.prim env' ∧
      EnvModelT V .verified env' ∧
      ThmTyped env'
  | [], ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim, h0, hTT, h => by
    have ht := SilentM.ok.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : env = env' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc,
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, hprim, h0, hTT⟩
  | d :: ds, ctx, ctx', limit, limit', env, env', hinv, hag, hnlaEnd, hcaps, hrc, hprim, h0, hTT, h => by
    simp only [checkDeclsTrieFinalLoop] at h
    cases hd : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d with
    | error _ => simp only [hd] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      simp only [hd] at h
      obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hd
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
      have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
      obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, hprim1, hm1⟩ :=
        checkDeclTrieFinal_envModelT hinv hag hnlaLim0 hcaps hrc hprim h0 hd
      have hTT1 : ThmTyped env1 :=
        checkDeclTrieFinal_thmTyped hinv hag hnlaLim0 hcaps hrc hprim h0 hTT hd
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprim2, hm2, hTT2⟩ :=
        checkDeclsTrieFinalLoop_full hinv1 hag1' hnlaEnd1 hcaps1 hrc1 hprim1 hm1 hTT1 h
      exact ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
        hcaps2, hrc2, hfa2, hprim2, hm2, hTT2⟩

/-- Full soundness package for `checkDeclsTrieFinalFromWithFinal`: yields
`FinalEnvAgree`, exact bi-directional `finalFind? ctx'.trie k = env'.find? k`,
`RecCtorsResolved`, `PrimEnableValid`, `EnvModelT V .verified env'`, and `ThmTyped env'`. -/
theorem checkDeclsTrieFinalFromWithFinal_full (V : Type w) [SetTheory V] {md : Mode}
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {env₀ env' : Env md} {plannedNew : List (ConstantInfo md)}
    {ds : List (Declaration md)} {ctx' : FinalEnv md}
    (h0 : EnvModelT V .verified env₀)
    (hTT0 : ThmTyped env₀)
    (h : checkDeclsTrieFinalFromWithFinal fuel pre ev env₀ plannedNew ds = .ok (ctx', env')) :
    FinalEnvAgree env' ctx' ∧
    (∀ k, finalFind? ctx'.trie k = env'.find? k) ∧
    RecCtorsResolved env' ∧
    PrimEnableValid ctx'.prim env' ∧
    EnvModelT V .verified env' ∧
    ThmTyped env' := by
  unfold checkDeclsTrieFinalFromWithFinal at h
  dsimp only at h
  by_cases hrcOk : addedRecCtorsOkIdx (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length env₀.consts = true
  case neg => simp [hrcOk] at h
  simp only [hrcOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hl : checkDeclsTrieFinalLoop fuel pre ev
      (mkFinalEnvWith (!listHasNatOpRoleFO env₀.consts)
        (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length, env₀.consts.length, env₀) ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok st =>
    obtain ⟨ctx1, limit1, env1⟩ := st
    simp only [hl] at h
    by_cases hlim : Nat.beq limit1 (env₀.consts.length + plannedNew.length) = true
    · simp only [hlim, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
      have hlimEq : limit1 = env₀.consts.length + plannedNew.length :=
        Nat.eq_of_beq_eq_true hlim
      have hinv := mkFinalTrieFrom_inv env₀ plannedNew
      have hag0 := mkFinalTrieFrom_agree env₀ plannedNew
      have hcaps0 := FinalCapsMatch.mkFinalEnvWith (natOps := !listHasNatOpRoleFO env₀.consts) hag0
      have hrc0 : RecCtorsResolved env₀ :=
        RecCtorsResolved.of_added hag0 RecCtorsResolved.empty (List.append_nil _).symm
          (fun _ hk => nomatch hk) hrcOk
      have hnlaEnd : NoLateAux (mkFinalTrieFrom env₀ plannedNew) limit1 :=
        NoLateAux.of_bound (fun _ _ _ hf =>
          hlimEq ▸ mkFinalTrieFrom_bound env₀ plannedNew hf)
      obtain ⟨htrie, _, _, hag', _, hrc', hfa', hprim', hm', hTT'⟩ :=
        checkDeclsTrieFinalLoop_full (V := V) hinv hag0 hnlaEnd hcaps0 hrc0
          (PrimEnableValid.none env₀) h0 hTT0 hl
      have hfindEq : ∀ k, finalFind? ctx1.trie k = env1.find? k := by
        intro k
        refine finalFind?_eq_env_find? (htrie.symm ▸ hag') (fun _ _ _ hfk => ?_) k
        rw [htrie] at hfk
        exact hlimEq ▸ mkFinalTrieFrom_bound env₀ plannedNew hfk
      exact ⟨hfa', hfindEq, hrc', hprim', hm', hTT'⟩
    · simp only [hlim] at h
      exact nomatch h

/-- Full soundness package for `ClaimVerify.runCertifiedKernelTrie`: yields
`FinalEnvAgree`, exact bi-directional `finalFind? ctx.trie k = env.find? k`,
`RecCtorsResolved`, `PrimEnableValid`, `EnvModelT V .verified env`, and `ThmTyped env`. -/
theorem runCertifiedKernelTrie_full (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (h : ClaimVerify.runCertifiedKernelTrie pre ev ds = some (ctx, env)) :
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    RecCtorsResolved env ∧
    PrimEnableValid ctx.prim env ∧
    EnvModelT V .verified env ∧
    ThmTyped env := by
  unfold ClaimVerify.runCertifiedKernelTrie at h
  cases hplan : ClaimVerify.planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rw [hplan] at h; exact nomatch h
  | some planned =>
    rw [hplan] at h
    dsimp only at h
    cases hchk : checkDeclsTrieFinalWithFinal ClaimVerify.claimKernelFuel pre ev planned ds with
    | error _ => rw [hchk] at h; exact nomatch h
    | ok res =>
      rw [hchk] at h
      obtain rfl := Option.some.inj h
      exact checkDeclsTrieFinalFromWithFinal_full V EnvModelT.empty ThmTyped.empty hchk

private theorem listReverseInterleavedStepAux_mem' :
    ∀ (xs acc : List ClaimVerify.InterleavedStep) (s : ClaimVerify.InterleavedStep),
      s ∈ ClaimVerify.listReverseInterleavedStepAux xs acc ↔ s ∈ xs ∨ s ∈ acc
  | [], acc, s => by
    simp only [ClaimVerify.listReverseInterleavedStepAux, List.not_mem_nil, false_or]
  | x :: xs, acc, s => by
    simp only [ClaimVerify.listReverseInterleavedStepAux]
    rw [listReverseInterleavedStepAux_mem' xs (x :: acc) s, List.mem_cons, List.mem_cons]
    exact ⟨fun h => by
        rcases h with hxs | (rfl | hacc)
        · exact Or.inl (Or.inr hxs)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hacc,
      fun h => by
        rcases h with (rfl | hxs) | hacc
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hxs
        · exact Or.inr (Or.inr hacc)⟩

private theorem planInterleavedLoopCircuit_steps_witnessed'
    {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv} {evPreOk : Bool} :
    ∀ (addrs : List Wire.DigestWords) (emitted : IxonWire.AddrNatTrie)
      (acc : ClaimVerify.PlanAcc) (revSteps : List ClaimVerify.InterleavedStep)
      (planned : List (ConstantInfo .anon)) (steps : List ClaimVerify.InterleavedStep),
      (∀ a ∈ addrs, a ∈ st.order) →
      StepsAssumedWitnessed rt st revSteps →
      ClaimVerify.planInterleavedLoopCircuit rt st evPreOk emitted acc revSteps addrs =
        some (planned, steps) →
      StepsAssumedWitnessed rt st steps
  | [], _, _, revSteps, _, steps, _, hrev, h => by
    unfold ClaimVerify.planInterleavedLoopCircuit at h
    cases h
    intro cis hmem
    unfold ClaimVerify.listReverseInterleavedStep at hmem
    rw [listReverseInterleavedStepAux_mem'] at hmem
    rcases hmem with h1 | h2
    · exact hrev cis h1
    · exact nomatch h2
  | addr :: rest, emitted, acc, revSteps, planned, steps, hsub, hrev, h => by
    unfold ClaimVerify.planInterleavedLoopCircuit at h
    dsimp only at h
    have hmem : addr ∈ st.order := hsub addr List.mem_cons_self
    have hsub' : ∀ a ∈ rest, a ∈ st.order := fun a ha => hsub a (List.mem_cons_of_mem addr ha)
    cases his : ClaimVerify.isAssumedStepNodeCircuit st addr with
    | true =>
      rw [his] at h; dsimp only at h
      cases hstep : ClaimVerify.stepAssumedAtCircuit rt st emitted addr acc.trie acc.natOps acc.natAssumed with
      | none => rw [hstep] at h; cases h
      | some p =>
        obtain ⟨emitted', cis⟩ := p
        rw [hstep] at h; dsimp only at h
        cases cis with
        | nil =>
          dsimp only at h
          exact planInterleavedLoopCircuit_steps_witnessed' rest emitted' _
            revSteps planned steps hsub' hrev h
        | cons c cs =>
          dsimp only at h
          have hrev' : StepsAssumedWitnessed rt st (.assumed (c :: cs) :: revSteps) := by
            intro cis' hm'
            rcases List.mem_cons.mp hm' with heq | hold
            · cases heq
              exact ⟨addr, hmem, emitted, emitted', acc.trie, acc.natOps, acc.natAssumed, hstep⟩
            · exact hrev cis' hold
          exact planInterleavedLoopCircuit_steps_witnessed' rest emitted' _
            (.assumed (c :: cs) :: revSteps)
            planned steps hsub' hrev' h
    | false =>
      rw [his] at h; dsimp only at h
      cases hbuild : ClaimVerify.buildOwnedDeclsAtCircuit rt st emitted addr acc.trie acc.natOps with
      | none => rw [hbuild] at h; cases h
      | some q =>
        obtain ⟨emitted', ds, preOk⟩ := q
        rw [hbuild] at h; dsimp only at h
        cases hpl : ClaimVerify.planDeclsFinalLoop
            (ClaimVerify.effPreForDecls preOk evPreOk ds) acc ds with
        | none => rw [hpl] at h; cases h
        | some acc' =>
          rw [hpl] at h; dsimp only at h
          split at h
          · exact nomatch h
          · cases ds with
            | nil =>
              dsimp only at h
              exact planInterleavedLoopCircuit_steps_witnessed' rest emitted' acc'
                revSteps planned steps hsub' hrev h
            | cons d ds' =>
              dsimp only at h
              have hrev' : StepsAssumedWitnessed rt st
                  (.owned (d :: ds') (ClaimVerify.effPreForDecls preOk evPreOk (d :: ds')) :: revSteps) := by
                intro cis' hm'
                rcases List.mem_cons.mp hm' with heq | hold
                · cases heq
                · exact hrev cis' hold
              exact planInterleavedLoopCircuit_steps_witnessed' rest emitted' acc'
                (.owned (d :: ds') (ClaimVerify.effPreForDecls preOk evPreOk (d :: ds')) :: revSteps)
                planned steps hsub' hrev' h

/-- Full soundness package for `ClaimVerify.runInterleavedCircuitWith` (given `AssumedStepsSound`):
yields `FinalEnvAgree`, exact bi-directional `finalFind? ctx.trie k = env.find? k`,
`RecCtorsResolved`, `PrimEnableValid`, and `EnvModelT V .verified env`. -/
theorem runInterleavedCircuitWith_full (V : Type w) [SetTheory V]
    {allowNativePrims : Bool} {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (hAsm : AssumedStepsSound V rt st)
    (h : ClaimVerify.runInterleavedCircuitWith allowNativePrims rt st = some (ctx, env)) :
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    RecCtorsResolved env ∧
    PrimEnableValid ctx.prim env ∧
    EnvModelT V .verified env := by
  unfold ClaimVerify.runInterleavedCircuitWith at h
  dsimp only at h
  cases hplan : ClaimVerify.planInterleavedLoopCircuit rt st
      (ClaimVerify.resolveEvEntriesCircuit rt st rt.evidence).2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := allowNativePrims } [] st.order with
  | none => rw [hplan] at h; exact nomatch h
  | some ps =>
    obtain ⟨planned, steps⟩ := ps
    rw [hplan] at h
    dsimp only at h
    have hcore (p : PrimEnable) (ctx' : FinalEnv .anon) (limit' : Nat) (env' : Env .anon)
        (hexec : ClaimVerify.execInterleavedFinalLoop
          (ClaimVerify.resolveEvEntriesCircuit rt st rt.evidence).1
          (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps =
          some (ctx', limit', env'))
        (hlim : Nat.beq limit' planned.length = true) :
        FinalEnvAgree env' ctx' ∧
        (∀ k, finalFind? ctx'.trie k = env'.find? k) ∧
        RecCtorsResolved env' ∧
        PrimEnableValid ctx'.prim env' ∧
        EnvModelT V .verified env' := by
      have hlimEq : limit' = planned.length := Nat.eq_of_beq_eq_true hlim
      have hwit : StepsAssumedWitnessed rt st steps :=
        planInterleavedLoopCircuit_steps_witnessed' st.order .empty
          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
            natOps := true, natAssumed := allowNativePrims } [] planned steps
          (fun _ ha => ha) (fun _ hm => nomatch hm) hplan
      have hinv : FinalTrieInv (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie :=
        mkFinalTrie_inv planned
      have hag0 : EnvAgree (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie 0 Env.empty :=
        mkFinalTrie_agree planned
      have hcaps0 : FinalCapsMatch (mkFinalEnvWithPrim p (mkFinalTrie planned) 0) Env.empty :=
        FinalCapsMatch.mkFinalEnvWithPrim (prim := p) hag0
      have hnlaEnd : NoLateAux (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie limit' :=
        NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
      obtain ⟨htrie, _, _, hag', _, hrc', hfa', hprim', hm'⟩ :=
        execInterleavedFinalLoop_envModelT V hAsm steps hwit
          hinv hag0 hnlaEnd hcaps0 RecCtorsResolved.empty (PrimEnableValid.empty p)
          EnvModelT.empty hexec
      have hfindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := by
        intro k
        refine finalFind?_eq_env_find? (htrie.symm ▸ hag') (fun _ _ _ hfk => ?_) k
        rw [htrie] at hfk
        exact hlimEq ▸ mkFinalTrie_bound planned hfk
      exact ⟨hfa', hfindEq, hrc', hprim', hm'⟩
    cases allowNativePrims <;> dsimp only at h
    · cases hexec : ClaimVerify.execInterleavedFinalLoop
          (ClaimVerify.resolveEvEntriesCircuit rt st rt.evidence).1
          (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie planned) 0, 0, Env.empty) steps with
      | none => rw [hexec] at h; exact nomatch h
      | some fin =>
        obtain ⟨ctx', limit', env'⟩ := fin
        rw [hexec] at h
        dsimp only at h
        cases hlim : Nat.beq limit' planned.length with
        | false => rw [hlim] at h; exact nomatch h
        | true =>
          rw [hlim] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact hcore PrimEnable.none _ limit' _ hexec hlim
    · cases hexec : ClaimVerify.execInterleavedFinalLoop
          (ClaimVerify.resolveEvEntriesCircuit rt st rt.evidence).1
          (mkFinalEnvWithPrim (ClaimVerify.primEnableForPlan (mkFinalTrie planned) steps)
            (mkFinalTrie planned) 0, 0, Env.empty) steps with
      | none => rw [hexec] at h; exact nomatch h
      | some fin =>
        obtain ⟨ctx', limit', env'⟩ := fin
        rw [hexec] at h
        dsimp only at h
        cases hlim : Nat.beq limit' planned.length with
        | false => rw [hlim] at h; exact nomatch h
        | true =>
          rw [hlim] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact hcore (ClaimVerify.primEnableForPlan (mkFinalTrie planned) steps) _ limit' _ hexec hlim

/-- Legacy 2-arg alias for `runInterleavedCircuitWith_full` (`allowNativePrims = true`). -/
theorem runInterleavedCircuit_full (V : Type w) [SetTheory V]
    {rt : IxonWire.WRoleTable} {st : ClaimVerify.LoadedEnv}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (hAsm : AssumedStepsSound V rt st)
    (h : ClaimVerify.runInterleavedCircuit rt st = some (ctx, env)) :
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    RecCtorsResolved env ∧
    PrimEnableValid ctx.prim env ∧
    EnvModelT V .verified env :=
  runInterleavedCircuitWith_full V hAsm h

/-! ## Section 5: Semantic Soundness for `checkEvalEnvPair`, `verifyEvalCircuit`, and `verifyEvalPure` -/

/-- Full semantic witness extracted unconditionally from an accepted `checkEvalEnvPair`
run against a verified environment `env`. -/
structure EvalPairSemantic (env : Env .anon) (kIn kOut : Key .anon) where
  cvIn : ConstantVal .anon
  cvOut : ConstantVal .anon
  vIn : Expr .anon
  vOut : Expr .anon
  nf : Expr .anon
  hintOut : ReducibilityHint
  findOut : env.find? kOut = some (.defnInfo cvOut vOut hintOut)
  findIn : (∃ hintIn, env.find? kIn = some (.defnInfo cvIn vIn hintIn)) ∨
           (env.find? kIn = some (.thmInfo cvIn vIn) ∧
            vIn.hasFvar = false ∧ vIn.looseBVarsBounded 0 = true)
  levelParamsLenEq : cvIn.levelParams.length = cvOut.levelParams.length
  typeEq : cvIn.type = cvOut.type
  typeErasePwEq : cvIn.type.erasePw = cvOut.type.erasePw
  typeEraseMetaEq : cvIn.type.eraseMeta = cvOut.type.eraseMeta
  nfDefEq : Ix.Kernel.Rules.DefEq env 0 vIn nf
  nfClosed : nf.hasFvar = false ∧ nf.looseBVarsBounded 0 = true ∧ nf.constsResolve env = true
  nfEq : nf = vOut
  nfErasePwEq : nf.erasePw = vOut.erasePw
  nfEraseMetaEq : nf.eraseMeta = vOut.eraseMeta

/-- **Semantic soundness of `ClaimVerify.checkEvalEnvPair` (`D6` exact `exprEqFO`):**
whenever `checkEvalEnvPair ctx kIn kOut = 1` against a verified `(ctx, env)`, the input
and output constants exist with matching level-parameter arity, exact equal types
(`cvIn.type = cvOut.type`), and a closed normal form `nf = vOut` with
`Ix.Kernel.Rules.DefEq env 0 vIn vOut`. -/
theorem checkEvalEnvPair_sound_semantic {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon} {kIn kOut : Key .anon}
    (hEnv : EnvModelT V .verified env)
    (hfa : FinalEnvAgree env ctx)
    (hfindEq : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hrc : RecCtorsResolved env)
    (hprim : PrimEnableValid ctx.prim env)
    (hThmClosed : ∀ cv v, env.find? kIn = some (.thmInfo cv v) →
      v.hasFvar = false ∧ v.looseBVarsBounded 0 = true)
    (h : ClaimVerify.checkEvalEnvPair ctx kIn kOut = 1) :
    Nonempty (EvalPairSemantic env kIn kOut) := by
  obtain ⟨⟨mp, hT⟩, _⟩ := hEnv
  unfold ClaimVerify.checkEvalEnvPair at h
  rw [hfindEq kIn, hfindEq kOut] at h
  cases hfIn : env.find? kIn with
  | none => rw [hfIn] at h; exact nomatch h
  | some ciIn =>
    rw [hfIn] at h
    cases hfOut : env.find? kOut with
    | none =>
      rw [hfOut] at h
      cases ciIn with
      | defnInfo _ _ _ | thmInfo _ _ =>
        simp only [ClaimVerify.evalInputConst?, ClaimVerify.evalOutputConst?] at h
        exact nomatch h
      | axiomInfo _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
        simp only [ClaimVerify.evalInputConst?] at h
        exact nomatch h
    | some ciOut =>
      rw [hfOut] at h
      cases ciOut with
      | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
        cases ciIn with
        | defnInfo _ _ _ | thmInfo _ _ =>
          simp only [ClaimVerify.evalInputConst?, ClaimVerify.evalOutputConst?] at h
          exact nomatch h
        | axiomInfo _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
          simp only [ClaimVerify.evalInputConst?] at h
          exact nomatch h
      | defnInfo cvOut vOut hintOut =>
        cases ciIn with
        | axiomInfo _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
          simp only [ClaimVerify.evalInputConst?] at h
          exact nomatch h
        | defnInfo cvIn vIn hintIn =>
          simp only [ClaimVerify.evalInputConst?, ClaimVerify.evalOutputConst?] at h
          cases hlen : Nat.beq cvIn.levelParams.length cvOut.levelParams.length with
          | false => rw [hlen] at h; exact nomatch h
          | true =>
            rw [hlen] at h; dsimp only at h
            cases hty : exprEqFO cvIn.type cvOut.type with
            | false => rw [hty] at h; exact nomatch h
            | true =>
              rw [hty] at h; dsimp only at h
              cases hnf : ClaimVerify.evalNfFuel ctx ClaimVerify.claimKernelFuel 0 vIn with
              | none => rw [hnf] at h; exact nomatch h
              | some nf =>
                rw [hnf] at h; dsimp only at h
                cases hval : exprEqFO nf vOut with
                | false => rw [hval] at h; exact nomatch h
                | true =>
                  obtain ⟨hdef, hfvNf, hlbNf, hresNf⟩ :=
                    evalNfFuel_defEq_defn mp hfa hrc hprim hfIn hnf
                  have htyEq : cvIn.type = cvOut.type := eq_of_exprEqFO hty
                  have hnfEq : nf = vOut := eq_of_exprEqFO hval
                  exact ⟨{
                    cvIn, cvOut, vIn, vOut, nf, hintOut
                    findOut := hfOut
                    findIn := Or.inl ⟨hintIn, hfIn⟩
                    levelParamsLenEq := Nat.eq_of_beq_eq_true hlen
                    typeEq := htyEq
                    typeErasePwEq := congrArg Expr.erasePw htyEq
                    typeEraseMetaEq := congrArg Expr.eraseMeta htyEq
                    nfDefEq := hdef
                    nfClosed := ⟨hfvNf, hlbNf, hresNf⟩
                    nfEq := hnfEq
                    nfErasePwEq := congrArg Expr.erasePw hnfEq
                    nfEraseMetaEq := congrArg Expr.eraseMeta hnfEq
                  }⟩
        | thmInfo cvIn vIn =>
          simp only [ClaimVerify.evalInputConst?, ClaimVerify.evalOutputConst?] at h
          cases hlen : Nat.beq cvIn.levelParams.length cvOut.levelParams.length with
          | false => rw [hlen] at h; exact nomatch h
          | true =>
            rw [hlen] at h; dsimp only at h
            cases hty : exprEqFO cvIn.type cvOut.type with
            | false => rw [hty] at h; exact nomatch h
            | true =>
              rw [hty] at h; dsimp only at h
              cases hnf : ClaimVerify.evalNfFuel ctx ClaimVerify.claimKernelFuel 0 vIn with
              | none => rw [hnf] at h; exact nomatch h
              | some nf =>
                rw [hnf] at h; dsimp only at h
                cases hval : exprEqFO nf vOut with
                | false => rw [hval] at h; exact nomatch h
                | true =>
                  obtain ⟨hfvIn, hlbIn⟩ := hThmClosed cvIn vIn hfIn
                  obtain ⟨hdef, hfvNf, hlbNf, hresNf⟩ :=
                    evalNfFuel_defEq_thm mp hT hfa hrc hprim hfIn hfvIn hlbIn hnf
                  have htyEq : cvIn.type = cvOut.type := eq_of_exprEqFO hty
                  have hnfEq : nf = vOut := eq_of_exprEqFO hval
                  exact ⟨{
                    cvIn, cvOut, vIn, vOut, nf, hintOut
                    findOut := hfOut
                    findIn := Or.inr ⟨hfIn, hfvIn, hlbIn⟩
                    levelParamsLenEq := Nat.eq_of_beq_eq_true hlen
                    typeEq := htyEq
                    typeErasePwEq := congrArg Expr.erasePw htyEq
                    typeEraseMetaEq := congrArg Expr.eraseMeta htyEq
                    nfDefEq := hdef
                    nfClosed := ⟨hfvNf, hlbNf, hresNf⟩
                    nfEq := hnfEq
                    nfErasePwEq := congrArg Expr.erasePw hnfEq
                    nfEraseMetaEq := congrArg Expr.eraseMeta hnfEq
                  }⟩

/-- **Upgrade from `nf = vOut` to full `Ix.Kernel.Rules.DefEq env 0 vIn vOut` and
set-theoretic model equality `M.cval kIn φ = M.cval kOut φ`.** -/
theorem EvalPairSemantic.defEq_and_model_of_nf_eq {V : Type w} [SetTheory V]
    {env : Env .anon} {kIn kOut : Key .anon}
    (hsem : EvalPairSemantic env kIn kOut)
    (hEnv : EnvModelT V .verified env)
    (hEq : hsem.nf = hsem.vOut) :
    Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut ∧
    ∃ M : Ix.Kernel.Model V env,
      (∀ φ : LevelParam → Nat, M.cval kIn φ = M.cval kOut φ) ∧
      (∀ (hintIn : ReducibilityHint),
        env.find? kIn = some (.defnInfo hsem.cvIn hsem.vIn hintIn) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
          Denotes M.cval env φ ρ hsem.vIn (M.cval kIn φ) ∧
          Denotes M.cval env φ ρ hsem.vOut (M.cval kIn φ)) := by
  have hdef : Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut := hEq ▸ hsem.nfDefEq
  exact ⟨hdef, model_eval_eq_of_defEq hEnv hsem.findOut hsem.findIn hdef⟩

/-- **Unconditional `DefEq` + set-theoretic model equality from `EvalPairSemantic` (`D6`):**
discharged directly via `hsem.nfEq` with zero binder or `PropWhen` side conditions! -/
theorem EvalPairSemantic.defEq_and_model {V : Type w} [SetTheory V]
    {env : Env .anon} {kIn kOut : Key .anon}
    (hsem : EvalPairSemantic env kIn kOut)
    (hEnv : EnvModelT V .verified env) :
    Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut ∧
    ∃ M : Ix.Kernel.Model V env,
      (∀ φ : LevelParam → Nat, M.cval kIn φ = M.cval kOut φ) ∧
      (∀ (hintIn : ReducibilityHint),
        env.find? kIn = some (.defnInfo hsem.cvIn hsem.vIn hintIn) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
          Denotes M.cval env φ ρ hsem.vIn (M.cval kIn φ) ∧
          Denotes M.cval env φ ρ hsem.vOut (M.cval kIn φ)) :=
  hsem.defEq_and_model_of_nf_eq hEnv hsem.nfEq

/-- **Unconditional semantic model equality for ground (binder-free) outputs.** -/
theorem EvalPairSemantic.model_eq_of_noBinders {V : Type w} [SetTheory V]
    {env : Env .anon} {kIn kOut : Key .anon}
    (hsem : EvalPairSemantic env kIn kOut)
    (hEnv : EnvModelT V .verified env)
    (_hnb : exprNoBinders hsem.vOut) :
    Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut ∧
    ∃ M : Ix.Kernel.Model V env,
      (∀ φ : LevelParam → Nat, M.cval kIn φ = M.cval kOut φ) ∧
      (∀ (hintIn : ReducibilityHint),
        env.find? kIn = some (.defnInfo hsem.cvIn hsem.vIn hintIn) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
          Denotes M.cval env φ ρ hsem.vIn (M.cval kIn φ) ∧
          Denotes M.cval env φ ρ hsem.vOut (M.cval kIn φ)) :=
  hsem.defEq_and_model hEnv

/-- **Semantic model equality whenever binder `PropWhen` annotations agree between
`nf` and `vOut`**. -/
theorem EvalPairSemantic.model_eq_of_pwAgree {V : Type w} [SetTheory V]
    {env : Env .anon} {kIn kOut : Key .anon}
    (hsem : EvalPairSemantic env kIn kOut)
    (hEnv : EnvModelT V .verified env)
    (_hpw : BinderPwAgree hsem.nf hsem.vOut) :
    Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut ∧
    ∃ M : Ix.Kernel.Model V env,
      (∀ φ : LevelParam → Nat, M.cval kIn φ = M.cval kOut φ) ∧
      (∀ (hintIn : ReducibilityHint),
        env.find? kIn = some (.defnInfo hsem.cvIn hsem.vIn hintIn) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
          Denotes M.cval env φ ρ hsem.vIn (M.cval kIn φ) ∧
          Denotes M.cval env φ ρ hsem.vOut (M.cval kIn φ)) :=
  hsem.defEq_and_model hEnv

/-- **Monomorphic `GroundedEval` upgrade from `EvalPairSemantic` + `ThmTyped`:**
whenever `cvIn.levelParams = []`, `DefEq env 0 cvOut.type cvIn.type`, and `nf = vOut`,
yields both `Ix.Kernel.Rules.DefEq env 0 (.const kIn []) (.const kOut [])` and
`Ix.DynamicLink.GroundedEval env (.const kIn []) (.const kOut []) cvIn.type`. -/
theorem EvalPairSemantic.groundedEval_of_mono {env : Env .anon} {kIn kOut : Key .anon}
    (hsem : EvalPairSemantic env kIn kOut)
    (hTT : ThmTyped env)
    (hlpsIn : hsem.cvIn.levelParams = [])
    (hty : Ix.Kernel.Rules.DefEq env 0 hsem.cvOut.type hsem.cvIn.type)
    (hEq : hsem.nf = hsem.vOut) :
    Ix.Kernel.Rules.DefEq env 0 (.const kIn []) (.const kOut []) ∧
    Ix.DynamicLink.GroundedEval env (.const kIn []) (.const kOut []) hsem.cvIn.type := by
  have hlpsOut : hsem.cvOut.levelParams = [] := by
    have hlen := hsem.levelParamsLenEq
    rw [hlpsIn, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero hlen.symm
  have hdef : Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut := hEq ▸ hsem.nfDefEq
  rcases hsem.findIn with ⟨hintIn, hfIn⟩ | ⟨hfIn, _, _⟩
  · exact groundedEval_of_eval_defn hfIn hsem.findOut hlpsIn hlpsOut hty hdef
  · exact groundedEval_of_eval_thm hfIn hsem.findOut hlpsIn hlpsOut hTT hty hdef

/-- **Unconditional monomorphic `GroundedEval` (`D6`):** requires only `cvIn.levelParams = []`
and `ThmTyped env` (`typeEq` and `nfEq` discharge the equality hypotheses automatically!). -/
theorem EvalPairSemantic.groundedEval_of_mono_uncond {env : Env .anon} {kIn kOut : Key .anon}
    (hsem : EvalPairSemantic env kIn kOut)
    (hTT : ThmTyped env)
    (hlpsIn : hsem.cvIn.levelParams = []) :
    Ix.Kernel.Rules.DefEq env 0 (.const kIn []) (.const kOut []) ∧
    Ix.DynamicLink.GroundedEval env (.const kIn []) (.const kOut []) hsem.cvIn.type :=
  hsem.groundedEval_of_mono hTT hlpsIn (hsem.typeEq ▸ Ix.Kernel.Rules.DefEq.refl) hsem.nfEq

/-- **Self-contained `ClaimVerify.verifyEvalCircuit` semantic soundness (zero extra hypotheses):**
whenever `verifyEvalCircuit validator payload = 1` with no assumption frontier
(`evalFrontier validator payload = none`), there exists a prepared claim `p` and verified
environment `env` satisfying `EnvModelT V .verified env`, `KernelModelBundle V env`,
`ThmTyped env`, and `Nonempty (EvalPairSemantic env p.inKey p.outKey)`. -/
theorem verifyEvalCircuit_selfContained_sound_semantic (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyEvalCircuit validator payload = 1)
    (hNoAsm : ClaimVerify.evalFrontier validator payload = none) :
    ∃ (p : ClaimVerify.PreparedEvalClaim) (env : Env .anon),
      ClaimVerify.prepareEvalCircuit validator payload = some p ∧
      EnvModelT V .verified env ∧
      KernelModelBundle V env ∧
      ThmTyped env ∧
      Nonempty (EvalPairSemantic env p.inKey p.outKey) := by
  unfold ClaimVerify.verifyEvalCircuit at h
  cases hp : ClaimVerify.prepareEvalCircuit validator payload with
  | none => rw [hp] at h; exact nomatch h
  | some p =>
    rw [hp] at h; dsimp only at h
    cases hk0 : p.kernel with
    | selfContained _ _ _ ds ev preOk =>
      rw [hk0] at h; dsimp only at h
      cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
      | none => rw [hk] at h; exact nomatch h
      | some res =>
        obtain ⟨ctx, env⟩ := res
        rw [hk] at h; dsimp only at h
        obtain ⟨hfa, hfindEq, hrc, hprim, hEnv, hTT⟩ := runCertifiedKernelTrie_full V hk
        have hThmClosed : ∀ cv v, env.find? p.inKey = some (.thmInfo cv v) →
            v.hasFvar = false ∧ v.looseBVarsBounded 0 = true :=
          fun cv v hf => let ht := hTT p.inKey cv v hf; ⟨ht.1, ht.2.1⟩
        exact ⟨p, env, rfl, hEnv, kernelModelBundle_of_envModelT V hEnv, hTT,
          checkEvalEnvPair_sound_semantic hEnv hfa hfindEq hrc hprim hThmClosed h⟩
    | compositional rt st _ =>
      have hsome : ClaimVerify.evalFrontier validator payload = some (rt, st) := by
        unfold ClaimVerify.evalFrontier
        rw [hp]
        dsimp only
        rw [hk0]
      rw [hNoAsm] at hsome
      exact nomatch hsome

/-- **Unconditional end-to-end semantic model equality for self-contained `verifyEvalCircuit` (`D6`):**
holds for ALL outputs (with or without binders) with zero extra hypotheses! -/
theorem verifyEvalCircuit_selfContained_model_eq (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyEvalCircuit validator payload = 1)
    (hNoAsm : ClaimVerify.evalFrontier validator payload = none) :
    ∃ (p : ClaimVerify.PreparedEvalClaim) (env : Env .anon)
      (hsem : EvalPairSemantic env p.inKey p.outKey),
      ClaimVerify.prepareEvalCircuit validator payload = some p ∧
      KernelModelBundle V env ∧
      ThmTyped env ∧
      Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut ∧
      ∃ M : Ix.Kernel.Model V env,
        (∀ φ : LevelParam → Nat, M.cval p.inKey φ = M.cval p.outKey φ) ∧
        (∀ (hintIn : ReducibilityHint),
          env.find? p.inKey = some (.defnInfo hsem.cvIn hsem.vIn hintIn) →
          ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
            Denotes M.cval env φ ρ hsem.vIn (M.cval p.inKey φ) ∧
            Denotes M.cval env φ ρ hsem.vOut (M.cval p.inKey φ)) := by
  obtain ⟨p, env, hp, hEnv, hB, hTT, ⟨hsem⟩⟩ :=
    verifyEvalCircuit_selfContained_sound_semantic V h hNoAsm
  obtain ⟨hdef, hmod⟩ := hsem.defEq_and_model hEnv
  exact ⟨p, env, hsem, hp, hB, hTT, hdef, hmod⟩

/-- **End-to-end semantic model equality for self-contained `verifyEvalCircuit` on ground
(binder-free) outputs (backward-compatible wrapper).** -/
theorem verifyEvalCircuit_selfContained_model_eq_of_noBinders (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyEvalCircuit validator payload = 1)
    (hNoAsm : ClaimVerify.evalFrontier validator payload = none) :
    ∃ (p : ClaimVerify.PreparedEvalClaim) (env : Env .anon)
      (hsem : EvalPairSemantic env p.inKey p.outKey),
      ClaimVerify.prepareEvalCircuit validator payload = some p ∧
      KernelModelBundle V env ∧
      ThmTyped env ∧
      (exprNoBinders hsem.vOut →
        Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut ∧
        ∃ M : Ix.Kernel.Model V env,
          (∀ φ : LevelParam → Nat, M.cval p.inKey φ = M.cval p.outKey φ) ∧
          (∀ (hintIn : ReducibilityHint),
            env.find? p.inKey = some (.defnInfo hsem.cvIn hsem.vIn hintIn) →
            ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
              Denotes M.cval env φ ρ hsem.vIn (M.cval p.inKey φ) ∧
              Denotes M.cval env φ ρ hsem.vOut (M.cval p.inKey φ))) := by
  obtain ⟨p, env, hp, hEnv, hB, hTT, ⟨hsem⟩⟩ :=
    verifyEvalCircuit_selfContained_sound_semantic V h hNoAsm
  exact ⟨p, env, hsem, hp, hB, hTT, fun hnb => hsem.model_eq_of_noBinders hEnv hnb⟩

/-- **Compositional + self-contained `ClaimVerify.verifyEvalCircuit` semantic soundness:**
given `AssumedStepsSound` on any frontier (and closedness of any stored theorem input),
acceptance yields `EnvModelT`, `KernelModelBundle`, and `Nonempty (EvalPairSemantic ...)`. -/
theorem verifyEvalCircuit_sound_semantic (V : Type w) [SetTheory V]
    {validator : Nat} {payload : Wire.ByteList}
    (h : ClaimVerify.verifyEvalCircuit validator payload = 1)
    (hAsm : ∀ rt st, ClaimVerify.evalFrontier validator payload = some (rt, st) →
      AssumedStepsSound V rt st)
    (hAsmThmClosed : ∀ rt st seeds ctx env p,
      ClaimVerify.prepareEvalCircuit validator payload = some p →
      p.kernel = .compositional rt st seeds →
      ClaimVerify.runInterleavedCircuitWith (ClaimVerify.validatorAllowsNativePrims validator) rt st = some (ctx, env) →
      ∀ cv v, env.find? p.inKey = some (.thmInfo cv v) →
        v.hasFvar = false ∧ v.looseBVarsBounded 0 = true) :
    ∃ (p : ClaimVerify.PreparedEvalClaim) (env : Env .anon),
      ClaimVerify.prepareEvalCircuit validator payload = some p ∧
      EnvModelT V .verified env ∧
      KernelModelBundle V env ∧
      Nonempty (EvalPairSemantic env p.inKey p.outKey) := by
  unfold ClaimVerify.verifyEvalCircuit at h
  cases hp : ClaimVerify.prepareEvalCircuit validator payload with
  | none => rw [hp] at h; exact nomatch h
  | some p =>
    rw [hp] at h; dsimp only at h
    cases hk0 : p.kernel with
    | selfContained _ _ _ ds ev preOk =>
      rw [hk0] at h; dsimp only at h
      cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
      | none => rw [hk] at h; exact nomatch h
      | some res =>
        obtain ⟨ctx, env⟩ := res
        rw [hk] at h; dsimp only at h
        obtain ⟨hfa, hfindEq, hrc, hprim, hEnv, hTT⟩ := runCertifiedKernelTrie_full V hk
        have hThmClosed : ∀ cv v, env.find? p.inKey = some (.thmInfo cv v) →
            v.hasFvar = false ∧ v.looseBVarsBounded 0 = true :=
          fun cv v hf => let ht := hTT p.inKey cv v hf; ⟨ht.1, ht.2.1⟩
        exact ⟨p, env, rfl, hEnv, kernelModelBundle_of_envModelT V hEnv,
          checkEvalEnvPair_sound_semantic hEnv hfa hfindEq hrc hprim hThmClosed h⟩
    | compositional rt st seeds =>
      rw [hk0] at h; dsimp only at h
      cases hk : ClaimVerify.runInterleavedCircuitWith (ClaimVerify.validatorAllowsNativePrims validator) rt st with
      | none => rw [hk] at h; exact nomatch h
      | some res =>
        obtain ⟨ctx, env⟩ := res
        rw [hk] at h; dsimp only at h
        have hstep : AssumedStepsSound V rt st :=
          hAsm rt st (by unfold ClaimVerify.evalFrontier; rw [hp]; dsimp only; rw [hk0])
        obtain ⟨hfa, hfindEq, hrc, hprim, hEnv⟩ := runInterleavedCircuitWith_full V hstep hk
        have hThmClosed := hAsmThmClosed rt st seeds ctx env p hp hk0 hk
        exact ⟨p, env, rfl, hEnv, kernelModelBundle_of_envModelT V hEnv,
          checkEvalEnvPair_sound_semantic hEnv hfa hfindEq hrc hprim hThmClosed h⟩

/-- **Host `ClaimVerify.verifyEvalPure` semantic soundness:**
whenever `verifyEvalPure store hashFn bindingAddr inAddr outAddr = some env`, `env`
carries `EnvModelT V .verified env`, `KernelModelBundle V env`, `ThmTyped env`, and
`Nonempty (EvalPairSemantic env kIn kOut)` for the parsed role table `rt`. -/
theorem verifyEvalPure_sound_semantic (V : Type w) [SetTheory V]
    {store : ClaimVerify.PureStore} {hashFn : Wire.ByteList → Wire.ByteList}
    {bindingAddr inAddr outAddr : Wire.ByteList} {env : Env .anon}
    (h : ClaimVerify.verifyEvalPure store hashFn bindingAddr inAddr outAddr = some env) :
    EnvModelT V .verified env ∧
    KernelModelBundle V env ∧
    ThmTyped env ∧
    ∃ rt : IxonWire.WRoleTable,
      Nonempty (EvalPairSemantic env
        (IxonWire.keyOfAddr rt (Wire.digestWordsOfByteList inAddr))
        (IxonWire.keyOfAddr rt (Wire.digestWordsOfByteList outAddr))) := by
  unfold ClaimVerify.verifyEvalPure at h
  dsimp only at h
  cases hrtB : ClaimVerify.storeLookupBytes bindingAddr store.roles with
  | none => rw [hrtB] at h; exact nomatch h
  | some rtBytes =>
    rw [hrtB] at h; dsimp only at h
    cases hhash : Wire.byteListEq (hashFn rtBytes) bindingAddr with
    | false => rw [hhash] at h; exact nomatch h
    | true =>
      rw [hhash] at h; dsimp only at h
      cases hparse : IxonWire.parseWRoleTableExact rtBytes with
      | none => rw [hparse] at h; exact nomatch h
      | some rt =>
        rw [hparse] at h; dsimp only at h
        cases hchkRT : IxonWire.checkWRoleTable rt with
        | false => rw [hchkRT] at h; exact nomatch h
        | true =>
          rw [hchkRT] at h; dsimp only at h
          cases hcol : ClaimVerify.collectPureFuel store (ClaimVerify.hashWordsOfFn hashFn) rt
              false false .empty .empty ClaimVerify.claimWalkFuel
              [.enter (Wire.digestWordsOfByteList inAddr) false false,
               .enter (Wire.digestWordsOfByteList outAddr) false false] .empty default with
          | none => rw [hcol] at h; exact nomatch h
          | some st =>
            rw [hcol] at h; dsimp only at h
            cases hbd : ClaimVerify.buildDeclsFromLoaded rt (ClaimVerify.hashWordsOfFn hashFn) st with
            | none => rw [hbd] at h; exact nomatch h
            | some bd =>
              obtain ⟨ds, ev, preOk⟩ := bd
              rw [hbd] at h; dsimp only at h
              cases hker : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
              | none => rw [hker] at h; exact nomatch h
              | some res =>
                obtain ⟨ctx, env'⟩ := res
                rw [hker] at h; dsimp only at h
                obtain ⟨hfa, hfindEq, hrc, hprim, hEnv, hTT⟩ := runCertifiedKernelTrie_full V hker
                set kIn := IxonWire.keyOfAddr rt (Wire.digestWordsOfByteList inAddr)
                set kOut := IxonWire.keyOfAddr rt (Wire.digestWordsOfByteList outAddr)
                have hThmClosed : ∀ cv v, env'.find? kIn = some (.thmInfo cv v) →
                    v.hasFvar = false ∧ v.looseBVarsBounded 0 = true :=
                  fun cv v hf => let ht := hTT kIn cv v hf; ⟨ht.1, ht.2.1⟩
                have hpair : env' = env ∧ ClaimVerify.checkEvalEnvPair ctx kIn kOut = 1 := by
                  unfold ClaimVerify.checkEvalEnvPair
                  cases h1 : finalFind? ctx.trie kIn with
                  | none => rw [h1] at h; dsimp only at h; exact nomatch h
                  | some ciIn =>
                    rw [h1] at h
                    cases h2 : finalFind? ctx.trie kOut with
                    | none =>
                      rw [h2] at h
                      cases ciIn <;> (dsimp only at h; exact nomatch h)
                    | some ciOut =>
                      rw [h2] at h
                      cases ciIn with
                      | defnInfo cvIn vIn _ =>
                        cases ciOut with
                        | defnInfo cvOut vOut _ =>
                          dsimp only at h
                          simp only [ClaimVerify.evalInputConst?, ClaimVerify.evalOutputConst?]
                          cases hlen : Nat.beq cvIn.levelParams.length cvOut.levelParams.length with
                          | false =>
                            simp only [hlen, Bool.false_and] at h
                            exact nomatch h
                          | true =>
                            dsimp only
                            cases hty : exprEqFO cvIn.type cvOut.type with
                            | false =>
                              simp only [hlen, hty, Bool.true_and] at h
                              exact nomatch h
                            | true =>
                              dsimp only
                              simp only [hlen, hty, Bool.true_and] at h
                              cases hnf : ClaimVerify.evalNfFuel ctx ClaimVerify.claimKernelFuel 0 vIn with
                              | none => rw [hnf] at h; dsimp only at h; exact nomatch h
                              | some nf =>
                                dsimp only
                                rw [hnf] at h; dsimp only at h
                                cases hval : exprEqFO nf vOut with
                                | false => rw [hval] at h; dsimp only at h; exact nomatch h
                                | true =>
                                  rw [hval] at h; dsimp only at h
                                  exact ⟨Option.some.inj h, rfl⟩
                        | _ => dsimp only at h; exact nomatch h
                      | thmInfo cvIn vIn =>
                        cases ciOut with
                        | defnInfo cvOut vOut _ =>
                          dsimp only at h
                          simp only [ClaimVerify.evalInputConst?, ClaimVerify.evalOutputConst?]
                          cases hlen : Nat.beq cvIn.levelParams.length cvOut.levelParams.length with
                          | false =>
                            simp only [hlen, Bool.false_and] at h
                            exact nomatch h
                          | true =>
                            dsimp only
                            cases hty : exprEqFO cvIn.type cvOut.type with
                            | false =>
                              simp only [hlen, hty, Bool.true_and] at h
                              exact nomatch h
                            | true =>
                              dsimp only
                              simp only [hlen, hty, Bool.true_and] at h
                              cases hnf : ClaimVerify.evalNfFuel ctx ClaimVerify.claimKernelFuel 0 vIn with
                              | none => rw [hnf] at h; dsimp only at h; exact nomatch h
                              | some nf =>
                                dsimp only
                                rw [hnf] at h; dsimp only at h
                                cases hval : exprEqFO nf vOut with
                                | false => rw [hval] at h; dsimp only at h; exact nomatch h
                                | true =>
                                  rw [hval] at h; dsimp only at h
                                  exact ⟨Option.some.inj h, rfl⟩
                        | _ => dsimp only at h; exact nomatch h
                      | _ => dsimp only at h; exact nomatch h
                obtain ⟨rfl, hchkPair⟩ := hpair
                exact ⟨hEnv, kernelModelBundle_of_envModelT V hEnv, hTT, rt,
                  checkEvalEnvPair_sound_semantic hEnv hfa hfindEq hrc hprim hThmClosed hchkPair⟩

/-- **Self-contained pure `Store` `Eval` semantic soundness (`PureVerify.verifyEvalStore`):**
whenever `verifyEvalStore s validator payload = 1` with no assumption frontier
(`evalStoreFrontier s validator payload = none`), there exists a prepared claim `p` and
verified environment `env` satisfying `EnvModelT V .verified env`, `KernelModelBundle V env`,
`ThmTyped env`, and `Nonempty (EvalPairSemantic env p.inKey p.outKey)`. -/
theorem verifyEvalStore_selfContained_sound_semantic (V : Type w) [SetTheory V]
    {s : Store} {validator : Nat} {payload : Wire.ByteList}
    (h : verifyEvalStore s validator payload = 1)
    (hNoAsm : evalStoreFrontier s validator payload = none) :
    ∃ (p : ClaimVerify.PreparedEvalClaim) (env : Env .anon),
      prepareEvalStore s validator payload = some p ∧
      EnvModelT V .verified env ∧
      KernelModelBundle V env ∧
      ThmTyped env ∧
      Nonempty (EvalPairSemantic env p.inKey p.outKey) := by
  unfold verifyEvalStore at h
  cases hp : prepareEvalStore s validator payload with
  | none => rw [hp] at h; exact nomatch h
  | some p =>
    rw [hp] at h; dsimp only at h
    cases hk0 : p.kernel with
    | selfContained _ _ _ ds ev preOk =>
      rw [hk0] at h; dsimp only at h
      cases hk : ClaimVerify.runCertifiedKernelTrie preOk ev ds with
      | none => rw [hk] at h; exact nomatch h
      | some res =>
        obtain ⟨ctx, env⟩ := res
        rw [hk] at h; dsimp only at h
        obtain ⟨hfa, hfindEq, hrc, hprim, hEnv, hTT⟩ := runCertifiedKernelTrie_full V hk
        have hThmClosed : ∀ cv v, env.find? p.inKey = some (.thmInfo cv v) →
            v.hasFvar = false ∧ v.looseBVarsBounded 0 = true :=
          fun cv v hf => let ht := hTT p.inKey cv v hf; ⟨ht.1, ht.2.1⟩
        exact ⟨p, env, rfl, hEnv, kernelModelBundle_of_envModelT V hEnv, hTT,
          checkEvalEnvPair_sound_semantic hEnv hfa hfindEq hrc hprim hThmClosed h⟩
    | compositional rt st _ =>
      have hsome : evalStoreFrontier s validator payload = some (rt, st) := by
        unfold evalStoreFrontier
        rw [hp]
        dsimp only
        rw [hk0]
      rw [hNoAsm] at hsome
      exact nomatch hsome

/-- **Unconditional end-to-end semantic model equality for self-contained `PureVerify.verifyEvalStore`:**
directly on the shipped pure `Store` path used by `IxCCAiur.IxVM.verify`, acceptance with no
assumption frontier yields `Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut` and a model
`M : Ix.Kernel.Model V env` in every set theory `V` assigning equal values to `p.inKey` and
`p.outKey`. -/
theorem verifyEvalStore_selfContained_model_eq (V : Type w) [SetTheory V]
    {s : Store} {validator : Nat} {payload : Wire.ByteList}
    (h : verifyEvalStore s validator payload = 1)
    (hNoAsm : evalStoreFrontier s validator payload = none) :
    ∃ (p : ClaimVerify.PreparedEvalClaim) (env : Env .anon)
      (hsem : EvalPairSemantic env p.inKey p.outKey),
      prepareEvalStore s validator payload = some p ∧
      EnvModelT V .verified env ∧
      KernelModelBundle V env ∧
      ThmTyped env ∧
      Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut ∧
      ∃ M : Ix.Kernel.Model V env,
        (∀ φ : LevelParam → Nat, M.cval p.inKey φ = M.cval p.outKey φ) ∧
        (∀ (hintIn : ReducibilityHint),
          env.find? p.inKey = some (.defnInfo hsem.cvIn hsem.vIn hintIn) →
          ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
            Denotes M.cval env φ ρ hsem.vIn (M.cval p.inKey φ) ∧
            Denotes M.cval env φ ρ hsem.vOut (M.cval p.inKey φ)) := by
  obtain ⟨p, env, hp, hEnv, hB, hTT, ⟨hsem⟩⟩ :=
    verifyEvalStore_selfContained_sound_semantic V h hNoAsm
  obtain ⟨hdef, hmod⟩ := hsem.defEq_and_model hEnv
  exact ⟨p, env, hsem, hp, hEnv, hB, hTT, hdef, hmod⟩

/-- **Monomorphic `GroundedEval` for self-contained `PureVerify.verifyEvalStore`:**
whenever the input constant has no universe parameters (`hsem.cvIn.levelParams = []`),
yields `Ix.Kernel.Rules.DefEq env 0 (.const p.inKey []) (.const p.outKey [])` and
`Ix.DynamicLink.GroundedEval env (.const p.inKey []) (.const p.outKey []) hsem.cvIn.type`. -/
theorem verifyEvalStore_selfContained_groundedEval (V : Type w) [SetTheory V]
    {s : Store} {validator : Nat} {payload : Wire.ByteList}
    (h : verifyEvalStore s validator payload = 1)
    (hNoAsm : evalStoreFrontier s validator payload = none) :
    ∃ (p : ClaimVerify.PreparedEvalClaim) (env : Env .anon)
      (hsem : EvalPairSemantic env p.inKey p.outKey),
      prepareEvalStore s validator payload = some p ∧
      EnvModelT V .verified env ∧
      KernelModelBundle V env ∧
      ThmTyped env ∧
      (hsem.cvIn.levelParams = [] →
        Ix.Kernel.Rules.DefEq env 0 (.const p.inKey []) (.const p.outKey []) ∧
        Ix.DynamicLink.GroundedEval env (.const p.inKey []) (.const p.outKey []) hsem.cvIn.type) := by
  obtain ⟨p, env, hp, hEnv, hB, hTT, ⟨hsem⟩⟩ :=
    verifyEvalStore_selfContained_sound_semantic V h hNoAsm
  exact ⟨p, env, hsem, hp, hEnv, hB, hTT, fun hlps => hsem.groundedEval_of_mono_uncond hTT hlps⟩

/-- info: 'IxCCAiur.IxVM.EvalSound.verifyEvalCircuit_selfContained_model_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms verifyEvalCircuit_selfContained_model_eq

/-- info: 'IxCCAiur.IxVM.EvalSound.verifyEvalStore_selfContained_sound_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms verifyEvalStore_selfContained_sound_semantic

/-- info: 'IxCCAiur.IxVM.EvalSound.verifyEvalStore_selfContained_model_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms verifyEvalStore_selfContained_model_eq

/-- info: 'IxCCAiur.IxVM.EvalSound.verifyEvalStore_selfContained_groundedEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms verifyEvalStore_selfContained_groundedEval

end IxCCAiur.IxVM.EvalSound
