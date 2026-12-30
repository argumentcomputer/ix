import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.IxonWire
import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.PureSoundness
import Ix.DynamicLink.Soundness
import IxCK.Kernel.Verify.Circuit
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
(`PureVerify.verifyEvalStore`).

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
     and exact bi-directional `∀ k, finalFind? ctx.trie k = env.find? k`).
5. **End-to-End `checkEvalEnvPair` and `verifyEvalStore` Semantic Soundness:**
   - `checkEvalEnvPair` compares types and normal forms with exact `exprEqFO` (`D6`), yielding
     unconditional `EvalPairSemantic` (`typeEq : cvIn.type = cvOut.type`, `nfEq : nf = vOut`),
     `Ix.Kernel.Rules.DefEq env 0 vIn vOut`, equal values `M.cval kIn φ = M.cval kOut φ` in
     every set theory `V`, and monomorphic `Ix.DynamicLink.GroundedEval` directly on the shipped
     pure `Store` verifier `PureVerify.verifyEvalStore` (used by `IxCCAiur.IxVM.verify`).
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

private theorem consBlockInds_noThm {md : Mode} (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat) (env : Env md),
      NewSat env (consBlockInds p₁ isRec cvTas i env) NotThm
  | [], _, env => NewSat.refl env NotThm
  | cvTa :: rest, i, env => by
    simp only [consBlockInds]
    exact (NewSat.cons (Q := NotThm) (fun _ _ h => by cases h)).trans
      (consBlockInds_noThm p₁ isRec rest (i + 1) _)

private theorem consBlockCtors_noThm {md : Mode} (nP : Nat) :
    ∀ (ctorss : List (List (ConstantVal md × Nat))) (env : Env md),
      NewSat env (consBlockCtors nP ctorss env) NotThm
  | [], env => NewSat.refl env NotThm
  | cs :: rest, env => by
    simp only [consBlockCtors]
    exact (consSumCtors_newSat (Q := NotThm) (fun _ _ _ _ _ h => by cases h)).trans
      (consBlockCtors_noThm nP rest _)

private theorem consBlockRecsT_noThm {md : Mode} (find? : Key md → Option (ConstantInfo md))
    (resolves : Expr md → Bool) (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))) (env : Env md),
      NewSat env (consBlockRecsT find? resolves p m out env) NotThm
  | _, [], env => NewSat.refl env NotThm
  | m, (cv, M, rhss) :: rest, env => by
    simp only [consBlockRecsT]
    exact (NewSat.cons (Q := NotThm) (fun _ _ h => by cases h)).trans
      (consBlockRecsT_noThm find? resolves p (m + 1) rest _)

private theorem blockTablesRunJ_noThm {md : Mode} {p : BlockShape md}
    {rows : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
    {env env' : Env md} (h : BlockTablesRunJ p rows env env') : NewSat env env' NotThm := by
  induction h with
  | nil => exact NewSat.refl _ NotThm
  | cons_table _ _ _ _ _ _ _ ih => exact (NewSat.cons (Q := NotThm) (fun _ _ h => by cases h)).trans ih
  | cons_skip _ _ ih => exact ih

private theorem declUniformRunJ_newSat_noThm {md : Mode} {J : Judgements md}
    {W : Env md → Nat → Expr md → Expr md → Prop}
    {env env₂ : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    (hrun : DeclUniformRunJ J W env block nP env₂) : NewSat env env₂ NotThm := by
  obtain ⟨w, hw⟩ := hrun
  let envC := consBlockCtors w.p₁.nP w.ctorsAs w.env₁
  have h1 : NewSat env w.env₁ NotThm := by
    rw [hw.inds_ok.env_eq]
    exact consBlockInds_noThm w.p₁ (blockRawRec w.p₀) w.cvTas 0 env
  have h2 : NewSat w.env₁ envC NotThm := consBlockCtors_noThm w.p₁.nP w.ctorsAs w.env₁
  have h3 := consBlockRecsT_noThm envC.find? (·.constsResolve envC) w.p₁ 0 w.out envC
  have h4 := blockTablesRunJ_noThm hw.tables_ok
  exact h1.trans (h2.trans (h3.trans h4))

private theorem thmTyped_declRunJ_uniform {md : Mode} {env env₂ : Env md} {d : Declaration md}
    (hTT : ThmTyped env)
    (h : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Ix.Kernel.Rules.Red env) env d env₂) :
    ThmTyped env₂ := by
  cases d with
  | indDecl block nP =>
    simp only [DeclRunJ] at h
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at h
      exact thmTyped_step_noThm (basisRun_envExt h) hTT (basis_newSat_noThm h)
    | none =>
      rw [hpin] at h
      exact thmTyped_step_noThm h.envExt hTT (declUniformRunJ_newSat_noThm h)
  | defnDecl cv value hint => exact thmTyped_declRunJ (d := .defnDecl cv value hint) hTT h
  | thmDecl cv value => exact thmTyped_declRunJ (d := .thmDecl cv value) hTT h
  | opaqueDecl cv value => exact thmTyped_declRunJ (d := .opaqueDecl cv value) hTT h
  | axiomDecl cv => exact thmTyped_declRunJ (d := .axiomDecl cv) hTT h
  | basisDecl kind => exact thmTyped_declRunJ (d := .basisDecl kind) hTT h
  | quotDecl k cv =>
    cases k with
    | type => exact thmTyped_declRunJ (d := .quotDecl .type cv) hTT h
    | ctor => exact thmTyped_declRunJ (d := .quotDecl .ctor cv) hTT h
    | lift => exact thmTyped_declRunJ (d := .quotDecl .lift cv) hTT h
    | ind => exact thmTyped_declRunJ (d := .quotDecl .ind cv) hTT h
    | sound => exact thmTyped_declRunJ (d := .quotDecl .sound cv) hTT h

/-- Single-declaration preservation of `ThmTyped` for `checkDeclTrieFinal`. -/
theorem checkDeclTrieFinal_thmTyped {V : Type w} [SetTheory V] {md : Mode}
    {ctx ctx' : FinalEnv md} (hinv : FinalTrieInv ctx.trie)
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {limit limit' : Nat} {env env' : Env md} {d : Declaration md}
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hrc : RecCtorsResolved env)
    (hprim : PrimEnableValid ctx.prim env)
    (h0 : EnvModelTU V .verified env) (hTT : ThmTyped env)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ThmTyped env' := by
  obtain ⟨⟨u, _⟩, _⟩ := h0
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step rulesPack_rulesJ hinv hag hnla hcaps u.mp.base2.wf hrc
      u.mp.toEnvFacts.nat_op_guard hprim h
  rcases hstep with rfl | hrun
  · exact hTT
  · exact thmTyped_declRunJ_uniform hTT hrun

/-- Loop preservation of `EnvAgree`, `FinalEnvAgree`, `RecCtorsResolved`, `PrimEnableValid`,
`EnvModelTU`, and `ThmTyped` across `checkDeclsTrieFinalLoop`. -/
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
      EnvModelTU V .verified env →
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
      EnvModelTU V .verified env' ∧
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
        checkDeclTrieFinal_envModelTU hinv hag hnlaLim0 hcaps hrc hprim h0 hd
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
    (h0 : EnvModelTU V .verified env₀)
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
      exact ⟨hfa', hfindEq, hrc', hprim', hm'.toT, hTT'⟩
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
      exact checkDeclsTrieFinalFromWithFinal_full V EnvModelTU.empty ThmTyped.empty hchk

/-! ## Section 5: Semantic Soundness for `checkEvalEnvPair` and `verifyEvalStore` -/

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

/-- info: 'IxCCAiur.IxVM.EvalSound.verifyEvalStore_selfContained_sound_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms verifyEvalStore_selfContained_sound_semantic

/-- info: 'IxCCAiur.IxVM.EvalSound.verifyEvalStore_selfContained_model_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms verifyEvalStore_selfContained_model_eq

/-- info: 'IxCCAiur.IxVM.EvalSound.verifyEvalStore_selfContained_groundedEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms verifyEvalStore_selfContained_groundedEval

/-! ## Section 6: Shared Step-Driver `Eval` Equivalence & Soundness (`W1 S8-a`) -/

/-- `ClaimVerify.evalNfFuel` is invariant under `FinalEnvCapsEquiv`. -/
theorem evalNfFuel_capsEquiv {ctx₁ ctx₂ : FinalEnv .anon}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) :
    ∀ (fuel d : Nat) (e : Expr .anon),
      ClaimVerify.evalNfFuel ctx₁ fuel d e = ClaimVerify.evalNfFuel ctx₂ fuel d e
  | 0, _, _ => rfl
  | fuel + 1, d, e => by
    unfold ClaimVerify.evalNfFuel
    rw [whnfFinal_capsEquiv h]
    cases whnfFinal ClaimVerify.claimKernelFuel ctx₂ d e with
    | error _ => rfl
    | ok w =>
      cases w with
      | lam t b m =>
        dsimp only
        rw [evalNfFuel_capsEquiv h fuel d t,
          evalNfFuel_capsEquiv h fuel (Nat.succ d) (instantiate1FO b (.fvar d t))]
      | forallE t b m =>
        dsimp only
        rw [evalNfFuel_capsEquiv h fuel d t,
          evalNfFuel_capsEquiv h fuel (Nat.succ d) (instantiate1FO b (.fvar d t))]
      | app f a =>
        dsimp only
        rw [evalNfFuel_capsEquiv h fuel d f, evalNfFuel_capsEquiv h fuel d a]
      | proj s i x =>
        dsimp only
        rw [evalNfFuel_capsEquiv h fuel d x]
      | bvar _ | fvar _ _ | sort _ | const _ _ | letE _ _ _ _ | lit _ => rfl

/-- `ClaimVerify.checkEvalEnvPair` is invariant under `FinalEnvCapsEquiv`. -/
theorem checkEvalEnvPair_capsEquiv {ctx₁ ctx₂ : FinalEnv .anon}
    (h : FinalEnvCapsEquiv ctx₁ ctx₂) (kIn kOut : Key .anon) :
    ClaimVerify.checkEvalEnvPair ctx₁ kIn kOut = ClaimVerify.checkEvalEnvPair ctx₂ kIn kOut := by
  unfold ClaimVerify.checkEvalEnvPair
  rw [h.trie]
  cases ClaimVerify.evalInputConst? (finalFind? ctx₂.trie kIn) with
  | none => rfl
  | some pIn =>
    cases ClaimVerify.evalOutputConst? (finalFind? ctx₂.trie kOut) with
    | none => rfl
    | some pOut =>
      dsimp only
      rw [evalNfFuel_capsEquiv h]

/-- Full `EvalSound` package for a single-step `runSteps PrimEnable.none` run
(directly mirroring `runCertifiedKernelTrie_full` via `W1 S8-a`). -/
theorem runSteps_owned_full (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {planned : List (ConstantInfo .anon)}
    {ds : List (Declaration .anon)} {ctx : FinalEnv .anon} {env : Env .anon}
    (h : ClaimVerify.runSteps PrimEnable.none ev planned [.owned ds pre] = some (ctx, env)) :
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    RecCtorsResolved env ∧
    PrimEnableValid ctx.prim env ∧
    EnvModelT V .verified env ∧
    ThmTyped env := by
  have hce := runStepsFrom_capsEquiv
    (FinalEnvCapsEquiv.mkFinalEnv_mkFinalEnvWithPrim_none (mkFinalTrie planned) 0)
    ev planned [.owned ds pre]
  unfold ClaimVerify.runSteps at h
  rw [h] at hce
  cases h0 : ClaimVerify.runStepsFrom (mkFinalEnv (mkFinalTrie planned) 0) ev planned [.owned ds pre] with
  | none => rw [h0] at hce; exact False.elim hce
  | some p0 =>
    obtain ⟨ctx₀, env₀⟩ := p0
    rw [h0] at hce
    obtain ⟨hEq, hEnvEq⟩ := hce
    subst hEnvEq
    have hchk : checkDeclsTrieFinalWithFinal ClaimVerify.claimKernelFuel pre ev planned ds =
        .ok (ctx₀, env₀) := by
      unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal
      dsimp only
      have htriEq : mkFinalTrieFrom (md := .anon) Env.empty planned = mkFinalTrie planned := rfl
      have hlenEmpty : (Env.empty (md := .anon)).consts.length = 0 := rfl
      have hcEmpty : (Env.empty (md := .anon)).consts = [] := rfl
      rw [htriEq, hlenEmpty, hcEmpty]
      simp only [addedRecCtorsOkIdx, listHasNatOpRoleFO, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      unfold ClaimVerify.runStepsFrom ClaimVerify.execInterleavedFinalLoop at h0
      dsimp only at h0
      cases hl : checkDeclsTrieFinalLoop ClaimVerify.claimKernelFuel pre ev
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
      | error _ => rw [hl] at h0; exact nomatch h0
      | ok s1 =>
        obtain ⟨c1, l1, e1⟩ := s1
        rw [hl] at h0; dsimp only [ClaimVerify.execInterleavedFinalLoop] at h0
        have hctxEq : mkFinalEnvWith true (mkFinalTrie planned) 0 = mkFinalEnv (mkFinalTrie planned) 0 := rfl
        rw [hctxEq, hl]; dsimp only
        cases hbeq : Nat.beq l1 planned.length with
        | false => rw [hbeq] at h0; exact nomatch h0
        | true =>
          rw [hbeq] at h0; simp only [↓reduceIte]
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h0)
          rfl
    obtain ⟨hfa0, hfind0, hrc0, hprim0, hEnv0, hTT0⟩ :=
      checkDeclsTrieFinalFromWithFinal_full V EnvModelTU.empty ThmTyped.empty hchk
    exact ⟨hEq.finalEnvAgree hfa0, fun k => hEq.trie ▸ hfind0 k, hrc0,
      hEq.prim ▸ hprim0, hEnv0, hTT0⟩

/-- info: 'IxCCAiur.IxVM.EvalSound.evalNfFuel_capsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms evalNfFuel_capsEquiv

/-- info: 'IxCCAiur.IxVM.EvalSound.checkEvalEnvPair_capsEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checkEvalEnvPair_capsEquiv

/-- info: 'IxCCAiur.IxVM.EvalSound.runSteps_owned_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms runSteps_owned_full

end IxCCAiur.IxVM.EvalSound
