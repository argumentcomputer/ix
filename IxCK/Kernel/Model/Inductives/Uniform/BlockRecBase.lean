module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockChecked
public import IxCK.Kernel.Model.Inductives.Uniform.RecLeaf
public import IxCK.Kernel.Model.Inductives.Uniform.PosContKit
public import IxCK.Kernel.Model.JudgeRulesCore
public import IxCK.Kernel.Verify.EnvGuards
public import IxCK.Kernel.Verify.Close
import IxCK.Kernel.Model.Inductives.StructTele
import IxCK.Kernel.Model.IndPinGrade
import IxCK.Kernel.Model.Inductives.StructRead
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Annot.BitLemmas
import IxCK.Kernel.Model.Annot.BitShift
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Model.CtxOkKit
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Leaves
import IxCK.Kernel.Rules.Inversion
import IxCK.Kernel.Model.Rules.IotaSoundKit
import IxCK.Kernel.Model.Iota

@[expose] public section

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam BinderMeta
  ConstantInfo ConstantVal IndCaps RecRule ProjTable EnvExt EtaFamiliesClosed
  ClassGen ClassSlot ClassCtor ClassField TargetMajor openPisAtFvars)

universe w
/-! ## Section 1: `EtaFamiliesClosed` preservation across Stage-3 recursors -/

section EtaClosed

variable {md : Mode}

private theorem etaFamiliesClosed_consRecs :
    ∀ (recs : List (UniformRecSpec md)) (env : Env md),
      EtaFamiliesClosed env →
      (recs.map (·.cv.name)).Nodup →
      (∀ r ∈ recs, env.find? r.cv.name = none) →
      EtaFamiliesClosed (consRecs recs env)
  | [], _, hE, _, _ => hE
  | r :: rest, env, hE, hnd, hfr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? (UniformBlockSpec.recInfo r).name = none := hfr r (.head _)
    have hE1 : EtaFamiliesClosed ⟨UniformBlockSpec.recInfo r :: env.consts⟩ :=
      EtaFamiliesClosed.cons_nonind hE hfr0 fun _ _ heq _ => nomatch heq
    refine etaFamiliesClosed_consRecs rest ⟨UniformBlockSpec.recInfo r :: env.consts⟩ hE1 hnd.2 ?_
    intro r' hr'
    rw [Ix.Kernel.Env.find?_cons]
    split
    · next heq =>
      change r.cv.name = r'.cv.name at heq
      exact absurd (heq ▸ List.mem_map_of_mem hr') hnd.1
    · exact hfr r' (.tail _ hr')

/-- Installing checked Stage-3 recursors preserves `EtaFamiliesClosed`. -/
theorem etaFamiliesClosed_recs_checked
    {env env₂ : Env md} {spec : UniformBlockSpec md} {rw : UniformRecsWitness md}
    (hE : Ix.Kernel.EtaFamiliesClosed env)
    (h : UniformRecsProof (rulesJW (md := md)) env spec env₂ rw) :
    Ix.Kernel.EtaFamiliesClosed env₂ := by
  rw [h.env_eq]
  exact etaFamiliesClosed_consRecs spec.recs env hE h.recs_nodup h.recs_fresh

end EtaClosed

/-! ## Section 2: `ExprEqPW`, telescope readings, and environment transport helpers -/

section SyntaxAndDenote

variable {md : Mode}

theorem ExprEqPW.trans {e₁ e₂ e₃ : Expr md}
    (h1 : ExprEqPW e₁ e₂) (h2 : ExprEqPW e₂ e₃) : ExprEqPW e₁ e₃ := by
  induction e₁ generalizing e₂ e₃ with
  | bvar _ =>
    cases e₂ with
    | bvar _ => cases e₃ with | bvar _ => exact Eq.trans h1 h2 | _ => exact False.elim h2
    | _ => exact False.elim h1
  | fvar _ _ =>
    cases e₂ with
    | fvar _ _ => cases e₃ with | fvar _ _ => exact Eq.trans h1 h2 | _ => exact False.elim h2
    | _ => exact False.elim h1
  | sort _ =>
    cases e₂ with
    | sort _ => cases e₃ with | sort _ => exact fun φ => Eq.trans (h1 φ) (h2 φ) | _ => exact False.elim h2
    | _ => exact False.elim h1
  | const _ _ =>
    cases e₂ with
    | const _ _ =>
      cases e₃ with
      | const _ _ =>
        exact ⟨Eq.trans h1.1 h2.1, Eq.trans h1.2.1 h2.2.1, fun φ => Eq.trans (h1.2.2 φ) (h2.2.2 φ)⟩
      | _ => exact False.elim h2
    | _ => exact False.elim h1
  | app _ _ ihf iha =>
    cases e₂ with
    | app _ _ =>
      cases e₃ with
      | app _ _ => exact ⟨ihf h1.1 h2.1, iha h1.2 h2.2⟩
      | _ => exact False.elim h2
    | _ => exact False.elim h1
  | lam _ _ _ iht ihb =>
    cases e₂ with
    | lam _ _ _ =>
      cases e₃ with
      | lam _ _ _ =>
        exact ⟨iht h1.1 h2.1, ihb h1.2.1 h2.2.1, fun φ => Eq.trans (h1.2.2 φ) (h2.2.2 φ)⟩
      | _ => exact False.elim h2
    | _ => exact False.elim h1
  | forallE _ _ _ iht ihb =>
    cases e₂ with
    | forallE _ _ _ =>
      cases e₃ with
      | forallE _ _ _ =>
        exact ⟨iht h1.1 h2.1, ihb h1.2.1 h2.2.1, fun φ => Eq.trans (h1.2.2 φ) (h2.2.2 φ)⟩
      | _ => exact False.elim h2
    | _ => exact False.elim h1
  | letE _ _ _ _ iht ihv ihb =>
    cases e₂ with
    | letE _ _ _ _ =>
      cases e₃ with
      | letE _ _ _ _ => exact ⟨iht h1.1 h2.1, ihv h1.2.1 h2.2.1, ihb h1.2.2 h2.2.2⟩
      | _ => exact False.elim h2
    | _ => exact False.elim h1
  | lit _ =>
    cases e₂ with
    | lit _ => cases e₃ with | lit _ => exact Eq.trans h1 h2 | _ => exact False.elim h2
    | _ => exact False.elim h1
  | proj _ _ _ ihe =>
    cases e₂ with
    | proj _ _ _ =>
      cases e₃ with
      | proj _ _ _ => exact ⟨Eq.trans h1.1 h2.1, Eq.trans h1.2.1 h2.2.1, ihe h1.2.2 h2.2.2⟩
      | _ => exact False.elim h2
    | _ => exact False.elim h1

theorem ExprEqPW.sizeB_eq {e₁ e₂ : Expr md} (h : ExprEqPW e₁ e₂) : e₁.sizeB = e₂.sizeB := by
  induction e₁ generalizing e₂ with
  | bvar _ => cases e₂ <;> first | exact False.elim h | rfl
  | fvar _ _ => cases e₂ <;> first | exact False.elim h | rfl
  | sort _ => cases e₂ <;> first | exact False.elim h | rfl
  | const _ _ => cases e₂ <;> first | exact False.elim h | rfl
  | lit _ => cases e₂ <;> first | exact False.elim h | rfl
  | app f a ihf iha =>
    cases e₂ with
    | app f' a' => simp [Expr.sizeB, ihf h.1, iha h.2]
    | _ => exact False.elim h
  | lam t b _ iht ihb =>
    cases e₂ with
    | lam t' b' _ => simp [Expr.sizeB, iht h.1, ihb h.2.1]
    | _ => exact False.elim h
  | forallE t b _ iht ihb =>
    cases e₂ with
    | forallE t' b' _ => simp [Expr.sizeB, iht h.1, ihb h.2.1]
    | _ => exact False.elim h
  | letE t v b _ iht ihv ihb =>
    cases e₂ with
    | letE t' v' b' _ => simp [Expr.sizeB, iht h.1, ihv h.2.1, ihb h.2.2]
    | _ => exact False.elim h
  | proj _ _ e ihe =>
    cases e₂ with
    | proj _ _ e' => simp [Expr.sizeB, ihe h.2.2]
    | _ => exact False.elim h

theorem ExprEqPW.instantiate1 {e₁ e₂ a₁ a₂ : Expr md} (he : ExprEqPW e₁ e₂)
    (ha : ExprEqPW a₁ a₂) : ∀ k : Nat, ExprEqPW (e₁.instantiate1 a₁ k) (e₂.instantiate1 a₂ k) := by
  induction e₁ generalizing e₂ with
  | bvar i =>
    intro k
    cases e₂ with
    | bvar j =>
      obtain rfl : i = j := he
      simp only [Expr.instantiate1]
      split
      · exact ha
      · split <;> rfl
    | _ => exact False.elim he
  | fvar i _ =>
    intro _
    cases e₂ with
    | fvar j _ => exact he
    | _ => exact False.elim he
  | sort _ =>
    intro _
    cases e₂ with
    | sort _ => exact he
    | _ => exact False.elim he
  | const _ _ =>
    intro _
    cases e₂ with
    | const _ _ => exact he
    | _ => exact False.elim he
  | lit _ =>
    intro _
    cases e₂ with
    | lit _ => exact he
    | _ => exact False.elim he
  | app f a ihf iha =>
    intro k
    cases e₂ with
    | app f' a' => exact ⟨ihf he.1 k, iha he.2 k⟩
    | _ => exact False.elim he
  | lam t b _ iht ihb =>
    intro k
    cases e₂ with
    | lam t' b' _ => exact ⟨iht he.1 k, ihb he.2.1 (k + 1), he.2.2⟩
    | _ => exact False.elim he
  | forallE t b _ iht ihb =>
    intro k
    cases e₂ with
    | forallE t' b' _ => exact ⟨iht he.1 k, ihb he.2.1 (k + 1), he.2.2⟩
    | _ => exact False.elim he
  | letE t v b _ iht ihv ihb =>
    intro k
    cases e₂ with
    | letE t' v' b' _ => exact ⟨iht he.1 k, ihv he.2.1 k, ihb he.2.2 (k + 1)⟩
    | _ => exact False.elim he
  | proj _ _ e ihe =>
    intro k
    cases e₂ with
    | proj _ _ e' => exact ⟨he.1, he.2.1, ihe he.2.2 k⟩
    | _ => exact False.elim he

theorem ExprEqPW.abstract1 (idx : Nat) {e₁ e₂ : Expr md} (he : ExprEqPW e₁ e₂) :
    ∀ k : Nat, ExprEqPW (e₁.abstract1 idx k) (e₂.abstract1 idx k) := by
  induction e₁ generalizing e₂ with
  | bvar i =>
    intro _
    cases e₂ with
    | bvar j => exact he
    | _ => exact False.elim he
  | fvar i _ =>
    intro k
    cases e₂ with
    | fvar j _ =>
      obtain rfl : i = j := he
      simp only [Expr.abstract1]
      split <;> rfl
    | _ => exact False.elim he
  | sort _ =>
    intro _
    cases e₂ with
    | sort _ => exact he
    | _ => exact False.elim he
  | const _ _ =>
    intro _
    cases e₂ with
    | const _ _ => exact he
    | _ => exact False.elim he
  | lit _ =>
    intro _
    cases e₂ with
    | lit _ => exact he
    | _ => exact False.elim he
  | app f a ihf iha =>
    intro k
    cases e₂ with
    | app f' a' => exact ⟨ihf he.1 k, iha he.2 k⟩
    | _ => exact False.elim he
  | lam t b _ iht ihb =>
    intro k
    cases e₂ with
    | lam t' b' _ => exact ⟨iht he.1 k, ihb he.2.1 (k + 1), he.2.2⟩
    | _ => exact False.elim he
  | forallE t b _ iht ihb =>
    intro k
    cases e₂ with
    | forallE t' b' _ => exact ⟨iht he.1 k, ihb he.2.1 (k + 1), he.2.2⟩
    | _ => exact False.elim he
  | letE t v b _ iht ihv ihb =>
    intro k
    cases e₂ with
    | letE t' v' b' _ => exact ⟨iht he.1 k, ihv he.2.1 k, ihb he.2.2 (k + 1)⟩
    | _ => exact False.elim he
  | proj _ _ e ihe =>
    intro k
    cases e₂ with
    | proj _ _ e' => exact ⟨he.1, he.2.1, ihe he.2.2 k⟩
    | _ => exact False.elim he

theorem ExprEqPW.exprMemberFree (names : List (Key md)) {e₁ e₂ : Expr md} (he : ExprEqPW e₁ e₂) :
    Ix.Kernel.Model.Uniform.exprMemberFree names e₁ = Ix.Kernel.Model.Uniform.exprMemberFree names e₂ := by
  induction e₁ generalizing e₂ with
  | bvar _ => cases e₂ <;> first | exact False.elim he | rfl
  | fvar _ _ => cases e₂ <;> first | exact False.elim he | rfl
  | sort _ => cases e₂ <;> first | exact False.elim he | rfl
  | lit _ => cases e₂ <;> first | exact False.elim he | rfl
  | const n _ =>
    cases e₂ with
    | const n' _ => obtain ⟨rfl, -, -⟩ := he; rfl
    | _ => exact False.elim he
  | app f a ihf iha =>
    cases e₂ with
    | app f' a' =>
      change (Ix.Kernel.Model.Uniform.exprMemberFree names f && Ix.Kernel.Model.Uniform.exprMemberFree names a) =
        (Ix.Kernel.Model.Uniform.exprMemberFree names f' && Ix.Kernel.Model.Uniform.exprMemberFree names a')
      rw [ihf he.1, iha he.2]
    | _ => exact False.elim he
  | lam t b _ iht ihb =>
    cases e₂ with
    | lam t' b' _ =>
      change (Ix.Kernel.Model.Uniform.exprMemberFree names t && Ix.Kernel.Model.Uniform.exprMemberFree names b) =
        (Ix.Kernel.Model.Uniform.exprMemberFree names t' && Ix.Kernel.Model.Uniform.exprMemberFree names b')
      rw [iht he.1, ihb he.2.1]
    | _ => exact False.elim he
  | forallE t b _ iht ihb =>
    cases e₂ with
    | forallE t' b' _ =>
      change (Ix.Kernel.Model.Uniform.exprMemberFree names t && Ix.Kernel.Model.Uniform.exprMemberFree names b) =
        (Ix.Kernel.Model.Uniform.exprMemberFree names t' && Ix.Kernel.Model.Uniform.exprMemberFree names b')
      rw [iht he.1, ihb he.2.1]
    | _ => exact False.elim he
  | letE t v b _ iht ihv ihb =>
    cases e₂ with
    | letE t' v' b' _ =>
      change (Ix.Kernel.Model.Uniform.exprMemberFree names t && Ix.Kernel.Model.Uniform.exprMemberFree names v && Ix.Kernel.Model.Uniform.exprMemberFree names b) =
        (Ix.Kernel.Model.Uniform.exprMemberFree names t' && Ix.Kernel.Model.Uniform.exprMemberFree names v' && Ix.Kernel.Model.Uniform.exprMemberFree names b')
      rw [iht he.1, ihv he.2.1, ihb he.2.2]
    | _ => exact False.elim he
  | proj s _ e ihe =>
    cases e₂ with
    | proj s' _ e' =>
      obtain ⟨rfl, -, hx⟩ := he
      change (!names.contains s && Ix.Kernel.Model.Uniform.exprMemberFree names e) =
        (!names.contains s && Ix.Kernel.Model.Uniform.exprMemberFree names e')
      rw [ihe hx]
    | _ => exact False.elim he

theorem ExprEqPW.exprNoFvarIn (lo hi : Nat) {e₁ e₂ : Expr md} (he : ExprEqPW e₁ e₂) :
    Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi e₁ = Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi e₂ := by
  induction e₁ generalizing e₂ with
  | bvar _ => cases e₂ <;> first | exact False.elim he | rfl
  | fvar i _ =>
    cases e₂ with
    | fvar j _ => obtain rfl : i = j := he; rfl
    | _ => exact False.elim he
  | sort _ => cases e₂ <;> first | exact False.elim he | rfl
  | const _ _ => cases e₂ <;> first | exact False.elim he | rfl
  | lit _ => cases e₂ <;> first | exact False.elim he | rfl
  | app f a ihf iha =>
    cases e₂ with
    | app f' a' =>
      change (Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi f && Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi a) =
        (Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi f' && Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi a')
      rw [ihf he.1, iha he.2]
    | _ => exact False.elim he
  | lam t b _ iht ihb =>
    cases e₂ with
    | lam t' b' _ =>
      change (Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi t && Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi b) =
        (Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi t' && Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi b')
      rw [iht he.1, ihb he.2.1]
    | _ => exact False.elim he
  | forallE t b _ iht ihb =>
    cases e₂ with
    | forallE t' b' _ =>
      change (Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi t && Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi b) =
        (Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi t' && Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi b')
      rw [iht he.1, ihb he.2.1]
    | _ => exact False.elim he
  | letE t v b _ iht ihv ihb =>
    cases e₂ with
    | letE t' v' b' _ =>
      change (Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi t && Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi v && Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi b) =
        (Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi t' && Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi v' && Ix.Kernel.Model.Uniform.exprNoFvarIn lo hi b')
      rw [iht he.1, ihv he.2.1, ihb he.2.2]
    | _ => exact False.elim he
  | proj _ _ e ihe =>
    cases e₂ with
    | proj _ _ e' => exact ihe (e₂ := e') he.2.2
    | _ => exact False.elim he

theorem ExprEqPW.letFree {e₁ e₂ : Expr md} (he : ExprEqPW e₁ e₂) :
    Ix.Kernel.Semantics.letFree e₁ = Ix.Kernel.Semantics.letFree e₂ := by
  induction e₁ generalizing e₂ with
  | bvar _ => cases e₂ <;> first | exact False.elim he | rfl
  | fvar _ _ => cases e₂ <;> first | exact False.elim he | rfl
  | sort _ => cases e₂ <;> first | exact False.elim he | rfl
  | const _ _ => cases e₂ <;> first | exact False.elim he | rfl
  | lit _ => cases e₂ <;> first | exact False.elim he | rfl
  | app f a ihf iha =>
    cases e₂ with
    | app f' a' =>
      change (Ix.Kernel.Semantics.letFree f && Ix.Kernel.Semantics.letFree a) =
        (Ix.Kernel.Semantics.letFree f' && Ix.Kernel.Semantics.letFree a')
      rw [ihf he.1, iha he.2]
    | _ => exact False.elim he
  | lam t b _ iht ihb =>
    cases e₂ with
    | lam t' b' _ =>
      change (Ix.Kernel.Semantics.letFree t && Ix.Kernel.Semantics.letFree b) =
        (Ix.Kernel.Semantics.letFree t' && Ix.Kernel.Semantics.letFree b')
      rw [iht he.1, ihb he.2.1]
    | _ => exact False.elim he
  | forallE t b _ iht ihb =>
    cases e₂ with
    | forallE t' b' _ =>
      change (Ix.Kernel.Semantics.letFree t && Ix.Kernel.Semantics.letFree b) =
        (Ix.Kernel.Semantics.letFree t' && Ix.Kernel.Semantics.letFree b')
      rw [iht he.1, ihb he.2.1]
    | _ => exact False.elim he
  | letE _ _ _ _ =>
    cases e₂ with
    | letE _ _ _ _ => rfl
    | _ => exact False.elim he
  | proj _ _ e ihe =>
    cases e₂ with
    | proj _ _ e' => exact ihe (e₂ := e') he.2.2
    | _ => exact False.elim he

/-- Abstracting `idx` and re-instantiating with `.fvar idx ty` preserves `ExprEqPW`
without any `fvarConsistent` side condition (crucial for `ClassGen.slotVar` / `motVar`). -/
theorem exprEqPW_instantiate1_abstract1 (idx : Nat) (ty : Expr md) :
    ∀ (e : Expr md) (k : Nat), e.looseBVarsBounded k = true →
      ExprEqPW ((e.abstract1 idx k).instantiate1 (.fvar idx ty) k) e := by
  intro e
  induction e with
  | bvar i =>
    intro k hb
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [Expr.abstract1, Expr.instantiate1]
    have hne : ¬ (i = k) := by omega
    have hgt : ¬ (i > k) := by omega
    simp [hne, hgt, ExprEqPW]
  | fvar j ty' =>
    intro k _
    simp only [Expr.abstract1]
    by_cases hji : j = idx
    · subst hji
      simp [ExprEqPW]
    · simp [hji, ExprEqPW]
  | sort _ => intro _ _; exact fun _ => rfl
  | const _ _ => intro _ _; exact ⟨rfl, rfl, fun _ => rfl⟩
  | lit _ => intro _ _; rfl
  | app f a ihf iha =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    exact ⟨ihf k hb.1, iha k hb.2⟩
  | lam t b _ iht ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    exact ⟨iht k hb.1, ihb (k + 1) hb.2, fun _ => rfl⟩
  | forallE t b _ iht ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    exact ⟨iht k hb.1, ihb (k + 1) hb.2, fun _ => rfl⟩
  | letE t v b _ iht ihv ihb =>
    intro k hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    exact ⟨iht k hb.1.1, ihv k hb.1.2, ihb (k + 1) hb.2⟩
  | proj _ _ e ihe =>
    intro k hb
    exact ⟨rfl, rfl, ihe k hb⟩

private theorem substFn_eq_of_map_eval (φ : LevelParam → Nat) :
    ∀ (ks : List LevelParam) {us vs : List Level},
      us.length = vs.length →
      us.map (Level.eval φ) = vs.map (Level.eval φ) →
      Level.substFn φ ks us = Level.substFn φ ks vs
  | [], _, _, _, _ => rfl
  | _ :: _, [], [], _, _ => rfl
  | _ :: _, [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, [], hlen, _ => by simp at hlen
  | _ :: ks, u :: us, v :: vs, hlen, hev => by
    simp only [List.map_cons, List.cons.injEq] at hev
    funext p
    simp only [Level.substFn, hev.1, substFn_eq_of_map_eval φ ks (by simpa using hlen) hev.2]

private theorem denoteMeta_of_exprEqPW_aux {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} :
    ∀ (n : Nat) (e₁ e₂ : Expr md), e₁.sizeB < n → ExprEqPW e₁ e₂ →
      ∀ (d : Nat), denoteMeta acval env φ d e₁ = denoteMeta acval env φ d e₂
  | 0, _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | n + 1, e₁, e₂, hlt, he, d => by
    cases e₁ with
    | bvar i =>
      cases e₂ with
      | bvar j => obtain rfl : i = j := he; rfl
      | _ => exact False.elim he
    | fvar i ty₁ =>
      cases e₂ with
      | fvar j ty₂ =>
        obtain rfl : i = j := he
        simp [denoteMeta_fvar]
      | _ => exact False.elim he
    | sort u =>
      cases e₂ with
      | sort v => simp [denoteMeta_sort, he φ]
      | _ => exact False.elim he
    | const c₁ us₁ =>
      cases e₂ with
      | const c₂ us₂ =>
        obtain ⟨rfl, hlen, hev⟩ := he
        simp only [denoteMeta]
        cases hf : env.find? c₁ with
        | none => rfl
        | some ci =>
          simp only [hlen]
          rw [substFn_eq_of_map_eval φ ci.toConstantVal.levelParams hlen (hev φ)]
      | _ => exact False.elim he
    | lit l₁ =>
      cases e₂ with
      | lit l₂ => obtain rfl : l₁ = l₂ := he; rfl
      | _ => exact False.elim he
    | app f₁ a₁ =>
      cases e₂ with
      | app f₂ a₂ =>
        simp only [Expr.sizeB] at hlt
        simp only [denoteMeta_app,
          denoteMeta_of_exprEqPW_aux n f₁ f₂ (by omega) he.1 d,
          denoteMeta_of_exprEqPW_aux n a₁ a₂ (by omega) he.2 d]
      | _ => exact False.elim he
    | lam t₁ b₁ m₁ =>
      cases e₂ with
      | lam t₂ b₂ m₂ =>
        simp only [Expr.sizeB] at hlt
        have ht := denoteMeta_of_exprEqPW_aux (acval := acval) (env := env) (φ := φ)
          n t₁ t₂ (by omega) he.1 d
        have hbi : ExprEqPW (b₁.instantiate1 (.fvar d t₁) 0) (b₂.instantiate1 (.fvar d t₂) 0) :=
          he.2.1.instantiate1 (show ExprEqPW (.fvar d t₁) (.fvar d t₂) from rfl) 0
        have hsz : (b₁.instantiate1 (.fvar d t₁) 0).sizeB < n := by
          rw [Expr.sizeB_instantiate1 (.fvar d t₁) rfl]; omega
        have hb := denoteMeta_of_exprEqPW_aux (acval := acval) (env := env) (φ := φ)
          n _ _ hsz hbi (d + 1)
        simp only [denoteMeta_lam, ht, hb, he.2.2 φ]
      | _ => exact False.elim he
    | forallE t₁ b₁ m₁ =>
      cases e₂ with
      | forallE t₂ b₂ m₂ =>
        simp only [Expr.sizeB] at hlt
        have ht := denoteMeta_of_exprEqPW_aux (acval := acval) (env := env) (φ := φ)
          n t₁ t₂ (by omega) he.1 d
        have hbi : ExprEqPW (b₁.instantiate1 (.fvar d t₁) 0) (b₂.instantiate1 (.fvar d t₂) 0) :=
          he.2.1.instantiate1 (show ExprEqPW (.fvar d t₁) (.fvar d t₂) from rfl) 0
        have hsz : (b₁.instantiate1 (.fvar d t₁) 0).sizeB < n := by
          rw [Expr.sizeB_instantiate1 (.fvar d t₁) rfl]; omega
        have hb := denoteMeta_of_exprEqPW_aux (acval := acval) (env := env) (φ := φ)
          n _ _ hsz hbi (d + 1)
        simp only [denoteMeta_forallE, ht, hb, he.2.2 φ]
      | _ => exact False.elim he
    | letE _ _ _ _ =>
      cases e₂ with
      | letE _ _ _ _ => simp [denoteMeta]
      | _ => exact False.elim he
    | proj s₁ i₁ x₁ =>
      cases e₂ with
      | proj s₂ i₂ x₂ =>
        obtain ⟨rfl, rfl, hx⟩ := he
        simp only [Expr.sizeB] at hlt
        simp only [denoteMeta_proj, denoteMeta_of_exprEqPW_aux n x₁ x₂ (by omega) hx d]
      | _ => exact False.elim he

/-- `ExprEqPW` strictly preserves `denoteMeta` at every level assignment and depth. -/
theorem denoteMeta_of_exprEqPW {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} {d : Nat} {e₁ e₂ : Expr md}
    (he : ExprEqPW e₁ e₂) :
    denoteMeta acval env φ d e₁ = denoteMeta acval env φ d e₂ :=
  denoteMeta_of_exprEqPW_aux (e₁.sizeB + 1) e₁ e₂ (Nat.lt_succ_self _) he d

/-- `closeTelescope` reads to `mkPisAV` when every binder domain and the body are
`looseBVarsBounded 0`. -/
theorem denoteMeta_closeTelescope {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} :
    ∀ (bs : List (Expr md × BinderMeta)) (d : Nat) (body : Expr md)
      (ds : List (Nat × Nat × AnnotTerm)) (ba : AnnotTerm),
      bs.length = ds.length →
      (∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × Nat × AnnotTerm),
        bs[i]? = some b → ds[i]? = some p →
        p.1 = 0 ∧ p.2.1 = pwBit φ b.2.pw ∧
        b.1.looseBVarsBounded 0 = true ∧
        denoteMeta acval env φ (d + i) b.1 = some p.2.2) →
      body.looseBVarsBounded 0 = true →
      denoteMeta acval env φ (d + bs.length) body = some ba →
      denoteMeta acval env φ d (Ix.Kernel.closeTelescope bs d body) = some (mkPisAV ds ba)
  | [], d, body, [], ba, _, _, _, hba => by
    simpa [Ix.Kernel.closeTelescope, mkPisAV] using hba
  | [], _, _, _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _, _, [], _, hlen, _, _, _ => by simp at hlen
  | (dom, mb) :: bs, d, body, (u, v, A) :: ds, ba, hlen, hdoms, hlb, hba => by
    obtain ⟨rfl, rfl, _, hden0⟩ := hdoms 0 (dom, mb) (u, v, A) rfl rfl
    have hlen' : bs.length = ds.length := by simpa using hlen
    have hdoms' : ∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × Nat × AnnotTerm),
        bs[i]? = some b → ds[i]? = some p →
        p.1 = 0 ∧ p.2.1 = pwBit φ b.2.pw ∧
        b.1.looseBVarsBounded 0 = true ∧
        denoteMeta acval env φ (d + 1 + i) b.1 = some p.2.2 := by
      intro i b p hb hp
      have h := hdoms (i + 1) b p (by simpa using hb) (by simpa using hp)
      rwa [show d + (i + 1) = d + 1 + i by omega] at h
    have hrest := denoteMeta_closeTelescope bs (d + 1) body ds ba hlen' hdoms' hlb
      (by rwa [show d + 1 + bs.length = d + (bs.length + 1) by omega])
    have hsubLb : (Ix.Kernel.closeTelescope bs (d + 1) body).looseBVarsBounded 0 = true := by
      have go : ∀ (xs : List (Expr md × BinderMeta)) (k : Nat) (bd : Expr md),
          (∀ (i : Nat) (b : Expr md × BinderMeta), xs[i]? = some b →
            b.1.looseBVarsBounded 0 = true) →
          bd.looseBVarsBounded 0 = true →
          (Ix.Kernel.closeTelescope xs k bd).looseBVarsBounded 0 = true := by
        intro xs
        induction xs with
        | nil => intro k bd _ h; exact h
        | cons x xs ih =>
          intro k bd hxs hbd
          simp only [Ix.Kernel.closeTelescope, Expr.looseBVarsBounded, Bool.and_eq_true]
          refine ⟨hxs 0 x rfl, Ix.Kernel.looseBVarsBounded_abstract1 _ 0 ?_⟩
          exact ih (k + 1) bd (fun i b hb => hxs (i + 1) b (by simpa using hb)) hbd
      exact go bs (d + 1) body (fun i b hb => by
        obtain ⟨p, hp⟩ : ∃ p, ds[i]? = some p :=
          ⟨_, List.getElem?_eq_getElem (by rw [← hlen']; exact (List.getElem?_eq_some_iff.mp hb).1)⟩
        exact (hdoms' i b p hb hp).2.2.1) hlb
    have hinst : denoteMeta acval env φ (d + 1)
        (((Ix.Kernel.closeTelescope bs (d + 1) body).abstract1 d 0).instantiate1 (.fvar d dom) 0) =
        denoteMeta acval env φ (d + 1) (Ix.Kernel.closeTelescope bs (d + 1) body) :=
      denoteMeta_of_exprEqPW (exprEqPW_instantiate1_abstract1 d dom _ 0 hsubLb)
    simp only [Ix.Kernel.closeTelescope, mkPisAV, denoteMeta_forallE]
    rw [show d + 0 = d from Nat.add_zero d] at hden0
    rw [hden0, hinst, hrest]
    rfl

/-- `closeLams` reads to `mkLamsAV` when every binder domain and the body are
`looseBVarsBounded 0`. -/
theorem denoteMeta_closeLams {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} :
    ∀ (bs : List (Expr md × BinderMeta)) (d : Nat) (body : Expr md)
      (ds : List (Nat × AnnotTerm)) (ba : AnnotTerm),
      bs.length = ds.length →
      (∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × AnnotTerm),
        bs[i]? = some b → ds[i]? = some p →
        p.1 = pwBit φ b.2.pw ∧
        b.1.looseBVarsBounded 0 = true ∧
        denoteMeta acval env φ (d + i) b.1 = some p.2) →
      body.looseBVarsBounded 0 = true →
      denoteMeta acval env φ (d + bs.length) body = some ba →
      denoteMeta acval env φ d (Ix.Kernel.closeLams bs d body) = some (mkLamsAV ds ba)
  | [], d, body, [], ba, _, _, _, hba => by
    simpa [Ix.Kernel.closeLams, mkLamsAV] using hba
  | [], _, _, _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _, _, [], _, hlen, _, _, _ => by simp at hlen
  | (dom, mb) :: bs, d, body, (v, A) :: ds, ba, hlen, hdoms, hlb, hba => by
    obtain ⟨rfl, _, hden0⟩ := hdoms 0 (dom, mb) (v, A) rfl rfl
    have hlen' : bs.length = ds.length := by simpa using hlen
    have hdoms' : ∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × AnnotTerm),
        bs[i]? = some b → ds[i]? = some p →
        p.1 = pwBit φ b.2.pw ∧
        b.1.looseBVarsBounded 0 = true ∧
        denoteMeta acval env φ (d + 1 + i) b.1 = some p.2 := by
      intro i b p hb hp
      have h := hdoms (i + 1) b p (by simpa using hb) (by simpa using hp)
      rwa [show d + (i + 1) = d + 1 + i by omega] at h
    have hrest := denoteMeta_closeLams bs (d + 1) body ds ba hlen' hdoms' hlb
      (by rwa [show d + 1 + bs.length = d + (bs.length + 1) by omega])
    have hsubLb : (Ix.Kernel.closeLams bs (d + 1) body).looseBVarsBounded 0 = true := by
      have go : ∀ (xs : List (Expr md × BinderMeta)) (k : Nat) (bd : Expr md),
          (∀ (i : Nat) (b : Expr md × BinderMeta), xs[i]? = some b →
            b.1.looseBVarsBounded 0 = true) →
          bd.looseBVarsBounded 0 = true →
          (Ix.Kernel.closeLams xs k bd).looseBVarsBounded 0 = true := by
        intro xs
        induction xs with
        | nil => intro k bd _ h; exact h
        | cons x xs ih =>
          intro k bd hxs hbd
          simp only [Ix.Kernel.closeLams, Expr.looseBVarsBounded, Bool.and_eq_true]
          refine ⟨hxs 0 x rfl, Ix.Kernel.looseBVarsBounded_abstract1 _ 0 ?_⟩
          exact ih (k + 1) bd (fun i b hb => hxs (i + 1) b (by simpa using hb)) hbd
      exact go bs (d + 1) body (fun i b hb => by
        obtain ⟨p, hp⟩ : ∃ p, ds[i]? = some p :=
          ⟨_, List.getElem?_eq_getElem (by rw [← hlen']; exact (List.getElem?_eq_some_iff.mp hb).1)⟩
        exact (hdoms' i b p hb hp).2.1) hlb
    have hinst : denoteMeta acval env φ (d + 1)
        (((Ix.Kernel.closeLams bs (d + 1) body).abstract1 d 0).instantiate1 (.fvar d dom) 0) =
        denoteMeta acval env φ (d + 1) (Ix.Kernel.closeLams bs (d + 1) body) :=
      denoteMeta_of_exprEqPW (exprEqPW_instantiate1_abstract1 d dom _ 0 hsubLb)
    simp only [Ix.Kernel.closeLams, mkLamsAV, denoteMeta_lam]
    rw [show d + 0 = d from Nat.add_zero d] at hden0
    rw [hden0, hinst, hrest]
    rfl

/-- `RecRuleLaw` depends on the `EnvModel` only through its `acval` field. -/
theorem RecRuleLaw.congr_acval {V : Type w} [SetTheory V] {env : Env md}
    {m₁ m₂ : EnvModel V env} (hac : m₁.acval = m₂.acval)
    {φ : LevelParam → Nat} {n : Key md} {cv : ConstantVal md} {mI rP : Nat} {rl : RecRule md}
    (h : RecRuleLaw m₁ φ n cv mI rP rl) :
    RecRuleLaw m₂ φ n cv mI rP rl := by
  unfold RecRuleLaw at h ⊢
  rw [← hac]
  exact h


end SyntaxAndDenote

/-! ## Section 3: `LfpClause` semantic bridges & alias-former `mkPisAV` inversion -/

section LfpBridges

variable {V : Type w} [SetTheory V] {md : Mode}

/-- Two elements of `interp V ρ (mkPisAV ab (.sort w))` (all nonzero bits) whose iterated `app`
agrees on every fitting spine are equal in `V`. -/
theorem eq_of_mem_mkPisAV_foldl_eq :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {w : Nat} {ρ : Nat → V} {f g : V},
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      f ∈ˢ interp V ρ (mkPisAV ab (.sort w)) →
      g ∈ˢ interp V ρ (mkPisAV ab (.sort w)) →
      (∀ is : List V, SpineFit ρ (ab.map (·.2.2)) is → is.foldl app f = is.foldl app g) →
      f = g
  | [], _, _, _, _, _, _, _, heq => heq [] trivial
  | (u, v, A) :: ab, w, ρ, f, g, hpos, hf, hg, heq => by
    have hv : v ≠ 0 := hpos (u, v, A) (.head _)
    have hpos' : ∀ d ∈ ab, d.2.1 ≠ 0 := fun d hd => hpos d (.tail _ hd)
    simp only [mkPisAV, interp_pi, piR_pos hv] at hf hg
    refine eq_of_mem_piSet_app_eq hf hg fun a ha => ?_
    exact eq_of_mem_mkPisAV_foldl_eq hpos'
      (app_mem_of_mem_piSet hf ha) (app_mem_of_mem_piSet hg ha) fun is his =>
      heq (a :: is) ⟨ha, his⟩

/-- **Exact leaf-to-hole equality**: for any recorded `LfpDatum D` in `u.lfpBlocks`,
applying the stored former leaf `acval (D.member mm) ψ` to a fitting parameter spine `as`
equals `D.holeVal ψ (consList as ρ) (D.carrier ψ (consList as ρ)) mm` in `V`. -/
theorem lfpClause_foldl_leaf_eq_holeVal {μ : CheckMode} {env : Env md}
    (u : EnvModelU V μ env) {D : LfpDatum V md} (hD : D ∈ u.lfpBlocks)
    {mm : Nat} (hmm : mm < D.k) (ψ : LevelParam → Nat) (ρ : Nat → V) (as : List V)
    (has : SpineFit ρ (D.params ψ) as) :
    as.foldl app (interp V ρ (u.mp.base2.acval (D.member mm) ψ)) =
      D.holeVal ψ (consList as ρ) (D.carrier ψ (consList as ρ)) mm := by
  obtain ⟨hL, -, hR, -⟩ := u.lfp_ok D hD
  obtain ⟨cv, caps, hf, hab⟩ := hR mm hmm
  obtain ⟨ta, ab, hta, hteq, hmap, hpos, -⟩ := hab ψ
  have hmem0 : interp V ρ (u.mp.base2.acval (D.member mm) ψ) ∈ˢ
      interp V ρ (mkPisAV ab (.sort (D.w ψ))) := by
    rw [← hteq ρ]
    have hmemC := u.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hf) ψ ta hta ρ
    have hnm : (ConstantInfo.indInfo cv caps).name = D.member mm :=
      Ix.Kernel.Semantics.Env.find?_name hf
    rwa [← hnm]
  have hlenP : as.length = (D.pars mm ψ).length := by
    rw [has.length_eq, hL.parsLen mm hmm ψ]
  have hab_split : ab = ab.take (D.pars mm ψ).length ++ ab.drop (D.pars mm ψ).length :=
    (List.take_append_drop _ _).symm
  have hmap_take : (ab.take (D.pars mm ψ).length).map (·.2.2) = D.pars mm ψ := by
    have h := congrArg (List.take (D.pars mm ψ).length) hmap
    rw [← List.map_take, List.take_left] at h
    exact h
  have hmap_drop : (ab.drop (D.pars mm ψ).length).map (·.2.2) = D.ids mm ψ := by
    have h := congrArg (List.drop (D.pars mm ψ).length) hmap
    rw [← List.map_drop, List.drop_left] at h
    exact h
  have hsatP : Sat V (D.params ψ).reverse (consList as ρ) := by
    simpa using sat_of_spineFit (Δ₀ := []) (Sat_nil V ρ) has
  have has_pars : SpineFit ρ (D.pars mm ψ) as :=
    spineFit_of_sat_reverse hlenP (hL.parsSat mm hmm ψ (consList as ρ) hsatP)
  have hmem_leaf : as.foldl app (interp V ρ (u.mp.base2.acval (D.member mm) ψ)) ∈ˢ
      interp V (consList as ρ) (mkPisAV (ab.drop (D.pars mm ψ).length) (.sort (D.w ψ))) := by
    have go : ∀ (pre suf : List (Nat × Nat × AnnotTerm)) (xs : List V) (σ : Nat → V) (f : V),
        (∀ d ∈ pre, d.2.1 ≠ 0) →
        f ∈ˢ interp V σ (mkPisAV (pre ++ suf) (.sort (D.w ψ))) →
        SpineFit σ (pre.map (·.2.2)) xs →
        xs.foldl app f ∈ˢ interp V (consList xs σ) (mkPisAV suf (.sort (D.w ψ))) := by
      intro pre
      induction pre with
      | nil =>
        intro suf xs σ f _ hf hsp
        cases xs with
        | nil => exact hf
        | cons _ _ => exact hsp.elim
      | cons d pre ih =>
        intro suf xs σ f hp hf hsp
        cases xs with
        | nil => exact hsp.elim
        | cons x xs =>
          have hv : d.2.1 ≠ 0 := hp d (.head _)
          simp only [List.cons_append, mkPisAV, interp_pi, piR_pos hv] at hf
          simp only [List.foldl_cons, consList_cons]
          exact ih suf xs (cons x σ) (app f x) (fun d' hd' => hp d' (.tail _ hd'))
            (app_mem_of_mem_piSet hf hsp.1) hsp.2
    rw [hab_split] at hmem0
    exact go (ab.take (D.pars mm ψ).length) (ab.drop (D.pars mm ψ).length) as ρ _
      (fun d hd => hpos d (List.mem_of_mem_take hd)) hmem0 (by rwa [hmap_take])
  have hpos_drop : ∀ d ∈ ab.drop (D.pars mm ψ).length, d.2.1 ≠ 0 :=
    fun d hd => hpos d (List.mem_of_mem_drop hd)
  have hmem_hole : D.holeVal ψ (consList as ρ) (D.carrier ψ (consList as ρ)) mm ∈ˢ
      interp V (consList as ρ) (mkPisAV (ab.drop (D.pars mm ψ).length) (.sort (D.w ψ))) := by
    unfold LfpDatum.holeVal
    rw [← hmap_drop]
    refine holeFam_mem_mkPisAV hpos_drop fun is his => ?_
    rw [hmap_drop] at his
    have hmmN : mm < D.N := Nat.lt_of_lt_of_le hmm hL.kN
    exact famSpace_app
      (lfpTuple_mem (D.w ψ) D.N (D.idx ψ (consList as ρ)) (D.Φ ψ (consList as ρ)) mm hmmN)
      (tupW_mem his)
  refine eq_of_mem_mkPisAV_foldl_eq hpos_drop hmem_leaf hmem_hole fun is his => ?_
  rw [hmap_drop] at his
  rw [← List.foldl_append, hL.leaf mm hmm ψ ρ as is has his, D.holeVal_app his]

/-- Every `mkPisAV ab (.sort w)` with nonzero binder bits is inhabited in `V`
(by the constant-`empty` function tower, since `empty ∈ˢ univ w`). -/
theorem mkPisAV_sort_inhabited :
    ∀ (ab : List (Nat × Nat × AnnotTerm)) (w : Nat) (ρ : Nat → V),
      (∀ d ∈ ab, d.2.1 ≠ 0) →
      ∃ f : V, f ∈ˢ interp V ρ (mkPisAV ab (.sort w)) := by
  intro ab w ρ hpos
  exact ⟨holeFam ρ (ab.map (·.2.2)) (fun _ => empty),
    holeFam_mem_mkPisAV hpos fun _ _ => empty_mem_univ w⟩

/-- Two equal inhabited `piSet`s have identical domains and pointwise-equal codomains. -/
theorem piSet_eq_inv {A₁ A₂ : V} {B₁ B₂ : V → V}
    (h : piSet A₁ B₁ = piSet A₂ B₂)
    (hne : ∃ f, f ∈ˢ piSet A₁ B₁) :
    A₁ = A₂ ∧ ∀ x, x ∈ˢ A₁ → B₁ x = B₂ x := by
  classical
  obtain ⟨f, hf₁⟩ := hne
  have hf₂ : f ∈ˢ piSet A₂ B₂ := h ▸ hf₁
  have hA : A₁ = A₂ := by
    apply ext
    intro x
    exact ⟨dom_sub_of_mem_piSet hf₂ hf₁ x, dom_sub_of_mem_piSet hf₁ hf₂ x⟩
  refine ⟨hA, fun x hx => ?_⟩
  apply ext
  intro y
  constructor
  · intro hy
    let g : V := graph (fun z => if z = x then y else app f z) A₁
    have hg₁ : g ∈ˢ piSet A₁ B₁ := by
      refine graph_mem_piSet fun z hz => ?_
      split
      · next hzx => subst hzx; exact hy
      · exact app_mem_of_mem_piSet hf₁ hz
    have hg₂ : g ∈ˢ piSet A₂ B₂ := h ▸ hg₁
    have happ := app_mem_of_mem_piSet hg₂ (hA ▸ hx)
    have hval : app g x = y := by
      dsimp only [g]
      rw [app_graph hx]
      simp
    rwa [hval] at happ
  · intro hy
    let g : V := graph (fun z => if z = x then y else app f z) A₂
    have hg₂ : g ∈ˢ piSet A₂ B₂ := by
      refine graph_mem_piSet fun z hz => ?_
      split
      · next hzx => subst hzx; exact hy
      · exact app_mem_of_mem_piSet hf₂ hz
    have hg₁ : g ∈ˢ piSet A₁ B₁ := h.symm ▸ hg₂
    have happ := app_mem_of_mem_piSet hg₁ hx
    have hval : app g x = y := by
      dsimp only [g]
      rw [app_graph (hA ▸ hx)]
      simp
    rwa [hval] at happ

/-- **Alias-former telescope inversion**: if two nonzero-bit Π-to-Sort towers have the
same length and equal interpretations at `ρ`, then they have equivalent `SpineFit`
relations at `ρ`, equal domains at every fitting prefix, and equal sorts (`w₁ = w₂`)
whenever any fitting spine exists. -/
theorem mkPisAV_sort_eq_inv :
    ∀ {ab₁ ab₂ : List (Nat × Nat × AnnotTerm)} {w₁ w₂ : Nat} {ρ : Nat → V},
      ab₁.length = ab₂.length →
      (∀ d ∈ ab₁, d.2.1 ≠ 0) →
      (∀ d ∈ ab₂, d.2.1 ≠ 0) →
      interp V ρ (mkPisAV ab₁ (.sort w₁)) = interp V ρ (mkPisAV ab₂ (.sort w₂)) →
      (∀ (xs : List V),
        (SpineFit ρ (ab₁.map (·.2.2)) xs ↔ SpineFit ρ (ab₂.map (·.2.2)) xs) ∧
        (SpineFit ρ (ab₁.map (·.2.2)) xs →
          w₁ = w₂ ∧
          ∀ (i : Nat), i < ab₁.length →
            interp V (consList (xs.take i) ρ) ((ab₁.map (·.2.2)).getD i default) =
              interp V (consList (xs.take i) ρ) ((ab₂.map (·.2.2)).getD i default)))
  | [], [], w₁, w₂, ρ, _, _, _, heq => by
    simp only [mkPisAV, interp_sort] at heq
    intro xs
    refine ⟨by cases xs <;> simp [SpineFit], fun _ => ⟨univ_inj heq, fun _ hi => nomatch hi⟩⟩
  | [], _ :: _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _ => by simp at hlen
  | (u₁, v₁, A₁) :: ab₁, (u₂, v₂, A₂) :: ab₂, w₁, w₂, ρ, hlen, hp₁, hp₂, heq => by
    have hv₁ : v₁ ≠ 0 := hp₁ (u₁, v₁, A₁) (.head _)
    have hv₂ : v₂ ≠ 0 := hp₂ (u₂, v₂, A₂) (.head _)
    have hp₁' : ∀ d ∈ ab₁, d.2.1 ≠ 0 := fun d hd => hp₁ d (.tail _ hd)
    have hp₂' : ∀ d ∈ ab₂, d.2.1 ≠ 0 := fun d hd => hp₂ d (.tail _ hd)
    have hlen' : ab₁.length = ab₂.length := by simpa using hlen
    simp only [mkPisAV, interp_pi, piR_pos hv₁, piR_pos hv₂] at heq
    have hne : ∃ f, f ∈ˢ piSet (interp V ρ A₁)
        (fun x => interp V (cons x ρ) (mkPisAV ab₁ (.sort w₁))) := by
      have h1 := mkPisAV_sort_inhabited ((u₁, v₁, A₁) :: ab₁) w₁ ρ hp₁
      simpa only [mkPisAV, interp_pi, piR_pos hv₁] using h1
    obtain ⟨hA, hB⟩ := piSet_eq_inv heq hne
    intro xs
    cases xs with
    | nil =>
      refine ⟨by simp [SpineFit], fun hsp => nomatch hsp⟩
    | cons x xs' =>
      constructor
      · simp only [List.map_cons, SpineFit]
        constructor
        · rintro ⟨hx, hsp'⟩
          exact ⟨hA ▸ hx, ((mkPisAV_sort_eq_inv hlen' hp₁' hp₂' (hB x hx) xs').1).mp hsp'⟩
        · rintro ⟨hx, hsp'⟩
          have hx₁ : x ∈ˢ interp V ρ A₁ := hA.symm ▸ hx
          exact ⟨hx₁, ((mkPisAV_sort_eq_inv hlen' hp₁' hp₂' (hB x hx₁) xs').1).mpr hsp'⟩
      · rintro ⟨hx, hsp'⟩
        obtain ⟨hw, hdoms⟩ := (mkPisAV_sort_eq_inv hlen' hp₁' hp₂' (hB x hx) xs').2 hsp'
        refine ⟨hw, fun i hi => ?_⟩
        cases i with
        | zero => simpa [consList] using hA
        | succ i' =>
          have hlt : i' < ab₁.length := by simp at hi; omega
          simpa [consList] using hdoms i' hlt

/-- Package any `LfpDatum D` at level valuation `ψ` and fixed index-tuple sets `Is`
as an `SClause V (Nat → V)` (for `NestKit`). -/
noncomputable def lfpDatumToSClause (D : LfpDatum V md) (ψ : LevelParam → Nat)
    (Is : Nat → V) : SClause V (Nat → V) where
  w := D.w ψ
  N := D.N
  Is := Is
  Φ := D.Φ ψ
  Fits := fun ρ X t c j fs => D.HFits ψ ρ X t c j fs
  inj := D.inj ψ

/-- `SClause.OkAt` for `lfpDatumToSClause` at any frame `ρ` satisfying `D.params ψ`
whose index-tuple sets agree with `Is`. -/
theorem lfpDatumToSClause_okAt {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {D : LfpDatum V md} (hL : LfpClause acval D) (ψ : LevelParam → Nat)
    {Is : Nat → V} {ρ : Nat → V}
    (hsat : Sat V (D.params ψ).reverse ρ) (hIs : D.idx ψ ρ = Is) :
    (lfpDatumToSClause D ψ Is).OkAt ρ := by
  have hmaps : MapsTuple (D.w ψ) D.N Is (D.Φ ψ ρ) := hIs ▸ hL.maps ψ ρ hsat
  obtain ⟨A, hAw, hAcc⟩ := hL.fitAcc ψ ρ hsat
  have hfib : ∀ X, InTupleSpace (D.w ψ) D.N Is X → ∀ c, c < D.N → ∀ t, t ∈ˢ Is c → ∀ x,
      x ∈ˢ app (D.Φ ψ ρ X c) t ↔ ∃ j fs, D.HFits ψ ρ X t c j fs ∧ x = D.inj ψ c j fs := by
    intro X hX c hc t ht x
    exact hL.fibre ψ ρ hsat X (hIs.symm ▸ hX) c hc t (hIs.symm ▸ ht) x
  have hmono : MonoTuple (D.w ψ) D.N Is (D.Φ ψ ρ) := by
    intro X Y hX hY hXY c hc t ht x hx
    obtain ⟨j, fs, hfit, rfl⟩ := (hfib X hX c hc t ht x).mp hx
    refine (hfib Y hY c hc t ht _).mpr ⟨j, fs, ?_, rfl⟩
    exact hAcc.mono (hIs.symm ▸ hX) (hIs.symm ▸ hY) (hIs.symm ▸ hXY) hc hfit
  have haccT : AccTuple (D.w ψ) D.N (D.idx ψ ρ) D.N (D.idx ψ ρ) (D.Φ ψ ρ) A :=
    hAcc.accTuple (hL.fibre ψ ρ hsat)
  have hclosed : ∃ L, IsClosedTuple (D.w ψ) D.N Is (D.Φ ψ ρ) L := by
    rw [← hIs]
    exact AccW.closed ⟨A, hAw, haccT⟩ (hL.maps ψ ρ hsat)
  exact ⟨hmono, hclosed, hfib⟩

end LfpBridges

/-! ## Section 4: `ClassGen` slot bijections -/

section ClassGenSlots

variable {md : Mode}

/-- Counting motives strictly before `s` in `slots` matches `ClassRead.motiveSlot`. -/
theorem motiveSlot_index_eq (slots : List (ClassSlot md)) :
    ∀ (c s : Nat),
      Ix.Kernel.ClassRead.motiveSlot ⟨slots, []⟩ c = some s →
      s < slots.length ∧
      (∃ k, slots[s]? = some (.motive k)) ∧
      ((List.range s).filter fun s' =>
        match slots.getD s' default with | .motive _ => true | _ => false).length = c := by
  let isMot : Nat → Bool := fun s' =>
    match slots[s']? with | some (.motive _) => true | _ => false
  let isMotD : Nat → Bool := fun s' =>
    match slots.getD s' default with | .motive _ => true | _ => false
  have hget : ∀ s', s' < slots.length → isMot s' = isMotD s' := by
    intro s' hs'
    simp only [isMot, isMotD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs',
      Option.getD_some]
    cases slots[s'] <;> rfl
  have hfilt : ∀ (n : Nat) (c s : Nat),
      ((List.range n).filter isMot)[c]? = some s →
      s < n ∧ isMot s = true ∧ ((List.range s).filter isMot).length = c := by
    intro n
    induction n with
    | zero => intro c s h; simp at h
    | succ n ih =>
      intro c s h
      rw [List.range_succ, List.filter_append] at h
      simp only [List.filter_cons, List.filter_nil] at h
      by_cases hn : isMot n = true
      · simp only [hn, ↓reduceIte] at h
        by_cases hc : c < ((List.range n).filter isMot).length
        · rw [List.getElem?_append_left hc] at h
          obtain ⟨hlt, hm, hlen⟩ := ih c s h
          exact ⟨by omega, hm, hlen⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hc)] at h
          have h0 : c - ((List.range n).filter isMot).length = 0 := by
            cases hsub : c - ((List.range n).filter isMot).length with
            | zero => rfl
            | succ k => rw [hsub] at h; simp at h
          rw [h0] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ⟨Nat.lt_succ_self n, hn, by omega⟩
      · have hn' : isMot n = false := Bool.eq_false_iff.mpr hn
        simp only [hn', Bool.false_eq_true, ↓reduceIte, List.append_nil] at h
        obtain ⟨hlt, hm, hlen⟩ := ih c s h
        exact ⟨by omega, hm, hlen⟩
  intro c s hms
  unfold Ix.Kernel.ClassRead.motiveSlot at hms
  obtain ⟨hlt, hm, hlen⟩ := hfilt slots.length c s hms
  have hsm : ∃ k, slots[s]? = some (.motive k) := by
    simp only [isMot] at hm
    cases hs : slots[s]? with
    | none => rw [hs] at hm; exact nomatch hm
    | some sl =>
      cases sl with
      | motive k => exact ⟨k, rfl⟩
      | minor _ _ _ => rw [hs] at hm; exact nomatch hm
  have hfeq : (List.range s).filter isMotD = (List.range s).filter isMot := by
    refine List.filter_congr fun x hx => ?_
    have hxs : x < s := List.mem_range.mp hx
    exact (hget x (Nat.lt_trans hxs hlt)).symm
  refine ⟨hlt, hsm, ?_⟩
  change ((List.range s).filter isMotD).length = c
  rw [hfeq]
  exact hlen

/-- Every class `c` with a valid `motiveSlot` maps its slot in `g.slots` back to class `c`. -/
theorem motiveSlot_roundtrip (g : ClassGen md) {c s : Nat}
    (hms : Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ c = some s) :
    s < g.slots.length ∧
    (∃ k, g.slots[s]? = some (.motive k)) ∧
    ((List.range s).filter fun s' =>
      match g.slots.getD s' default with | .motive _ => true | _ => false).length = c :=
  motiveSlot_index_eq g.slots c s hms

theorem mapM_length_of_eq_some {α β : Type _} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by
    simp only [List.mapM_nil, Pure.pure, Option.some.injEq] at h
    rw [← h]; rfl
  | _ :: xs, ys, h => by
    simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨_, _, rest, hrest, rfl⟩ := h
    simp [mapM_length_of_eq_some hrest]

private theorem nodup_map_of_inj_on {α β : Type _} {f : α → β} :
    ∀ {xs : List α}, xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_of_inj_on hnd.2 fun a ha b hb =>
      hinj a (.tail _ ha) b (.tail _ hb)⟩
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    have hxy : y = x := hinj y (.tail _ hy) x (.head _) heq
    exact hnd.1 (hxy ▸ hy)

/-- `ClassGen.prefixBinders = some pre` gives `pre.length = g.nP + g.slots.length`. -/
theorem prefixBinders_length {g : ClassGen md} {pre : List (Expr md × BinderMeta)}
    (hpre : g.prefixBinders = some pre) (hplen : g.params.length = g.nP) :
    pre.length = g.nP + g.slots.length := by
  unfold ClassGen.prefixBinders at hpre
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hpre
  obtain ⟨slotBs, hmap, rfl⟩ := hpre
  have hlen : slotBs.length = g.slots.length := by
    have h := mapM_length_of_eq_some hmap
    simpa using h
  simp [hplen, hlen]

/-- Indexing into a successful `List.mapM` over `Option`. -/
theorem mapM_getElem?_of_eq_some {α β : Type _} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ {i : Nat} {x : α}, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = some y
  | [], _, _, _, _, hx => nomatch hx
  | a :: xs, ys, hmap, i, x, hx => by
    simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff,
      Option.some.injEq] at hmap
    obtain ⟨b, hb, rest, hrest, rfl⟩ := hmap
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      exact ⟨b, rfl, hb⟩
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hx ⊢
      exact mapM_getElem?_of_eq_some hrest hx

/-- Slot-by-slot inversion of `ClassGen.prefixBinders = some pre`. -/
theorem prefixBinders_getElem? {g : ClassGen md} {pre : List (Expr md × BinderMeta)}
    (hpre : g.prefixBinders = some pre) (hplen : g.params.length = g.nP) :
    (∀ p, p < g.nP → pre[p]? = some (g.binder (g.params.getD p default))) ∧
    (∀ s, s < g.slots.length →
      match g.slots[s]? with
      | some (.motive _) =>
        let c := ((List.range s).filter fun s' =>
          match g.slots.getD s' default with | .motive _ => true | _ => false).length
        ∃ mty, g.motiveTy c (g.nP + s) = some mty ∧ pre[g.nP + s]? = some (mty, g.bm)
      | some (.minor c C _) =>
        ∃ x mnty, (g.ctors.getD c []).find? (·.cv.name == C) = some x ∧
          g.minorTy c x (g.nP + s) = some mnty ∧ pre[g.nP + s]? = some (mnty, g.bm)
      | none => False) := by
  unfold ClassGen.prefixBinders at hpre
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hpre
  obtain ⟨slotBs, hmap, rfl⟩ := hpre
  have hlenP : (g.params.map g.binder).length = g.nP := by simp [hplen]
  constructor
  · intro p hp
    rw [List.getElem?_append_left (by omega), List.getElem?_map,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : p < g.params.length)]
    rfl
  · intro s hs
    have hrange : (List.range g.slots.length)[s]? = some s := by
      rw [List.getElem?_range hs]
    obtain ⟨b, hb, hfb⟩ := mapM_getElem?_of_eq_some hmap hrange
    have hpre_s : (g.params.map g.binder ++ slotBs)[g.nP + s]? = some b := by
      rw [List.getElem?_append_right (by omega), hlenP, Nat.add_sub_cancel_left]
      exact hb
    have hslotD : g.slots.getD s default = g.slots[s] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
    rw [List.getElem?_eq_getElem hs]
    rw [hslotD] at hfb
    cases hsl : g.slots[s] with
    | motive k =>
      rw [hsl] at hfb
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hfb
      obtain ⟨mty, hmty, rfl⟩ := hfb
      exact ⟨mty, hmty, hpre_s⟩
    | minor c C ihs =>
      rw [hsl] at hfb
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hfb
      obtain ⟨x, hx, mnty, hmnty, rfl⟩ := hfb
      exact ⟨x, mnty, hx, hmnty, hpre_s⟩

/-- Pigeonhole on lists: if `A` is `Nodup`, every element of `A` appears in `B`, and
`B.length ≤ A.length`, then `B` is `Nodup` and has the same elements as `A`. -/
private theorem nodup_of_subset_le_length {α : Type _} :
    ∀ {A B : List α}, A.Nodup → (∀ x ∈ A, x ∈ B) → B.length ≤ A.length →
      B.Nodup ∧ ∀ y ∈ B, y ∈ A
  | [], B, _, _, hlen => by
    cases B with
    | nil => exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
    | cons _ _ => simp at hlen
  | a :: A, B, hnd, hsub, hlen => by
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a (.head _)
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem haB
    have hlen' : (B₁ ++ B₂).length ≤ A.length := by
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega
    have hsub' : ∀ x ∈ A, x ∈ B₁ ++ B₂ := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      have hxB := hsub x (.tail _ hx)
      simp only [List.mem_append, List.mem_cons] at hxB ⊢
      rcases hxB with h1 | rfl | h2
      · exact Or.inl h1
      · exact absurd rfl hne
      · exact Or.inr h2
    obtain ⟨hnd', hmem'⟩ := nodup_of_subset_le_length hnd.2 hsub' hlen'
    have haNot : a ∉ B₁ ++ B₂ := fun ha => hnd.1 (hmem' a ha)
    have hndB : (B₁ ++ a :: B₂).Nodup := by
      rw [List.nodup_append] at hnd' ⊢
      refine ⟨hnd'.1, List.nodup_cons.mpr ⟨fun ha2 => haNot (List.mem_append_right _ ha2), hnd'.2.1⟩,
        fun x hx1 y hy2 => ?_⟩
      rcases List.mem_cons.mp hy2 with rfl | hy2'
      · exact fun heq => haNot (heq ▸ List.mem_append_left _ hx1)
      · exact hnd'.2.2 x hx1 y hy2'
    refine ⟨hndB, fun y hy => ?_⟩
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    rcases hy with h1 | rfl | h2
    · exact Or.inr (hmem' y (List.mem_append_left _ h1))
    · exact Or.inl rfl
    · exact Or.inr (hmem' y (List.mem_append_right _ h2))

/-- In a `Nodup`-keyed list, `find?` recovers the exact element `x` matching its own key. -/
theorem find?_eq_some_of_nodup_map {α β : Type _} [BEq β] [LawfulBEq β] (f : α → β) :
    ∀ {xs : List α} {x : α}, (xs.map f).Nodup → x ∈ xs →
      xs.find? (fun y => f y == f x) = some x
  | [], _, _, hx => nomatch hx
  | a :: xs, x, hnd, hx => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?]
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp
    · have hne : f a ≠ f x := fun h => hnd.1 (h ▸ List.mem_map_of_mem hx')
      have hbeq : (f a == f x) = false := beq_false_of_ne hne
      simp only [hbeq]
      exact find?_eq_some_of_nodup_map f hnd.2 hx'

/-- From `minor_slots`, `minor_count`, and `prefixBinders`, every class's constructors have
distinct names (`Nodup`), `find?` finds each `x` directly, and `classGenRule`'s `zip.find?`
hits the unique minor slot `s` of `(c, x)`. -/
theorem minor_slots_bijection {g : ClassGen md} {pre : List (Expr md × BinderMeta)}
    (hpre : g.prefixBinders = some pre) (hplen : g.params.length = g.nP)
    (hctlen : g.ctors.length = g.cls.length)
    (hmin : ∀ c, c < g.cls.length → ∀ x ∈ g.ctors.getD c [],
      ∃ (s : Nat) (ihs : List (Nat × Nat)), g.slots[s]? = some (ClassSlot.minor c x.cv.name ihs) ∧
        ∀ (s' c' : Nat) (C' : Key md) (ihs' : List (Nat × Nat)),
          g.slots[s']? = some (ClassSlot.minor c' C' ihs') →
          c' = c → C' = x.cv.name → s' = s)
    (hcnt : (g.slots.filter Ix.Kernel.ClassSlot.isMinor).length =
      (g.ctors.map List.length).sum) :
    (∀ c, c < g.cls.length → ((g.ctors.getD c []).map (·.cv.name)).Nodup) ∧
    (∀ c, c < g.cls.length → ∀ x ∈ g.ctors.getD c [],
      (g.ctors.getD c []).find? (·.cv.name == x.cv.name) = some x) ∧
    (∀ c, c < g.cls.length → ∀ x ∈ g.ctors.getD c [],
      ∃ (s : Nat) (ihs : List (Nat × Nat)),
        s < g.slots.length ∧
        g.slots[s]? = some (ClassSlot.minor c x.cv.name ihs) ∧
        ((List.range g.slots.length).zip g.slots).find? (fun (_, sl) =>
          match sl with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) =
          some (s, ClassSlot.minor c x.cv.name ihs)) := by
  have hpreGet := (prefixBinders_getElem? hpre hplen).2
  let minIdxs : List Nat := (List.range g.slots.length).filter fun s =>
    match g.slots[s]? with | some (.minor ..) => true | _ => false
  let slotKey : Nat → Nat × Key md := fun s =>
    match g.slots[s]? with | some (.minor c C _) => (c, C) | _ => (0, default)
  let A : List (Nat × Key md) := minIdxs.map slotKey
  let B : List (Nat × Key md) :=
    (List.range g.ctors.length).flatMap fun c =>
      (g.ctors.getD c []).map fun x => (c, x.cv.name)
  have hminIdxs_len : minIdxs.length = (g.slots.filter Ix.Kernel.ClassSlot.isMinor).length := by
    have go : ∀ (n : Nat) (L : List (ClassSlot md)), n ≤ L.length →
        ((List.range n).filter fun s =>
          match L[s]? with | some (.minor ..) => true | _ => false).length =
        ((L.take n).filter Ix.Kernel.ClassSlot.isMinor).length := by
      intro n
      induction n with
      | zero => intro L _; simp
      | succ n ih =>
        intro L hle
        rw [List.range_succ, List.filter_append, List.take_succ_eq_append_getElem (by omega),
          List.filter_append, List.length_append, List.length_append, ih L (by omega)]
        congr 1
        simp only [List.filter_cons, List.filter_nil, List.getElem?_eq_getElem (by omega : n < L.length)]
        cases L[n] <;> rfl
    have h := go g.slots.length g.slots (Nat.le_refl _)
    simpa [minIdxs] using h
  have hB_len : B.length = (g.ctors.map List.length).sum := by
    have go : ∀ (n : Nat) (LL : List (List (ClassCtor md))), n ≤ LL.length →
        (((List.range n).flatMap fun c => (LL.getD c []).map fun x => (c, x.cv.name))).length =
        ((LL.take n).map List.length).sum := by
      intro n
      induction n with
      | zero => intro LL _; simp
      | succ n ih =>
        intro LL hle
        rw [List.range_succ, List.flatMap_append, List.length_append,
          List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append,
          ih LL (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : n < LL.length)]
    have h := go g.ctors.length g.ctors (Nat.le_refl _)
    simpa [B] using h
  have hA_nodup : A.Nodup := by
    refine nodup_map_of_inj_on (List.nodup_range.filter _) ?_
    intro s₁ hs₁ s₂ hs₂ hkeq
    have hs₁' := List.mem_filter.mp hs₁
    have hs₂' := List.mem_filter.mp hs₂
    have hlt₁ : s₁ < g.slots.length := List.mem_range.mp hs₁'.1
    have hlt₂ : s₂ < g.slots.length := List.mem_range.mp hs₂'.1
    cases h1 : g.slots[s₁]? with
    | none => rw [h1] at hs₁'; exact nomatch hs₁'.2
    | some sl₁ =>
      cases sl₁ with
      | motive _ => rw [h1] at hs₁'; exact nomatch hs₁'.2
      | minor c₁ C₁ ihs₁ =>
        cases h2 : g.slots[s₂]? with
        | none => rw [h2] at hs₂'; exact nomatch hs₂'.2
        | some sl₂ =>
          cases sl₂ with
          | motive _ => rw [h2] at hs₂'; exact nomatch hs₂'.2
          | minor c₂ C₂ ihs₂ =>
            have hk : (c₁, C₁) = (c₂, C₂) := by simpa [slotKey, h1, h2] using hkeq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
            have hpg := hpreGet s₁ hlt₁
            rw [h1] at hpg
            obtain ⟨x, -, hfx, -⟩ := hpg
            have hxmem : x ∈ g.ctors.getD c₁ [] := List.mem_of_find?_eq_some hfx
            have hxnm : x.cv.name = C₁ := by
              have hb := List.find?_some hfx
              simpa using hb
            have hc₁ : c₁ < g.cls.length := by
              by_cases hlt : c₁ < g.ctors.length
              · omega
              · have hnil : g.ctors.getD c₁ [] = [] := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
                rw [hnil] at hxmem; exact nomatch hxmem
            obtain ⟨s₀, ihs₀, -, huniq⟩ := hmin c₁ hc₁ x hxmem
            have e1 := huniq s₁ c₁ C₁ ihs₁ h1 rfl hxnm.symm
            have e2 := huniq s₂ c₁ C₁ ihs₂ h2 rfl hxnm.symm
            exact e1.trans e2.symm
  have hA_sub_B : ∀ p ∈ A, p ∈ B := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    have hs' := List.mem_filter.mp hs
    have hlt : s < g.slots.length := List.mem_range.mp hs'.1
    cases h1 : g.slots[s]? with
    | none => rw [h1] at hs'; exact nomatch hs'.2
    | some sl =>
      cases sl with
      | motive _ => rw [h1] at hs'; exact nomatch hs'.2
      | minor c C ihs =>
        have hpg := hpreGet s hlt
        rw [h1] at hpg
        obtain ⟨x, -, hfx, -⟩ := hpg
        have hxmem : x ∈ g.ctors.getD c [] := List.mem_of_find?_eq_some hfx
        have hxnm : x.cv.name = C := by simpa using List.find?_some hfx
        have hc : c < g.ctors.length := by
          by_cases hltc : c < g.ctors.length
          · exact hltc
          · have hnil : g.ctors.getD c [] = [] := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hltc)]
            rw [hnil] at hxmem; exact nomatch hxmem
        simp only [slotKey, h1, B, List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨c, hc, x, hxmem, by rw [hxnm]⟩
  have hB_nodup : B.Nodup :=
    (nodup_of_subset_le_length hA_nodup hA_sub_B (by
      rw [hB_len, List.length_map, hminIdxs_len, hcnt]; exact Nat.le_refl _)).1
  have hcls_nodup : ∀ c, c < g.cls.length → ((g.ctors.getD c []).map (·.cv.name)).Nodup := by
    intro c hc
    have hcr : c ∈ List.range g.ctors.length := List.mem_range.mpr (by omega)
    obtain ⟨L₁, L₂, hsp⟩ := List.append_of_mem hcr
    have hBsp : B = (L₁.flatMap fun c' => (g.ctors.getD c' []).map fun x => (c', x.cv.name)) ++
        ((g.ctors.getD c []).map fun x => (c, x.cv.name)) ++
        (L₂.flatMap fun c' => (g.ctors.getD c' []).map fun x => (c', x.cv.name)) := by
      simp [B, hsp, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rw [hBsp] at hB_nodup
    have hmid : ((g.ctors.getD c []).map fun x => (c, x.cv.name)).Nodup :=
      ((List.nodup_append.mp (List.nodup_append.mp hB_nodup).1).2.1)
    have hmap2 : (g.ctors.getD c []).map (·.cv.name) =
        ((g.ctors.getD c []).map fun x => (c, x.cv.name)).map Prod.snd := by
      simp [List.map_map, Function.comp_def]
    rw [hmap2]
    refine nodup_map_of_inj_on hmid ?_
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨x₁, -, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨x₂, -, rfl⟩ := List.mem_map.mp hp₂
    simp only at heq
    rw [heq]
  refine ⟨hcls_nodup, fun c hc x hx => find?_eq_some_of_nodup_map (·.cv.name) (hcls_nodup c hc) hx,
    fun c hc x hx => ?_⟩
  obtain ⟨s, ihs, hs, huniq⟩ := hmin c hc x hx
  have hslt : s < g.slots.length := (List.getElem?_eq_some_iff.mp hs).1
  refine ⟨s, ihs, hslt, hs, ?_⟩
  let pred : Nat × ClassSlot md → Bool := fun (_, sl) =>
    match sl with | .minor c' C _ => c' == c && C == x.cv.name | _ => false
  have hmemZ : (s, ClassSlot.minor c x.cv.name ihs) ∈ (List.range g.slots.length).zip g.slots := by
    rw [List.mem_iff_getElem?]
    refine ⟨s, ?_⟩
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_range hslt, hs⟩
  have hpredS : pred (s, ClassSlot.minor c x.cv.name ihs) = true := by
    simp [pred]
  cases hf : ((List.range g.slots.length).zip g.slots).find? pred with
  | none =>
    have hfl := List.find?_eq_none.mp hf _ hmemZ
    rw [hpredS] at hfl; exact nomatch hfl
  | some p =>
    obtain ⟨s', sl'⟩ := p
    have hpmem := List.mem_of_find?_eq_some hf
    have hppr := List.find?_some hf
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hpmem
    rw [List.getElem?_zip_eq_some] at hidx
    have hidxLt : idx < g.slots.length := (List.getElem?_eq_some_iff.mp hidx.2).1
    have hs'eq : idx = s' := by
      have h1 := hidx.1
      rw [List.getElem?_range hidxLt, Option.some.injEq] at h1
      exact h1
    subst hs'eq
    cases sl' with
    | motive _ => simp [pred] at hppr
    | minor c' C' ihs' =>
      simp only [pred, Bool.and_eq_true, beq_iff_eq] at hppr
      obtain ⟨hc'eq, hC'eq⟩ := hppr
      have hss : idx = s := huniq idx c' C' ihs' hidx.2 hc'eq hC'eq
      subst hss
      have hsame : ClassSlot.minor c' C' ihs' = ClassSlot.minor c x.cv.name ihs :=
        Option.some.inj (hidx.2.symm.trans hs)
      rw [hsame] at hf
      exact hf

/-! ### Generic `openPisAtFvars`, `targetPiDomsWith`, and `uInstPisWith` lemmas -/

theorem openPisAtFvars_length :
    ∀ {n d : Nat} {e rest : Expr md} {fvs : List (Expr md)},
      openPisAtFvars n e d = some (fvs, rest) → fvs.length = n
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, d, .forallE dom body _, rest, fvs, h => by
    simp only [openPisAtFvars] at h
    cases ho : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho] at h; exact nomatch h
    | some p =>
      rw [ho] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp [openPisAtFvars_length ho]
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h =>
    nomatch h

theorem openPisAtFvars_getElem? :
    ∀ {n d : Nat} {e rest : Expr md} {fvs : List (Expr md)},
      openPisAtFvars n e d = some (fvs, rest) →
      ∀ {i : Nat} {fv : Expr md}, fvs[i]? = some fv →
        ∃ dom, fv = .fvar (d + i) dom
  | 0, _, _, _, _, h, _, _, hf => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hf; exact nomatch hf
  | n + 1, d, .forallE dom body _, rest, fvs, h, i, fv, hf => by
    simp only [openPisAtFvars] at h
    cases ho : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho] at h; exact nomatch h
    | some p =>
      rw [ho] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
        exact ⟨dom, hf.symm⟩
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hf
        obtain ⟨dom', hdom'⟩ := openPisAtFvars_getElem? ho hf
        exact ⟨dom', by rwa [show d + 1 + i' = d + (i' + 1) by omega] at hdom'⟩
  | _ + 1, _, .bvar _, _, _, h, _, _, _ | _ + 1, _, .fvar _ _, _, _, h, _, _, _
  | _ + 1, _, .sort _, _, _, h, _, _, _ | _ + 1, _, .const _ _, _, _, h, _, _, _
  | _ + 1, _, .app _ _, _, _, h, _, _, _ | _ + 1, _, .lam _ _ _, _, _, h, _, _, _
  | _ + 1, _, .letE _ _ _ _, _, _, h, _, _, _ | _ + 1, _, .lit _, _, _, h, _, _, _
  | _ + 1, _, .proj _ _ _, _, _, h, _, _, _ => nomatch h

theorem openPisAtFvars_looseBVarsBounded :
    ∀ {n d : Nat} {e rest : Expr md} {fvs : List (Expr md)},
      openPisAtFvars n e d = some (fvs, rest) →
      e.looseBVarsBounded 0 = true →
      (∀ fv ∈ fvs, fv.fvarTypeD.looseBVarsBounded 0 = true) ∧
      rest.looseBVarsBounded 0 = true
  | 0, _, _, _, _, h, hb => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ hm => nomatch hm), hb⟩
  | n + 1, d, .forallE dom body _, rest, fvs, h, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [openPisAtFvars] at h
    cases ho : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho] at h; exact nomatch h
    | some p =>
      rw [ho] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hb' := Ix.Kernel.looseBVarsBounded_instantiate1 body 0 hb.2 (d := d) (ty := dom)
      obtain ⟨ih1, ih2⟩ := openPisAtFvars_looseBVarsBounded ho hb'
      refine ⟨fun fv hfv => ?_, ih2⟩
      rcases List.mem_cons.mp hfv with rfl | hfv'
      · exact hb.1
      · exact ih1 fv hfv'
  | _ + 1, _, .bvar _, _, _, h, _ | _ + 1, _, .fvar _ _, _, _, h, _
  | _ + 1, _, .sort _, _, _, h, _ | _ + 1, _, .const _ _, _, _, h, _
  | _ + 1, _, .app _ _, _, _, h, _ | _ + 1, _, .lam _ _ _, _, _, h, _
  | _ + 1, _, .letE _ _ _ _, _, _, h, _ | _ + 1, _, .lit _, _, _, h, _
  | _ + 1, _, .proj _ _ _, _, _, h, _ => nomatch h

theorem openPisAtFvars_WScoped :
    ∀ {n d : Nat} {e rest : Expr md} {fvs : List (Expr md)},
      openPisAtFvars n e d = some (fvs, rest) →
      Expr.WScoped d e →
      (∀ i fv, fvs[i]? = some fv → Expr.WScoped (d + i) fv.fvarTypeD) ∧
      Expr.WScoped (d + n) rest
  | 0, _, _, _, _, h, hw => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ _ hf => nomatch hf), hw⟩
  | n + 1, d, .forallE dom body _, rest, fvs, h, hw => by
    simp only [Expr.WScoped] at hw
    simp only [openPisAtFvars] at h
    cases ho : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho] at h; exact nomatch h
    | some p =>
      rw [ho] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hw' : Expr.WScoped (d + 1) (body.instantiate1 (.fvar d dom)) :=
        hw.1.instantiate1 0 hw.2
      obtain ⟨ih1, ih2⟩ := openPisAtFvars_WScoped ho hw'
      refine ⟨fun i fv hf => ?_, by rwa [show d + 1 + n = d + (n + 1) by omega] at ih2⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
        subst hf
        simpa [Expr.fvarTypeD] using hw.1
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hf
        have h1 := ih1 i' fv hf
        rwa [show d + 1 + i' = d + (i' + 1) by omega] at h1
  | _ + 1, _, .bvar _, _, _, h, _ | _ + 1, _, .fvar _ _, _, _, h, _
  | _ + 1, _, .sort _, _, _, h, _ | _ + 1, _, .const _ _, _, _, h, _
  | _ + 1, _, .app _ _, _, _, h, _ | _ + 1, _, .lam _ _ _, _, _, h, _
  | _ + 1, _, .letE _ _ _ _, _, _, h, _ | _ + 1, _, .lit _, _, _, h, _
  | _ + 1, _, .proj _ _ _, _, _, h, _ => nomatch h

/-- `openPisAtFvars` decomposes `denoteMeta` of a Π-telescope into `mkPisAV` and
the individual `denoteMeta` readings of every opened binder domain and body. -/
theorem openPisAtFvars_denoteMeta {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} :
    ∀ {n d : Nat} {e rest : Expr md} {fvs : List (Expr md)} {ea : AnnotTerm},
      openPisAtFvars n e d = some (fvs, rest) →
      denoteMeta acval env φ d e = some ea →
      ∃ ab ra, ab.length = n ∧ ea = mkPisAV ab ra ∧
        denoteMeta acval env φ (d + n) rest = some ra ∧
        ∀ i fv p, fvs[i]? = some fv → ab[i]? = some p →
          p.1 = 0 ∧ denoteMeta acval env φ (d + i) fv.fvarTypeD = some p.2.2
  | 0, d, e, rest, fvs, ea, ho, hden => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨[], ea, rfl, rfl, hden, fun _ _ _ hf _ => nomatch hf⟩
  | n + 1, d, .forallE dom body m, rest, fvs, ea, ho, hden => by
    simp only [openPisAtFvars] at ho
    cases ho' : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho'] at ho; exact nomatch ho
    | some p =>
      rw [ho'] at ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
      obtain ⟨da, ba, hda, hba, rfl⟩ := denoteMeta_forallE_inv hden
      obtain ⟨ab, ra, hablen, rfl, hra, hdoms⟩ := openPisAtFvars_denoteMeta ho' hba
      refine ⟨(0, pwBit φ m.pw, da) :: ab, ra, by simp [hablen], rfl,
        by rwa [show d + 1 + n = d + (n + 1) by omega] at hra, fun i fv q hfv hq => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hfv hq
        subst hfv; subst hq
        exact ⟨rfl, by simpa [Expr.fvarTypeD] using hda⟩
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hfv hq
        have h := hdoms i' fv q hfv hq
        rwa [show d + 1 + i' = d + (i' + 1) by omega] at h
  | _ + 1, _, .bvar _, _, _, _, h, _ | _ + 1, _, .fvar _ _, _, _, _, h, _
  | _ + 1, _, .sort _, _, _, _, h, _ | _ + 1, _, .const _ _, _, _, _, h, _
  | _ + 1, _, .app _ _, _, _, _, h, _ | _ + 1, _, .lam _ _ _, _, _, _, h, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, h, _ | _ + 1, _, .lit _, _, _, _, h, _
  | _ + 1, _, .proj _ _ _, _, _, _, h, _ => nomatch h

theorem instPisWith_eq_uInstPisWith :
    ∀ (ds : List (Expr md)) (e : Expr md), Ix.Kernel.instPisWith ds e = uInstPisWith ds e
  | [], _ => rfl
  | _ :: ds, .forallE _ _ _ => instPisWith_eq_uInstPisWith ds _
  | _ :: _, .bvar _ | _ :: _, .fvar _ _ | _ :: _, .sort _ | _ :: _, .const _ _
  | _ :: _, .app _ _ | _ :: _, .lam _ _ _ | _ :: _, .letE _ _ _ _ | _ :: _, .lit _
  | _ :: _, .proj _ _ _ => rfl

/-- `denoteMeta` commutes with `Expr.mkAppN`. -/
theorem denoteMeta_mkAppN {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} {d : Nat} :
    ∀ {fn : Expr md} {args : List (Expr md)} {fna : AnnotTerm} {argsa : List AnnotTerm},
      args.length = argsa.length →
      denoteMeta acval env φ d fn = some fna →
      (∀ (i : Nat) (a : Expr md) (aa : AnnotTerm), args[i]? = some a → argsa[i]? = some aa →
        denoteMeta acval env φ d a = some aa) →
      denoteMeta acval env φ d (Expr.mkAppN fn args) = some (AnnotTerm.mkAppN fna argsa)
  | _, [], _, [], _, hfn, _ => hfn
  | _, [], _, _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _, _, [], hlen, _, _ => by simp at hlen
  | fn, a :: args, fna, aa :: argsa, hlen, hfn, hargs => by
    have ha0 : denoteMeta acval env φ d a = some aa := hargs 0 a aa rfl rfl
    have hfn' : denoteMeta acval env φ d (.app fn a) = some (.app fna aa) := by
      rw [denoteMeta_app, hfn, ha0]; rfl
    show denoteMeta acval env φ d (Expr.mkAppN (.app fn a) args) =
      some (AnnotTerm.mkAppN (.app fna aa) argsa)
    exact denoteMeta_mkAppN (by simpa using hlen) hfn'
      fun i a' aa' ha haa => hargs (i + 1) a' aa' (by simpa using ha) (by simpa using haa)

/-- `AnnotTerm.inst` distributes cleanly through `mkPisAV`. -/
theorem mkPisAV_inst :
    ∀ (ab : List (Nat × Nat × AnnotTerm)) (body x : AnnotTerm) (k : Nat),
      (mkPisAV ab body).inst x k =
        mkPisAV (ab.zipIdx.map fun (p, j) => (p.1, p.2.1, p.2.2.inst x (k + j)))
          (body.inst x (k + ab.length))
  | [], body, x, k => by simp [mkPisAV]
  | (u, v, A) :: ab, body, x, k => by
    simp only [mkPisAV, AnnotTerm.inst_pi, List.zipIdx_cons, List.map_cons, Nat.add_zero,
      List.length_cons]
    congr 1
    rw [mkPisAV_inst ab body x (k + 1)]
    congr 1
    · rw [List.zipIdx_succ, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [show k + 1 + ab.length = k + (ab.length + 1) by omega]

private theorem cons_instE {V : Type w} (a v : V) (k : Nat) (ρ : Nat → V) :
    cons a (instE k v ρ) = instE (k + 1) v (cons a ρ) := by
  funext j
  cases j with
  | zero => rfl
  | succ j' =>
    simp only [cons, instE]
    by_cases h1 : j' < k
    · have h2 : j' + 1 < k + 1 := by omega
      simp [h1, h2]
    · have h2 : ¬ (j' + 1 < k + 1) := by omega
      by_cases h3 : j' = k
      · subst h3; simp [h1, h2]
      · have h4 : ¬ (j' + 1 = k + 1) := by omega
        have hsub : j' + 1 - 1 = j' := by omega
        have hsub' : j' - 1 + 1 = j' := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, hsub]
        cases hj' : j' with
        | zero => omega
        | succ m => rfl

private theorem instE_consList_go {V : Type w} (v : V) :
    ∀ (xs : List V) (k : Nat) (ρ : Nat → V),
      instE (k + xs.length) v (consList xs ρ) = consList xs (instE k v ρ)
  | [], _, _ => rfl
  | a :: xs, k, ρ => by
    simp only [List.length_cons, consList_cons]
    rw [show k + (xs.length + 1) = (k + 1) + xs.length by omega,
      instE_consList_go v xs (k + 1) (cons a ρ), ← cons_instE]

theorem instE_consList_eq_cons {V : Type w} (v : V) (xs : List V) (ρ : Nat → V) :
    instE xs.length v (consList xs ρ) = consList (v :: xs) ρ := by
  have h := instE_consList_go v xs 0 ρ
  have h0 : instE 0 v ρ = cons v ρ := by
    funext j; cases j <;> rfl
  simpa [h0, consList_cons] using h

/-- `uInstPisWith` reads to a `mkPisAV` whose domains and body interpret identically to
the original `mkPisAV` under `consList (dsa.map (interp V ρ))`. -/
theorem denoteMeta_uInstPisWith {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (k : Nat),
      (acval n ψ).liftN 1 k = acval n ψ)
    (hainst : ∀ (n : Key md) (ψ : LevelParam → Nat) (y : AnnotTerm) (k : Nat),
      (acval n ψ).inst y k = acval n ψ) :
    ∀ {ds : List (Expr md)} {e e' : Expr md} {ab : List (Nat × Nat × AnnotTerm)}
      {bodyA : AnnotTerm} {dsa : List AnnotTerm} {d : Nat},
      ds.length ≤ ab.length →
      ds.length = dsa.length →
      Expr.fvarsBelow d e →
      (∀ a ∈ ds, Expr.WScoped d a ∧ a.looseBVarsBounded 0 = true) →
      (∀ (i : Nat) (a : Expr md) (x : AnnotTerm), ds[i]? = some a → dsa[i]? = some x →
        denoteMeta acval env φ d a = some x) →
      denoteMeta acval env φ d e = some (mkPisAV ab bodyA) →
      uInstPisWith ds e = some e' →
      ∃ (ab' : List (Nat × Nat × AnnotTerm)) (bodyA' : AnnotTerm),
        denoteMeta acval env φ d e' = some (mkPisAV ab' bodyA') ∧
        ab'.length = ab.length - ds.length ∧
        (∀ (i : Nat) (p q : Nat × Nat × AnnotTerm), ab'[i]? = some p → (ab.drop ds.length)[i]? = some q →
          p.1 = q.1 ∧ p.2.1 = q.2.1) ∧
        (∀ (V : Type w) [SetTheory V] (ρ : Nat → V),
          (∀ (ys : List V) (i : Nat) (p q : Nat × Nat × AnnotTerm),
            ys.length = i → ab'[i]? = some p → (ab.drop ds.length)[i]? = some q →
            interp V (consList ys ρ) p.2.2 =
              interp V (consList (dsa.map (interp V ρ) ++ ys) ρ) q.2.2) ∧
          (∀ ys : List V, ys.length = ab'.length →
            interp V (consList ys ρ) bodyA' =
              interp V (consList (dsa.map (interp V ρ) ++ ys) ρ) bodyA))
  | [], e, e', ab, bodyA, [], d, _, _, _, _, _, hden, hinst => by
    obtain rfl := Option.some.inj hinst
    refine ⟨ab, bodyA, hden, by simp, fun i p q hp hq => ?_, fun V _ ρ => ⟨fun ys i p q _ hp hq => ?_, fun ys _ => ?_⟩⟩
    · obtain rfl := Option.some.inj (hp.symm.trans hq)
      exact ⟨rfl, rfl⟩
    · obtain rfl := Option.some.inj (hp.symm.trans hq)
      rfl
    · rfl
  | [], _, _, _, _, _ :: _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, _, _, _, _, [], _, _, hlen, _, _, _, _, _ => by simp at hlen
  | a :: ds, .forallE dom body mb, e', (u, v, A) :: ab, bodyA, x :: dsa, d,
      hle, hlen, hfb, hws, hdsa, hden, hinst => by
    obtain ⟨da, ba, _, hba, hpiEq⟩ := denoteMeta_forallE_inv hden
    have hba' : ba = mkPisAV ab bodyA := by
      simp only [mkPisAV, AnnotTerm.pi.injEq] at hpiEq
      exact hpiEq.2.2.2.symm
    subst hba'
    have hws0 := hws a (.head _)
    have hx0 : denoteMeta acval env φ d a = some x := hdsa 0 a x rfl rfl
    have hfbB : Expr.fvarsBelow d body := hfb.2
    have hbeta := denoteMeta_beta (env := env) (φ := φ) (ty := dom) hacl hainst hfbB hws0.1 hws0.2 hx0 0
    rw [hba, Option.map_some, mkPisAV_inst] at hbeta
    have hfb1 : Expr.fvarsBelow d (body.instantiate1 a) :=
      Ix.Kernel.Expr.fvarsBelow_instantiate1_gen hws0.1.fvarsBelow 0 hfbB
    let ab1 := ab.zipIdx.map fun (p, j) => (p.1, p.2.1, p.2.2.inst x (0 + j))
    let bodyA1 := bodyA.inst x (0 + ab.length)
    obtain ⟨ab', bodyA', hden', hlen', hbits', hsem'⟩ :=
      denoteMeta_uInstPisWith hacl hainst (ab := ab1) (bodyA := bodyA1) (dsa := dsa)
        (by simp [ab1]; simp at hle; omega) (by simpa using hlen) hfb1
        (fun a' ha' => hws a' (.tail _ ha'))
        (fun i a' x' ha hx => hdsa (i + 1) a' x' (by simpa using ha) (by simpa using hx))
        hbeta hinst
    have hab1_get : ∀ (i : Nat) (q : Nat × Nat × AnnotTerm), ab[i]? = some q →
        ab1[i]? = some (q.1, q.2.1, q.2.2.inst x i) := by
      intro i q hq
      simp only [ab1, List.getElem?_map, List.getElem?_zipIdx, hq, Option.map_some, Nat.zero_add]
    have hds_len : ds.length = dsa.length := by simpa using hlen
    refine ⟨ab', bodyA', hden', by simp [ab1] at hlen' ⊢; omega, fun i p q hp hq => ?_,
      fun V _ ρ => ⟨fun ys i p q hys hp hq => ?_, fun ys hys => ?_⟩⟩
    · simp only [List.length_cons, List.drop_succ_cons] at hq
      have hq' : ab[ds.length + i]? = some q := by rwa [List.getElem?_drop] at hq
      have hq1 : (ab1.drop ds.length)[i]? = some (q.1, q.2.1, q.2.2.inst x (ds.length + i)) := by
        rw [List.getElem?_drop]; exact hab1_get (ds.length + i) q hq'
      exact hbits' i p (q.1, q.2.1, q.2.2.inst x (ds.length + i)) hp hq1
    · simp only [List.length_cons, List.drop_succ_cons] at hq
      have hq' : ab[ds.length + i]? = some q := by rwa [List.getElem?_drop] at hq
      have hq1 : (ab1.drop ds.length)[i]? = some (q.1, q.2.1, q.2.2.inst x (ds.length + i)) := by
        rw [List.getElem?_drop]; exact hab1_get (ds.length + i) q hq'
      have h1 := (hsem' V ρ).1 ys i p _ hys hp hq1
      rw [h1]
      have hlen_c : (dsa.map (interp V ρ) ++ ys).length = ds.length + i := by
        simp [hys, hds_len]
      have hsh : shiftE (ds.length + i) 0 (consList (dsa.map (interp V ρ) ++ ys) ρ) = ρ := by
        rw [← hlen_c, shiftE_consList]
      rw [interp_inst, hsh, ← hlen_c, instE_consList_eq_cons]
      rfl
    · have h1 := (hsem' V ρ).2 ys hys
      rw [h1]
      have hlen_c : (dsa.map (interp V ρ) ++ ys).length = ab.length := by
        simp [ab1] at hlen'
        simp [hys, hlen', hds_len]
        simp at hle; omega
      have hsh : shiftE ab.length 0 (consList (dsa.map (interp V ρ) ++ ys) ρ) = ρ := by
        rw [← hlen_c, shiftE_consList]
      simp only [bodyA1, Nat.zero_add]
      rw [interp_inst, hsh, ← hlen_c, instE_consList_eq_cons]
      rfl
  | _ :: _, .forallE _ _ _, _, [], _, _ :: _, _, hle, _, _, _, _, _, _ => by simp at hle
  | _ :: _, .bvar _, _, _, _, _, _, _, _, _, _, _, _, hinst
  | _ :: _, .fvar _ _, _, _, _, _, _, _, _, _, _, _, _, hinst
  | _ :: _, .sort _, _, _, _, _, _, _, _, _, _, _, _, hinst
  | _ :: _, .const _ _, _, _, _, _, _, _, _, _, _, _, _, hinst
  | _ :: _, .app _ _, _, _, _, _, _, _, _, _, _, _, _, hinst
  | _ :: _, .lam _ _ _, _, _, _, _, _, _, _, _, _, _, _, hinst
  | _ :: _, .letE _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, hinst
  | _ :: _, .lit _, _, _, _, _, _, _, _, _, _, _, _, hinst
  | _ :: _, .proj _ _ _, _, _, _, _, _, _, _, _, _, _, _, hinst => nomatch hinst

end ClassGenSlots

/-! ## Section 4.2: Nested-pin grading from `Rules.Infer` -/

section NestedPinBridge

variable {V : Type w} [SetTheory V] {md : Mode}

private theorem stripPis_instantiate1_body :
    ∀ (n : Nat) {e : Expr md} {bs : List (Expr md × BinderMeta)} {body a : Expr md} (k : Nat),
      e.stripPis n = some (bs, body) →
      ∃ bs', (e.instantiate1 a k).stripPis n = some (bs', body.instantiate1 a (k + n))
  | 0, _, _, _, _, k, hs => by
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    exact ⟨[], by simp [Ix.Kernel.Expr.stripPis]⟩
  | n + 1, e, bs, body, a, k, hs => by
    obtain ⟨dom, b, mb, bs₀, rfl, hsb⟩ := Ix.Kernel.Semantics.stripPis_succ_inv hs
    obtain ⟨bs₀', hsb'⟩ := stripPis_instantiate1_body n (a := a) (k + 1) hsb
    refine ⟨(dom.instantiate1 a k, mb) :: bs₀', ?_⟩
    simp only [Expr.instantiate1]
    have h := Ix.Kernel.Semantics.stripPis_succ_forallE (t := dom.instantiate1 a k) (m := mb) hsb'
    rwa [show k + 1 + n = k + (n + 1) by omega] at h

theorem openPisAtFvars_of_stripPis :
    ∀ (n : Nat) {e : Expr md} {bs : List (Expr md × BinderMeta)} {body : Expr md} (d : Nat),
      e.stripPis n = some (bs, body) →
      ∃ fvs, openPisAtFvars n e d = some (fvs, Expr.instSpine fvs (n - 1) body) ∧
        fvs.length = n
  | 0, _, _, _, _, hs => by
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨-, rfl⟩ := hs
    exact ⟨[], rfl, rfl⟩
  | n + 1, e, bs, body, d, hs => by
    obtain ⟨dom, b, mb, bs₀, rfl, hsb⟩ := Ix.Kernel.Semantics.stripPis_succ_inv hs
    obtain ⟨bs₀', hsb'⟩ := stripPis_instantiate1_body n (a := .fvar d dom) 0 hsb
    simp only [Nat.zero_add] at hsb'
    obtain ⟨fvs', ho', hlen'⟩ := openPisAtFvars_of_stripPis n (d + 1) hsb'
    refine ⟨.fvar d dom :: fvs', ?_, by simp [hlen']⟩
    simp only [openPisAtFvars, ho']
    rfl

theorem openPisAtFvars_add :
    ∀ (m n d : Nat) {e rest : Expr md} {fvs : List (Expr md)},
      openPisAtFvars (m + n) e d = some (fvs, rest) →
      ∃ rest₁, openPisAtFvars m e d = some (fvs.take m, rest₁) ∧
        openPisAtFvars n rest₁ (d + m) = some (fvs.drop m, rest)
  | 0, n, d, e, rest, fvs, h => by
    exact ⟨e, rfl, by simpa using h⟩
  | m + 1, n, d, .forallE dom body _, rest, fvs, h => by
    rw [show m + 1 + n = (m + n) + 1 by omega] at h
    simp only [openPisAtFvars] at h
    cases ho : openPisAtFvars (m + n) (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho] at h; exact nomatch h
    | some p =>
      rw [ho] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨rest₁, h1, h2⟩ := openPisAtFvars_add m n (d + 1) ho
      refine ⟨rest₁, ?_, by rwa [show d + 1 + m = d + (m + 1) by omega] at h2⟩
      simp only [openPisAtFvars, h1, List.take_succ_cons]
  | m + 1, n, _, .bvar _, _, _, h | m + 1, n, _, .fvar _ _, _, _, h
  | m + 1, n, _, .sort _, _, _, h | m + 1, n, _, .const _ _, _, _, h
  | m + 1, n, _, .app _ _, _, _, h | m + 1, n, _, .lam _ _ _, _, _, h
  | m + 1, n, _, .letE _ _ _ _, _, _, h | m + 1, n, _, .lit _, _, _, h
  | m + 1, n, _, .proj _ _ _, _, _, h => by
    rw [show m + 1 + n = (m + n) + 1 by omega] at h
    exact nomatch h

private theorem instSpine_append :
    ∀ (xs ys : List (Expr md)) (e : Expr md),
      Expr.instSpine (xs ++ ys) (xs.length + ys.length - 1) e =
        Expr.instSpine ys (ys.length - 1) (Expr.instSpine xs (xs.length + ys.length - 1) e)
  | [], _, _ => by simp [Expr.instSpine]
  | x :: xs, ys, e => by
    have h1 : (x :: xs).length + ys.length - 1 = xs.length + ys.length := by simp
    show Expr.instSpine (xs ++ ys) ((x :: xs).length + ys.length - 1 - 1)
        (e.instantiate1 x ((x :: xs).length + ys.length - 1)) = _
    rw [h1]
    exact instSpine_append xs ys (e.instantiate1 x (xs.length + ys.length))

theorem liftLooseBVars_eq_self_of_looseBVarsBounded (k : Nat) :
    ∀ (e : Expr md) (d : Nat), e.looseBVarsBounded d = true → e.liftLooseBVars k d = e
  | .bvar i, d, hb => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [Expr.liftLooseBVars]
    have hnot : ¬ (i ≥ d) := by omega
    simp [hnot]
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, d, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.liftLooseBVars,
      liftLooseBVars_eq_self_of_looseBVarsBounded k f d hb.1,
      liftLooseBVars_eq_self_of_looseBVarsBounded k a d hb.2]
  | .lam t b _, d, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.liftLooseBVars,
      liftLooseBVars_eq_self_of_looseBVarsBounded k t d hb.1,
      liftLooseBVars_eq_self_of_looseBVarsBounded k b (d + 1) hb.2]
  | .forallE t b _, d, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.liftLooseBVars,
      liftLooseBVars_eq_self_of_looseBVarsBounded k t d hb.1,
      liftLooseBVars_eq_self_of_looseBVarsBounded k b (d + 1) hb.2]
  | .letE t v b _, d, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.liftLooseBVars,
      liftLooseBVars_eq_self_of_looseBVarsBounded k t d hb.1.1,
      liftLooseBVars_eq_self_of_looseBVarsBounded k v d hb.1.2,
      liftLooseBVars_eq_self_of_looseBVarsBounded k b (d + 1) hb.2]
  | .proj _ _ e, d, hb => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_eq_self_of_looseBVarsBounded k e d hb]

private theorem instantiate1_eq_self_of_looseBVarsBounded (a : Expr md) :
    ∀ (e : Expr md) (k : Nat), e.looseBVarsBounded k = true → e.instantiate1 a k = e
  | .bvar i, k, hb => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
    simp only [Expr.instantiate1]
    have h1 : ¬ (i = k) := by omega
    have h2 : ¬ (i > k) := by omega
    simp [h1, h2]
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f x, k, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1,
      instantiate1_eq_self_of_looseBVarsBounded a f k hb.1,
      instantiate1_eq_self_of_looseBVarsBounded a x k hb.2]
  | .lam t b _, k, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1,
      instantiate1_eq_self_of_looseBVarsBounded a t k hb.1,
      instantiate1_eq_self_of_looseBVarsBounded a b (k + 1) hb.2]
  | .forallE t b _, k, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1,
      instantiate1_eq_self_of_looseBVarsBounded a t k hb.1,
      instantiate1_eq_self_of_looseBVarsBounded a b (k + 1) hb.2]
  | .letE t v b _, k, hb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [Expr.instantiate1,
      instantiate1_eq_self_of_looseBVarsBounded a t k hb.1.1,
      instantiate1_eq_self_of_looseBVarsBounded a v k hb.1.2,
      instantiate1_eq_self_of_looseBVarsBounded a b (k + 1) hb.2]
  | .proj _ _ e, k, hb => by
    simp only [Expr.instantiate1, instantiate1_eq_self_of_looseBVarsBounded a e k hb]

theorem looseBVarsBounded_mono {e : Expr md} :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → e.looseBVarsBounded k₁ = true →
      e.looseBVarsBounded k₂ = true := by
  induction e with
  | bvar i =>
    intro k₁ k₂ hle hb
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb ⊢; omega
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _ _; rfl
  | app f a ihf iha =>
    intro k₁ k₂ hle hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨ihf hle hb.1, iha hle hb.2⟩
  | lam t b _ iht ihb =>
    intro k₁ k₂ hle hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨iht hle hb.1, ihb (by omega) hb.2⟩
  | forallE t b _ iht ihb =>
    intro k₁ k₂ hle hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨iht hle hb.1, ihb (by omega) hb.2⟩
  | letE t v b _ iht ihv ihb =>
    intro k₁ k₂ hle hb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨⟨iht hle hb.1.1, ihv hle hb.1.2⟩, ihb (by omega) hb.2⟩
  | proj _ _ e ihe =>
    intro k₁ k₂ hle hb
    exact ihe hle hb

private theorem instantiate1_liftLooseBVars (k : Nat) {a : Expr md}
    (ha : a.looseBVarsBounded 0 = true) :
    ∀ (e : Expr md) (d t : Nat), d ≤ t →
      (e.liftLooseBVars k d).instantiate1 a (t + k) = (e.instantiate1 a t).liftLooseBVars k d
  | .bvar i, d, t, hdt => by
    simp only [Expr.liftLooseBVars, Expr.instantiate1]
    by_cases hid : i ≥ d
    · simp only [hid, ↓reduceIte, Expr.instantiate1]
      by_cases hit : i = t
      · subst hit
        simp only [↓reduceIte]
        exact (liftLooseBVars_eq_self_of_looseBVarsBounded k a d
          (looseBVarsBounded_mono (Nat.zero_le d) ha)).symm
      · have hne : ¬ (i + k = t + k) := by omega
        by_cases hgt : i > t
        · have hgt' : i + k > t + k := by omega
          have hge' : i - 1 ≥ d := by omega
          simp only [hit, hne, hgt, hgt', ↓reduceIte, Expr.liftLooseBVars, hge']
          congr 1; omega
        · have hgt' : ¬ (i + k > t + k) := by omega
          simp only [hit, hne, hgt, hgt', ↓reduceIte, Expr.liftLooseBVars, hid]
    · have h1 : ¬ (i = t + k) := by omega
      have h2 : ¬ (i > t + k) := by omega
      have h3 : ¬ (i = t) := by omega
      have h4 : ¬ (i > t) := by omega
      simp only [hid, ↓reduceIte, Expr.instantiate1, h1, h2, h3, h4, Expr.liftLooseBVars]
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f x, d, t, hdt => by
    simp only [Expr.liftLooseBVars, Expr.instantiate1,
      instantiate1_liftLooseBVars k ha f d t hdt,
      instantiate1_liftLooseBVars k ha x d t hdt]
  | .lam ty b _, d, t, hdt => by
    simp only [Expr.liftLooseBVars, Expr.instantiate1,
      instantiate1_liftLooseBVars k ha ty d t hdt,
      show t + k + 1 = (t + 1) + k by omega,
      instantiate1_liftLooseBVars k ha b (d + 1) (t + 1) (by omega)]
  | .forallE ty b _, d, t, hdt => by
    simp only [Expr.liftLooseBVars, Expr.instantiate1,
      instantiate1_liftLooseBVars k ha ty d t hdt,
      show t + k + 1 = (t + 1) + k by omega,
      instantiate1_liftLooseBVars k ha b (d + 1) (t + 1) (by omega)]
  | .letE ty v b _, d, t, hdt => by
    simp only [Expr.liftLooseBVars, Expr.instantiate1,
      instantiate1_liftLooseBVars k ha ty d t hdt,
      instantiate1_liftLooseBVars k ha v d t hdt,
      show t + k + 1 = (t + 1) + k by omega,
      instantiate1_liftLooseBVars k ha b (d + 1) (t + 1) (by omega)]
  | .proj _ _ e, d, t, hdt => by
    simp only [Expr.liftLooseBVars, Expr.instantiate1,
      instantiate1_liftLooseBVars k ha e d t hdt]

private theorem instSpine_liftLooseBVars (k : Nat) :
    ∀ (xs : List (Expr md)) (t : Nat) (e : Expr md),
      (∀ x ∈ xs, x.looseBVarsBounded 0 = true) →
      xs.length ≤ t + 1 →
      Expr.instSpine xs (t + k) (e.liftLooseBVars k 0) =
        (Expr.instSpine xs t e).liftLooseBVars k 0
  | [], _, _, _, _ => rfl
  | x :: xs, t, e, hx, hle => by
    show Expr.instSpine xs (t + k - 1) ((e.liftLooseBVars k 0).instantiate1 x (t + k)) = _
    rw [instantiate1_liftLooseBVars k (hx x (.head _)) e 0 t (Nat.zero_le t)]
    cases xs with
    | nil => rfl
    | cons x' xs' =>
      have ht : 1 ≤ t := by simp at hle; omega
      rw [show t + k - 1 = (t - 1) + k by omega]
      exact instSpine_liftLooseBVars k (x' :: xs') (t - 1) (e.instantiate1 x t)
        (fun y hy => hx y (.tail _ hy)) (by simp at hle ⊢; omega)

theorem looseBVarsBounded_instSpine :
    ∀ (xs : List (Expr md)) (e : Expr md),
      (∀ x ∈ xs, x.looseBVarsBounded 0 = true) →
      e.looseBVarsBounded xs.length = true →
      (Expr.instSpine xs (xs.length - 1) e).looseBVarsBounded 0 = true
  | [], _, _, hb => hb
  | x :: xs, e, hx, hb => by
    have h1 : (e.instantiate1 x xs.length).looseBVarsBounded xs.length = true :=
      Ix.Kernel.Expr.looseBVarsBounded_instantiate1_gen (hx x (.head _)) hb
    exact looseBVarsBounded_instSpine xs (e.instantiate1 x xs.length)
      (fun y hy => hx y (.tail _ hy)) h1

private theorem instSpine_eq_self_of_looseBVarsBounded :
    ∀ (ys : List (Expr md)) (t : Nat) (e : Expr md),
      e.looseBVarsBounded 0 = true → Expr.instSpine ys t e = e
  | [], _, _, _ => rfl
  | y :: ys, t, e, hb => by
    show Expr.instSpine ys (t - 1) (e.instantiate1 y t) = e
    rw [instantiate1_eq_self_of_looseBVarsBounded y e t (looseBVarsBounded_mono (Nat.zero_le t) hb)]
    exact instSpine_eq_self_of_looseBVarsBounded ys (t - 1) e hb

theorem instSpine_append_liftLooseBVars {xs ys : List (Expr md)} {p : Expr md}
    (hx : ∀ x ∈ xs, x.looseBVarsBounded 0 = true)
    (hp : p.looseBVarsBounded xs.length = true) :
    Expr.instSpine (xs ++ ys) (xs.length + ys.length - 1) (p.liftLooseBVars ys.length 0) =
      Expr.instSpine xs (xs.length - 1) p := by
  rw [instSpine_append]
  cases xs with
  | nil =>
    simp only [Expr.instSpine]
    rw [liftLooseBVars_eq_self_of_looseBVarsBounded ys.length p 0 hp]
    exact instSpine_eq_self_of_looseBVarsBounded ys (ys.length - 1) p hp
  | cons x xs' =>
    have h1 : (x :: xs').length + ys.length - 1 = ((x :: xs').length - 1) + ys.length := by
      simp
    rw [h1, instSpine_liftLooseBVars ys.length (x :: xs') ((x :: xs').length - 1) p hx (by simp)]
    have hlb := looseBVarsBounded_instSpine (x :: xs') p hx hp
    rw [liftLooseBVars_eq_self_of_looseBVarsBounded ys.length _ 0 hlb]
    exact instSpine_eq_self_of_looseBVarsBounded ys (ys.length - 1) _ hlb

private theorem instantiate1_mkAppN (a : Expr md) (k : Nat) :
    ∀ (fn : Expr md) (args : List (Expr md)),
      (Expr.mkAppN fn args).instantiate1 a k =
        Expr.mkAppN (fn.instantiate1 a k) (args.map (Expr.instantiate1 · a k))
  | _, [] => rfl
  | fn, x :: args => by
    show (Expr.mkAppN (.app fn x) args).instantiate1 a k = _
    rw [instantiate1_mkAppN a k (.app fn x) args]
    rfl

theorem instSpine_mkAppN :
    ∀ (xs : List (Expr md)) (t : Nat) (fn : Expr md) (args : List (Expr md)),
      Expr.instSpine xs t (Expr.mkAppN fn args) =
        Expr.mkAppN (Expr.instSpine xs t fn) (args.map (Expr.instSpine xs t))
  | [], _, _, _ => by simp [Expr.instSpine]
  | x :: xs, t, fn, args => by
    show Expr.instSpine xs (t - 1) ((Expr.mkAppN fn args).instantiate1 x t) = _
    rw [instantiate1_mkAppN, instSpine_mkAppN xs (t - 1)]
    simp [List.map_map, Function.comp_def, Expr.instSpine]

private theorem fvarLeaves_instSpine :
    ∀ (xs : List (Expr md)) (t : Nat) (e : Expr md) (l : Nat × Expr md),
      l ∈ (Expr.instSpine xs t e).fvarLeaves →
      l ∈ e.fvarLeaves ∨ ∃ x ∈ xs, l ∈ x.fvarLeaves
  | [], _, _, _, hl => Or.inl hl
  | x :: xs, t, e, l, hl => by
    rcases fvarLeaves_instSpine xs (t - 1) (e.instantiate1 x t) l hl with h1 | ⟨y, hy, h2⟩
    · rcases Ix.Kernel.Expr.fvarLeaves_instantiate1 e t h1 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨x, .head _, h3⟩
    · exact Or.inr ⟨y, .tail _ hy, h2⟩

private theorem ctxOk_weakenTop_replicate {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat} :
    ∀ (k : Nat) {d : Nat} {Δa : List AnnotTerm} {B : AnnotTerm} {e : Expr md},
      CtxOk m φ d Δa e → CtxOk m φ (d + k) (List.replicate k B ++ Δa) e
  | 0, _, _, _, _, hC => hC
  | k + 1, d, Δa, B, e, hC => by
    have ih := ctxOk_weakenTop_replicate k (B := B) hC
    have h1 := CtxOk.weakenTop (Ba := B) ih
    rwa [show d + k + 1 = d + (k + 1) by omega] at h1

private theorem ctxOk_weakenTop_append {env : Env md} {m : EnvModel V env} {φ : LevelParam → Nat} :
    ∀ (Γ : List AnnotTerm) {d : Nat} {Δa : List AnnotTerm} {e : Expr md},
      CtxOk m φ d Δa e → CtxOk m φ (d + Γ.length) (Γ ++ Δa) e
  | [], _, _, _, hC => hC
  | B :: Γ, d, Δa, e, hC => by
    have ih := ctxOk_weakenTop_append Γ hC
    have h1 := CtxOk.weakenTop (Ba := B) ih
    rw [show d + (B :: Γ).length = d + Γ.length + 1 by simp; omega]
    exact h1

private theorem infer_mkAppN_arg {env : Env md} {d : Nat} :
    ∀ {args : List (Expr md)} {fn T : Expr md},
      Ix.Kernel.Rules.Infer env .full d (Expr.mkAppN fn args) T →
      ∀ a ∈ args, ∃ ta, Ix.Kernel.Rules.Infer env .full d a ta
  | [], _, _, _, _, ha => nomatch ha
  | x :: args, fn, T, hinf, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · have go : ∀ (ys : List (Expr md)) (g U : Expr md),
          Ix.Kernel.Rules.Infer env .full d (Expr.mkAppN g ys) U →
          ∃ tg, Ix.Kernel.Rules.Infer env .full d g tg := by
        intro ys
        induction ys with
        | nil => intro g U h; exact ⟨U, h⟩
        | cons y ys ih =>
          intro g U h
          obtain ⟨tgy, hgy⟩ := ih (.app g y) U h
          obtain ⟨tg, _, _, _, _, htg, -⟩ := Ix.Kernel.Rules.Infer.app_inv hgy
          exact ⟨tg, htg⟩
      obtain ⟨tfx, hfx⟩ := go args (.app fn a) T hinf
      obtain ⟨_, _, _, _, ta, _, _, hta, -⟩ := Ix.Kernel.Rules.Infer.app_inv hfx
      exact ⟨ta, hta⟩
    · exact infer_mkAppN_arg (fn := .app fn x) hinf a ha'

private theorem infer_openPisAtFvars_plain {env : Env md} :
    ∀ {n d : Nat} {e rest st : Expr md} {fvs : List (Expr md)},
      Ix.Kernel.Rules.Infer env .full d e st →
      openPisAtFvars n e d = some (fvs, rest) →
      ∃ st', Ix.Kernel.Rules.Infer env .full (d + n) rest st'
  | 0, _, _, _, st, _, hinf, ho => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨-, rfl⟩ := ho
    exact ⟨st, hinf⟩
  | n + 1, d, .forallE dom body _, rest, st, fvs, hinf, ho => by
    simp only [openPisAtFvars] at ho
    cases ho' : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho'] at ho; exact nomatch ho
    | some p =>
      rw [ho'] at ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
      obtain ⟨_, _, bs, _, _, _, hbs, -⟩ := Ix.Kernel.Rules.Infer.forallE_inv hinf
      obtain ⟨st', hst'⟩ := infer_openPisAtFvars_plain hbs ho'
      exact ⟨st', by rwa [show d + 1 + n = d + (n + 1) by omega] at hst'⟩
  | _ + 1, _, .bvar _, _, _, _, _, ho | _ + 1, _, .fvar _ _, _, _, _, _, ho
  | _ + 1, _, .sort _, _, _, _, _, ho | _ + 1, _, .const _ _, _, _, _, _, ho
  | _ + 1, _, .app _ _, _, _, _, _, ho | _ + 1, _, .lam _ _ _, _, _, _, _, ho
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, ho | _ + 1, _, .lit _, _, _, _, _, ho
  | _ + 1, _, .proj _ _ _, _, _, _, _, ho => nomatch ho

private theorem infer_openPisAtFvars_ctxOk {μ : CheckMode} {env : Env md}
    (mp : EnvModelM V μ env) {φ : LevelParam → Nat} :
    ∀ {n d : Nat} {e rest st : Expr md} {fvs : List (Expr md)}
      {ea ra : AnnotTerm} {Γ Δa : List AnnotTerm},
      Ix.Kernel.Rules.Infer env .full d e st →
      openPisAtFvars n e d = some (fvs, rest) →
      denoteMeta mp.base2.acval env φ d e = some ea →
      PiTeleAV n ea Γ ra →
      CtxOk mp.base2 φ d Δa e →
      e.looseBVarsBounded 0 = true →
      Expr.LeavesBounded e →
      (∃ st', Ix.Kernel.Rules.Infer env .full (d + n) rest st') ∧
      CtxOk mp.base2 φ (d + n) (Γ ++ Δa) rest ∧
      (∀ x ∈ fvs, CtxOk mp.base2 φ (d + n) (Γ ++ Δa) x ∧ Expr.LeavesBounded x)
  | 0, d, e, rest, st, fvs, ea, ra, Γ, Δa, hinf, ho, _, hpt, hC, _, _ => by
    cases hpt
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨⟨st, hinf⟩, hC, fun _ hm => nomatch hm⟩
  | n + 1, d, .forallE dom body m, rest, st, fvs, ea, ra, Γ, Δa, hinf, ho, hden, hpt, hC, hlb, hLB => by
    simp only [openPisAtFvars] at ho
    cases ho' : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [ho'] at ho; exact nomatch ho
    | some p =>
      rw [ho'] at ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
      obtain ⟨u, v, A, B, Γ', rfl, rfl, hpt'⟩ := hpt.succ_inv
      obtain ⟨da, ba, hda, hba, hpiEq⟩ := denoteMeta_forallE_inv hden
      simp only [AnnotTerm.pi.injEq] at hpiEq
      obtain ⟨-, -, rfl, rfl⟩ := hpiEq
      obtain ⟨s, u', bs, v', hs, -, hbs, -⟩ := Ix.Kernel.Rules.Infer.forallE_inv hinf
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
      have hC_dom : CtxOk mp.base2 φ d Δa dom := CtxOk.forallE_ty hC
      have hC_body : CtxOk mp.base2 φ d Δa body :=
        hC.of_subset fun _ hl => by rw [Expr.fvarLeaves]; exact List.mem_append_right _ hl
      have hLB_dom : Expr.LeavesBounded dom := fun l hl =>
        hLB l (by rw [Expr.fvarLeaves]; exact List.mem_append_left _ hl)
      have hLB_body : Expr.LeavesBounded body := fun l hl =>
        hLB l (by rw [Expr.fvarLeaves]; exact List.mem_append_right _ hl)
      have hJS := judgeSoundW_rulesJW mp
      have hokA : ∀ ρ : Nat → V, Sat V Δa ρ → WellDenotedV V ρ A := by
        obtain ⟨sa, hsa⟩ := hJS.reads φ hs hC_dom.wScoped hlb.1 hLB_dom hC_dom hda
        exact (hJS.infer φ hs hC_dom.wScoped hlb.1 hLB_dom hC_dom hda hsa).1
      have hC_open : CtxOk mp.base2 φ (d + 1) (A :: Δa) (body.instantiate1 (.fvar d dom)) :=
        CtxOk.open hC_body hC_dom hda hokA
      have hC_fv0 : CtxOk mp.base2 φ (d + 1) (A :: Δa) (.fvar d dom) := by
        have hb0 : CtxOk mp.base2 φ d Δa (.bvar 0) :=
          CtxOk.of_fvarLeaves_nil hC.length (by simp [Expr.fvarLeaves])
        have h := CtxOk.open hb0 hC_dom hda hokA
        simpa [Expr.instantiate1] using h
      have hLB_fv0 : Expr.LeavesBounded (.fvar d dom : Expr md) := by
        intro l hl
        simp only [Expr.fvarLeaves, List.mem_cons] at hl
        rcases hl with rfl | hl'
        · exact hlb.1
        · exact hLB_dom l hl'
      have hLB_open : Expr.LeavesBounded (body.instantiate1 (.fvar d dom)) := by
        intro l hl
        rcases Ix.Kernel.Expr.fvarLeaves_instantiate1 body 0 hl with hl' | hl'
        · exact hLB_body l hl'
        · exact hLB_fv0 l hl'
      have hlb' : (body.instantiate1 (.fvar d dom)).looseBVarsBounded 0 = true :=
        Ix.Kernel.looseBVarsBounded_instantiate1 body 0 hlb.2 (d := d) (ty := dom)
      obtain ⟨⟨st', hst'⟩, hC_rest, hC_fvs⟩ :=
        infer_openPisAtFvars_ctxOk mp hbs ho' hba hpt' hC_open hlb' hLB_open
      have hΓ'len : Γ'.length = n := hpt'.length
      have hC_fv0' : CtxOk mp.base2 φ (d + (n + 1)) ((Γ' ++ [A]) ++ Δa) (.fvar d dom) := by
        have h := ctxOk_weakenTop_append Γ' hC_fv0
        rw [hΓ'len, show d + 1 + n = d + (n + 1) by omega] at h
        simpa only [List.append_assoc, List.singleton_append] using h
      refine ⟨⟨st', by rwa [show d + 1 + n = d + (n + 1) by omega] at hst'⟩,
        by
          rw [show d + 1 + n = d + (n + 1) by omega] at hC_rest
          simpa only [List.append_assoc, List.singleton_append] using hC_rest,
        fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hC_fv0', hLB_fv0⟩
      · obtain ⟨hCx, hLBx⟩ := hC_fvs x hx'
        rw [show d + 1 + n = d + (n + 1) by omega] at hCx
        exact ⟨by simpa only [List.append_assoc, List.singleton_append] using hCx, hLBx⟩
  | _ + 1, _, .bvar _, _, _, _, _, _, _, _, _, ho, _, _, _, _, _
  | _ + 1, _, .fvar _ _, _, _, _, _, _, _, _, _, ho, _, _, _, _, _
  | _ + 1, _, .sort _, _, _, _, _, _, _, _, _, ho, _, _, _, _, _
  | _ + 1, _, .const _ _, _, _, _, _, _, _, _, _, ho, _, _, _, _, _
  | _ + 1, _, .app _ _, _, _, _, _, _, _, _, _, ho, _, _, _, _, _
  | _ + 1, _, .lam _ _ _, _, _, _, _, _, _, _, _, ho, _, _, _, _, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, _, _, _, _, ho, _, _, _, _, _
  | _ + 1, _, .lit _, _, _, _, _, _, _, _, _, ho, _, _, _, _, _
  | _ + 1, _, .proj _ _ _, _, _, _, _, _, _, _, _, ho, _, _, _, _, _ => nomatch ho

private theorem expr_mkAppN_getAppFn_getAppArgs :
    ∀ (e : Expr md), Expr.mkAppN e.getAppFn e.getAppArgs = e
  | .app f a => by
    have hgo : ∀ (g : Expr md) (xs : List (Expr md)) (y : Expr md),
        Expr.mkAppN g (xs ++ [y]) = .app (Expr.mkAppN g xs) y := by
      intro g xs y
      induction xs generalizing g with
      | nil => rfl
      | cons x xs ih' => exact ih' (.app g x)
    simp only [Expr.getAppFn, Expr.getAppArgs]
    rw [hgo, expr_mkAppN_getAppFn_getAppArgs f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _
  | .forallE _ _ _ | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

/-- **Nested-pin grading directly from `Rules.Infer`** on the recursor's stored type:
requires NO extra pin-typing field in `UniformRecsProof` and works even when an index
domain is uninhabited (`Empty`). -/
theorem nestedPinGrade_of_infer {μ : CheckMode} {env : Env md}
    (mp : EnvModelM V μ env) {φ : LevelParam → Nat}
    {ty st : Expr md} {rP mI : Nat} (hle : rP ≤ mI)
    (htyf : ty.hasFvar = false) (htylb : ty.looseBVarsBounded 0 = true)
    (hinf : Ix.Kernel.Rules.Infer env .full 0 ty st)
    {pre : List (Expr md × BinderMeta)} {dom body : Expr md} {bm : BinderMeta}
    {D : Key md} {lvls : List Level} {pins : List (Expr md)}
    (hstrip : ty.stripPis mI = some (pre, .forallE dom body bm))
    (hfn : dom.getAppFn = .const D lvls)
    (hargs : dom.getAppArgs =
      pins.map (Expr.liftLooseBVars (mI - rP) 0) ++
        (List.range (mI - rP)).map (fun i => Expr.bvar (mI - rP - 1 - i)))
    {TVa RP : AnnotTerm} {ΓP : List AnnotTerm}
    (hden : denoteMeta mp.base2.acval env φ 0 ty = some TVa)
    (htowerP : PiTeleAV rP TVa ΓP RP)
    {pin : Expr md} (hpinMem : pin ∈ pins)
    (hpinf : pin.hasFvar = false) (hpinlb : pin.looseBVarsBounded rP = true)
    {vpa : AnnotTerm}
    (hvpden : denoteMeta mp.base2.acval env φ rP (openRev 0 rP pin) = some vpa)
    {ρ : Nat → V} {zs : List AnnotTerm} {restR : AnnotTerm}
    (hzslen : zs.length = rP)
    (hzsOk : ∀ z ∈ zs, WellDenotedV V ρ z)
    (hfit : TeleFitPA V ρ TVa zs restR) :
    WellDenotedV V ρ (Ix.Kernel.Model.AnnotTerm.instRevChain zs vpa) := by
  let k := mI - rP
  have hmI_eq : rP + k = mI := by omega
  obtain ⟨fvs, hoAll, hfvslen⟩ := openPisAtFvars_of_stripPis mI 0 hstrip
  rw [← hmI_eq] at hoAll
  obtain ⟨mid, hoP, hoK⟩ := openPisAtFvars_add rP k 0 hoAll
  rw [Nat.zero_add] at hoK
  let os := fvs.take rP
  let ifs := fvs.drop rP
  have hoslen : os.length = rP := by simp [os, hfvslen, hle]
  have hifslen : ifs.length = k := by simp [ifs, hfvslen, k]
  have hsplit : os ++ ifs = fvs := List.take_append_drop rP fvs
  have htyLeaves : ty.fvarLeaves = [] := fvarLeaves_eq_nil_of_not_hasFvar htyf
  have hC0 : CtxOk mp.base2 φ 0 [] ty := CtxOk.nil htyLeaves
  have hLB0 : Expr.LeavesBounded ty := fun l hl => by rw [htyLeaves] at hl; exact nomatch hl
  obtain ⟨⟨stMid, hinfMid⟩, _, hC_os⟩ :=
    infer_openPisAtFvars_ctxOk mp hinf hoP hden htowerP hC0 htylb hLB0
  simp only [Nat.zero_add, List.append_nil] at hinfMid hC_os
  obtain ⟨stDom, hinfDom⟩ := infer_openPisAtFvars_plain hinfMid hoK
  have hDomOpen : Expr.instSpine fvs (mI - 1) (.forallE dom body bm) =
      .forallE (Expr.instSpine fvs (mI - 1) dom) (Expr.instSpine fvs mI body) bm := by
    have go : ∀ (xs : List (Expr md)) (t : Nat) (d b : Expr md), xs.length ≤ t + 1 →
        Expr.instSpine xs t (.forallE d b bm) =
          .forallE (Expr.instSpine xs t d) (Expr.instSpine xs (t + 1) b) bm := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _; rfl
      | cons x xs ih =>
        intro t d b hlen
        show Expr.instSpine xs (t - 1) (.forallE (d.instantiate1 x t) (b.instantiate1 x (t + 1)) bm) = _
        cases xs with
        | nil => rfl
        | cons x' xs' =>
          cases t with
          | zero => simp at hlen
          | succ t' =>
            exact ih t' (d.instantiate1 x (t' + 1)) (b.instantiate1 x (t' + 2))
              (by simp at hlen ⊢; omega)
    cases fvs with
    | nil => rfl
    | cons x xs =>
      have hm : mI = xs.length + 1 := by simpa using hfvslen.symm
      rw [hm]
      simpa using go (x :: xs) xs.length dom body (by simp)
  rw [hmI_eq] at hinfDom
  rw [hDomOpen] at hinfDom
  obtain ⟨sDom, -, -, -, hinfDom', -⟩ := Ix.Kernel.Rules.Infer.forallE_inv hinfDom
  have hdomEq : dom = Expr.mkAppN (.const D lvls) dom.getAppArgs := by
    rw [← hfn]; exact (expr_mkAppN_getAppFn_getAppArgs dom).symm
  rw [hdomEq, instSpine_mkAppN] at hinfDom'
  have hosLb : ∀ x ∈ os, x.looseBVarsBounded 0 = true := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨dom_i, rfl⟩ := openPisAtFvars_getElem? hoP hi
    rfl
  have hpinLiftMem : pin.liftLooseBVars k 0 ∈ dom.getAppArgs := by
    rw [hargs]
    exact List.mem_append_left _ (List.mem_map_of_mem hpinMem)
  have hpinOpenMem : Expr.instSpine os (rP - 1) pin ∈
      dom.getAppArgs.map (Expr.instSpine fvs (mI - 1)) := by
    rw [List.mem_map]
    refine ⟨pin.liftLooseBVars k 0, hpinLiftMem, ?_⟩
    rw [← hsplit, ← hmI_eq, ← hoslen, ← hifslen]
    exact instSpine_append_liftLooseBVars hosLb (by rwa [hoslen])
  obtain ⟨tPin, hinfPin⟩ := infer_mkAppN_arg hinfDom' _ hpinOpenMem
  have hC_pinP : CtxOk mp.base2 φ rP ΓP (Expr.instSpine os (rP - 1) pin) := by
    refine ⟨htowerP.length, fun l hl => ?_⟩
    rcases fvarLeaves_instSpine os (rP - 1) pin l hl with h1 | ⟨x, hx, h2⟩
    · rw [fvarLeaves_eq_nil_of_not_hasFvar hpinf] at h1
      exact nomatch h1
    · exact (hC_os x hx).1.2 l h2
  have hLB_pin : Expr.LeavesBounded (Expr.instSpine os (rP - 1) pin) := by
    intro l hl
    rcases fvarLeaves_instSpine os (rP - 1) pin l hl with h1 | ⟨x, hx, h2⟩
    · rw [fvarLeaves_eq_nil_of_not_hasFvar hpinf] at h1
      exact nomatch h1
    · exact (hC_os x hx).2 l h2
  have hC_pin : CtxOk mp.base2 φ (rP + k) (List.replicate k (.sort 0) ++ ΓP)
      (Expr.instSpine os (rP - 1) pin) :=
    ctxOk_weakenTop_replicate k hC_pinP
  have hpinOpenLb : (Expr.instSpine os (rP - 1) pin).looseBVarsBounded 0 = true := by
    rw [← hoslen]
    exact looseBVarsBounded_instSpine os pin hosLb (by rwa [hoslen])
  have hcert : ∀ w0 : AnnotTerm,
      denoteMeta mp.base2.acval env φ (rP + k) (Expr.instSpine os (rP - 1) pin) = some w0 →
      ∀ σ : Nat → V, Sat V (List.replicate k (.sort 0) ++ ΓP) σ → WellDenotedV V σ w0 := by
    intro w0 hw0 σ hσ
    have hJS := judgeSoundW_rulesJW mp
    have hinfPin' : Ix.Kernel.Rules.Infer env .full (rP + k) (Expr.instSpine os (rP - 1) pin) tPin := by
      rwa [hmI_eq]
    obtain ⟨ta, hta⟩ := hJS.reads φ hinfPin' hC_pin.wScoped hpinOpenLb hLB_pin hC_pin hw0
    exact (hJS.infer φ hinfPin' hC_pin.wScoped hpinOpenLb hLB_pin hC_pin hw0 hta).1 σ hσ
  have hshape : ∀ (i : Nat) (x : Expr md), os[i]? = some x → ∃ dom_i, x = Expr.fvar i dom_i := by
    intro i x hx
    obtain ⟨dom_i, hEq⟩ := openPisAtFvars_getElem? hoP hx
    exact ⟨dom_i, by simpa using hEq⟩
  have hwsOs : ∀ x ∈ os, Expr.WScoped (rP + k) x := by
    intro x hx
    exact (hC_os x hx).1.wScoped.mono (Nat.le_add_right rP k)
  have hainst : ∀ (n : Key md) (ψ : LevelParam → Nat) (y : AnnotTerm) (k : Nat),
      (mp.base2.acval n ψ).inst y k = mp.base2.acval n ψ := fun n ψ y k =>
    AnnotTerm.inst_eq_self (mp.base2.acval n ψ)
      (Term.bvarsBelow.mono (Nat.zero_le k) (mp.base2.acval_erase n ψ ▸ mp.base2.cval_closed n ψ)) y
  exact Ix.Kernel.Model.nestedPinGrade
    mp.base2.acval_closed hainst mp.base2.acval_erase mp.base2.cval_closed
    hoslen hshape hwsOs hosLb hpinf hpinlb hvpden htowerP hcert hzslen hzsOk hfit

end NestedPinBridge

/-! ## Section 4.3: `Rules.Annot`/`Infer` spine & bit bridges, `ExprEqPW`/`WrapT` spine extraction, and `mkPisAV`/`mkLamsAV`/`TeleFitPA` bridges -/

section DefEqAndSpineBridges

variable {V : Type w} [SetTheory V] {md : Mode}

/-- `Rules.Annot` preserves `fvarConsistent d ty` on any `WScoped d` expression opened at `d`. -/
private theorem fvarConsistent_of_wscoped_lt {d : Nat} {ty : Expr md} :
    ∀ {e : Expr md}, Expr.WScoped d e → Expr.fvarConsistent d ty e := by
  intro e
  induction e with
  | fvar idx ty' =>
    intro hw heq
    simp only [Expr.WScoped] at hw
    exact absurd heq (Nat.ne_of_lt hw.1)
  | app f a ihf iha =>
    intro hw; simp only [Expr.WScoped] at hw; exact ⟨ihf hw.1, iha hw.2⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro hw; simp only [Expr.WScoped] at hw; exact ⟨iht hw.1, ihb hw.2⟩
  | letE t v b _ iht ihv ihb =>
    intro hw; simp only [Expr.WScoped] at hw; exact ⟨iht hw.1, ihv hw.2.1, ihb hw.2.2⟩
  | proj _ _ e ihe =>
    intro hw; simp only [Expr.WScoped] at hw; exact ihe hw
  | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial

private theorem fvarConsistent_instantiate1 {d : Nat} {ty : Expr md} :
    ∀ {e v : Expr md} (k : Nat),
      Expr.fvarConsistent d ty e → Expr.fvarConsistent d ty v →
      Expr.fvarConsistent d ty (e.instantiate1 v k) := by
  intro e
  induction e with
  | bvar i =>
    intro v k _ hv
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> trivial
  | fvar idx ty' =>
    intro v k he _
    exact he
  | app f a ihf iha =>
    intro v k he hv; exact ⟨ihf k he.1 hv, iha k he.2 hv⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro v k he hv; exact ⟨iht k he.1 hv, ihb (k + 1) he.2 hv⟩
  | letE t w b _ iht ihw ihb =>
    intro v k he hv; exact ⟨iht k he.1 hv, ihw k he.2.1 hv, ihb (k + 1) he.2.2 hv⟩
  | proj _ _ e ihe =>
    intro v k he hv; exact ihe k he hv
  | sort _ | const _ _ | lit _ => intro _ _ _ _; trivial

private theorem fvarConsistent_abstract1 {d d' : Nat} {ty : Expr md} :
    ∀ {e : Expr md} (k : Nat),
      Expr.fvarConsistent d ty e → Expr.fvarConsistent d ty (e.abstract1 d' k) := by
  intro e
  induction e with
  | fvar idx ty' =>
    intro k he
    simp only [Expr.abstract1]
    split
    · trivial
    · exact he
  | app f a ihf iha =>
    intro k he; exact ⟨ihf k he.1, iha k he.2⟩
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro k he; exact ⟨iht k he.1, ihb (k + 1) he.2⟩
  | letE t w b _ iht ihw ihb =>
    intro k he; exact ⟨iht k he.1, ihw k he.2.1, ihb (k + 1) he.2.2⟩
  | proj _ _ e ihe =>
    intro k he; exact ihe k he
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; trivial

private theorem annot_fvarConsistent {d₀ : Nat} {ty₀ : Expr md} :
    ∀ {d : Nat} {e e' : Expr md},
      Ix.Kernel.Rules.Annot d e e' →
      d₀ < d →
      Expr.fvarConsistent d₀ ty₀ e →
      Expr.fvarConsistent d₀ ty₀ e' := by
  intro d e e' han
  induction han with
  | bvar | fvar _ | sort | const | lit => intro _ hc; exact hc
  | app _ _ ihf iha => intro hlt hc; exact ⟨ihf hlt hc.1, iha hlt hc.2⟩
  | @forallE d1 ty bd ty' bd' mb pw _ _ iht ihb =>
    intro hlt hc
    have ht' := iht hlt hc.1
    have hfv : Expr.fvarConsistent d₀ ty₀ (.fvar d1 ty') := fun heq => absurd heq (Nat.ne_of_gt hlt)
    have hb' := ihb (Nat.lt_succ_of_lt hlt) (fvarConsistent_instantiate1 0 hc.2 hfv)
    exact ⟨ht', fvarConsistent_abstract1 0 hb'⟩
  | @lam d1 ty bd ty' bd' mb pw _ _ iht ihb =>
    intro hlt hc
    have ht' := iht hlt hc.1
    have hfv : Expr.fvarConsistent d₀ ty₀ (.fvar d1 ty') := fun heq => absurd heq (Nat.ne_of_gt hlt)
    have hb' := ihb (Nat.lt_succ_of_lt hlt) (fvarConsistent_instantiate1 0 hc.2 hfv)
    exact ⟨ht', fvarConsistent_abstract1 0 hb'⟩
  | proj _ ih => intro hlt hc; exact ih hlt hc
  | letE _ ih =>
    intro hlt hc; exact ih hlt (fvarConsistent_instantiate1 0 hc.2.2 hc.2.1)
  | letE' _ _ ihv ihb =>
    intro hlt hc; exact ihb hlt (fvarConsistent_instantiate1 0 hc.2.2 (ihv hlt hc.2.1))

/-- `Rules.Annot` preserves `fvarConsistent d ty`, giving `(body'.abstract1 d).instantiate1 (.fvar d ty') = body'`. -/
theorem annot_abstract1_instantiate1 {d : Nat} {ty' body body' : Expr md}
    (hwbody : Expr.WScoped d body)
    (hbbody : body.looseBVarsBounded 1 = true)
    (han : Ix.Kernel.Rules.Annot (d + 1) (body.instantiate1 (.fvar d ty')) body') :
    (body'.abstract1 d).instantiate1 (.fvar d ty') = body' := by
  have hcons0 : Expr.fvarConsistent d ty' (body.instantiate1 (.fvar d ty')) :=
    fvarConsistent_instantiate1 0 (fvarConsistent_of_wscoped_lt hwbody) (fun _ => rfl)
  have hcons : Expr.fvarConsistent d ty' body' :=
    annot_fvarConsistent han (Nat.lt_succ_self d) hcons0
  have hlb' : body'.looseBVarsBounded 0 = true :=
    Ix.Kernel.Model.annot_bounded han (Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 hbbody)
  exact Ix.Kernel.abstract1_instantiate1 body' 0 hcons hlb'

/-- Exact binder-list formula for `stripPis` after `instantiate1`. -/
theorem stripPis_instantiate1_exact :
    ∀ {n k : Nat} {e v : Expr md} {bs : List (Expr md × BinderMeta)} {body : Expr md},
      e.stripPis n = some (bs, body) →
      (e.instantiate1 v k).stripPis n =
        some ((bs.zipIdx k).map fun (p, j) => (p.1.instantiate1 v j, p.2),
              body.instantiate1 v (k + n))
  | 0, k, e, v, bs, body, hs => by
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp [Ix.Kernel.Expr.stripPis]
  | n + 1, k, .forallE ty bd mb, v, bs, body, hs => by
    simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
    obtain ⟨⟨bs0, body0⟩, hs0, heq⟩ := hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have ih := stripPis_instantiate1_exact (k := k + 1) (v := v) hs0
    simp only [Expr.instantiate1, Ix.Kernel.Expr.stripPis, ih, Option.map_some, List.zipIdx_cons,
      List.map_cons, Nat.add_assoc, Nat.add_comm 1 n]
  | _ + 1, _, .bvar _, _, _, _, hs | _ + 1, _, .fvar _ _, _, _, _, hs
  | _ + 1, _, .sort _, _, _, _, hs | _ + 1, _, .const _ _, _, _, _, hs
  | _ + 1, _, .app _ _, _, _, _, hs | _ + 1, _, .lam _ _ _, _, _, _, hs
  | _ + 1, _, .letE _ _ _ _, _, _, _, hs | _ + 1, _, .lit _, _, _, _, hs
  | _ + 1, _, .proj _ _ _, _, _, _, hs => by simp [Ix.Kernel.Expr.stripPis] at hs

/-- Walking `n` outer `∀`-binders through `Rules.Annot` simultaneously peels `openPisAtFvars`
on the annotated term `e'` and yields `Rules.Annot` on every opened domain and on the
opened body (opened with `e'`'s own `fvar`s). -/
theorem annot_openPisAtFvars :
    ∀ {n d : Nat} {e e' : Expr md} {bs : List (Expr md × BinderMeta)} {body : Expr md},
      Expr.WScoped d e → e.looseBVarsBounded 0 = true →
      Ix.Kernel.Rules.Annot d e e' → e.stripPis n = some (bs, body) →
      ∃ os' body',
        openPisAtFvars n e' d = some (os', body') ∧
        os'.length = n ∧
        Ix.Kernel.Rules.Annot (d + n) (Expr.instSpine os' (n - 1) body) body' ∧
        ∀ (i : Nat) (dom_i : Expr md) (bm_i : BinderMeta) (x_i : Expr md),
          bs[i]? = some (dom_i, bm_i) → os'[i]? = some x_i →
          ∃ dom'_i, x_i = .fvar (d + i) dom'_i ∧
            Ix.Kernel.Rules.Annot (d + i) (Expr.instSpine (os'.take i) (i - 1) dom_i) dom'_i
  | 0, d, e, e', bs, body, _, _, han, hs => by
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨[], e', rfl, rfl, by simpa [Expr.instSpine] using han, fun _ _ _ _ h _ => nomatch h⟩
  | n + 1, d, e, e', bs, body, hw, hlb, han, hs => by
    cases e with
    | forallE ty bd mb =>
      simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
      obtain ⟨⟨bs0, body0⟩, hs0, heq⟩ := hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      cases han with
      | forallE hty hbd =>
        rename_i ty' bd' pw'
        simp only [Expr.WScoped] at hw
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
        have hwty' := Ix.Kernel.Model.annot_wscoped hty hw.1
        have hreopen : (bd'.abstract1 d).instantiate1 (.fvar d ty') = bd' :=
          annot_abstract1_instantiate1 hw.2 hlb.2 hbd
        have hs_inst := stripPis_instantiate1_exact (k := 0) (v := .fvar d ty') hs0
        simp only [Nat.zero_add] at hs_inst
        obtain ⟨os', body', ho', hlen', hanBody', hdoms'⟩ :=
          annot_openPisAtFvars (hwty'.instantiate1 0 hw.2)
            (Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 hlb.2) hbd hs_inst
        refine ⟨.fvar d ty' :: os', body', ?_, by simp [hlen'], ?_, ?_⟩
        · simp only [openPisAtFvars, hreopen, ho']
        · have hbdEq : Expr.instSpine (.fvar d ty' :: os') (n + 1 - 1) body0 =
              Expr.instSpine os' (n - 1) (body0.instantiate1 (.fvar d ty') n) := by
            cases n with
            | zero =>
              have hnil : os' = [] := List.eq_nil_of_length_eq_zero hlen'
              subst hnil; rfl
            | succ n' => rfl
          rw [hbdEq, show d + (n + 1) = d + 1 + n by omega]
          exact hanBody'
        · intro i dom_i bm_i x_i hbi hxi
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbi hxi
            obtain ⟨rfl, rfl⟩ := hbi
            subst hxi
            exact ⟨ty', rfl, by simpa [Expr.instSpine] using hty⟩
          | succ i' =>
            simp only [List.getElem?_cons_succ] at hbi hxi
            have hbi' : ((bs0.zipIdx 0).map fun (p, k) => (p.1.instantiate1 (.fvar d ty') k, p.2))[i']? =
                some (dom_i.instantiate1 (.fvar d ty') i', bm_i) := by
              rw [List.getElem?_map, List.getElem?_zipIdx, hbi]
              simp
            obtain ⟨dom'_i, hxEq, han_i⟩ := hdoms' i' _ bm_i x_i hbi' hxi
            refine ⟨dom'_i, by rw [hxEq, show d + (i' + 1) = d + 1 + i' by omega], ?_⟩
            have hdomEq : Expr.instSpine ((.fvar d ty' :: os').take (i' + 1)) (i' + 1 - 1) dom_i =
                Expr.instSpine (os'.take i') (i' - 1) (dom_i.instantiate1 (.fvar d ty') i') := by
              cases i' with
              | zero => rfl
              | succ _ => rfl
            rw [hdomEq, show d + (i' + 1) = d + 1 + i' by omega]
            exact han_i
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Ix.Kernel.Expr.stripPis] at hs

/-- `Rules.Annot` preserves iterated applications (`Expr.mkAppN`). -/
theorem annot_mkAppN {d : Nat} :
    ∀ {f : Expr md} {args : List (Expr md)} {e' : Expr md},
      Ix.Kernel.Rules.Annot d (Expr.mkAppN f args) e' →
      ∃ f' args', e' = Expr.mkAppN f' args' ∧ args'.length = args.length ∧
        Ix.Kernel.Rules.Annot d f f' ∧
        ∀ (i : Nat) (a a' : Expr md),
          args[i]? = some a → args'[i]? = some a' → Ix.Kernel.Rules.Annot d a a' := by
  intro f args
  induction args generalizing f with
  | nil =>
    intro e' han
    exact ⟨e', [], rfl, rfl, han, fun _ _ _ h _ => nomatch h⟩
  | cons a rest ih =>
    intro e' han
    obtain ⟨fa', rest', rfl, hlen, hfa, hrest⟩ := ih (f := .app f a) han
    cases hfa with
    | app hf ha =>
      rename_i f' a'
      refine ⟨f', a' :: rest', rfl, by simp [hlen], hf, fun i x x' hx hx' => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hx'
        subst hx; subst hx'; exact ha
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hx hx'
        exact hrest i' x x' hx hx'

/-- Inferring `Expr.mkAppN (.fvar k tf) args` where `tf` has a Π-to-Sort type of exact arity
`args.length` produces that `.sort u` directly (since `.forallE` is rigid under `Rules.Red`). -/
theorem infer_mkAppN_fvar_forallE_sort {env : Env md} {d k : Nat} {u : Level}
    {tf ty : Expr md} {args : List (Expr md)} {bs : List (Expr md × BinderMeta)}
    (hinf : Ix.Kernel.Rules.Infer env .full d (Expr.mkAppN (.fvar k tf) args) ty)
    (hs : tf.stripPis args.length = some (bs, .sort u)) :
    ty = .sort u := by
  have hdet : ∀ (n : Nat) (e1 : Expr md) (bs1 : List (Expr md × BinderMeta)) (body1 : Expr md),
      e1.stripPis n = some (bs1, body1) →
      ∀ (e2 : Expr md) (ts : List (Expr md)) (t2 : Expr md),
        ts.length = n →
        Ix.Kernel.Rules.Infer env .full d (Expr.mkAppN e2 ts) t2 →
        (∀ t0, Ix.Kernel.Rules.Infer env .full d e2 t0 → t0 = e1) →
        t2 = body1.instSpine ts (n - 1) := by
    intro n
    induction n with
    | zero =>
      intro e1 bs1 body1 hs1 e2 ts t2 hts hi2 hdet2
      cases ts with
      | nil =>
        simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs1
        obtain ⟨_, rfl⟩ := hs1
        simp only [Expr.mkAppN] at hi2
        simpa [Expr.instSpine] using hdet2 t2 hi2
      | cons _ _ => simp at hts
    | succ n ih' =>
      intro e1 bs1 body1 hs1 e2 ts t2 hts hi2 hdet2
      cases ts with
      | nil => simp at hts
      | cons x xs =>
        cases e1 with
        | forallE d0 b0 m0 =>
          simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs1
          obtain ⟨⟨bs0, b1⟩, hs0, heq⟩ := hs1
          obtain ⟨_, rfl⟩ := Prod.mk.inj heq
          have hi2' : Ix.Kernel.Rules.Infer env .full d (Expr.mkAppN (.app e2 x) xs) t2 := hi2
          have hdet_app : ∀ tx, Ix.Kernel.Rules.Infer env .full d (.app e2 x) tx →
              tx = Expr.instantiate1 b0 x := by
            intro tx htx
            obtain ⟨tf0, dom0, bd0, mt0, _, he2', hred0, _, _, rfl⟩ :=
              Ix.Kernel.Rules.Infer.app_inv htx
            have htf0 : tf0 = .forallE d0 b0 m0 := hdet2 tf0 he2'
            subst htf0
            have hrig := Ix.Kernel.Rules.Red.rigid hred0 rfl
            obtain ⟨rfl, rfl, rfl⟩ := Expr.forallE.inj hrig
            rfl
          have hsx := stripPis_instantiate1_exact (k := 0) (v := x) hs0
          simp only [Nat.zero_add] at hsx
          have hrec := ih' (Expr.instantiate1 b0 x) _ (b1.instantiate1 x n) hsx (.app e2 x) xs t2
            (by simpa using hts) hi2' hdet_app
          cases n with
          | zero =>
            have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hts)
            subst hxs; exact hrec
          | succ _ => exact hrec
        | _ => simp [Ix.Kernel.Expr.stripPis] at hs1
  have hsort : ty = (Expr.sort u).instSpine args (args.length - 1) :=
    hdet args.length tf bs (.sort u) hs (.fvar k tf) args ty rfl hinf
      (fun _ ht0 => Ix.Kernel.Rules.Infer.fvar_inv ht0)
  have hinstSort : ∀ (ls : List (Expr md)) (m : Nat),
      (Expr.sort (md := md) u).instSpine ls m = .sort u := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons _ rest ihs => intro m; exact ihs (m - 1)
  rw [hsort, hinstSort]

/-- If `e` infers a type via `Rules.Infer`, peels `n` outer `∀`-binders via `openPisAtFvars n e d`,
and every inference on the opened body yields `.sort u`, then EVERY one of the `n` peeled
`∀`-binders has `pw` evaluating to `0` iff `u.eval ψ = 0`. -/
theorem infer_openPisAtFvars_pw_iff {env : Env md} {u : Level} :
    ∀ {n d : Nat} {e ty : Expr md} {os : List (Expr md)} {body : Expr md}
      {bs : List (Expr md × BinderMeta)} {bodyS : Expr md},
      Ix.Kernel.Rules.Infer env .full d e ty →
      openPisAtFvars n e d = some (os, body) →
      e.stripPis n = some (bs, bodyS) →
      (∀ ty', Ix.Kernel.Rules.Infer env .full (d + n) body ty' → ty' = .sort u) →
      (∃ v, ty = .sort v ∧ ∀ ψ : LevelParam → Nat, v.eval ψ = 0 ↔ u.eval ψ = 0) ∧
      ∀ b ∈ bs, ∀ ψ : LevelParam → Nat, pwBit ψ b.2.pw = 0 ↔ u.eval ψ = 0
  | 0, d, e, ty, os, body, bs, bodyS, hinf, ho, hs, hbd => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨⟨u, hbd ty (by simpa using hinf), fun _ => Iff.rfl⟩, fun _ h => nomatch h⟩
  | n + 1, d, e, ty, os, body, bs, bodyS, hinf, ho, hs, hbd => by
    cases e with
    | forallE dom bd mb =>
      simp only [openPisAtFvars] at ho
      cases ho0 : openPisAtFvars n (bd.instantiate1 (.fvar d dom)) (d + 1) with
      | none => rw [ho0] at ho; exact nomatch ho
      | some p =>
        obtain ⟨os0, body0⟩ := p
        rw [ho0] at ho
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
        simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
        obtain ⟨⟨bs0, bodyS0⟩, hs0, heqS⟩ := hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqS
        obtain ⟨s, u0, bsTy, v0, _, _, hinfBd, hredV, hpw, rfl⟩ :=
          Ix.Kernel.Rules.Infer.forallE_inv hinf
        have hsInst := stripPis_instantiate1_exact (k := 0) (v := .fvar d dom) hs0
        simp only [Nat.zero_add] at hsInst
        have hbd' : ∀ ty', Ix.Kernel.Rules.Infer env .full ((d + 1) + n) body0 ty' → ty' = .sort u := by
          intro ty' h'
          exact hbd ty' (by rwa [show d + (n + 1) = (d + 1) + n by omega])
        obtain ⟨⟨vRec, rfl, hvIff⟩, hrest⟩ :=
          infer_openPisAtFvars_pw_iff hinfBd ho0 hsInst hbd'
        have hvEq : v0 = vRec := Ix.Kernel.Rules.Red.sort_eq hredV
        subst hvEq
        refine ⟨⟨.imax u0 v0, rfl, fun ψ => ?_⟩, fun b hb ψ => ?_⟩
        · simp only [Level.eval]
          by_cases hv : v0.eval ψ = 0
          · simp only [hv, ↓reduceIte, true_iff]
            exact (hvIff ψ).mp hv
          · have hne : (u0.eval ψ).max (v0.eval ψ) ≠ 0 := by
              unfold Nat.max; omega
            simp only [hv, ↓reduceIte, hne, false_iff]
            exact mt (hvIff ψ).mpr hv
        · simp only [List.mem_cons] at hb
          rcases hb with rfl | hb'
          · rw [← hpw, pwBit_zeronessOf]
            have h0 := hvIff ψ
            by_cases hv : v0.eval ψ = 0
            · simp [hv, h0.mp hv]
            · simp [hv, mt h0.mpr hv]
          · obtain ⟨i, hilt, rfl⟩ := List.mem_iff_getElem.mp hb'
            have hmem' : (bs0[i].1.instantiate1 (.fvar d dom) i, bs0[i].2) ∈
                ((bs0.zipIdx 0).map fun (p, k) => (p.1.instantiate1 (.fvar d dom) k, p.2)) := by
              refine List.mem_map.mpr ⟨(bs0[i], i), ?_, rfl⟩
              have hzip : (bs0.zipIdx 0)[i]? = some (bs0[i], i) := by
                simp [List.getElem?_zipIdx, List.getElem?_eq_getElem hilt]
              exact List.mem_of_getElem? hzip
            exact hrest _ hmem' ψ
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [openPisAtFvars] at ho

/-- **Inhabited `mkPisAV` equality inversion for nonzero-bit telescopes**:
if `f ∈ˢ interp V ρ (mkPisAV ab₁ B₁)` and `interp V ρ (mkPisAV ab₁ B₁) = interp V ρ (mkPisAV ab₂ B₂)`
where both telescopes have length `xs.length` and every binder bit is nonzero, then
`TeleFitPA V ρ (mkPisAV ab₂ B₂) xs rest₂` transfers directly to `ab₁` and equates the
codomains `interp V ρ rest₂ = interp V (consList (xs.map (interp V ρ)) ρ) B₁`! -/
theorem teleFitPA_of_mkPisAV_eq_pos :
    ∀ {ab₁ ab₂ : List (Nat × Nat × AnnotTerm)} {B₁ B₂ : AnnotTerm} {ρ : Nat → V}
      {xs : List AnnotTerm} {rest₂ : AnnotTerm} {f : V},
      ab₁.length = ab₂.length →
      xs.length = ab₂.length →
      (∀ d ∈ ab₁, d.2.1 ≠ 0) →
      (∀ d ∈ ab₂, d.2.1 ≠ 0) →
      f ∈ˢ interp V ρ (mkPisAV ab₁ B₁) →
      interp V ρ (mkPisAV ab₁ B₁) = interp V ρ (mkPisAV ab₂ B₂) →
      TeleFitPA V ρ (mkPisAV ab₂ B₂) xs rest₂ →
      SpineFit ρ (ab₁.map (·.2.2)) (xs.map (interp V ρ)) ∧
      interp V ρ rest₂ = interp V (consList (xs.map (interp V ρ)) ρ) B₁
  | [], [], B₁, B₂, ρ, [], rest₂, _, _, _, _, _, _, heq, hfit => by
    cases hfit
    exact ⟨trivial, heq.symm⟩
  | [], _ :: _, _, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, _ :: _, _, _, _, [], _, _, _, hxl, _, _, _, _, _ => by simp at hxl
  | [], [], _, _, _, _ :: _, _, _, _, hxl, _, _, _, _, _ => by simp at hxl
  | (u₁, v₁, A₁) :: ab₁, (u₂, v₂, A₂) :: ab₂, B₁, B₂, ρ, a :: xs, rest₂, f,
      hlen, hxl, hp₁, hp₂, hf, heq, hfit => by
    have hv₁ : v₁ ≠ 0 := hp₁ (u₁, v₁, A₁) (.head _)
    have hv₂ : v₂ ≠ 0 := hp₂ (u₂, v₂, A₂) (.head _)
    have hp₁' : ∀ d ∈ ab₁, d.2.1 ≠ 0 := fun d hd => hp₁ d (.tail _ hd)
    have hp₂' : ∀ d ∈ ab₂, d.2.1 ≠ 0 := fun d hd => hp₂ d (.tail _ hd)
    simp only [mkPisAV, interp_pi, piR_pos hv₁, piR_pos hv₂] at hf heq
    obtain ⟨hA, hB⟩ := piSet_eq_inv heq ⟨f, hf⟩
    cases hfit with
    | cons ha hrest =>
      have ha₁ : interp V ρ a ∈ˢ interp V ρ A₁ := hA.symm ▸ ha
      have hf₁ : app f (interp V ρ a) ∈ˢ interp V (cons (interp V ρ a) ρ) (mkPisAV ab₁ B₁) :=
        app_mem_of_mem_piSet hf ha₁
      have hBeq : interp V (cons (interp V ρ a) ρ) (mkPisAV ab₁ B₁) =
          interp V (cons (interp V ρ a) ρ) (mkPisAV ab₂ B₂) := hB (interp V ρ a) ha₁
      rw [mkPisAV_inst] at hrest
      let ab₂' := ab₂.zipIdx.map fun (p, j) => (p.1, p.2.1, p.2.2.inst a (0 + j))
      let B₂' := B₂.inst a (0 + ab₂.length)
      let ab₁' := ab₁.zipIdx.map fun (p, j) => (p.1, p.2.1, p.2.2.inst a (0 + j))
      let B₁' := B₁.inst a (0 + ab₁.length)
      have hmk₁ : interp V ρ (mkPisAV ab₁' B₁') =
          interp V (cons (interp V ρ a) ρ) (mkPisAV ab₁ B₁) := by
        have h1 : mkPisAV ab₁' B₁' = (mkPisAV ab₁ B₁).inst a 0 := (mkPisAV_inst ab₁ B₁ a 0).symm
        rw [h1, interp_inst0]
      have hmk₂ : interp V ρ (mkPisAV ab₂' B₂') =
          interp V (cons (interp V ρ a) ρ) (mkPisAV ab₂ B₂) := by
        have h1 : mkPisAV ab₂' B₂' = (mkPisAV ab₂ B₂).inst a 0 := (mkPisAV_inst ab₂ B₂ a 0).symm
        rw [h1, interp_inst0]
      have hp₁'' : ∀ d ∈ ab₁', d.2.1 ≠ 0 := by
        intro d hd
        obtain ⟨⟨p, j⟩, hpj, rfl⟩ := List.mem_map.mp hd
        obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hpj
        simp only [List.getElem_zipIdx, Prod.mk.injEq] at heq
        exact hp₁' p (heq.1 ▸ List.getElem_mem (by simpa using hlt))
      have hp₂'' : ∀ d ∈ ab₂', d.2.1 ≠ 0 := by
        intro d hd
        obtain ⟨⟨p, j⟩, hpj, rfl⟩ := List.mem_map.mp hd
        obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hpj
        simp only [List.getElem_zipIdx, Prod.mk.injEq] at heq
        exact hp₂' p (heq.1 ▸ List.getElem_mem (by simpa using hlt))
      obtain ⟨hsp', hres'⟩ := teleFitPA_of_mkPisAV_eq_pos (ab₁ := ab₁') (ab₂ := ab₂')
        (B₁ := B₁') (B₂ := B₂') (f := app f (interp V ρ a))
        (by simp [ab₁', ab₂']; simpa using hlen)
        (by simp [ab₂']; simpa using hxl)
        hp₁'' hp₂'' (hmk₁.symm ▸ hf₁) (hmk₁.trans (hBeq.trans hmk₂.symm)) hrest
      have hsp_uninst : ∀ (es : List (Nat × Nat × AnnotTerm)) (k : Nat) (pre : List V) (ys : List V),
          pre.length = k →
          SpineFit (consList pre ρ) ((es.zipIdx k).map fun (p, j) => p.2.2.inst a j) ys →
          SpineFit (consList pre (cons (interp V ρ a) ρ)) (es.map (·.2.2)) ys := by
        intro es
        induction es with
        | nil => intro _ _ ys _ h; cases ys with | nil => trivial | cons _ _ => exact h.elim
        | cons e es ih =>
          intro k pre ys hpk h
          cases ys with
          | nil => exact h.elim
          | cons y ys =>
            simp only [List.zipIdx_cons, List.map_cons, SpineFit] at h ⊢
            have h1 := h.1
            rw [interp_inst, ← hpk, shiftE_consList, instE_consList_eq_cons] at h1
            refine ⟨h1, ?_⟩
            have h2 := ih (k + 1) (pre ++ [y]) ys (by simp [hpk])
              (by simpa [consList_append, consList_cons] using h.2)
            simpa [consList_append, consList_cons] using h2
      have hmap₁ : ab₁'.map (·.2.2) = (ab₁.zipIdx 0).map fun (p, j) => p.2.2.inst a j := by
        simp [ab₁', List.map_map, Function.comp_def]
      rw [hmap₁] at hsp'
      have hsp1 := hsp_uninst ab₁ 0 [] (xs.map (interp V ρ)) rfl hsp'
      refine ⟨⟨ha₁, hsp1⟩, ?_⟩
      rw [hres']
      have hlen_xs : (xs.map (interp V ρ)).length = ab₁.length := by
        simp only [List.length_map]
        have h1 : ab₁.length = ab₂.length := by simpa using hlen
        have h2 : xs.length = ab₂.length := by simpa using hxl
        omega
      simp only [B₁', Nat.zero_add, List.map_cons, consList_cons]
      rw [interp_inst, ← hlen_xs, shiftE_consList, instE_consList_eq_cons]
      rfl

/-- Applying a `WellDenotedV` term whose value is `pt` (the `Prop` regime) to any list of
`WellDenotedV` arguments stays `WellDenotedV` and evaluates to `pt`. -/
theorem wellDenotedV_mkAppN_pt {ρ : Nat → V} :
    ∀ {f : AnnotTerm} {args : List AnnotTerm},
      WellDenotedV V ρ f →
      interp V ρ f = pt →
      (∀ a ∈ args, WellDenotedV V ρ a) →
      WellDenotedV V ρ (AnnotTerm.mkAppN f args) ∧ interp V ρ (AnnotTerm.mkAppN f args) = pt := by
  intro f args
  induction args generalizing f with
  | nil => intro hwf hpt _; exact ⟨hwf, hpt⟩
  | cons a args ih =>
    intro hwf hpt hwa
    have ha := hwa a (.head _)
    have hfa : WellDenotedV V ρ (.app f a) := by
      refine ⟨?_, ?_⟩
      · rw [WellDenoted_app]
        refine ⟨hwf.1, ha.1, 0, sing (interp V ρ a), fun _ => truthVal True, ?_, ?_, ?_⟩
        · rw [hpt, piR_zero]
          exact pt_mem_truthVal fun _ _ => ⟨pt, pt_mem_truthVal trivial⟩
        · exact mem_sing.mpr rfl
        · intro _ _ _
          exact truthVal_mem_univZero True
      · rw [AnnotValid_app]; exact ⟨hwf.2, ha.2⟩
    have hfa_pt : interp V ρ (.app f a) = pt := by
      rw [interp_app, hpt, app_pt]
    exact ih hfa hfa_pt (fun x hx => hwa x (.tail _ hx))

theorem ExprEqPW.stripPis :
    ∀ {n : Nat} {e₁ e₂ : Expr md} {bs₁ : List (Expr md × BinderMeta)} {body₁ : Expr md},
      ExprEqPW e₁ e₂ → e₁.stripPis n = some (bs₁, body₁) →
      ∃ bs₂ body₂, e₂.stripPis n = some (bs₂, body₂) ∧ bs₁.length = bs₂.length ∧
        ExprEqPW body₁ body₂ ∧
        ∀ (i : Nat) (b₁ b₂ : Expr md × BinderMeta), bs₁[i]? = some b₁ → bs₂[i]? = some b₂ →
          ExprEqPW b₁.1 b₂.1 ∧ ∀ φ : LevelParam → Nat, pwBit φ b₁.2.pw = pwBit φ b₂.2.pw
  | 0, e₁, e₂, bs₁, body₁, he, hs => by
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨[], e₂, rfl, rfl, he, fun _ _ _ h _ => nomatch h⟩
  | n + 1, e₁, e₂, bs₁, body₁, he, hs => by
    cases e₁ with
    | forallE dom₁ b₁ m₁ =>
      simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
      obtain ⟨⟨bs₁', body₁'⟩, hsb₁, heq⟩ := hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      cases e₂ with
      | forallE dom₂ b₂ m₂ =>
        obtain ⟨bs₂', body₂, hsb₂, hlen', hbd', hdoms'⟩ := ExprEqPW.stripPis he.2.1 hsb₁
        refine ⟨(dom₂, m₂) :: bs₂', body₂,
          Ix.Kernel.Semantics.stripPis_succ_forallE (t := dom₂) (m := m₂) hsb₂,
          by simp [hlen'], hbd', fun i x₁ x₂ hx₁ hx₂ => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx₁ hx₂
          subst hx₁; subst hx₂
          exact ⟨he.1, he.2.2⟩
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hx₁ hx₂
          exact hdoms' i' x₁ x₂ hx₁ hx₂
      | _ => exact False.elim he
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Ix.Kernel.Expr.stripPis] at hs

theorem ExprEqPW.getAppFn_getAppArgs {e₁ e₂ : Expr md} (he : ExprEqPW e₁ e₂) :
    ExprEqPW e₁.getAppFn e₂.getAppFn ∧
    e₁.getAppArgs.length = e₂.getAppArgs.length ∧
    ∀ (i : Nat) (a₁ a₂ : Expr md),
      e₁.getAppArgs[i]? = some a₁ → e₂.getAppArgs[i]? = some a₂ → ExprEqPW a₁ a₂ := by
  induction e₁ generalizing e₂ with
  | app f₁ a₁ ihf _ =>
    cases e₂ with
    | app f₂ a₂ =>
      obtain ⟨hfn, hlen, hargs⟩ := ihf he.1
      refine ⟨hfn, by simp [Expr.getAppArgs, hlen], fun i x₁ x₂ hx₁ hx₂ => ?_⟩
      simp only [Expr.getAppArgs] at hx₁ hx₂
      by_cases hi : i < f₁.getAppArgs.length
      · rw [List.getElem?_append_left hi] at hx₁
        rw [List.getElem?_append_left (by omega)] at hx₂
        exact hargs i x₁ x₂ hx₁ hx₂
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hx₁
        rw [List.getElem?_append_right (by omega)] at hx₂
        rw [← hlen] at hx₂
        cases hd : i - f₁.getAppArgs.length with
        | zero =>
          rw [hd] at hx₁ hx₂
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx₁ hx₂
          subst hx₁; subst hx₂
          exact he.2
        | succ _ => rw [hd] at hx₁; simp at hx₁
    | _ => exact False.elim he
  | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    cases e₂ with
    | app _ _ => exact False.elim he
    | _ => exact ⟨he, rfl, fun _ _ _ h _ => nomatch h⟩

theorem WrapT.getAppFn_getAppArgs {find? : Key md → Option (ConstantInfo md)}
    {e₁ e₂ : Expr md} (hw : Ix.Kernel.Semantics.WrapT find? e₁ e₂) :
    Ix.Kernel.Semantics.WrapT find? e₁.getAppFn e₂.getAppFn ∧
    e₁.getAppArgs.length = e₂.getAppArgs.length ∧
    ∀ (i : Nat) (a₁ a₂ : Expr md),
      e₁.getAppArgs[i]? = some a₁ → e₂.getAppArgs[i]? = some a₂ →
        Ix.Kernel.Semantics.WrapT find? a₁ a₂ := by
  induction hw with
  | @app f₁ a₁ f₂ a₂ hf ha ihf _ =>
    obtain ⟨hfn, hlen, hargs⟩ := ihf
    refine ⟨hfn, by simp [Expr.getAppArgs, hlen], fun i x₁ x₂ hx₁ hx₂ => ?_⟩
    simp only [Expr.getAppArgs] at hx₁ hx₂
    by_cases hi : i < f₁.getAppArgs.length
    · rw [List.getElem?_append_left hi] at hx₁
      rw [List.getElem?_append_left (by omega)] at hx₂
      exact hargs i x₁ x₂ hx₁ hx₂
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hx₁
      rw [List.getElem?_append_right (by omega)] at hx₂
      rw [← hlen] at hx₂
      cases hd : i - f₁.getAppArgs.length with
      | zero =>
        rw [hd] at hx₁ hx₂
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx₁ hx₂
        subst hx₁; subst hx₂
        exact ha
      | succ _ => rw [hd] at hx₁; simp at hx₁
  | bvar _ => exact ⟨.bvar _, rfl, fun _ _ _ h _ => nomatch h⟩
  | fvar _ _ _ => exact ⟨.fvar _ _ _, rfl, fun _ _ _ h _ => nomatch h⟩
  | sort h => exact ⟨.sort h, rfl, fun _ _ _ h _ => nomatch h⟩
  | const h => exact ⟨.const h, rfl, fun _ _ _ h _ => nomatch h⟩
  | lit _ => exact ⟨.lit _, rfl, fun _ _ _ h _ => nomatch h⟩
  | lam h1 h2 h3 h4 => exact ⟨.lam h1 h2 h3 h4, rfl, fun _ _ _ h _ => nomatch h⟩
  | forallE h1 h2 h3 h4 => exact ⟨.forallE h1 h2 h3 h4, rfl, fun _ _ _ h _ => nomatch h⟩
  | proj h => exact ⟨.proj h, rfl, fun _ _ _ h _ => nomatch h⟩

/-- A `ConsumeStar` chain starting at an inductive-headed application is always reflexive
(an `.indInfo` constant is never a `.defnInfo` wrapper). -/
theorem consumeStar_ind_eq {env : Env md} {C : Key md} {cv : ConstantVal md} {caps : IndCaps md}
    (hf : env.find? C = some (.indInfo cv caps)) {e a : Expr md} {us : List Level}
    (hfn : e.getAppFn = .const C us) (hc : Ix.Kernel.Semantics.ConsumeStar env.find? e a) :
    a = e := by
  cases hc with
  | refl => rfl
  | @step _ mid _ hstep _ =>
    obtain ⟨w, ws, rest, rfl, hw⟩ := Ix.Kernel.Semantics.consumeWrapper_inv hstep
    have hfn' : (Expr.mkAppN (.const w ws) (mid :: rest)).getAppFn = .const w ws := by
      rw [Ix.Kernel.Expr.getAppFn_mkAppN]; rfl
    rw [hfn'] at hfn
    obtain ⟨rfl, -⟩ := Expr.const.inj hfn
    simp [Ix.Kernel.Semantics.wrapperArity, hf] at hw

/-- `WellDenotedV` of a `mkPisAV` telescope. -/
theorem wellDenotedV_mkPisAV :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {body : AnnotTerm} {ρ : Nat → V},
      (∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ab[i]? = some p →
        ∀ pre : List V, SpineFit ρ ((ab.take i).map (·.2.2)) pre →
          WellDenotedV V (consList pre ρ) p.2.2 ∧
          (p.2.1 = 0 → ∀ x, x ∈ˢ interp V (consList pre ρ) p.2.2 →
            interp V (cons x (consList pre ρ)) (mkPisAV (ab.drop (i + 1)) body) ∈ˢ (univZero : V))) →
      (∀ xs : List V, SpineFit ρ (ab.map (·.2.2)) xs → WellDenotedV V (consList xs ρ) body) →
      WellDenotedV V ρ (mkPisAV ab body)
  | [], _, _, _, hbody => by
    have h := hbody [] trivial
    simpa [mkPisAV] using h
  | (u, v, A) :: ab, body, ρ, hdoms, hbody => by
    have h0 := hdoms 0 (u, v, A) rfl [] trivial
    simp only [consList_nil, List.drop_succ_cons, List.drop_zero] at h0
    have hrest : ∀ x, x ∈ˢ interp V ρ A → WellDenotedV V (cons x ρ) (mkPisAV ab body) := by
      intro x hx
      refine wellDenotedV_mkPisAV (fun i p hp pre hsp => ?_) (fun xs hsp => hbody (x :: xs) ⟨hx, hsp⟩)
      have h := hdoms (i + 1) p (by simpa using hp) (x :: pre) ⟨hx, hsp⟩
      simpa [consList_cons] using h
    refine ⟨?_, ?_⟩
    · show WellDenoted V ρ (.pi u v A (mkPisAV ab body))
      rw [WellDenoted_pi]
      exact ⟨h0.1.1, fun x hx => (hrest x hx).1⟩
    · show AnnotValid V ρ (.pi u v A (mkPisAV ab body))
      rw [AnnotValid_pi]
      exact ⟨h0.1.2, fun x hx => (hrest x hx).2, h0.2⟩

/-- Iterated `piR` over a list of `(bit, domain)` pairs and a semantic codomain family. -/
noncomputable def piRTele (ρ : Nat → V) : List (Nat × AnnotTerm) → (List V → V) → V
  | [], B => B []
  | (v, A) :: ds, B => piR v (interp V ρ A) (fun x => piRTele (cons x ρ) ds (fun xs => B (x :: xs)))

theorem piRTele_mkPisAV :
    ∀ (ab : List (Nat × Nat × AnnotTerm)) (B : AnnotTerm) (ρ : Nat → V),
      piRTele ρ (ab.map fun p => (p.2.1, p.2.2)) (fun xs => interp V (consList xs ρ) B) =
        interp V ρ (mkPisAV ab B)
  | [], _, _ => rfl
  | (_, _, _) :: ab, B, ρ => by
    simp only [List.map_cons, piRTele, mkPisAV, interp_pi]
    refine piR_congr fun x _ => ?_
    simpa [consList_cons] using piRTele_mkPisAV ab B (cons x ρ)

theorem piRTele_mem_univZero :
    ∀ {ds : List (Nat × AnnotTerm)} {ρ : Nat → V} {B : List V → V},
      (∀ d ∈ ds, d.1 = 0) →
      (∀ xs : List V, SpineFit ρ (ds.map (·.2)) xs → B xs ∈ˢ (univZero : V)) →
      piRTele ρ ds B ∈ˢ (univZero : V)
  | [], _, _, _, hB => hB [] trivial
  | (v, A) :: ds, ρ, B, h0, _ => by
    have hv : v = 0 := h0 (v, A) (.head _)
    simp only [piRTele, hv]
    exact piR_zero_mem_univZero

/-- `WellDenotedV` of a `mkLamsAV` telescope given a target family `B`. -/
theorem wellDenotedV_mkLamsAV :
    ∀ {ds : List (Nat × AnnotTerm)} {body : AnnotTerm} {ρ : Nat → V} {B : List V → V},
      (∀ (i : Nat) (p : Nat × AnnotTerm), ds[i]? = some p →
        ∀ pre : List V, SpineFit ρ ((ds.take i).map (·.2)) pre →
          WellDenotedV V (consList pre ρ) p.2) →
      (∀ xs : List V, SpineFit ρ (ds.map (·.2)) xs →
        WellDenotedV V (consList xs ρ) body ∧ interp V (consList xs ρ) body ∈ˢ B xs) →
      (∀ (i : Nat) (p : Nat × AnnotTerm), ds[i]? = some p → p.1 = 0 →
        (∀ q ∈ ds.drop (i + 1), q.1 = 0) ∧
        ∀ xs : List V, SpineFit ρ (ds.map (·.2)) xs → B xs ∈ˢ (univZero : V)) →
      WellDenotedV V ρ (mkLamsAV ds body) ∧
        interp V ρ (mkLamsAV ds body) ∈ˢ piRTele ρ ds B
  | [], _, _, _, _, hbody, _ => hbody [] trivial
  | (v, A) :: ds, body, ρ, B, hdoms, hbody, hzero => by
    have h0 := hdoms 0 (v, A) rfl [] trivial
    simp only [consList_nil] at h0
    have hsub : ∀ x, x ∈ˢ interp V ρ A →
        WellDenotedV V (cons x ρ) (mkLamsAV ds body) ∧
        interp V (cons x ρ) (mkLamsAV ds body) ∈ˢ
          piRTele (cons x ρ) ds (fun xs => B (x :: xs)) := by
      intro x hx
      refine wellDenotedV_mkLamsAV
        (fun i p hp pre hsp => by
          have h := hdoms (i + 1) p (by simpa using hp) (x :: pre) ⟨hx, hsp⟩
          simpa [consList_cons] using h)
        (fun xs hsp => hbody (x :: xs) ⟨hx, hsp⟩)
        (fun i p hp hp0 => by
          obtain ⟨hq, hB⟩ := hzero (i + 1) p (by simpa using hp) hp0
          exact ⟨by simpa using hq, fun xs hsp => hB (x :: xs) ⟨hx, hsp⟩⟩)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show WellDenoted V ρ (.lam v A (mkLamsAV ds body))
      rw [WellDenoted_lam]
      refine ⟨h0.1, fun x hx => (hsub x hx).1.1,
        fun x => piRTele (cons x ρ) ds (fun xs => B (x :: xs)),
        fun x hx => (hsub x hx).2, fun hv0 x hx => ?_⟩
      obtain ⟨hq, hB⟩ := hzero 0 (v, A) rfl hv0
      exact piRTele_mem_univZero (by simpa using hq) fun xs hxs => hB (x :: xs) ⟨hx, hxs⟩
    · show AnnotValid V ρ (.lam v A (mkLamsAV ds body))
      rw [AnnotValid_lam]
      exact ⟨h0.2, fun x hx => (hsub x hx).1.2⟩
    · show lamR v (interp V ρ A) (fun x => interp V (cons x ρ) (mkLamsAV ds body)) ∈ˢ
        piR v (interp V ρ A) (fun x => piRTele (cons x ρ) ds (fun xs => B (x :: xs)))
      exact lamR_mem fun x hx => (hsub x hx).2

/-- `TeleFitPA` on a `mkPisAV` telescope unpacks to `SpineFit` and the residual `interp`. -/
theorem teleFitPA_mkPisAV_inv :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {body : AnnotTerm} {ρ : Nat → V}
      {xs : List AnnotTerm} {rest : AnnotTerm},
      xs.length = ab.length →
      TeleFitPA V ρ (mkPisAV ab body) xs rest →
      SpineFit ρ (ab.map (·.2.2)) (xs.map (interp V ρ)) ∧
      interp V ρ rest = interp V (consList (xs.map (interp V ρ)) ρ) body
  | [], body, ρ, [], rest, _, hfit => by
    cases hfit
    exact ⟨trivial, rfl⟩
  | [], _, _, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _, _, [], _, hlen, _ => by simp at hlen
  | (u, v, A) :: ab, body, ρ, a :: xs, rest, hlen, hfit => by
    cases hfit with
    | cons ha hrest =>
      rw [mkPisAV_inst] at hrest
      let ab1 := ab.zipIdx.map fun (p, j) => (p.1, p.2.1, p.2.2.inst a (0 + j))
      let body1 := body.inst a (0 + ab.length)
      obtain ⟨hsp1, hres1⟩ := teleFitPA_mkPisAV_inv (ab := ab1) (body := body1)
        (by simp [ab1]; simpa using hlen) hrest
      have hsp_eq : ∀ (es : List (Nat × Nat × AnnotTerm)) (k : Nat) (pre : List V) (ys : List V),
          pre.length = k →
          SpineFit (consList pre ρ)
            ((es.zipIdx k).map fun (p, j) => p.2.2.inst a j) ys →
          SpineFit (consList pre (cons (interp V ρ a) ρ)) (es.map (·.2.2)) ys := by
        intro es
        induction es with
        | nil =>
          intro k pre ys _ hsp
          cases ys with
          | nil => trivial
          | cons _ _ => exact hsp.elim
        | cons e es ih =>
          intro k pre ys hpk hsp
          cases ys with
          | nil => exact hsp.elim
          | cons y ys =>
            simp only [List.zipIdx_cons, List.map_cons, SpineFit] at hsp ⊢
            have hy : y ∈ˢ interp V (consList pre (cons (interp V ρ a) ρ)) e.2.2 := by
              have h1 := hsp.1
              rw [interp_inst, ← hpk, shiftE_consList, instE_consList_eq_cons] at h1
              exact h1
            refine ⟨hy, ?_⟩
            have h2 := ih (k + 1) (pre ++ [y]) ys (by simp [hpk]) (by
              simpa [consList_append, consList_cons] using hsp.2)
            simpa [consList_append, consList_cons] using h2
      have hsp' : SpineFit (cons (interp V ρ a) ρ) (ab.map (·.2.2)) (xs.map (interp V ρ)) := by
        have h1 : ab1.map (·.2.2) = (ab.zipIdx 0).map fun (p, j) => p.2.2.inst a j := by
          simp [ab1, List.map_map, Function.comp_def]
        rw [h1] at hsp1
        simpa [consList_nil] using hsp_eq ab 0 [] (xs.map (interp V ρ)) rfl hsp1
      refine ⟨⟨ha, hsp'⟩, ?_⟩
      rw [hres1]
      have hlen_xs : (xs.map (interp V ρ)).length = ab.length := by simp; simpa using hlen
      simp only [body1, Nat.zero_add, List.map_cons, consList_cons]
      rw [interp_inst, ← hlen_xs, shiftE_consList, instE_consList_eq_cons]
      rfl

theorem piTeleR_teleOfFields_eq_mkPisAV :
    ∀ {ℓ : Nat} {ab : List (Nat × Nat × AnnotTerm)} {B : AnnotTerm} {ρ : Nat → V},
      (∀ d ∈ ab, (d.2.1 = 0 ↔ ℓ = 0)) →
      piTeleR ℓ (teleOfFields ρ (ab.map (·.2.2))) (fun xs => interp V (consList xs ρ) B) =
        interp V ρ (mkPisAV ab B)
  | _, [], _, _, _ => rfl
  | ℓ, (u, v, A) :: ab, B, ρ, hbits => by
    have hv : v = 0 ↔ ℓ = 0 := hbits (u, v, A) (.head _)
    have hbits' : ∀ d ∈ ab, (d.2.1 = 0 ↔ ℓ = 0) := fun d hd => hbits d (.tail _ hd)
    change piR ℓ (interp V ρ A)
        (fun x => piTeleR ℓ (teleOfFields (cons x ρ) (ab.map (·.2.2)))
          (fun xs => interp V (consList (x :: xs) ρ) B)) =
      piR v (interp V ρ A) (fun x => interp V (cons x ρ) (mkPisAV ab B))
    by_cases hℓ : ℓ = 0
    · have hv0 : v = 0 := hv.mpr hℓ
      subst hℓ; subst hv0
      refine piR_congr fun x _ => ?_
      simpa [consList_cons] using piTeleR_teleOfFields_eq_mkPisAV hbits' (B := B) (ρ := cons x ρ)
    · have hvpos : v ≠ 0 := fun h => hℓ (hv.mp h)
      rw [piR_pos hℓ, piR_pos hvpos]
      refine piSet_congr fun x _ => ?_
      simpa [consList_cons] using piTeleR_teleOfFields_eq_mkPisAV hbits' (B := B) (ρ := cons x ρ)

/-- `lamTeleR ℓ (teleOfFields ρ (ab.map (·.2.2))) F` inhabits `interp V ρ (mkPisAV ab B)`
whenever `F` inhabits `B` on every fitting spine. -/
theorem lamTeleR_mem_mkPisAV {ℓ : Nat} {ab : List (Nat × Nat × AnnotTerm)} {B : AnnotTerm}
    {ρ : Nat → V} {F : List V → V}
    (hbits : ∀ d ∈ ab, (d.2.1 = 0 ↔ ℓ = 0))
    (hF : ∀ xs : List V, SpineFit ρ (ab.map (·.2.2)) xs →
      F xs ∈ˢ interp V (consList xs ρ) B) :
    lamTeleR ℓ (teleOfFields ρ (ab.map (·.2.2))) F ∈ˢ interp V ρ (mkPisAV ab B) := by
  rw [← piTeleR_teleOfFields_eq_mkPisAV hbits]
  exact lamTeleR_mem ℓ (teleOfFields ρ (ab.map (·.2.2))) fun xs hxs =>
    hF xs ((fitsS_teleOfFields (V := V) (ρ := ρ)).mp hxs)

/-- `WellDenotedV` of an iterated application `AnnotTerm.mkAppN f args` along a `mkPisAV` type. -/
theorem wellDenotedV_mkAppN_of_mkPisAV :
    ∀ {ab : List (Nat × Nat × AnnotTerm)} {B : AnnotTerm} {ρ : Nat → V}
      {f : AnnotTerm} {args : List AnnotTerm},
      args.length = ab.length →
      WellDenotedV V ρ f →
      interp V ρ f ∈ˢ interp V ρ (mkPisAV ab B) →
      (∀ a ∈ args, WellDenotedV V ρ a) →
      SpineFit ρ (ab.map (·.2.2)) (args.map (interp V ρ)) →
      (∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ab[i]? = some p → p.2.1 = 0 →
        ∀ pre : List V, SpineFit ρ ((ab.take (i + 1)).map (·.2.2)) pre →
          interp V (consList pre ρ) (mkPisAV (ab.drop (i + 1)) B) ∈ˢ (univZero : V)) →
      WellDenotedV V ρ (AnnotTerm.mkAppN f args) ∧
      interp V ρ (AnnotTerm.mkAppN f args) ∈ˢ
        interp V (consList (args.map (interp V ρ)) ρ) B
  | [], B, ρ, f, [], _, hwf, hmf, _, _, _ => ⟨hwf, hmf⟩
  | [], _, _, _, _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, _, _, _, [], hlen, _, _, _, _, _ => by simp at hlen
  | (u, v, A) :: ab, B, ρ, f, a :: args, hlen, hwf, hmf, hwa, hsp, hzero => by
    have ha_wd : WellDenotedV V ρ a := hwa a (.head _)
    have hsp0 : interp V ρ a ∈ˢ interp V ρ A := hsp.1
    have hfa_wd : WellDenotedV V ρ (.app f a) := by
      refine ⟨?_, ?_⟩
      · rw [WellDenoted_app]
        refine ⟨hwf.1, ha_wd.1, v, interp V ρ A, fun x => interp V (cons x ρ) (mkPisAV ab B),
          hmf, hsp0, fun hv0 x hx => ?_⟩
        have h := hzero 0 (u, v, A) rfl hv0 [x] ⟨hx, trivial⟩
        simpa [consList_cons] using h
      · rw [AnnotValid_app]; exact ⟨hwf.2, ha_wd.2⟩
    have hfa_mem : interp V ρ (.app f a) ∈ˢ interp V (cons (interp V ρ a) ρ) (mkPisAV ab B) := by
      rw [interp_app]
      by_cases hv0 : v = 0
      · subst hv0
        have hcodZ : interp V (cons (interp V ρ a) ρ) (mkPisAV ab B) ∈ˢ (univZero : V) := by
          have h := hzero 0 (u, 0, A) rfl rfl [interp V ρ a] ⟨hsp0, trivial⟩
          simpa [consList_cons] using h
        have hfpt : interp V ρ f = pt := by
          have := piR_zero_mem_univZero (V := V) (A := interp V ρ A)
            (B := fun x => interp V (cons x ρ) (mkPisAV ab B))
          exact eq_pt_of_mem_univZero this hmf
        rw [hfpt, app_pt]
        obtain ⟨y, hy⟩ := piR_zero_elim hmf hsp0
        rwa [eq_pt_of_mem_univZero hcodZ hy] at hy
      · rw [mkPisAV, interp_pi, piR_pos hv0] at hmf
        exact app_mem_of_mem_piSet hmf hsp0
    let ab1 := ab.zipIdx.map fun (p, j) => (p.1, p.2.1, p.2.2.inst a (0 + j))
    let B1 := B.inst a (0 + ab.length)
    have hmk_eq : interp V ρ (mkPisAV ab1 B1) = interp V (cons (interp V ρ a) ρ) (mkPisAV ab B) := by
      have h1 : mkPisAV ab1 B1 = (mkPisAV ab B).inst a 0 := (mkPisAV_inst ab B a 0).symm
      rw [h1, interp_inst0]
    have hsp1 : SpineFit ρ (ab1.map (·.2.2)) (args.map (interp V ρ)) := by
      have go : ∀ (es : List (Nat × Nat × AnnotTerm)) (k : Nat) (pre : List V) (ys : List V),
          pre.length = k →
          SpineFit (consList pre (cons (interp V ρ a) ρ)) (es.map (·.2.2)) ys →
          SpineFit (consList pre ρ) ((es.zipIdx k).map fun (p, j) => p.2.2.inst a j) ys := by
        intro es
        induction es with
        | nil =>
          intro _ _ ys _ h; cases ys with | nil => trivial | cons _ _ => exact h.elim
        | cons e es ih =>
          intro k pre ys hpk h
          cases ys with
          | nil => exact h.elim
          | cons y ys =>
            simp only [List.zipIdx_cons, List.map_cons, SpineFit] at h ⊢
            refine ⟨?_, ?_⟩
            · rw [interp_inst, ← hpk, shiftE_consList, instE_consList_eq_cons]
              exact h.1
            · have h2 := ih (k + 1) (pre ++ [y]) ys (by simp [hpk])
                (by simpa [consList_append, consList_cons] using h.2)
              simpa [consList_append, consList_cons] using h2
      have hmap : ab1.map (·.2.2) = (ab.zipIdx 0).map fun (p, j) => p.2.2.inst a j := by
        simp [ab1, List.map_map, Function.comp_def]
      rw [hmap]
      exact go ab 0 [] (args.map (interp V ρ)) rfl hsp.2
    have hzero1 : ∀ (i : Nat) (p : Nat × Nat × AnnotTerm), ab1[i]? = some p → p.2.1 = 0 →
        ∀ pre : List V, SpineFit ρ ((ab1.take (i + 1)).map (·.2.2)) pre →
          interp V (consList pre ρ) (mkPisAV (ab1.drop (i + 1)) B1) ∈ˢ (univZero : V) := by
      intro i p hp hp0 pre hpre
      have hilt : i < ab.length := by
        have hlt := (List.getElem?_eq_some_iff.mp hp).1
        simpa [ab1] using hlt
      have hp' : ab[i]? = some ab[i] := List.getElem?_eq_getElem hilt
      have hp_eq : p = (ab[i].1, ab[i].2.1, ab[i].2.2.inst a i) := by
        simp only [ab1, List.getElem?_map, List.getElem?_zipIdx, hp', Option.map_some,
          Nat.zero_add, Option.some.injEq] at hp
        exact hp.symm
      have hp0' : ab[i].2.1 = 0 := by rw [hp_eq] at hp0; exact hp0
      have hpre' : SpineFit (cons (interp V ρ a) ρ) ((ab.take (i + 1)).map (·.2.2)) pre := by
        have go : ∀ (es : List (Nat × Nat × AnnotTerm)) (k : Nat) (pref : List V) (ys : List V),
            pref.length = k →
            SpineFit (consList pref ρ) ((es.zipIdx k).map fun (p, j) => p.2.2.inst a j) ys →
            SpineFit (consList pref (cons (interp V ρ a) ρ)) (es.map (·.2.2)) ys := by
          intro es
          induction es with
          | nil => intro _ _ ys _ h; cases ys with | nil => trivial | cons _ _ => exact h.elim
          | cons e es ih =>
            intro k pref ys hpk h
            cases ys with
            | nil => exact h.elim
            | cons y ys =>
              simp only [List.zipIdx_cons, List.map_cons, SpineFit] at h ⊢
              have h1 := h.1
              rw [interp_inst, ← hpk, shiftE_consList, instE_consList_eq_cons] at h1
              refine ⟨h1, ?_⟩
              have h2 := ih (k + 1) (pref ++ [y]) ys (by simp [hpk])
                (by simpa [consList_append, consList_cons] using h.2)
              simpa [consList_append, consList_cons] using h2
        have htk : (ab1.take (i + 1)).map (·.2.2) =
            ((ab.take (i + 1)).zipIdx 0).map fun (p, j) => p.2.2.inst a j := by
          refine List.ext_getElem (by simp [ab1]) fun k hk1 hk2 => ?_
          simp [ab1]
        rw [htk] at hpre
        exact go (ab.take (i + 1)) 0 [] pre rfl hpre
      have hdrop_eq : mkPisAV (ab1.drop (i + 1)) B1 =
          (mkPisAV (ab.drop (i + 1)) B).inst a (i + 1) := by
        rw [mkPisAV_inst]
        congr 1
        · refine List.ext_getElem (by simp [ab1]) fun k hk1 hk2 => ?_
          simp [ab1, Nat.add_comm]
        · simp only [B1, List.length_drop, Nat.zero_add]
          congr 1; omega
      have hpreLen : pre.length = i + 1 := by
        rw [hpre'.length_eq, List.length_map, List.length_take]; omega
      rw [hdrop_eq, interp_inst, show i + 1 = pre.length from hpreLen.symm,
        shiftE_consList, instE_consList_eq_cons, ← show i + 1 = pre.length from hpreLen.symm]
      have hz := hzero (i + 1) ab[i] (by simp [hilt]) hp0' (interp V ρ a :: pre) ⟨hsp0, hpre'⟩
      simpa [consList_cons] using hz
    have hrec := wellDenotedV_mkAppN_of_mkPisAV (ab := ab1) (B := B1) (f := .app f a) (args := args)
      (by simp [ab1]; simpa using hlen) hfa_wd (hmk_eq.symm ▸ hfa_mem)
      (fun x hx => hwa x (.tail _ hx)) hsp1 hzero1
    refine ⟨hrec.1, ?_⟩
    have hmem2 := hrec.2
    have hlen_args : (args.map (interp V ρ)).length = ab.length := by simp; simpa using hlen
    simp only [B1, Nat.zero_add] at hmem2
    rw [interp_inst, ← hlen_args, shiftE_consList, instE_consList_eq_cons] at hmem2
    simpa [List.map_cons, consList_cons] using hmem2

end DefEqAndSpineBridges

section SharedDenoteBase

variable {V : Type w} [SetTheory V] {md : Mode}

/-- `denoteMeta` at depth `d` produces an `AnnotTerm` whose erasure has `bvarsBelow d`
whenever `e` is `WScoped d` and `looseBVarsBounded 0`. -/
theorem denoteMeta_bvarsBelow {env : Env md} (m : EnvModel V env) {φ : LevelParam → Nat} :
    ∀ {d : Nat} {e : Expr md} {ea : AnnotTerm},
      Expr.WScoped d e → e.looseBVarsBounded 0 = true →
      denoteMeta m.acval env φ d e = some ea →
      Ix.Kernel.Term.Term.bvarsBelow d ea.erase := by
  intro d e ea hws hlb hden
  have hd : Ix.Kernel.Verify.denote m.cvalE env φ d e = some ea.erase :=
    denoteMeta_erase m.acval_erase d e hden
  exact Ix.Kernel.Verify.denote_bvarsBelow m.cval_closed d e hws hlb hd

omit [SetTheory V] in
private theorem consList_get_ge_base :
    ∀ (vs : List V) (ρ : Nat → V) (k : Nat), vs.length ≤ k →
      consList vs ρ k = ρ (k - vs.length)
  | [], _, _, _ => by simp [consList]
  | v :: vs, ρ, k, hk => by
    simp only [List.length_cons] at hk
    rw [consList_cons, consList_get_ge_base vs (cons v ρ) k (by omega)]
    have hsub : k - vs.length = (k - (vs.length + 1)) + 1 := by omega
    rw [hsub]; rfl

omit [SetTheory V] in
/-- Lookup into `consList vs ρ` at `vs.length - 1 - i` returns `vs[i]`. -/
theorem consList_getElem :
    ∀ (vs : List V) (ρ : Nat → V) (i : Nat) (hi : i < vs.length),
      consList vs ρ (vs.length - 1 - i) = vs[i]
  | [], _, _, hi => by simp at hi
  | v :: vs, ρ, 0, _ => by
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
    rw [consList_cons, consList_get_ge_base vs (cons v ρ) vs.length (Nat.le_refl _)]
    simp
  | v :: vs, ρ, i + 1, hi => by
    have hi' : i < vs.length := by simp at hi; omega
    simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ, consList_cons]
    have hsub : vs.length - (i + 1) = vs.length - 1 - i := by omega
    rw [hsub]
    exact consList_getElem vs (cons v ρ) i hi'

end SharedDenoteBase


end Ix.Kernel.Model.Uniform
