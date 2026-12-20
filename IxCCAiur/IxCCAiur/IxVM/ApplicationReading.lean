import IxCCAiur.IxVM.IxonWire
import IxCK.Kernel.Audit.Axioms

/-! # Reading applications of universes and references

An application tree without binders or sharing nodes reads directly from
the reference keys and universe table. The annotated route consumes no binder nodes, so the
choice of route can affect success but cannot change the expression.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ApplicationReading

open Ix.Kernel IxonWire

inductive Reads (ctx : ConvCtx) : WExpr → Expr .anon → Prop where
  | ref {i us k ls} (h : idxKeyLookup ctx.refKeysTree i = some k)
      (levels : resolveUnivIdxsTree ctx.univsTree us = some ls) : Reads ctx (.ref i us) (.const k ls)
  | sort {i u} (level : idxLevelLookup ctx.univsTree i = some u) : Reads ctx (.sort i) (.sort u)
  | app {f a kf ka} (hf : Reads ctx f kf) (ha : Reads ctx a ka) : Reads ctx (.app f a) (.app kf ka)

theorem Reads.plain {ctx : ConvCtx} {slots : IdxShareSlotTree} {fuel e x y}
    (h : Reads ctx e x) (ok : convPlainSlotFuel slots ctx fuel e = some y) : y = x := by
  induction h generalizing fuel y with
  | ref hk levels =>
    cases fuel with
    | zero => exact nomatch ok
    | succ _ =>
      simp only [convPlainSlotFuel, hk, levels, Option.some.injEq] at ok
      exact ok.symm
  | sort level =>
    cases fuel with
    | zero => exact nomatch ok
    | succ fuel =>
      cases fuel with
      | zero => exact nomatch ok
      | succ _ =>
        simp only [convPlainSlotFuel, convPlainSlotColdFuel, level, Option.some.injEq] at ok
        exact ok.symm
  | app _ _ ihf iha =>
    cases fuel with
    | zero => exact nomatch ok
    | succ _ =>
      simp only [convPlainSlotFuel] at ok
      split at ok
      · contradiction
      split at ok
      · cases ok
        congr 1
        · exact ihf ‹_›
        · exact iha ‹_›
      · contradiction

theorem Reads.tree {ctx : ConvCtx} {tree : IdxExprTree} {fuel e x y}
    (h : Reads ctx e x) (ok : wExprToKernelExprTreeFuel tree ctx fuel e = some y) : y = x := by
  induction h generalizing fuel y with
  | ref hk levels =>
    cases fuel with
    | zero => exact nomatch ok
    | succ _ =>
      simp only [wExprToKernelExprTreeFuel, hk, levels, Option.some.injEq] at ok
      exact ok.symm
  | sort level =>
    cases fuel with
    | zero => exact nomatch ok
    | succ _ =>
      simp only [wExprToKernelExprTreeFuel, level, Option.some.injEq] at ok
      exact ok.symm
  | app _ _ ihf iha =>
    cases fuel with
    | zero => exact nomatch ok
    | succ _ =>
      simp only [wExprToKernelExprTreeFuel] at ok
      split at ok
      · contradiction
      split at ok
      · cases ok
        congr 1
        · exact ihf ‹_›
        · exact iha ‹_›
      · contradiction

theorem Reads.annotated {actx : AnnotSlotCtx} {fuel e x y nodes rest}
    (h : Reads actx.conv e x) (ok : annotateWExprSlotFuel actx fuel e nodes = .ok y rest) :
    y = x ∧ rest = nodes := by
  induction h generalizing fuel y nodes rest with
  | ref hk levels =>
    cases fuel with
    | zero => exact nomatch ok
    | succ _ =>
      simp only [annotateWExprSlotFuel, annotateWExprSlotRef, hk, levels] at ok
      cases ok
      exact ⟨rfl, rfl⟩
  | sort level =>
    cases fuel with
    | zero => exact nomatch ok
    | succ fuel =>
      cases fuel with
      | zero => exact nomatch ok
      | succ _ =>
        simp only [annotateWExprSlotFuel, annotateWExprSlotColdFuel, level] at ok
        cases ok
        exact ⟨rfl, rfl⟩
  | app _ _ ihf iha =>
    cases fuel with
    | zero => exact nomatch ok
    | succ fuel =>
      cases fuel with
      | zero => exact nomatch ok
      | succ _ =>
        simp only [annotateWExprSlotFuel, annotateWExprSlotAppFuel] at ok
        split at ok
        · contradiction
        rename_i h1
        split at ok
        · contradiction
        rename_i h2
        cases ok
        obtain ⟨hf, hn⟩ := ihf h1
        obtain ⟨ha, hr⟩ := iha h2
        exact ⟨by rw [hf, ha], hr.trans hn⟩

theorem Reads.fallback {ctx : ConvCtx} {sharing e x y}
    (h : Reads ctx e x) (ok : (convertRootUnannotFallback ctx sharing e).toExpr? = some y) :
    y = x := by
  unfold convertRootUnannotFallback at ok
  dsimp only at ok
  split at ok
  · cases ok; exact h.tree ‹_›
  · exact nomatch ok

theorem Reads.exact {r : RootConvCtx} {i e x y}
    (h : Reads r.actx.conv e x) (ok : (convertRootSlotCtx r i e).toExpr? = some y) :
    y = x := by
  unfold convertRootSlotCtx at ok
  repeat' split at ok
  all_goals first
    | exact h.fallback ok
    | (cases ok; exact (h.annotated ‹_›).1)
    | (cases ok; exact h.plain ‹_›)

end IxCCAiur.IxVM.ApplicationReading

#guard_kernel_axioms IxCCAiur.IxVM.ApplicationReading.Reads.exact [propext, Classical.choice, Quot.sound]
