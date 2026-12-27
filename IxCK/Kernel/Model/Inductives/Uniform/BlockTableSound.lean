module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockChecked
public import IxCK.Kernel.Model.Inductives.Uniform.DeclBlockStep
import IxCK.Kernel.Model.Inductives.StructBodyFrames
import IxCK.Kernel.Model.Inductives.FixEntryLaw
import IxCK.Kernel.Model.Inductives.StructStageTable
import IxCK.Kernel.Model.Inductives.StructLaws
import IxCK.Kernel.Model.Inductives.StructStageFormer
import IxCK.Kernel.Model.Inductives.StructRecKit2
import IxCK.Kernel.Model.Inductives.StructBits
import IxCK.Kernel.Model.Inductives.FixData
import IxCK.Kernel.Model.Inductives.StructTele
import IxCK.Kernel.Model.Inductives.StructEntryFree
import IxCK.Kernel.Model.Inductives.StructIntro
import IxCK.Kernel.Model.Inductives.SharedParams
import IxCK.Kernel.Verify.Inductives.StructBody
import IxCK.Kernel.Verify.Inductives.StructPartsInv
import IxCK.Kernel.Verify.ProjSlots
import IxCK.Kernel.Semantics.Inductives.WrapRelFacts
import IxCK.Kernel.Model.JudgeRulesCore
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Inductives.NativeJudge
import IxCK.Kernel.Model.Inductives.SumStageCtor
import IxCK.Kernel.Model.IndDomGrade
import IxCK.Kernel.Model.DeclWeakenRules

@[expose] public section

/-!
# Soundness of Stage 4 (optional projection tables) for `UniformBlockProof` (`BlockTableSound`)

Establishes `stageUniformTables_checked` and `stageUniformTables_checked_noThm`:
given a uniform block proof `UniformBlockProof rulesJW env spec env₂ w` and an
`EnvModelU V μ (envAfterRecs spec env)` whose recorded `LfpDatum` satisfies the
tagged-tower constructor injection equation (`hDinj`), folds all optional Stage-4
projection tables (`spec.tables`) via `DeclBlockStep.stageUniformTables` (with
`ThmValOk`) or `DeclBlockStep.stageUniformTablesNoExt` (without `ThmValOk`).

Key components:
1. **Skeleton projection-slot exclusion (`NoProjAtSkel`, `SameProjShape`,
   `infer_projSlotsSkel`)**: establishes `NoProjEnv (envAfterRecs spec env) tbl.structName i`
   and cross-table `NoProjAt` for every constant in the block (including both the
   `ConstantValCheckJ` and `WrapRel` recursor arms).
2. **One-constructor fibre identity**: equates `app (D.carrier ψ ρp m) pt` with
   `sumSet (D.w ψ) (sumFibre (D.w ψ) ρp [Fs_decl ++ [idxEqAV []]])` using `hDinj`,
   `LfpReads`, `LfpCtorReads`, and `LfpClause`.
3. **Tower entry laws**: discharges `TowerEntryLaw` clauses (A) Typing, (B) Iota,
   and (C) Eta (`TowerEtaLaw`) via `StructBodyFrames.bodyFrames`,
   `FixEntryLaw.wellDenoted_projAV_succ_fibre`, and `Tower.uniform_eta_of_lfpClause`.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam BinderMeta
  ConstantInfo ConstantVal IndCaps RecRule ProjEntry ProjTable EnvExt
  ClassGen ClassSlot ClassCtor ClassField TargetMajor openPisAtFvars)

universe w

/-! ## Section 1: Skeleton projection-slot exclusion (`NoProjAtSkel`, `SameProjShape`) -/

section NoProjSkel

variable {md : Mode}

/-- No `.proj T i` node anywhere in `e`, ignoring `.fvar` type annotations. -/
private def NoProjAtSkel (T : Key md) (i : Nat) : Expr md → Prop
  | .proj s j e => ¬ (s = T ∧ j = i) ∧ NoProjAtSkel T i e
  | .app f a => NoProjAtSkel T i f ∧ NoProjAtSkel T i a
  | .lam ty b _ => NoProjAtSkel T i ty ∧ NoProjAtSkel T i b
  | .forallE ty b _ => NoProjAtSkel T i ty ∧ NoProjAtSkel T i b
  | .letE t v b _ => NoProjAtSkel T i t ∧ NoProjAtSkel T i v ∧ NoProjAtSkel T i b
  | _ => True

private theorem NoProjAtSkel.of_noProjAt {T : Key md} {i : Nat} :
    ∀ {e : Expr md}, Expr.NoProjAt T i e → NoProjAtSkel T i e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .fvar _ _, _ => trivial
  | .app _ _, h =>
    have h' := Expr.noProjAt_app.mp h
    ⟨NoProjAtSkel.of_noProjAt h'.1, NoProjAtSkel.of_noProjAt h'.2⟩
  | .lam _ _ _, h =>
    have h' := Expr.noProjAt_lam.mp h
    ⟨NoProjAtSkel.of_noProjAt h'.1, NoProjAtSkel.of_noProjAt h'.2⟩
  | .forallE _ _ _, h =>
    have h' := Expr.noProjAt_forallE.mp h
    ⟨NoProjAtSkel.of_noProjAt h'.1, NoProjAtSkel.of_noProjAt h'.2⟩
  | .letE _ _ _ _, h =>
    have h' := Expr.noProjAt_letE.mp h
    ⟨NoProjAtSkel.of_noProjAt h'.1, NoProjAtSkel.of_noProjAt h'.2.1,
      NoProjAtSkel.of_noProjAt h'.2.2⟩
  | .proj _ _ _, h =>
    have h' := Expr.noProjAt_proj.mp h
    ⟨h'.1, NoProjAtSkel.of_noProjAt h'.2⟩

private theorem NoProjAtSkel.to_noProjAt_of_not_hasFvar {T : Key md} {i : Nat} :
    ∀ {e : Expr md}, e.hasFvar = false → NoProjAtSkel T i e → Expr.NoProjAt T i e
  | .bvar _, _, _ => by simp
  | .sort _, _, _ => by simp
  | .const _ _, _, _ => by simp
  | .lit _, _, _ => by simp
  | .fvar _ _, hf, _ => by simp [Expr.hasFvar] at hf
  | .app _ _, hf, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    exact Expr.noProjAt_app.mpr
      ⟨NoProjAtSkel.to_noProjAt_of_not_hasFvar hf.1 h.1,
       NoProjAtSkel.to_noProjAt_of_not_hasFvar hf.2 h.2⟩
  | .lam _ _ _, hf, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    exact Expr.noProjAt_lam.mpr
      ⟨NoProjAtSkel.to_noProjAt_of_not_hasFvar hf.1 h.1,
       NoProjAtSkel.to_noProjAt_of_not_hasFvar hf.2 h.2⟩
  | .forallE _ _ _, hf, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    exact Expr.noProjAt_forallE.mpr
      ⟨NoProjAtSkel.to_noProjAt_of_not_hasFvar hf.1 h.1,
       NoProjAtSkel.to_noProjAt_of_not_hasFvar hf.2 h.2⟩
  | .letE _ _ _ _, hf, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    exact Expr.noProjAt_letE.mpr
      ⟨NoProjAtSkel.to_noProjAt_of_not_hasFvar hf.1.1 h.1,
       NoProjAtSkel.to_noProjAt_of_not_hasFvar hf.1.2 h.2.1,
       NoProjAtSkel.to_noProjAt_of_not_hasFvar hf.2 h.2.2⟩
  | .proj _ _ _, hf, h =>
    Expr.noProjAt_proj.mpr ⟨h.1, NoProjAtSkel.to_noProjAt_of_not_hasFvar hf h.2⟩

private theorem NoProjAtSkel.of_memberFree {names : List (Key md)} {T : Key md} {i : Nat}
    (hT : names.contains T = true) :
    ∀ {e : Expr md}, exprMemberFree names e = true → NoProjAtSkel T i e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .fvar _ _, _ => trivial
  | .app _ _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    exact ⟨NoProjAtSkel.of_memberFree hT h.1, NoProjAtSkel.of_memberFree hT h.2⟩
  | .lam _ _ _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    exact ⟨NoProjAtSkel.of_memberFree hT h.1, NoProjAtSkel.of_memberFree hT h.2⟩
  | .forallE _ _ _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    exact ⟨NoProjAtSkel.of_memberFree hT h.1, NoProjAtSkel.of_memberFree hT h.2⟩
  | .letE _ _ _ _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    exact ⟨NoProjAtSkel.of_memberFree hT h.1.1, NoProjAtSkel.of_memberFree hT h.1.2,
      NoProjAtSkel.of_memberFree hT h.2⟩
  | .proj s _ _, h => by
    simp only [exprMemberFree, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨?_, NoProjAtSkel.of_memberFree hT h.2⟩
    rintro ⟨rfl, _⟩
    rw [hT] at h
    exact nomatch h.1

private theorem NoProjAtSkel.uReplaceFVars {T : Key md} {i : Nat} {f : Nat → Option (Expr md)}
    (hf : ∀ r e, f r = some e → NoProjAtSkel T i e) :
    ∀ {e : Expr md}, NoProjAtSkel T i e → NoProjAtSkel T i (uReplaceFVars f e)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar r _, _ => by
    unfold Ix.Kernel.Model.Uniform.uReplaceFVars
    cases hfr : f r with
    | none => trivial
    | some e => exact hf r e hfr
  | .app _ _, h => ⟨NoProjAtSkel.uReplaceFVars hf h.1, NoProjAtSkel.uReplaceFVars hf h.2⟩
  | .lam _ _ _, h => ⟨NoProjAtSkel.uReplaceFVars hf h.1, NoProjAtSkel.uReplaceFVars hf h.2⟩
  | .forallE _ _ _, h => ⟨NoProjAtSkel.uReplaceFVars hf h.1, NoProjAtSkel.uReplaceFVars hf h.2⟩
  | .letE _ _ _ _, h =>
    ⟨NoProjAtSkel.uReplaceFVars hf h.1, NoProjAtSkel.uReplaceFVars hf h.2.1,
      NoProjAtSkel.uReplaceFVars hf h.2.2⟩
  | .proj _ _ _, h => ⟨h.1, NoProjAtSkel.uReplaceFVars hf h.2⟩

private theorem NoProjAtSkel.of_exprEqPW {T : Key md} {i : Nat} :
    ∀ {e₁ e₂ : Expr md}, ExprEqPW e₁ e₂ → NoProjAtSkel T i e₁ → NoProjAtSkel T i e₂ := by
  intro e₁
  induction e₁ with
  | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro e₂ heq _; cases e₂ <;> first | exact False.elim heq | trivial
  | app _ _ ihf iha =>
    intro e₂ heq h; cases e₂ <;> first | exact False.elim heq | exact ⟨ihf heq.1 h.1, iha heq.2 h.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro e₂ heq h; cases e₂ <;> first | exact False.elim heq | exact ⟨iht heq.1 h.1, ihb heq.2.1 h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    intro e₂ heq h; cases e₂ <;> first | exact False.elim heq | exact ⟨iht heq.1 h.1, ihv heq.2.1 h.2.1, ihb heq.2.2 h.2.2⟩
  | proj _ _ _ ihe =>
    intro e₂ heq h
    cases e₂ with
    | proj s₂ j₂ e₂ =>
      obtain ⟨rfl, rfl, hsub⟩ := heq
      exact ⟨h.1, ihe hsub h.2⟩
    | _ => exact False.elim heq

private theorem NoProjAtSkel.instantiate1 {T : Key md} {i : Nat} {v : Expr md}
    (hv : NoProjAtSkel T i v) :
    ∀ (e : Expr md) (k : Nat), NoProjAtSkel T i e → NoProjAtSkel T i (e.instantiate1 v k)
  | .bvar j, k, _ => by
    unfold Expr.instantiate1
    split
    · exact hv
    · split <;> trivial
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ | .fvar _ _, _, _ => trivial
  | .app f a, k, h => ⟨NoProjAtSkel.instantiate1 hv f k h.1, NoProjAtSkel.instantiate1 hv a k h.2⟩
  | .lam ty b _, k, h =>
    ⟨NoProjAtSkel.instantiate1 hv ty k h.1, NoProjAtSkel.instantiate1 hv b (k + 1) h.2⟩
  | .forallE ty b _, k, h =>
    ⟨NoProjAtSkel.instantiate1 hv ty k h.1, NoProjAtSkel.instantiate1 hv b (k + 1) h.2⟩
  | .letE t vl b _, k, h =>
    ⟨NoProjAtSkel.instantiate1 hv t k h.1, NoProjAtSkel.instantiate1 hv vl k h.2.1,
      NoProjAtSkel.instantiate1 hv b (k + 1) h.2.2⟩
  | .proj _ _ e, k, h => ⟨h.1, NoProjAtSkel.instantiate1 hv e k h.2⟩

private theorem NoProjAtSkel.of_instantiate1 {T : Key md} {i : Nat} {v : Expr md} :
    ∀ (e : Expr md) (k : Nat), NoProjAtSkel T i (e.instantiate1 v k) → NoProjAtSkel T i e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ | .fvar _ _, _, _ => trivial
  | .app f a, k, h => ⟨NoProjAtSkel.of_instantiate1 f k h.1, NoProjAtSkel.of_instantiate1 a k h.2⟩
  | .lam ty b _, k, h =>
    ⟨NoProjAtSkel.of_instantiate1 ty k h.1, NoProjAtSkel.of_instantiate1 b (k + 1) h.2⟩
  | .forallE ty b _, k, h =>
    ⟨NoProjAtSkel.of_instantiate1 ty k h.1, NoProjAtSkel.of_instantiate1 b (k + 1) h.2⟩
  | .letE t vl b _, k, h =>
    ⟨NoProjAtSkel.of_instantiate1 t k h.1, NoProjAtSkel.of_instantiate1 vl k h.2.1,
      NoProjAtSkel.of_instantiate1 b (k + 1) h.2.2⟩
  | .proj _ _ e, k, h => ⟨h.1, NoProjAtSkel.of_instantiate1 e k h.2⟩

private theorem NoProjAtSkel.abstract1 {T : Key md} {i idx : Nat} :
    ∀ (e : Expr md) (k : Nat), NoProjAtSkel T i e → NoProjAtSkel T i (e.abstract1 idx k)
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .fvar j _, k, _ => by unfold Expr.abstract1; split <;> trivial
  | .app f a, k, h => ⟨NoProjAtSkel.abstract1 f k h.1, NoProjAtSkel.abstract1 a k h.2⟩
  | .lam ty b _, k, h =>
    ⟨NoProjAtSkel.abstract1 ty k h.1, NoProjAtSkel.abstract1 b (k + 1) h.2⟩
  | .forallE ty b _, k, h =>
    ⟨NoProjAtSkel.abstract1 ty k h.1, NoProjAtSkel.abstract1 b (k + 1) h.2⟩
  | .letE t vl b _, k, h =>
    ⟨NoProjAtSkel.abstract1 t k h.1, NoProjAtSkel.abstract1 vl k h.2.1,
      NoProjAtSkel.abstract1 b (k + 1) h.2.2⟩
  | .proj _ _ e, k, h => ⟨h.1, NoProjAtSkel.abstract1 e k h.2⟩

private theorem NoProjAtSkel.instantiateLevelParams {T : Key md} {i : Nat}
    {lps : List LevelParam} {us : List Level} :
    ∀ (e : Expr md), NoProjAtSkel T i e → NoProjAtSkel T i (e.instantiateLevelParams lps us)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .fvar _ _, _ => trivial
  | .app f a, h =>
    ⟨NoProjAtSkel.instantiateLevelParams f h.1, NoProjAtSkel.instantiateLevelParams a h.2⟩
  | .lam ty b _, h =>
    ⟨NoProjAtSkel.instantiateLevelParams ty h.1, NoProjAtSkel.instantiateLevelParams b h.2⟩
  | .forallE ty b _, h =>
    ⟨NoProjAtSkel.instantiateLevelParams ty h.1, NoProjAtSkel.instantiateLevelParams b h.2⟩
  | .letE t vl b _, h =>
    ⟨NoProjAtSkel.instantiateLevelParams t h.1, NoProjAtSkel.instantiateLevelParams vl h.2.1,
      NoProjAtSkel.instantiateLevelParams b h.2.2⟩
  | .proj _ _ e, h => ⟨h.1, NoProjAtSkel.instantiateLevelParams e h.2⟩

private theorem NoProjAtSkel.mkAppN {T : Key md} {i : Nat} :
    ∀ {f : Expr md} {args : List (Expr md)},
      NoProjAtSkel T i f → (∀ a ∈ args, NoProjAtSkel T i a) →
      NoProjAtSkel T i (Expr.mkAppN f args)
  | _, [], hf, _ => hf
  | f, a :: _as, hf, ha =>
    NoProjAtSkel.mkAppN (f := .app f a) ⟨hf, ha a (.head _)⟩ fun x hx => ha x (.tail _ hx)

private theorem NoProjAtSkel.getAppArgs {T : Key md} {i : Nat} :
    ∀ {e : Expr md}, NoProjAtSkel T i e → ∀ a ∈ e.getAppArgs, NoProjAtSkel T i a
  | .app f a, h, x, hx => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact NoProjAtSkel.getAppArgs h.1 x hx
    · exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx | .letE _ _ _ _, _, _, hx
  | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

private theorem NoProjAtSkel.instPisWith {T : Key md} {i : Nat} :
    ∀ {args : List (Expr md)} {e res : Expr md},
      (∀ a ∈ args, NoProjAtSkel T i a) → NoProjAtSkel T i e →
      Ix.Kernel.instPisWith args e = some res → NoProjAtSkel T i res
  | [], _, _, _, he, h => by cases h; exact he
  | a :: as, .forallE _ b _, _, ha, he, h =>
    NoProjAtSkel.instPisWith (fun x hx => ha x (.tail _ hx))
      (NoProjAtSkel.instantiate1 (ha a (.head _)) b 0 he.2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by simp [Ix.Kernel.instPisWith] at h

private theorem NoProjAtSkel.uInstPisWith {T : Key md} {i : Nat} :
    ∀ {args : List (Expr md)} {e res : Expr md},
      (∀ a ∈ args, NoProjAtSkel T i a) → NoProjAtSkel T i e →
      uInstPisWith args e = some res → NoProjAtSkel T i res
  | [], _, _, _, he, h => by cases h; exact he
  | a :: as, .forallE _ b _, _, ha, he, h =>
    NoProjAtSkel.uInstPisWith (fun x hx => ha x (.tail _ hx))
      (NoProjAtSkel.instantiate1 (ha a (.head _)) b 0 he.2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by cases h

private theorem NoProjAtSkel.openPisAtFvars {T : Key md} {i : Nat} :
    ∀ {n d : Nat} {e : Expr md} {fvs : List (Expr md)} {res : Expr md},
      openPisAtFvars n e d = some (fvs, res) → NoProjAtSkel T i e →
      (∀ fv ∈ fvs, NoProjAtSkel T i fv.fvarTypeD) ∧ NoProjAtSkel T i res
  | 0, _, _, _, _, h, he => by
    unfold Ix.Kernel.openPisAtFvars at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨(fun _ hm => nomatch hm), he⟩
  | n + 1, d, .forallE dom body _, fvs, res, h, he => by
    unfold Ix.Kernel.openPisAtFvars at h
    dsimp only at h
    split at h
    · rename_i fvs' res' h'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨hf, hr⟩ := NoProjAtSkel.openPisAtFvars h'
        (NoProjAtSkel.instantiate1 (v := .fvar d dom) trivial body 0 he.2)
      refine ⟨fun fv hfv => ?_, hr⟩
      rcases List.mem_cons.mp hfv with rfl | hfv'
      · exact he.1
      · exact hf fv hfv'
    · exact nomatch h
  | _ + 1, _, .bvar _, _, _, h, _ | _ + 1, _, .fvar _ _, _, _, h, _
  | _ + 1, _, .sort _, _, _, h, _ | _ + 1, _, .const _ _, _, _, h, _
  | _ + 1, _, .app _ _, _, _, h, _ | _ + 1, _, .lam _ _ _, _, _, h, _
  | _ + 1, _, .letE _ _ _ _, _, _, h, _ | _ + 1, _, .lit _, _, _, h, _
  | _ + 1, _, .proj _ _ _, _, _, h, _ => by unfold Ix.Kernel.openPisAtFvars at h; cases h

private theorem NoProjAtSkel.closeTelescope {T : Key md} {i : Nat} :
    ∀ (bs : List (Expr md × BinderMeta)) (d : Nat) (body : Expr md),
      (∀ b ∈ bs, NoProjAtSkel T i b.1) → NoProjAtSkel T i body →
      NoProjAtSkel T i (Ix.Kernel.closeTelescope bs d body)
  | [], _, _, _, hb => hb
  | (_, _) :: bs, d, body, hbs, hb =>
    ⟨hbs _ (.head _),
     NoProjAtSkel.abstract1 _ 0
       (NoProjAtSkel.closeTelescope bs (d + 1) body (fun b hm => hbs b (.tail _ hm)) hb)⟩

private theorem NoProjAtSkel.closeLams {T : Key md} {i : Nat} :
    ∀ (bs : List (Expr md × BinderMeta)) (d : Nat) (body : Expr md),
      (∀ b ∈ bs, NoProjAtSkel T i b.1) → NoProjAtSkel T i body →
      NoProjAtSkel T i (Ix.Kernel.closeLams bs d body)
  | [], _, _, _, hb => hb
  | (_, _) :: bs, d, body, hbs, hb =>
    ⟨hbs _ (.head _),
     NoProjAtSkel.abstract1 _ 0
       (NoProjAtSkel.closeLams bs (d + 1) body (fun b hm => hbs b (.tail _ hm)) hb)⟩

/-- Structural equivalence modulo `.fvar` indices/types and binder/let metadata. -/
private def SameProjShape : Expr md → Expr md → Prop
  | .bvar i, .bvar j => i = j
  | .fvar _ _, .fvar _ _ => True
  | .sort _, .sort _ => True
  | .const _ _, .const _ _ => True
  | .lit _, .lit _ => True
  | .app f₁ a₁, .app f₂ a₂ => SameProjShape f₁ f₂ ∧ SameProjShape a₁ a₂
  | .lam t₁ b₁ _, .lam t₂ b₂ _ => SameProjShape t₁ t₂ ∧ SameProjShape b₁ b₂
  | .forallE t₁ b₁ _, .forallE t₂ b₂ _ => SameProjShape t₁ t₂ ∧ SameProjShape b₁ b₂
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _ =>
      SameProjShape t₁ t₂ ∧ SameProjShape v₁ v₂ ∧ SameProjShape b₁ b₂
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ => s₁ = s₂ ∧ i₁ = i₂ ∧ SameProjShape e₁ e₂
  | _, _ => False

private theorem SameProjShape.refl : ∀ e : Expr md, SameProjShape e e
  | .bvar _ => rfl
  | .fvar _ _ | .sort _ | .const _ _ | .lit _ => trivial
  | .app f a => ⟨SameProjShape.refl f, SameProjShape.refl a⟩
  | .lam t b _ => ⟨SameProjShape.refl t, SameProjShape.refl b⟩
  | .forallE t b _ => ⟨SameProjShape.refl t, SameProjShape.refl b⟩
  | .letE t v b _ => ⟨SameProjShape.refl t, SameProjShape.refl v, SameProjShape.refl b⟩
  | .proj _ _ e => ⟨rfl, rfl, SameProjShape.refl e⟩

private theorem SameProjShape.noProjAtSkel {T : Key md} {i : Nat} :
    ∀ {e₁ e₂ : Expr md}, SameProjShape e₁ e₂ → NoProjAtSkel T i e₁ → NoProjAtSkel T i e₂
  | .bvar _, .bvar _, _, _ | .fvar _ _, .fvar _ _, _, _ | .sort _, .sort _, _, _
  | .const _ _, .const _ _, _, _ | .lit _, .lit _, _, _ => trivial
  | .app _ _, .app _ _, hs, h =>
    ⟨SameProjShape.noProjAtSkel hs.1 h.1, SameProjShape.noProjAtSkel hs.2 h.2⟩
  | .lam _ _ _, .lam _ _ _, hs, h =>
    ⟨SameProjShape.noProjAtSkel hs.1 h.1, SameProjShape.noProjAtSkel hs.2 h.2⟩
  | .forallE _ _ _, .forallE _ _ _, hs, h =>
    ⟨SameProjShape.noProjAtSkel hs.1 h.1, SameProjShape.noProjAtSkel hs.2 h.2⟩
  | .letE _ _ _ _, .letE _ _ _ _, hs, h =>
    ⟨SameProjShape.noProjAtSkel hs.1 h.1, SameProjShape.noProjAtSkel hs.2.1 h.2.1,
      SameProjShape.noProjAtSkel hs.2.2 h.2.2⟩
  | .proj _ _ _, .proj _ _ _, ⟨rfl, rfl, hs⟩, h =>
    ⟨h.1, SameProjShape.noProjAtSkel hs h.2⟩
  | .bvar _, .fvar _ _, hs, _ | .bvar _, .sort _, hs, _ | .bvar _, .const _ _, hs, _
  | .bvar _, .lit _, hs, _ | .bvar _, .app _ _, hs, _ | .bvar _, .lam _ _ _, hs, _
  | .bvar _, .forallE _ _ _, hs, _ | .bvar _, .letE _ _ _ _, hs, _ | .bvar _, .proj _ _ _, hs, _
  | .fvar _ _, .bvar _, hs, _ | .fvar _ _, .sort _, hs, _ | .fvar _ _, .const _ _, hs, _
  | .fvar _ _, .lit _, hs, _ | .fvar _ _, .app _ _, hs, _ | .fvar _ _, .lam _ _ _, hs, _
  | .fvar _ _, .forallE _ _ _, hs, _ | .fvar _ _, .letE _ _ _ _, hs, _ | .fvar _ _, .proj _ _ _, hs, _
  | .sort _, .bvar _, hs, _ | .sort _, .fvar _ _, hs, _ | .sort _, .const _ _, hs, _
  | .sort _, .lit _, hs, _ | .sort _, .app _ _, hs, _ | .sort _, .lam _ _ _, hs, _
  | .sort _, .forallE _ _ _, hs, _ | .sort _, .letE _ _ _ _, hs, _ | .sort _, .proj _ _ _, hs, _
  | .const _ _, .bvar _, hs, _ | .const _ _, .fvar _ _, hs, _ | .const _ _, .sort _, hs, _
  | .const _ _, .lit _, hs, _ | .const _ _, .app _ _, hs, _ | .const _ _, .lam _ _ _, hs, _
  | .const _ _, .forallE _ _ _, hs, _ | .const _ _, .letE _ _ _ _, hs, _ | .const _ _, .proj _ _ _, hs, _
  | .lit _, .bvar _, hs, _ | .lit _, .fvar _ _, hs, _ | .lit _, .sort _, hs, _
  | .lit _, .const _ _, hs, _ | .lit _, .app _ _, hs, _ | .lit _, .lam _ _ _, hs, _
  | .lit _, .forallE _ _ _, hs, _ | .lit _, .letE _ _ _ _, hs, _ | .lit _, .proj _ _ _, hs, _
  | .app _ _, .bvar _, hs, _ | .app _ _, .fvar _ _, hs, _ | .app _ _, .sort _, hs, _
  | .app _ _, .const _ _, hs, _ | .app _ _, .lit _, hs, _ | .app _ _, .lam _ _ _, hs, _
  | .app _ _, .forallE _ _ _, hs, _ | .app _ _, .letE _ _ _ _, hs, _ | .app _ _, .proj _ _ _, hs, _
  | .lam _ _ _, .bvar _, hs, _ | .lam _ _ _, .fvar _ _, hs, _ | .lam _ _ _, .sort _, hs, _
  | .lam _ _ _, .const _ _, hs, _ | .lam _ _ _, .lit _, hs, _ | .lam _ _ _, .app _ _, hs, _
  | .lam _ _ _, .forallE _ _ _, hs, _ | .lam _ _ _, .letE _ _ _ _, hs, _ | .lam _ _ _, .proj _ _ _, hs, _
  | .forallE _ _ _, .bvar _, hs, _ | .forallE _ _ _, .fvar _ _, hs, _ | .forallE _ _ _, .sort _, hs, _
  | .forallE _ _ _, .const _ _, hs, _ | .forallE _ _ _, .lit _, hs, _ | .forallE _ _ _, .app _ _, hs, _
  | .forallE _ _ _, .lam _ _ _, hs, _ | .forallE _ _ _, .letE _ _ _ _, hs, _ | .forallE _ _ _, .proj _ _ _, hs, _
  | .letE _ _ _ _, .bvar _, hs, _ | .letE _ _ _ _, .fvar _ _, hs, _ | .letE _ _ _ _, .sort _, hs, _
  | .letE _ _ _ _, .const _ _, hs, _ | .letE _ _ _ _, .lit _, hs, _ | .letE _ _ _ _, .app _ _, hs, _
  | .letE _ _ _ _, .lam _ _ _, hs, _ | .letE _ _ _ _, .forallE _ _ _, hs, _ | .letE _ _ _ _, .proj _ _ _, hs, _
  | .proj _ _ _, .bvar _, hs, _ | .proj _ _ _, .fvar _ _, hs, _ | .proj _ _ _, .sort _, hs, _
  | .proj _ _ _, .const _ _, hs, _ | .proj _ _ _, .lit _, hs, _ | .proj _ _ _, .app _ _, hs, _
  | .proj _ _ _, .lam _ _ _, hs, _ | .proj _ _ _, .forallE _ _ _, hs, _ | .proj _ _ _, .letE _ _ _ _, hs, _ =>
    hs.elim

private theorem SameProjShape.instantiate1 {v₁ v₂ : Expr md} (hv : SameProjShape v₁ v₂) :
    ∀ {e₁ e₂ : Expr md} (k : Nat), SameProjShape e₁ e₂ →
      SameProjShape (e₁.instantiate1 v₁ k) (e₂.instantiate1 v₂ k)
  | .bvar j₁, .bvar j₂, k, h => by
    obtain rfl : j₁ = j₂ := h
    unfold Expr.instantiate1
    split
    · exact hv
    · split <;> rfl
  | .fvar _ _, .fvar _ _, _, _ | .sort _, .sort _, _, _ | .const _ _, .const _ _, _, _
  | .lit _, .lit _, _, _ => trivial
  | .app _ _, .app _ _, k, h =>
    ⟨SameProjShape.instantiate1 hv k h.1, SameProjShape.instantiate1 hv k h.2⟩
  | .lam _ _ _, .lam _ _ _, k, h =>
    ⟨SameProjShape.instantiate1 hv k h.1, SameProjShape.instantiate1 hv (k + 1) h.2⟩
  | .forallE _ _ _, .forallE _ _ _, k, h =>
    ⟨SameProjShape.instantiate1 hv k h.1, SameProjShape.instantiate1 hv (k + 1) h.2⟩
  | .letE _ _ _ _, .letE _ _ _ _, k, h =>
    ⟨SameProjShape.instantiate1 hv k h.1, SameProjShape.instantiate1 hv k h.2.1,
      SameProjShape.instantiate1 hv (k + 1) h.2.2⟩
  | .proj _ _ _, .proj _ _ _, k, ⟨rfl, rfl, h⟩ =>
    ⟨rfl, rfl, SameProjShape.instantiate1 hv k h⟩
  | .bvar _, .fvar _ _, _, h | .bvar _, .sort _, _, h | .bvar _, .const _ _, _, h
  | .bvar _, .lit _, _, h | .bvar _, .app _ _, _, h | .bvar _, .lam _ _ _, _, h
  | .bvar _, .forallE _ _ _, _, h | .bvar _, .letE _ _ _ _, _, h | .bvar _, .proj _ _ _, _, h
  | .fvar _ _, .bvar _, _, h | .fvar _ _, .sort _, _, h | .fvar _ _, .const _ _, _, h
  | .fvar _ _, .lit _, _, h | .fvar _ _, .app _ _, _, h | .fvar _ _, .lam _ _ _, _, h
  | .fvar _ _, .forallE _ _ _, _, h | .fvar _ _, .letE _ _ _ _, _, h | .fvar _ _, .proj _ _ _, _, h
  | .sort _, .bvar _, _, h | .sort _, .fvar _ _, _, h | .sort _, .const _ _, _, h
  | .sort _, .lit _, _, h | .sort _, .app _ _, _, h | .sort _, .lam _ _ _, _, h
  | .sort _, .forallE _ _ _, _, h | .sort _, .letE _ _ _ _, _, h | .sort _, .proj _ _ _, _, h
  | .const _ _, .bvar _, _, h | .const _ _, .fvar _ _, _, h | .const _ _, .sort _, _, h
  | .const _ _, .lit _, _, h | .const _ _, .app _ _, _, h | .const _ _, .lam _ _ _, _, h
  | .const _ _, .forallE _ _ _, _, h | .const _ _, .letE _ _ _ _, _, h | .const _ _, .proj _ _ _, _, h
  | .lit _, .bvar _, _, h | .lit _, .fvar _ _, _, h | .lit _, .sort _, _, h
  | .lit _, .const _ _, _, h | .lit _, .app _ _, _, h | .lit _, .lam _ _ _, _, h
  | .lit _, .forallE _ _ _, _, h | .lit _, .letE _ _ _ _, _, h | .lit _, .proj _ _ _, _, h
  | .app _ _, .bvar _, _, h | .app _ _, .fvar _ _, _, h | .app _ _, .sort _, _, h
  | .app _ _, .const _ _, _, h | .app _ _, .lit _, _, h | .app _ _, .lam _ _ _, _, h
  | .app _ _, .forallE _ _ _, _, h | .app _ _, .letE _ _ _ _, _, h | .app _ _, .proj _ _ _, _, h
  | .lam _ _ _, .bvar _, _, h | .lam _ _ _, .fvar _ _, _, h | .lam _ _ _, .sort _, _, h
  | .lam _ _ _, .const _ _, _, h | .lam _ _ _, .lit _, _, h | .lam _ _ _, .app _ _, _, h
  | .lam _ _ _, .forallE _ _ _, _, h | .lam _ _ _, .letE _ _ _ _, _, h | .lam _ _ _, .proj _ _ _, _, h
  | .forallE _ _ _, .bvar _, _, h | .forallE _ _ _, .fvar _ _, _, h | .forallE _ _ _, .sort _, _, h
  | .forallE _ _ _, .const _ _, _, h | .forallE _ _ _, .lit _, _, h | .forallE _ _ _, .app _ _, _, h
  | .forallE _ _ _, .lam _ _ _, _, h | .forallE _ _ _, .letE _ _ _ _, _, h | .forallE _ _ _, .proj _ _ _, _, h
  | .letE _ _ _ _, .bvar _, _, h | .letE _ _ _ _, .fvar _ _, _, h | .letE _ _ _ _, .sort _, _, h
  | .letE _ _ _ _, .const _ _, _, h | .letE _ _ _ _, .lit _, _, h | .letE _ _ _ _, .app _ _, _, h
  | .letE _ _ _ _, .lam _ _ _, _, h | .letE _ _ _ _, .forallE _ _ _, _, h | .letE _ _ _ _, .proj _ _ _, _, h
  | .proj _ _ _, .bvar _, _, h | .proj _ _ _, .fvar _ _, _, h | .proj _ _ _, .sort _, _, h
  | .proj _ _ _, .const _ _, _, h | .proj _ _ _, .lit _, _, h | .proj _ _ _, .app _ _, _, h
  | .proj _ _ _, .lam _ _ _, _, h | .proj _ _ _, .forallE _ _ _, _, h | .proj _ _ _, .letE _ _ _ _, _, h =>
    h.elim

private theorem SameProjShape.targetPiDomsWith :
    ∀ {xs₁ xs₂ : List (Expr md)} {e₁ e₂ : Expr md} {ws₁ ws₂ : List (Expr md)},
      xs₁.length = xs₂.length →
      (∀ k, k < xs₁.length → SameProjShape (xs₁.getD k default) (xs₂.getD k default)) →
      SameProjShape e₁ e₂ →
      Ix.Kernel.targetPiDomsWith xs₁ e₁ = some ws₁ →
      Ix.Kernel.targetPiDomsWith xs₂ e₂ = some ws₂ →
      ws₁.length = ws₂.length ∧
      ∀ k, k < ws₁.length → SameProjShape (ws₁.getD k default) (ws₂.getD k default)
  | [], [], _, _, ws₁, ws₂, _, _, _, h1, h2 => by
    cases h1; cases h2; exact ⟨rfl, fun _ hk => nomatch hk⟩
  | _ :: _, [], _, _, _, _, hl, _, _, _, _ | [], _ :: _, _, _, _, _, hl, _, _, _, _ => by
    simp at hl
  | x₁ :: xs₁, x₂ :: xs₂, e₁, e₂, ws₁, ws₂, hl, hxs, he, h1, h2 => by
    cases e₁ with
    | forallE d₁ b₁ _ =>
      cases e₂ with
      | forallE d₂ b₂ _ =>
        unfold Ix.Kernel.targetPiDomsWith at h1 h2
        cases h1' : Ix.Kernel.targetPiDomsWith xs₁ (b₁.instantiate1 x₁) with
        | none => rw [h1'] at h1; exact nomatch h1
        | some ws₁' =>
          cases h2' : Ix.Kernel.targetPiDomsWith xs₂ (b₂.instantiate1 x₂) with
          | none => rw [h2'] at h2; exact nomatch h2
          | some ws₂' =>
            rw [h1'] at h1; rw [h2'] at h2
            obtain rfl := Option.some.inj h1
            obtain rfl := Option.some.inj h2
            have hx0 : SameProjShape x₁ x₂ := hxs 0 (Nat.zero_lt_succ _)
            obtain ⟨hlen', hrest⟩ := SameProjShape.targetPiDomsWith (by simpa using hl)
              (fun k hk => hxs (k + 1) (Nat.succ_lt_succ hk))
              (SameProjShape.instantiate1 hx0 0 he.2) h1' h2'
            refine ⟨by simp [hlen'], fun k hk => ?_⟩
            cases k with
            | zero => exact he.1
            | succ k => exact hrest k (by simpa using hk)
      | _ => exact he.elim
    | _ => unfold Ix.Kernel.targetPiDomsWith at h1; exact nomatch h1

private theorem SameProjShape.openPisAtFvars :
    ∀ {n d₁ d₂ : Nat} {e₁ e₂ : Expr md} {fvs₁ fvs₂ : List (Expr md)} {r₁ r₂ : Expr md},
      SameProjShape e₁ e₂ →
      openPisAtFvars n e₁ d₁ = some (fvs₁, r₁) →
      openPisAtFvars n e₂ d₂ = some (fvs₂, r₂) →
      fvs₁.length = fvs₂.length ∧
      (∀ k, k < fvs₁.length →
        SameProjShape (fvs₁.getD k default).fvarTypeD (fvs₂.getD k default).fvarTypeD) ∧
      SameProjShape r₁ r₂
  | 0, _, _, _, _, fvs₁, fvs₂, r₁, r₂, he, h1, h2 => by
    unfold Ix.Kernel.openPisAtFvars at h1 h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
    exact ⟨rfl, (fun _ hk => nomatch hk), he⟩
  | n + 1, d₁, d₂, e₁, e₂, fvs₁, fvs₂, r₁, r₂, he, h1, h2 => by
    cases e₁ with
    | forallE t₁ b₁ _ =>
      cases e₂ with
      | forallE t₂ b₂ _ =>
        unfold Ix.Kernel.openPisAtFvars at h1 h2
        dsimp only at h1 h2
        split at h1
        · rename_i fvs₁' r₁' h1'
          split at h2
          · rename_i fvs₂' r₂' h2'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
            obtain ⟨hlen', hrest, hr⟩ := SameProjShape.openPisAtFvars
              (SameProjShape.instantiate1 (v₁ := .fvar d₁ t₁) (v₂ := .fvar d₂ t₂) trivial 0 he.2)
              h1' h2'
            refine ⟨by simp [hlen'], fun k hk => ?_, hr⟩
            cases k with
            | zero => exact he.1
            | succ k => exact hrest k (by simpa using hk)
          · exact nomatch h2
        · exact nomatch h1
      | _ => exact he.elim
    | _ => unfold Ix.Kernel.openPisAtFvars at h1; exact nomatch h1

private theorem SameProjShape.getAppArgs :
    ∀ {e₁ e₂ : Expr md}, SameProjShape e₁ e₂ →
      e₁.getAppArgs.length = e₂.getAppArgs.length ∧
      ∀ k, k < e₁.getAppArgs.length →
        SameProjShape (e₁.getAppArgs.getD k default) (e₂.getAppArgs.getD k default)
  | .app f₁ a₁, .app f₂ a₂, h => by
    obtain ⟨hlen, hf⟩ := SameProjShape.getAppArgs h.1
    simp only [Expr.getAppArgs, List.length_append, List.length_singleton]
    refine ⟨by omega, fun k hk => ?_⟩
    by_cases hlt : k < f₁.getAppArgs.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simpa [List.getD_eq_getElem?_getD] using hf k hlt
    · have hkEq : k = f₁.getAppArgs.length := by omega
      subst hkEq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show f₁.getAppArgs.length - f₂.getAppArgs.length = 0 by omega]
      exact h.2
  | .bvar _, .bvar _, _ | .fvar _ _, .fvar _ _, _ | .sort _, .sort _, _
  | .const _ _, .const _ _, _ | .lit _, .lit _, _
  | .lam _ _ _, .lam _ _ _, _ | .forallE _ _ _, .forallE _ _ _, _
  | .letE _ _ _ _, .letE _ _ _ _, _ | .proj _ _ _, .proj _ _ _, _ =>
    ⟨rfl, fun _ hk => by simp [Expr.getAppArgs] at hk⟩
  | .bvar _, .fvar _ _, h | .bvar _, .sort _, h | .bvar _, .const _ _, h
  | .bvar _, .lit _, h | .bvar _, .app _ _, h | .bvar _, .lam _ _ _, h
  | .bvar _, .forallE _ _ _, h | .bvar _, .letE _ _ _ _, h | .bvar _, .proj _ _ _, h
  | .fvar _ _, .bvar _, h | .fvar _ _, .sort _, h | .fvar _ _, .const _ _, h
  | .fvar _ _, .lit _, h | .fvar _ _, .app _ _, h | .fvar _ _, .lam _ _ _, h
  | .fvar _ _, .forallE _ _ _, h | .fvar _ _, .letE _ _ _ _, h | .fvar _ _, .proj _ _ _, h
  | .sort _, .bvar _, h | .sort _, .fvar _ _, h | .sort _, .const _ _, h
  | .sort _, .lit _, h | .sort _, .app _ _, h | .sort _, .lam _ _ _, h
  | .sort _, .forallE _ _ _, h | .sort _, .letE _ _ _ _, h | .sort _, .proj _ _ _, h
  | .const _ _, .bvar _, h | .const _ _, .fvar _ _, h | .const _ _, .sort _, h
  | .const _ _, .lit _, h | .const _ _, .app _ _, h | .const _ _, .lam _ _ _, h
  | .const _ _, .forallE _ _ _, h | .const _ _, .letE _ _ _ _, h | .const _ _, .proj _ _ _, h
  | .lit _, .bvar _, h | .lit _, .fvar _ _, h | .lit _, .sort _, h
  | .lit _, .const _ _, h | .lit _, .app _ _, h | .lit _, .lam _ _ _, h
  | .lit _, .forallE _ _ _, h | .lit _, .letE _ _ _ _, h | .lit _, .proj _ _ _, h
  | .app _ _, .bvar _, h | .app _ _, .fvar _ _, h | .app _ _, .sort _, h
  | .app _ _, .const _ _, h | .app _ _, .lit _, h | .app _ _, .lam _ _ _, h
  | .app _ _, .forallE _ _ _, h | .app _ _, .letE _ _ _ _, h | .app _ _, .proj _ _ _, h
  | .lam _ _ _, .bvar _, h | .lam _ _ _, .fvar _ _, h | .lam _ _ _, .sort _, h
  | .lam _ _ _, .const _ _, h | .lam _ _ _, .lit _, h | .lam _ _ _, .app _ _, h
  | .lam _ _ _, .forallE _ _ _, h | .lam _ _ _, .letE _ _ _ _, h | .lam _ _ _, .proj _ _ _, h
  | .forallE _ _ _, .bvar _, h | .forallE _ _ _, .fvar _ _, h | .forallE _ _ _, .sort _, h
  | .forallE _ _ _, .const _ _, h | .forallE _ _ _, .lit _, h | .forallE _ _ _, .app _ _, h
  | .forallE _ _ _, .lam _ _ _, h | .forallE _ _ _, .letE _ _ _ _, h | .forallE _ _ _, .proj _ _ _, h
  | .letE _ _ _ _, .bvar _, h | .letE _ _ _ _, .fvar _ _, h | .letE _ _ _ _, .sort _, h
  | .letE _ _ _ _, .const _ _, h | .letE _ _ _ _, .lit _, h | .letE _ _ _ _, .app _ _, h
  | .letE _ _ _ _, .lam _ _ _, h | .letE _ _ _ _, .forallE _ _ _, h | .letE _ _ _ _, .proj _ _ _, h
  | .proj _ _ _, .bvar _, h | .proj _ _ _, .fvar _ _, h | .proj _ _ _, .sort _, h
  | .proj _ _ _, .const _ _, h | .proj _ _ _, .lit _, h | .proj _ _ _, .app _ _, h
  | .proj _ _ _, .lam _ _ _, h | .proj _ _ _, .forallE _ _ _, h | .proj _ _ _, .letE _ _ _ _, h =>
    h.elim

private theorem openPisAtFvars_isFvar :
    ∀ {n d : Nat} {e : Expr md} {fvs : List (Expr md)} {r : Expr md},
      openPisAtFvars n e d = some (fvs, r) →
      ∀ fv ∈ fvs, ∃ j ty, fv = .fvar j ty
  | 0, _, _, _, _, h, _, hm => by
    unfold openPisAtFvars at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h); exact nomatch hm
  | n + 1, d, .forallE dom body _, _, _, h, fv, hfv => by
    unfold Ix.Kernel.openPisAtFvars at h
    dsimp only at h
    split at h
    · rename_i fvs' r' h'
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
      rcases List.mem_cons.mp hfv with rfl | hfv'
      · exact ⟨d, dom, rfl⟩
      · exact openPisAtFvars_isFvar h' fv hfv'
    · exact nomatch h
  | _ + 1, _, .bvar _, _, _, h, _, _ | _ + 1, _, .fvar _ _, _, _, h, _, _
  | _ + 1, _, .sort _, _, _, h, _, _ | _ + 1, _, .const _ _, _, _, h, _, _
  | _ + 1, _, .app _ _, _, _, h, _, _ | _ + 1, _, .lam _ _ _, _, _, h, _, _
  | _ + 1, _, .letE _ _ _ _, _, _, h, _, _ | _ + 1, _, .lit _, _, _, h, _, _
  | _ + 1, _, .proj _ _ _, _, _, h, _, _ => by unfold openPisAtFvars at h; cases h

/-- Any full-grade `Rules.Infer` derivation avoids `.proj T i` when slot `(T, i)`
is absent from `env` (skeleton form requiring no `FvarTysOk`). -/
private theorem infer_noProjAtSkel {env : Env md} {T : Key md} {i : Nat}
    (hslot : env.findProj? T i = none) :
    ∀ {g : Rules.Grade} {d : Nat} {e t : Expr md},
      Rules.Infer env g d e t → g = .full → NoProjAtSkel T i e
  | _, _, _, _, .sort, _ | _, _, _, _, .fvar _, _ | _, _, _, _, .const _ _ _, _
  | _, _, _, _, .natLit _, _ | _, _, _, _, .strLit _, _ => trivial
  | _, _, _, _, .forallE (body := body) hs _ hbs _ _, hg =>
    ⟨infer_noProjAtSkel hslot hs hg,
     NoProjAtSkel.of_instantiate1 body 0 (infer_noProjAtSkel hslot hbs hg)⟩
  | _, _, _, _, .lam (body := body) hs _ hbt _ _ _ _, hg =>
    ⟨infer_noProjAtSkel hslot (hs hg) rfl,
     NoProjAtSkel.of_instantiate1 body 0 (infer_noProjAtSkel hslot hbt hg)⟩
  | _, _, _, _, .lamPW (body := body) hs _ hbt _ _, hg =>
    ⟨infer_noProjAtSkel hslot (hs hg) rfl,
     NoProjAtSkel.of_instantiate1 body 0 (infer_noProjAtSkel hslot hbt hg)⟩
  | _, _, _, _, .app htf _ hta _, hg =>
    ⟨infer_noProjAtSkel hslot htf hg, infer_noProjAtSkel hslot hta hg⟩
  | _, _, _, _, .appSkip _ _ _, hg => nomatch hg
  | _, _, _, _, .proj htpe _ _ hent _ _ _, hg =>
    ⟨(fun ⟨h1, h2⟩ => by subst h1; subst h2; rw [hslot] at hent; exact nomatch hent),
     infer_noProjAtSkel hslot htpe hg⟩

/-! ### Cross-table `structProjBodies` preservation of `NoProjAt` -/

private theorem noProjAt_instantiate1Lift {T : Key md} {i : Nat} :
    ∀ (e v : Expr md) (k : Nat),
      Expr.NoProjAt T i e → Expr.NoProjAt T i v →
      Expr.NoProjAt T i (e.instantiate1Lift v k)
  | .bvar _, v, k, _, hv => by
    unfold Expr.instantiate1Lift
    split
    · exact Ix.Kernel.Expr.NoProjAt.liftLooseBVars hv
    · split <;> simp
  | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => by
    unfold Expr.instantiate1Lift; simp
  | .fvar _ _, _, _, he, _ => he
  | .app f a, v, k, he, hv => by
    have h := Expr.noProjAt_app.mp he
    exact Expr.noProjAt_app.mpr
      ⟨noProjAt_instantiate1Lift f v k h.1 hv, noProjAt_instantiate1Lift a v k h.2 hv⟩
  | .lam ty b _, v, k, he, hv => by
    have h := Expr.noProjAt_lam.mp he
    exact Expr.noProjAt_lam.mpr
      ⟨noProjAt_instantiate1Lift ty v k h.1 hv, noProjAt_instantiate1Lift b v (k + 1) h.2 hv⟩
  | .forallE ty b _, v, k, he, hv => by
    have h := Expr.noProjAt_forallE.mp he
    exact Expr.noProjAt_forallE.mpr
      ⟨noProjAt_instantiate1Lift ty v k h.1 hv, noProjAt_instantiate1Lift b v (k + 1) h.2 hv⟩
  | .letE t vl b _, v, k, he, hv => by
    have h := Expr.noProjAt_letE.mp he
    exact Expr.noProjAt_letE.mpr
      ⟨noProjAt_instantiate1Lift t v k h.1 hv, noProjAt_instantiate1Lift vl v k h.2.1 hv,
       noProjAt_instantiate1Lift b v (k + 1) h.2.2 hv⟩
  | .proj _ _ sub, v, k, he, hv => by
    have h := Expr.noProjAt_proj.mp he
    exact Expr.noProjAt_proj.mpr ⟨h.1, noProjAt_instantiate1Lift sub v k h.2 hv⟩

private theorem noProjAt_instPisAtLift {T : Key md} {i : Nat} :
    ∀ {args : List (Expr md)} {e res : Expr md},
      (∀ a ∈ args, Expr.NoProjAt T i a) → Expr.NoProjAt T i e →
      Expr.instPisAtLift args e = some res → Expr.NoProjAt T i res
  | [], _, _, _, he, h => by cases h; exact he
  | a :: as, .forallE _ b _, _, ha, he, h =>
    noProjAt_instPisAtLift (fun x hx => ha x (.tail _ hx))
      (noProjAt_instantiate1Lift b a 0 (Expr.noProjAt_forallE.mp he).2 (ha a (.head _))) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by cases h

private theorem noProjAt_structProjBodiesGo {T T' : Key md} {i : Nat} (hne : T' ≠ T) :
    ∀ {k o : Nat} {e : Expr md} {bs : List (Expr md)},
      Expr.NoProjAt T i e →
      Ix.Kernel.structProjBodiesGo T' k o e = some bs →
      ∀ b ∈ bs, Expr.NoProjAt T i b
  | 0, _, _, _, _, h, _, hb => by cases h; exact nomatch hb
  | k + 1, o, .forallE _ body _, _, he, h, b, hb => by
    unfold Ix.Kernel.structProjBodiesGo at h
    cases hrest : Ix.Kernel.structProjBodiesGo T' k (o + 1) (body.instantiate1Lift (Ix.Kernel.structProjArgP T' o)) with
    | none => rw [hrest] at h; exact nomatch h
    | some rest =>
      rw [hrest] at h
      obtain rfl := Option.some.inj h
      have he' := Expr.noProjAt_forallE.mp he
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact he'.1
      · have harg : Expr.NoProjAt T i (.proj T' o (.bvar 0)) :=
          Expr.noProjAt_proj.mpr ⟨fun ⟨h1, _⟩ => hne h1, by simp⟩
        exact noProjAt_structProjBodiesGo hne
          (noProjAt_instantiate1Lift body _ 0 he'.2 harg) hrest b hb'
  | _ + 1, _, .bvar _, _, _, h, _, _ | _ + 1, _, .fvar _ _, _, _, h, _, _
  | _ + 1, _, .sort _, _, _, h, _, _ | _ + 1, _, .const _ _, _, _, h, _, _
  | _ + 1, _, .app _ _, _, _, h, _, _ | _ + 1, _, .lam _ _ _, _, _, h, _, _
  | _ + 1, _, .letE _ _ _ _, _, _, h, _, _ | _ + 1, _, .lit _, _, _, h, _, _
  | _ + 1, _, .proj _ _ _, _, _, h, _, _ => by cases h

private theorem noProjAt_structProjBodies {T T' : Key md} {i nP nF : Nat} {cty : Expr md}
    {bodies : Array (Expr md)} (hne : T' ≠ T) (hcty : Expr.NoProjAt T i cty)
    (hb : Ix.Kernel.structProjBodies T' nP nF cty = some bodies) :
    ∀ j, j < bodies.size → Expr.NoProjAt T i (bodies.getD j default) := by
  unfold Ix.Kernel.structProjBodies at hb
  cases hr : Expr.instPisAtLift (Ix.Kernel.structProjPs nP) cty with
  | none => simp [hr] at hb
  | some r =>
    simp only [hr] at hb
    cases hbs : Ix.Kernel.structProjBodiesGo T' nF 0 r with
    | none => simp [hbs] at hb
    | some bs =>
      simp only [hbs, Option.map_some, Option.some.injEq] at hb
      subst hb
      have hrNP : Expr.NoProjAt T i r := noProjAt_instPisAtLift (fun a ha => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; simp) hcty hr
      intro j hj
      rw [Array.getD, dif_pos hj]
      exact noProjAt_structProjBodiesGo hne hrNP hbs _ (List.getElem_mem (by simpa using hj))

private theorem noProjAt_of_liftLooseBVars {T : Key md} {i : Nat} :
    ∀ (e : Expr md) (n c : Nat), Expr.NoProjAt T i (e.liftLooseBVars n c) → Expr.NoProjAt T i e
  | .bvar _, _, _, _ => by simp
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => by simp
  | .fvar _ _, _, _, h => h
  | .app f a, n, c, h =>
    have h' := Expr.noProjAt_app.mp h
    Expr.noProjAt_app.mpr ⟨noProjAt_of_liftLooseBVars f n c h'.1, noProjAt_of_liftLooseBVars a n c h'.2⟩
  | .lam ty b _, n, c, h =>
    have h' := Expr.noProjAt_lam.mp h
    Expr.noProjAt_lam.mpr ⟨noProjAt_of_liftLooseBVars ty n c h'.1, noProjAt_of_liftLooseBVars b n (c + 1) h'.2⟩
  | .forallE ty b _, n, c, h =>
    have h' := Expr.noProjAt_forallE.mp h
    Expr.noProjAt_forallE.mpr ⟨noProjAt_of_liftLooseBVars ty n c h'.1, noProjAt_of_liftLooseBVars b n (c + 1) h'.2⟩
  | .letE t vl b _, n, c, h =>
    have h' := Expr.noProjAt_letE.mp h
    Expr.noProjAt_letE.mpr ⟨noProjAt_of_liftLooseBVars t n c h'.1,
      noProjAt_of_liftLooseBVars vl n c h'.2.1, noProjAt_of_liftLooseBVars b n (c + 1) h'.2.2⟩
  | .proj _ _ sub, n, c, h =>
    have h' := Expr.noProjAt_proj.mp h
    Expr.noProjAt_proj.mpr ⟨h'.1, noProjAt_of_liftLooseBVars sub n c h'.2⟩

private theorem noProjAt_of_stripPis {T : Key md} {i : Nat} :
    ∀ {n : Nat} {e res : Expr md} {bs : List (Expr md × BinderMeta)},
      e.stripPis n = some (bs, res) → Expr.NoProjAt T i e → Expr.NoProjAt T i res
  | 0, _, _, _, h, he => by cases h; exact he
  | n + 1, .forallE _ b _, _, _, h, he => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, hb, heq⟩ := h
    cases heq
    exact noProjAt_of_stripPis hb (Expr.noProjAt_forallE.mp he).2
  | _ + 1, .bvar _, _, _, h, _ | _ + 1, .fvar _ _, _, _, h, _ | _ + 1, .sort _, _, _, h, _
  | _ + 1, .const _ _, _, _, h, _ | _ + 1, .app _ _, _, _, h, _ | _ + 1, .lam _ _ _, _, _, h, _
  | _ + 1, .letE _ _ _ _, _, _, h, _ | _ + 1, .lit _, _, _, h, _
  | _ + 1, .proj _ _ _, _, _, h, _ => by simp [Expr.stripPis] at h

private theorem noProjAt_getAppArgs {T : Key md} {i : Nat} :
    ∀ {e : Expr md}, Expr.NoProjAt T i e → ∀ a ∈ e.getAppArgs, Expr.NoProjAt T i a
  | .app f a, h, x, hx => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    have h' := Expr.noProjAt_app.mp h
    rcases hx with hx | rfl
    · exact noProjAt_getAppArgs h'.1 x hx
    · exact h'.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx | .letE _ _ _ _, _, _, hx
  | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

end NoProjSkel

/-! ## Section 2: `NoProjEnv (envAfterRecs spec env) tbl.structName i` -/

section NoProjBlock

variable {md : Mode}

private theorem noProjEnv_consInfos {T : Key md} {i : Nat} :
    ∀ {env : Env md} {cs : List (ConstantInfo md)},
      NoProjEnv env T i → (∀ c ∈ cs, NoProjHead c T i) → NoProjEnv (consInfos env cs) T i
  | _, [], h, _ => h
  | env, c :: _cs, h, hh =>
    noProjEnv_consInfos (env := ⟨c :: env.consts⟩) (h.cons (hh c (.head _)))
      fun c' hc' => hh c' (.tail _ hc')

private theorem findProj?_none_of_not_table {env : Env md} {T : Key md} {i : Nat}
    (hnone : env.find? (Ix.Kernel.projTableName T) = none) :
    env.findProj? T i = none := by
  unfold Ix.Kernel.Env.findProj?
  rw [hnone]

private theorem noProjAt_of_constantValRunJ {env : Env md} {cv : ConstantVal md} {ty : Expr md}
    {T : Key md} {i : Nat}
    (hrun : ConstantValRunJ (rulesJW (md := md)).toJudgements env cv ty)
    (hslot : env.findProj? T i = none) : Expr.NoProjAt T i ty := by
  obtain ⟨_, _, _, _, _, hnf, hann, _, _, st, _, hinf, _⟩ := hrun
  exact judgeInv_rulesJ.annot_noProjAt hann ⟨st, hinf⟩ hnf hslot

private theorem noProjAt_of_constantValCheckJ {env : Env md} {cv cv' : ConstantVal md}
    {T : Key md} {i : Nat}
    (hchk : ConstantValCheckJ (rulesJW (md := md)).toJudgements env cv cv')
    (hslot : env.findProj? T i = none) : Expr.NoProjAt T i cv'.type := by
  obtain ⟨ty, hrun, rfl⟩ := hchk
  exact noProjAt_of_constantValRunJ hrun hslot

private theorem noProjAt_of_rules_infer_closed {env : Env md} {e t : Expr md} {T : Key md} {i : Nat}
    (hinf : Rules.Infer env .full 0 e t) (hnf : e.hasFvar = false)
    (hslot : env.findProj? T i = none) : Expr.NoProjAt T i e :=
  NoProjAtSkel.to_noProjAt_of_not_hasFvar hnf (infer_noProjAtSkel hslot hinf rfl)

private theorem getD_eq_of_lt {α : Type} [Inhabited α] {L : List α} {l : Nat} (h : l < L.length) :
    L.getD l default = L[l] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem optBind_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y :=
  Option.bind_eq_some_iff.mp h

private theorem noProjAtSkel_classGenRule {env env₂ envC : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md} {rwW : UniformRecsWitness md}
    {T : Key md} {i c : Nat} {ci : TargetMajor md} {x : ClassCtor md}
    {recOf : Nat → Option (Key md)} {rlvls : List Level} {gen : Expr md}
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (hrw : UniformRecsProof (rulesJW (md := md)) envC spec (envAfterRecs spec env) rwW)
    (hTmem : spec.memberNames.contains T = true)
    (hTfresh : env.find? T = none)
    (hslotC : envC.findProj? T i = none)
    (hnpC : NoProjEnv envC T i)
    (hc : c < rwW.g.cls.length) (_hci : rwW.g.cls[c]? = some ci)
    (hxMem : x ∈ rwW.g.ctors.getD c [])
    (hgen : Ix.Kernel.classGenRule rwW.g recOf rlvls c x = some gen) :
    NoProjAtSkel T i gen := by
  -- Step 1: Every `synTy` in `rwW.memberSynTys` has `NoProjAt T i`
  have hSynNP : ∀ m, m < spec.members.length → ∀ synTy,
      rwW.memberSynTys[m]? = some synTy → Expr.NoProjAt T i synTy := by
    intro m hm synTy hsyn
    obtain ⟨mem, synTy', _, _, h1, h2, _, _, hdisj⟩ := hrw.member_syn_ok m hm
    rw [hsyn] at h2; obtain rfl := Option.some.inj h2
    rcases hdisj with heq | ⟨synRaw, _, _, _, hrfv, hann, _, _, hinf, _, _⟩
    · rw [← heq]
      obtain ⟨mem', _, _, _, _, _, hm', _, _, hrun, _⟩ := h.formers_ok m hm
      rw [h1] at hm'; obtain rfl := Option.some.inj hm'
      exact Ix.Kernel.Expr.noProjAt_of_constsResolve hTfresh _ hrun.2.2.2.2.2.2.2.2.1
    · have hnfS : synTy.hasFvar = false :=
        Expr.not_hasFvar_of_fvarsBelow_zero
          ((annot_wscoped hann (Expr.WScoped.of_not_hasFvar hrfv)).fvarsBelow)
      exact noProjAt_of_rules_infer_closed hinf hnfS hslotC
  -- Step 2: `rwW.g.params` have `NoProjAtSkel T i` on `.fvarTypeD`
  have hParamsNP : ∀ p ∈ rwW.g.params, NoProjAtSkel T i p.fvarTypeD := by
    have h0lt : 0 < rwW.memberSynTys.length := by rw [hrw.memberSynTys_len]; exact h.k_pos
    obtain ⟨syn0, hsyn0⟩ : ∃ syn0, rwW.memberSynTys[0]? = some syn0 :=
      ⟨rwW.memberSynTys[0], List.getElem?_eq_getElem h0lt⟩
    obtain ⟨_, hop⟩ := hrw.g_params_open syn0 hsyn0
    exact (NoProjAtSkel.openPisAtFvars hop
      (NoProjAtSkel.of_noProjAt (hSynNP 0 h.k_pos syn0 hsyn0))).1
  -- Step 3: Every `ci'` in `rwW.g.cls` has `NoProjAtSkel T i` on `ci'.ds` and `g.formerTys[c']`
  have hClsNP : ∀ c', c' < rwW.g.cls.length →
      (∀ d ∈ (rwW.g.cls.getD c' default).ds, NoProjAtSkel T i d) ∧
      NoProjAtSkel T i (rwW.g.formerTys.getD c' default) := by
    intro c' hc'
    by_cases hlt : c' < spec.members.length
    · obtain ⟨_, synTy, ci', _, hsyn, hci', _, _, _, hds, _, _, _, hft⟩ :=
        hrw.member_classes c' hlt
      have hciD : rwW.g.cls.getD c' default = ci' := by
        rw [List.getD_eq_getElem?_getD, hci']; rfl
      have hftD : rwW.g.formerTys.getD c' default = synTy := by
        rw [List.getD_eq_getElem?_getD, hft]; rfl
      rw [hciD, hftD, hds]
      refine ⟨fun d hd => ?_, NoProjAtSkel.of_noProjAt (hSynNP c' hlt synTy hsyn)⟩
      have h0lt : 0 < rwW.memberSynTys.length := by rw [hrw.memberSynTys_len]; exact h.k_pos
      obtain ⟨syn0, hsyn0⟩ : ∃ syn0, rwW.memberSynTys[0]? = some syn0 :=
        ⟨rwW.memberSynTys[0], List.getElem?_eq_getElem h0lt⟩
      obtain ⟨_, hop⟩ := hrw.g_params_open syn0 hsyn0
      obtain ⟨_, _, rfl⟩ := openPisAtFvars_isFvar hop d hd
      trivial
    · obtain ⟨ci', cvC, capsC, _, _, _, hci', _, _, _, hfC, _, _, _, _, hft, _⟩ :=
        hrw.aux_classes c' (by omega) hc'
      have hciD : rwW.g.cls.getD c' default = ci' := by
        rw [List.getD_eq_getElem?_getD, hci']; rfl
      have hftD : rwW.g.formerTys.getD c' default =
          cvC.type.instantiateLevelParams cvC.levelParams ci'.lvls := by
        rw [List.getD_eq_getElem?_getD, hft]; rfl
      rw [hciD, hftD]
      refine ⟨fun d hd => ?_, ?_⟩
      · obtain ⟨ci'', _, _, _, pArgs, _, _, _, _, _, hci'', _, _, _, _, _, _, _, _,
          hpArgsOk, hpArgsLen, hpArgsBack, _⟩ := hrw.aux_seeds c' (by omega) hc'
        rw [hci'] at hci''; cases hci''
        obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hd
        have hpP : p < pArgs.length := hpArgsLen.symm ▸ hp
        have hpaNP : NoProjAtSkel T i (pArgs.getD p default) := by
          rw [getD_eq_of_lt hpP]
          exact NoProjAtSkel.of_memberFree hTmem (hpArgsOk _ (List.getElem_mem hpP)).2.2.2
        have h0lt : 0 < rwW.memberSynTys.length := by rw [hrw.memberSynTys_len]; exact h.k_pos
        obtain ⟨syn0, hsyn0⟩ : ∃ syn0, rwW.memberSynTys[0]? = some syn0 :=
          ⟨rwW.memberSynTys[0], List.getElem?_eq_getElem h0lt⟩
        obtain ⟨_, hop⟩ := hrw.g_params_open syn0 hsyn0
        have hBackNP : ∀ r e, recNfBackMap spec.nP spec.posCtx.hi
            (rootMemberTargets spec rwW.g) [] r = some e → NoProjAtSkel T i e := by
          intro r e hfe
          simp only [recNfBackMap] at hfe
          split at hfe
          · exact nomatch hfe
          · split at hfe
            · have hm := List.mem_of_getElem? hfe
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
              refine NoProjAtSkel.mkAppN trivial fun a ha => ?_
              obtain ⟨_, _, rfl⟩ := openPisAtFvars_isFvar hop a ha
              trivial
            · simp at hfe
        have hrepNP := NoProjAtSkel.uReplaceFVars hBackNP hpaNP
        have hEqP := hpArgsBack p hp
        rw [getD_eq_of_lt hp] at hEqP
        exact NoProjAtSkel.of_exprEqPW hEqP hrepNP
      · exact NoProjAtSkel.instantiateLevelParams _
          (NoProjAtSkel.of_noProjAt (hnpC.type _ (Ix.Kernel.Semantics.Env.find?_mem hfC)))
  -- Step 4: Every constructor `x'` of class `c'` has `NoProjAtSkel T i` on `x'.tyD` and on `ihParts`
  have hCtorNP : ∀ c', c' < rwW.g.cls.length → ∀ x' ∈ rwW.g.ctors.getD c' [],
      NoProjAtSkel T i x'.tyD ∧
      ∀ (fvs : List (Expr md)) (r : Expr md) (wsD : List (Expr md)),
        openPisAtFvars x'.nF x'.tyD fvs.length = some (fvs, r) ∨
          (∃ d0, openPisAtFvars x'.nF x'.tyD d0 = some (fvs, r)) →
        Ix.Kernel.targetPiDomsWith fvs x'.tyN = some wsD →
        ∀ k, k < x'.nF → ∀ t tele d1 xs idx,
          x'.kinds.getD k .ordinary = .recursive t tele →
          rwW.g.ihParts t tele (wsD.getD k default) d1 = some (xs, idx) →
          (∀ xfv ∈ xs, NoProjAtSkel T i xfv.fvarTypeD) ∧
          (∀ a ∈ idx, NoProjAtSkel T i a) := by
    intro c' hc' x' hx'
    obtain ⟨ci', xs', hci', hxs', hlenXs, hallC⟩ := hrw.ctors_ok c' hc'
    have hxsD : rwW.g.ctors.getD c' [] = xs' := by rw [List.getD_eq_getElem?_getD, hxs']; rfl
    rw [hxsD] at hx'
    obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx'
    obtain ⟨cA, x'', hcA, hx'', hcvEq0, _, hrc⟩ := hallC j hj
    rw [List.getElem?_eq_getElem hj, hxj] at hx''
    obtain rfl : x' = x'' := Option.some.inj hx''
    have hciD : rwW.g.cls.getD c' default = ci' := by rw [List.getD_eq_getElem?_getD, hci']; rfl
    have hcvNP : NoProjAtSkel T i x'.cv.type := by
      rw [hcvEq0]
      by_cases hlt : c' < spec.members.length
      · obtain ⟨m0, hm0, _, _, _, _, _, hst0⟩ := hrw.members_stored c' hlt
        obtain ⟨m1, _, ci1, hm1, _, hci1, _, _, _, _, _, _, hct1, _⟩ := hrw.member_classes c' hlt
        rw [hm0] at hm1; obtain rfl := Option.some.inj hm1
        rw [hci'] at hci1; obtain rfl := Option.some.inj hci1
        have hcA' : cA ∈ m0.ctors.map (fun x => (x.cv, x.nF)) := hct1 ▸ List.mem_of_getElem? hcA
        obtain ⟨cs0, hcs0, heq0⟩ := List.mem_map.mp hcA'
        have hfCtor : envC.find? cs0.cv.name = some (.ctorInfo cs0.cv spec.nP cs0.nF) := hst0 cs0 hcs0
        rw [← (Prod.mk.inj heq0).1]
        exact NoProjAtSkel.of_noProjAt (hnpC.type _ (Ix.Kernel.Semantics.Env.find?_mem hfCtor))
      · obtain ⟨ci'', _, _, _, _, _, hci'', _, _, _, _, _, _, _, _, _, _, _, _, hclen, hctorsA, _⟩ :=
          hrw.aux_classes c' (by omega) hc'
        rw [hci'] at hci''; obtain rfl := Option.some.inj hci''
        have hjC : j < ci'.ctors.length := by omega
        obtain ⟨cA', cn, _, hcA', _, hfc⟩ := hctorsA j hjC
        rw [hcA] at hcA'; obtain rfl := Option.some.inj hcA'
        exact NoProjAtSkel.of_noProjAt (hnpC.type _ (Ix.Kernel.Semantics.Env.find?_mem hfc))
    obtain ⟨_, htyD, _, dfvs, dres, ws0, hop0, hws0, _, _, _, _, _, _, hfields⟩ := hrc
    have htyDNP : NoProjAtSkel T i x'.tyD := by
      refine NoProjAtSkel.uInstPisWith (fun d hd => (hClsNP c' hc').1 d (hciD.symm ▸ hd)) ?_ htyD
      unfold Ix.Kernel.targetCtorAt
      cases ci'.member with
      | some _ => exact hcvNP
      | none => exact NoProjAtSkel.instantiateLevelParams _ hcvNP
    refine ⟨htyDNP, fun fvs r wsD hopD hwsD k hk t tele d1 xs idx hkind hih => ?_⟩
    have hfvLen : fvs.length = x'.nF := by
      rcases hopD with h1 | ⟨_, h1⟩
      · exact openPisAtFvars_length _ h1
      · exact openPisAtFvars_length _ h1
    have hdfvLen : dfvs.length = x'.nF := openPisAtFvars_length _ hop0
    have hfvSh : ∀ p, p < dfvs.length → SameProjShape (dfvs.getD p default) (fvs.getD p default) := by
      intro p hp
      have hp1 : p < dfvs.length := hp
      have hp2 : p < fvs.length := by omega
      obtain ⟨_, _, h1⟩ := openPisAtFvars_isFvar hop0 _ (List.getElem_mem hp1)
      obtain ⟨_, _, h2⟩ : ∃ j ty, fvs[p] = .fvar j ty := by
        rcases hopD with hd' | ⟨_, hd'⟩
        · exact openPisAtFvars_isFvar hd' _ (List.getElem_mem hp2)
        · exact openPisAtFvars_isFvar hd' _ (List.getElem_mem hp2)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
        List.getElem?_eq_getElem hp2, Option.getD_some, h1, h2]
      trivial
    obtain ⟨hwsLen, hwsSh⟩ :=
      SameProjShape.targetPiDomsWith (by omega) hfvSh (SameProjShape.refl x'.tyN) hws0 hwsD
    have hfk := hfields k hk
    dsimp only at hfk
    rw [hkind] at hfk
    obtain ⟨_, xs0, leaf0, _, _, hopX0, _, _, _, _, _, hxmf0, hidxmf0, _⟩ := hfk
    unfold Ix.Kernel.ClassGen.ihParts at hih
    obtain ⟨⟨xs', leaf'⟩, hopX1, hih2⟩ := optBind_some hih
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hih2)
    have hkWs0 : k < ws0.length := by omega
    obtain ⟨hxsLen, hxsSh, hleafSh⟩ :=
      SameProjShape.openPisAtFvars (hwsSh k hkWs0) hopX0 hopX1
    refine ⟨fun xfv hxfv => ?_, fun a ha => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hxfv
      have hp0 : p < xs0.length := by omega
      have hsh := hxsSh p hp0
      have hmf := hxmf0 xs0[p] (List.getElem_mem hp0)
      have hsk0 := NoProjAtSkel.of_memberFree (i := i) hTmem hmf
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp0,
        List.getElem?_eq_getElem hp, Option.getD_some] at hsh
      exact SameProjShape.noProjAtSkel hsh hsk0
    · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ha
      have hshA := SameProjShape.getAppArgs hleafSh
      have hpIdx : (rwW.g.cls.getD t default).nPc + p < leaf0.getAppArgs.length := by
        simp only [List.length_drop] at hp; omega
      have hsh := hshA.2 ((rwW.g.cls.getD t default).nPc + p) hpIdx
      have hpDrop0 : p < (leaf0.getAppArgs.drop (rwW.g.cls.getD t default).nPc).length := by
        simp only [List.length_drop]; omega
      have hmf := hidxmf0 _ (List.getElem_mem hpDrop0)
      have hsk0 := NoProjAtSkel.of_memberFree (i := i) hTmem hmf
      have hget0 : (leaf0.getAppArgs.drop (rwW.g.cls.getD t default).nPc)[p] =
          leaf0.getAppArgs.getD ((rwW.g.cls.getD t default).nPc + p) default := by
        rw [List.getElem_drop]
        conv => rhs; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpIdx, Option.getD_some]
      have hget1 : (leaf'.getAppArgs.drop (rwW.g.cls.getD t default).nPc)[p] =
          leaf'.getAppArgs.getD ((rwW.g.cls.getD t default).nPc + p) default := by
        rw [List.getElem_drop]
        conv => rhs; rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show (rwW.g.cls.getD t default).nPc + p < leaf'.getAppArgs.length by
            simp only [List.length_drop] at hp; omega),
          Option.getD_some]
      rw [hget0] at hsk0
      rw [hget1]
      exact SameProjShape.noProjAtSkel hsh hsk0
  -- Step 5: Every binder in `rwW.g.pre` has `NoProjAtSkel T i`
  have hPreNP : ∀ b ∈ rwW.g.pre, NoProjAtSkel T i b.1 := by
    have hmemMapM : ∀ {α β : Type} {xs : List α} {ys : List β} {f : α → Option β},
        xs.mapM f = some ys → ∀ y ∈ ys, ∃ s ∈ xs, f s = some y := by
      intro α β xs
      induction xs with
      | nil => intro ys f hm y hy; cases hm; exact nomatch hy
      | cons x rest ih =>
        intro ys f hm y hy
        rw [List.mapM_cons] at hm
        change Option.bind (f x) (fun y0 => Option.bind (rest.mapM f) fun ys' => some (y0 :: ys')) = some ys at hm
        rw [Option.bind_eq_some_iff] at hm
        obtain ⟨y0, hy0, h2⟩ := hm
        rw [Option.bind_eq_some_iff] at h2
        obtain ⟨ys', hys', h3⟩ := h2
        obtain rfl := Option.some.inj h3
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨x, .head _, hy0⟩
        · obtain ⟨s, hs, hfs⟩ := ih hys' y hy'
          exact ⟨s, .tail _ hs, hfs⟩
    have hpre := hrw.g_pre
    unfold Ix.Kernel.ClassGen.prefixBinders at hpre
    obtain ⟨slotBs, hslotBs, hpreEq⟩ := optBind_some hpre
    have hpreEq' : rwW.g.params.map rwW.g.binder ++ slotBs = rwW.g.pre := Option.some.inj hpreEq
    intro b hb
    rw [← hpreEq'] at hb
    rcases List.mem_append.mp hb with hbp | hbs
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hbp
      exact hParamsNP p hp
    · obtain ⟨s, hs, hfs⟩ := hmemMapM hslotBs b hbs
      have hsLt : s < rwW.g.slots.length := List.mem_range.mp hs
      dsimp only at hfs
      cases hslotS : rwW.g.slots.getD s default with
      | motive _ =>
        rw [hslotS] at hfs
        dsimp only at hfs
        obtain ⟨mty, hmty, hbeq⟩ := optBind_some hfs
        obtain rfl : (mty, rwW.g.bm) = b := Option.some.inj hbeq
        unfold Ix.Kernel.ClassGen.motiveTy Ix.Kernel.ClassGen.major at hmty
        dsimp only at hmty
        obtain ⟨⟨ifs, maj⟩, hmaj, hresM⟩ := optBind_some hmty
        obtain rfl : Ix.Kernel.closeTelescope (ifs.map Ix.Kernel.classBinder) (rwW.g.nP + s)
            (.forallE maj (.sort rwW.g.elim) default) = mty := Option.some.inj hresM
        obtain ⟨ty, hinst, hmaj2⟩ := optBind_some hmaj
        obtain ⟨⟨ifs', _⟩, hopI, hmaj3⟩ := optBind_some hmaj2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hmaj3)
        let cM := ((List.range s).filter fun s' =>
          match rwW.g.slots.getD s' default with | .motive _ => true | _ => false).length
        have hcMLt : cM < rwW.g.cls.length := by
          have hsub : ((List.range s).filter fun s' =>
              match rwW.g.slots.getD s' default with | .motive _ => true | _ => false).length <
              (rwW.g.slots.filter fun | ClassSlot.motive _ => true | ClassSlot.minor .. => false).length := by
            have hfiltEq : ∀ (n : Nat), n ≤ rwW.g.slots.length →
                ((List.range n).filter fun s' =>
                  match rwW.g.slots.getD s' default with | .motive _ => true | _ => false).length =
                ((rwW.g.slots.take n).filter fun | ClassSlot.motive _ => true | ClassSlot.minor .. => false).length := by
              intro n
              induction n with
              | zero => intro _; simp
              | succ n ih =>
                intro hn
                rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
                  List.take_succ, List.getElem?_eq_getElem (by omega), Option.toList_some,
                  List.filter_append, List.length_append]
                congr 1
                have hgn : rwW.g.slots.getD n default = rwW.g.slots[n]'(by omega) := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                simp only [List.filter_cons, List.filter_nil, hgn]
                cases rwW.g.slots[n]'(by omega) <;> simp
            have htake : (rwW.g.slots.take (s + 1)).filter
                  (fun | ClassSlot.motive _ => true | ClassSlot.minor .. => false) =
                (rwW.g.slots.take s).filter
                  (fun | ClassSlot.motive _ => true | ClassSlot.minor .. => false) ++
                [rwW.g.slots[s]] := by
              rw [List.take_succ, List.getElem?_eq_getElem hsLt, Option.toList_some,
                List.filter_append]
              congr 1
              have hgetS : rwW.g.slots[s] = rwW.g.slots.getD s default := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsLt]
              rw [List.filter_cons, List.filter_nil, hgetS, hslotS]
              rfl
            have hleFull : ((rwW.g.slots.take (s + 1)).filter
                  (fun | ClassSlot.motive _ => true | ClassSlot.minor .. => false)).length ≤
                (rwW.g.slots.filter
                  (fun | ClassSlot.motive _ => true | ClassSlot.minor .. => false)).length := by
              have hsplitS : rwW.g.slots = rwW.g.slots.take (s + 1) ++ rwW.g.slots.drop (s + 1) :=
                (List.take_append_drop (s + 1) rwW.g.slots).symm
              conv => rhs; rw [hsplitS]
              rw [List.filter_append, List.length_append]
              exact Nat.le_add_right _ _
            rw [hfiltEq s (by omega)]
            rw [htake, List.length_append, List.length_singleton] at hleFull
            omega
          have hmc : (rwW.g.slots.filter fun | ClassSlot.motive _ => true | ClassSlot.minor .. => false).length =
              rwW.g.cls.length := hrw.motive_count
          omega
        obtain ⟨hdsNP, hftNP⟩ := hClsNP cM hcMLt
        have htyNP : NoProjAtSkel T i ty := NoProjAtSkel.instPisWith hdsNP hftNP hinst
        have hifsNP := (NoProjAtSkel.openPisAtFvars hopI htyNP).1
        refine NoProjAtSkel.closeTelescope _ _ _ (fun b' hb' => ?_) ⟨?_, trivial⟩
        · obtain ⟨fv, hfv, rfl⟩ := List.mem_map.mp hb'
          exact hifsNP fv hfv
        · refine NoProjAtSkel.mkAppN trivial fun a ha => ?_
          rcases List.mem_append.mp ha with ha1 | ha2
          · exact hdsNP a ha1
          · obtain ⟨_, _, rfl⟩ := openPisAtFvars_isFvar hopI a ha2; trivial
      | minor cM C _ =>
        rw [hslotS] at hfs
        dsimp only at hfs
        obtain ⟨xM, hxMfind, hfs2⟩ := optBind_some hfs
        obtain ⟨mty, hmty, hbeq⟩ := optBind_some hfs2
        obtain rfl : (mty, rwW.g.bm) = b := Option.some.inj hbeq
        have hxMemM : xM ∈ rwW.g.ctors.getD cM [] := List.mem_of_find?_eq_some hxMfind
        have hcMLt : cM < rwW.g.cls.length := by
          rcases Nat.lt_or_ge cM rwW.g.cls.length with hlt | hge
          · exact hlt
          · have hge' : rwW.g.ctors.length ≤ cM := by rw [hrw.g_ctors_len]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge'] at hxMemM
            exact nomatch hxMemM
        obtain ⟨hdsNP, _⟩ := hClsNP cM hcMLt
        obtain ⟨htyDNP, hihNP⟩ := hCtorNP cM hcMLt xM hxMemM
        unfold Ix.Kernel.ClassGen.minorTy at hmty
        dsimp only at hmty
        obtain ⟨⟨fvsM, resM⟩, hopM, hmty2⟩ := optBind_some hmty
        obtain ⟨wsM, hwsM, hmty3⟩ := optBind_some hmty2
        obtain ⟨ihsM, hihsM, hmty4⟩ := optBind_some hmty3
        obtain rfl := Option.some.inj hmty4
        obtain ⟨hfvsNP, hresNP⟩ := NoProjAtSkel.openPisAtFvars hopM htyDNP
        refine NoProjAtSkel.closeTelescope _ _ _ (fun b' hb' => ?_) ?_
        · rcases List.mem_append.mp hb' with hb1 | hb2
          · obtain ⟨fv, hfv, rfl⟩ := List.mem_map.mp hb1
            exact hfvsNP fv hfv
          · obtain ⟨l, hl, hfl⟩ := hmemMapM hihsM b' hb2
            dsimp only at hfl
            obtain ⟨⟨xsI, idxI⟩, hihI, hfl2⟩ := optBind_some hfl
            obtain rfl := Option.some.inj hfl2
            have hltL := List.mem_range.mp hl
            have hrecMem := List.getElem_mem hltL
            obtain ⟨k, hkR, hkm⟩ := List.mem_filterMap.mp hrecMem
            have hkLt := List.mem_range.mp hkR
            cases hki : xM.kinds.getD k .ordinary with
            | ordinary => rw [hki] at hkm; exact nomatch hkm
            | recursive t tele =>
              rw [hki] at hkm
              have hpair := Option.some.inj hkm
              rw [getD_eq_of_lt hltL, ← hpair] at hihI
              obtain ⟨hxsNP, hidxNP⟩ := hihNP fvsM resM wsM (Or.inr ⟨_, hopM⟩) hwsM k hkLt t tele _ xsI idxI hki hihI
              refine NoProjAtSkel.closeTelescope _ _ _ (fun b'' hb'' => ?_) ?_
              · obtain ⟨xfv, hxfv, rfl⟩ := List.mem_map.mp hb''
                exact hxsNP xfv hxfv
              · refine NoProjAtSkel.mkAppN trivial fun a ha => ?_
                rcases List.mem_append.mp ha with ha1 | ha2
                · exact hidxNP a ha1
                · simp only [List.mem_singleton] at ha2; subst ha2
                  refine NoProjAtSkel.mkAppN ?_ fun a' ha' => ?_
                  · rw [getD_eq_of_lt hltL, ← hpair]
                    by_cases hkF : k < fvsM.length
                    · rw [getD_eq_of_lt hkF]
                      obtain ⟨_, _, hfvEq⟩ := openPisAtFvars_isFvar hopM _ (List.getElem_mem hkF)
                      rw [hfvEq]; trivial
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                      trivial
                  · unfold Ix.Kernel.ClassGen.ihParts at hihI
                    obtain ⟨⟨_, _⟩, hopX', hihI2⟩ := optBind_some hihI
                    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hihI2)
                    obtain ⟨_, _, rfl⟩ := openPisAtFvars_isFvar hopX' a' ha'
                    trivial
        · refine NoProjAtSkel.mkAppN trivial fun a ha => ?_
          rcases List.mem_append.mp ha with ha1 | ha2
          · exact NoProjAtSkel.getAppArgs hresNP a (List.mem_of_mem_drop ha1)
          · simp only [List.mem_singleton] at ha2; subst ha2
            refine NoProjAtSkel.mkAppN trivial fun a' ha' => ?_
            rcases List.mem_append.mp ha' with h1 | h2
            · exact hdsNP a' h1
            · obtain ⟨_, _, rfl⟩ := openPisAtFvars_isFvar hopM a' h2; trivial
  -- Step 6: Unfold `classGenRule` and assemble
  obtain ⟨htyDNP, hihNP⟩ := hCtorNP c hc x hxMem
  unfold Ix.Kernel.classGenRule at hgen
  dsimp only at hgen
  obtain ⟨⟨s, sl⟩, _, hgen2⟩ := optBind_some hgen
  obtain ⟨⟨fvs, r⟩, hopF, hgen3⟩ := optBind_some hgen2
  obtain ⟨ws, hws, hgen4⟩ := optBind_some hgen3
  obtain ⟨ihs, hihs, hgen5⟩ := optBind_some hgen4
  obtain rfl := Option.some.inj hgen5
  obtain ⟨hfvsNP, _⟩ := NoProjAtSkel.openPisAtFvars hopF htyDNP
  refine NoProjAtSkel.closeLams _ _ _ (fun b hb => ?_) ?_
  · rcases List.mem_append.mp hb with hb1 | hb2
    · exact hPreNP b hb1
    · obtain ⟨fv, hfv, rfl⟩ := List.mem_map.mp hb2
      exact hfvsNP fv hfv
  · refine NoProjAtSkel.mkAppN trivial fun a ha => ?_
    rcases List.mem_append.mp ha with ha1 | ha2
    · obtain ⟨_, _, rfl⟩ := openPisAtFvars_isFvar hopF a ha1; trivial
    · have hmemFM : ∀ {xs : List Nat} {ys : List (Expr md)}
          {f : Nat → Option (Option (Expr md))},
          xs.filterMapM f = some ys → ∀ y ∈ ys, ∃ k ∈ xs, f k = some (some y) := by
        intro xs ys f hm y hy
        have hloop : ∀ (l : List Nat) (acc : List (Expr md)) (out : List (Expr md)),
            List.filterMapM.loop f l acc = some out →
            ∀ y ∈ out, y ∈ acc ∨ ∃ k ∈ l, f k = some (some y) := by
          intro l
          induction l with
          | nil =>
            intro acc out hl y hy
            unfold List.filterMapM.loop at hl
            have hlEq : acc.reverse = out := Option.some.inj hl
            rw [← hlEq, List.mem_reverse] at hy
            exact Or.inl hy
          | cons z zs ihz =>
            intro acc out hl y hy
            unfold List.filterMapM.loop at hl
            obtain ⟨o, ho, hrest⟩ := optBind_some hl
            cases o with
            | none =>
              rcases ihz acc out hrest y hy with hacc | ⟨k, hk, hfk⟩
              · exact Or.inl hacc
              · exact Or.inr ⟨k, .tail _ hk, hfk⟩
            | some b0 =>
              rcases ihz (b0 :: acc) out hrest y hy with hacc | ⟨k, hk, hfk⟩
              · rcases List.mem_cons.mp hacc with rfl | hacc'
                · exact Or.inr ⟨z, .head _, ho⟩
                · exact Or.inl hacc'
              · exact Or.inr ⟨k, .tail _ hk, hfk⟩
        rcases hloop xs [] ys hm y hy with hnil | ⟨k, hk, hfk⟩
        · exact nomatch hnil
        · exact ⟨k, hk, hfk⟩
      obtain ⟨k, hkR, hfk⟩ := hmemFM hihs a ha2
      have hkLt := List.mem_range.mp hkR
      dsimp only at hfk
      cases hki : x.kinds.getD k .ordinary with
      | ordinary => rw [hki] at hfk; exact nomatch Option.some.inj hfk
      | recursive t tele =>
        rw [hki] at hfk
        dsimp only at hfk
        obtain ⟨⟨xsI, idxI⟩, hihI, hfk2⟩ := optBind_some hfk
        obtain ⟨rRec, _, hfk3⟩ := optBind_some hfk2
        obtain rfl := Option.some.inj (Option.some.inj hfk3)
        obtain ⟨hxsNP, hidxNP⟩ := hihNP fvs r ws (Or.inr ⟨_, hopF⟩) hws k hkLt t tele _ xsI idxI hki hihI
        refine NoProjAtSkel.closeLams _ _ _ (fun b' hb' => ?_) ?_
        · obtain ⟨xfv, hxfv, rfl⟩ := List.mem_map.mp hb'
          exact hxsNP xfv hxfv
        · refine NoProjAtSkel.mkAppN trivial fun a' ha' => ?_
          rcases List.mem_append.mp ha' with h1 | h2
          · rcases List.mem_append.mp h1 with hp | hi'
            · obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hp
              split
              · have hjP : j' < rwW.g.params.length := by rw [hrw.g_params_len, ← hrw.g_nP]; omega
                have h0lt : 0 < rwW.memberSynTys.length := by rw [hrw.memberSynTys_len]; exact h.k_pos
                obtain ⟨syn0, hsyn0⟩ : ∃ syn0, rwW.memberSynTys[0]? = some syn0 :=
                  ⟨rwW.memberSynTys[0], List.getElem?_eq_getElem h0lt⟩
                obtain ⟨_, hop0⟩ := hrw.g_params_open syn0 hsyn0
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjP, Option.getD_some]
                obtain ⟨_, _, hfvEq⟩ := openPisAtFvars_isFvar hop0 _ (List.getElem_mem hjP)
                rw [hfvEq]; trivial
              · trivial
            · exact hidxNP a' hi'
          · simp only [List.mem_singleton] at h2; subst h2
            refine NoProjAtSkel.mkAppN ?_ fun a'' ha'' => ?_
            · by_cases hkF : k < fvs.length
              · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkF, Option.getD_some]
                obtain ⟨_, _, hfvEq⟩ := openPisAtFvars_isFvar hopF _ (List.getElem_mem hkF)
                rw [hfvEq]; trivial
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
                trivial
            · unfold Ix.Kernel.ClassGen.ihParts at hihI
              obtain ⟨⟨_, _⟩, hopX', hihI2⟩ := optBind_some hihI
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hihI2)
              obtain ⟨_, _, rfl⟩ := openPisAtFvars_isFvar hopX' a'' ha''
              trivial

private theorem noProjEnv_envAfterRecs {env env₂ : Env md} {spec : UniformBlockSpec md}
    {w : UniformBlockWitness md}
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (hwfEnv : Ix.Kernel.EnvWF env)
    {tbl : ProjTable md} (htbl : tbl ∈ spec.tables) (i : Nat) :
    NoProjEnv (envAfterRecs spec env) tbl.structName i := by
  obtain ⟨⟨m, mem, c0, _, hm, hmemName, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _⟩ :=
    h.tables_ok tbl htbl
  have hTmem : mem ∈ spec.members := List.mem_of_getElem? hm
  have hTmemNames : spec.memberNames.contains tbl.structName = true := by
    rw [← hmemName]
    exact List.contains_iff_mem.mpr (List.mem_map_of_mem hTmem)
  have hTfresh : env.find? tbl.structName = none := by
    rw [← hmemName]
    exact h.names_fresh (UniformBlockSpec.memberInfo mem) (by
      simp only [blockInfos, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hTmem))))
  have hTblFreshEnv : env.find? (Ix.Kernel.projTableName tbl.structName) = none :=
    h.names_fresh (.projInfo tbl) (by
      simp only [blockInfos, List.mem_append]
      exact Or.inr (List.mem_map_of_mem htbl))
  have hTblNotInPre : ∀ c ∈
      (spec.members.map UniformBlockSpec.memberInfo ++
       spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) ++
       spec.recs.map UniformBlockSpec.recInfo),
      c.name ≠ Ix.Kernel.projTableName tbl.structName := by
    intro c hc heq
    have hnd := h.names_nodup
    unfold blockInfos at hnd
    rw [List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 c.name (List.mem_map_of_mem hc) (Ix.Kernel.projTableName tbl.structName)
      (List.mem_map_of_mem (f := ConstantInfo.name) (List.mem_map_of_mem (f := ConstantInfo.projInfo) htbl)) heq
  -- Stage 0: pre-block `env`
  have hnp0 : NoProjEnv env tbl.structName i := noProjEnv_of_fresh hwfEnv hTfresh i
  -- Stage 1: `envAfterFormers`
  have hnp1 : NoProjEnv (envAfterFormers spec env) tbl.structName i := by
    refine noProjEnv_consInfos hnp0 fun c hc => ?_
    obtain ⟨mem', hmem', rfl⟩ := List.mem_map.mp hc
    obtain ⟨m', hm', hget⟩ := List.getElem_of_mem hmem'
    obtain ⟨mem'', _, _, _, _, _, h1, _, _, hrun, _⟩ := h.formers_ok m' hm'
    rw [List.getElem?_eq_getElem hm', hget] at h1; obtain rfl := Option.some.inj h1
    exact NoProjHead.ofType
      (Ix.Kernel.Expr.noProjAt_of_constsResolve hTfresh _ hrun.2.2.2.2.2.2.2.2.1)
      (fun _ _ _ h' => nomatch h') (fun _ _ _ _ h' => nomatch h') (fun _ h' => nomatch h')
  have hslot1 : (envAfterFormers spec env).findProj? tbl.structName i = none :=
    findProj?_none_of_not_table (consInfos_find?_fresh env _ _ hTblFreshEnv fun c hc =>
      hTblNotInPre c (List.mem_append_left _ (List.mem_append_left _ hc)))
  -- Stage 2: `envAfterCtors`
  have hnp2 : NoProjEnv (envAfterCtors spec env) tbl.structName i := by
    refine noProjEnv_consInfos hnp1 fun c hc => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    unfold UniformBlockSpec.flatCtors at he
    rw [List.mem_flatten] at he
    obtain ⟨l, hl, hel⟩ := he
    obtain ⟨m', hm', rfl⟩ := List.mem_mapIdx.mp hl
    obtain ⟨j', hj', heqE⟩ := List.mem_mapIdx.mp hel
    obtain ⟨mem', _, ss', hm'eq, _, _, _, hctors⟩ := h.ctors_ok m' hm'
    rw [List.getElem?_eq_getElem hm'] at hm'eq; obtain rfl := Option.some.inj hm'eq
    obtain ⟨cSpec, _, _, _, _, _, _, _, _, hcSpec, _, hrun, _⟩ := hctors j' hj'
    rw [List.getElem?_eq_getElem hj'] at hcSpec; obtain rfl := Option.some.inj hcSpec
    rw [← heqE]
    exact NoProjHead.ofType (noProjAt_of_constantValRunJ hrun hslot1)
      (fun _ _ _ h' => nomatch h') (fun _ _ _ _ h' => nomatch h') (fun _ h' => nomatch h')
  have hslot2 : (envAfterCtors spec env).findProj? tbl.structName i = none := by
    refine findProj?_none_of_not_table ?_
    rw [envAfterCtors, envAfterFormers, ← consInfos_append]
    exact consInfos_find?_fresh env _ _ hTblFreshEnv fun c hc =>
      hTblNotInPre c (List.mem_append_left _ hc)
  -- Stage 3: `envAfterRecs`
  rcases h.recs_ok with ⟨hrecsNil, _⟩ | ⟨rwW, _, hrw⟩
  · rw [envAfterRecs, consRecs, hrecsNil]; exact hnp2
  · have hslotBare : (consRecsBare spec.recs (envAfterCtors spec env)).findProj? tbl.structName i = none := by
      refine findProj?_none_of_not_table ?_
      rw [consRecsBare, envAfterCtors, envAfterFormers, ← consInfos_append, ← consInfos_append]
      refine consInfos_find?_fresh env _ _ hTblFreshEnv fun c hc => ?_
      rcases List.mem_append.mp hc with h1 | h2
      · exact hTblNotInPre c (List.mem_append_left _ (List.mem_append_left _ h1))
      · rcases List.mem_append.mp h2 with h2a | h2b
        · exact hTblNotInPre c (List.mem_append_left _ (List.mem_append_right _ h2a))
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h2b
          exact hTblNotInPre (UniformBlockSpec.recInfo r)
            (List.mem_append_right _ (List.mem_map_of_mem hr))
    refine noProjEnv_consInfos hnp2 fun cInf hcInf => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hcInf
    obtain ⟨cIdx, hcIdx, hrEq⟩ := List.getElem_of_mem hr
    have hcCls : cIdx < rwW.g.cls.length := by rw [← hrw.recs_len]; exact hcIdx
    obtain ⟨r', ci, cvRi, xs, gty, hr', hci, hcvRi, hxs, _, _, _, _, hccRi, _, htyArm, hrlLen, hrules⟩ :=
      hrw.recs_ok cIdx hcCls
    rw [List.getElem?_eq_getElem hcIdx, hrEq] at hr'
    obtain rfl : r = r' := Option.some.inj hr'
    have hTyNP : Expr.NoProjAt tbl.structName i r.cv.type := by
      rcases htyArm with ⟨cvG, _, _, _, hccG, _, _, heqTy⟩ | ⟨_, _, _, _, _, _, heqTy⟩
      · rw [heqTy]; exact noProjAt_of_constantValCheckJ hccG hslot2
      · rw [heqTy]; exact noProjAt_of_constantValCheckJ hccRi hslot2
    refine ⟨hTyNP, (fun _ _ _ h' => nomatch h'), (fun cv' mI' rP' rules' heq rl hrl => ?_),
      (fun _ h' => nomatch h')⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj heq
    obtain ⟨j, hj, hrlEq⟩ := List.getElem_of_mem hrl
    have hjXs : j < xs.length := by rw [← hrlLen]; exact hj
    obtain ⟨x, rl', gen, hx, hrl', _, _, hgen, _, hgfv, hruleArm, _, _, _, hfp, hfireNested⟩ :=
      hrules j hjXs
    rw [List.getElem?_eq_getElem hj, hrlEq] at hrl'
    obtain rfl : rl = rl' := Option.some.inj hrl'
    refine ⟨?_, ?_⟩
    · rcases hruleArm with
        ⟨_, genA, _, _, _, _, _, hannG, _, _, _, hinfG, _, _, hagree⟩ |
        ⟨_, _, _, hrfv, _, _, _, hwrap, hlf, _⟩
      · rcases hagree with hEq | ⟨hrfv, _, _, _, _, _, _, hinfR, _⟩
        · rw [hEq]
          have hnfA : genA.hasFvar = false :=
            Expr.not_hasFvar_of_fvarsBelow_zero
              ((annot_wscoped hannG (Expr.WScoped.of_not_hasFvar hgfv)).fvarsBelow)
          exact noProjAt_of_rules_infer_closed hinfG hnfA hslotBare
        · exact noProjAt_of_rules_infer_closed hinfR hrfv hslotBare
      · have hxMem : x ∈ rwW.g.ctors.getD cIdx [] := by
          rw [List.getD_eq_getElem?_getD, hxs]; exact List.mem_of_getElem? hx
        have hgenSkel := noProjAtSkel_classGenRule h hrw hTmemNames hTfresh hslot2 hnp2
          hcCls hci hxMem hgen
        have hgenNP : Expr.NoProjAt tbl.structName i gen :=
          NoProjAtSkel.to_noProjAt_of_not_hasFvar hgfv hgenSkel
        exact (hwrap.toWrapT hlf).noProjAt tbl.structName i hgfv hgenNP
    · intro lvls pins hfire pin hpin
      cases hmemCi : ci.member with
      | some _ =>
        have hp := hfp (by simp [hmemCi])
        rw [hp] at hfire; exact nomatch hfire
      | none =>
        rcases hfireNested (by simp [hmemCi]) with hinert | ⟨lvls', pins', hfire', _, _, _, pre, dom, body, bm, D, hstrip, _, hargs⟩
        · rw [hinert] at hfire; exact nomatch hfire
        · rw [hfire'] at hfire
          cases hfire
          have hdomNP : Expr.NoProjAt tbl.structName i dom :=
            (Expr.noProjAt_forallE.mp (noProjAt_of_stripPis hstrip hTyNP)).1
          have hpinMem : pin.liftLooseBVars (r.majorIdx - r.numRecParams) 0 ∈ dom.getAppArgs := by
            rw [hargs]
            exact List.mem_append_left _ (List.mem_map_of_mem hpin)
          exact noProjAt_of_liftLooseBVars pin _ 0 (noProjAt_getAppArgs hdomNP _ hpinMem)

end NoProjBlock

/-! ## Section 3: One-constructor fibre identity from `LfpDatum` + `hDinj` -/

section FibreIdentity

variable {V : Type w} [SetTheory V] {md : Mode}

private theorem eq_of_mem_piSet {A f g : V} {B : V → V}
    (hf : f ∈ˢ piSet A B) (hg : g ∈ˢ piSet A B)
    (heq : ∀ x, x ∈ˢ A → SetTheory.app f x = SetTheory.app g x) : f = g := by
  rw [← eq_graph_app_of_mem_piSet hf, ← eq_graph_app_of_mem_piSet hg]
  exact graph_congr heq

private theorem foldl_app_member_eq_holeVal_go {w : Nat} :
    ∀ {abI : List (Nat × Nat × AnnotTerm)} {ρ : Nat → V} {f : V} {g : List V → V},
      (∀ d ∈ abI, d.2.1 ≠ 0) →
      f ∈ˢ interp V ρ (mkPisAV abI (.sort w)) →
      (∀ is, SpineFit ρ (abI.map (·.2.2)) is →
        is.foldl SetTheory.app f = g is ∧ g is ∈ˢ (univ w : V)) →
      f = holeFam ρ (abI.map (·.2.2)) g
  | [], ρ, f, g, _, _, hfg => (hfg [] trivial).1
  | (u, v, A) :: rest, ρ, f, g, hpos, hf, hfg => by
    have hv : v ≠ 0 := hpos _ (.head _)
    have hfPi : f ∈ˢ piSet (interp V ρ A) (fun x => interp V (cons x ρ) (mkPisAV rest (.sort w))) := by
      simpa only [mkPisAV, interp_pi, piR, hv, ↓reduceIte] using hf
    have hholePi : holeFam ρ (A :: rest.map (·.2.2)) g ∈ˢ
        piSet (interp V ρ A) (fun x => interp V (cons x ρ) (mkPisAV rest (.sort w))) := by
      have h1 := holeFam_mem_mkPisAV (V := V) (ab := (u, v, A) :: rest) (w := w) (ρ := ρ) (g := g)
        hpos (fun is hsp => (hfg is hsp).2)
      simpa only [List.map_cons, mkPisAV, interp_pi, piR, hv, ↓reduceIte] using h1
    simp only [List.map_cons]
    refine eq_of_mem_piSet hfPi hholePi fun x hx => ?_
    have hax : SetTheory.app f x ∈ˢ interp V (cons x ρ) (mkPisAV rest (.sort w)) :=
      app_mem_of_mem_piSet hfPi hx
    have hholeApp : SetTheory.app (holeFam ρ (A :: rest.map (·.2.2)) g) x =
        holeFam (cons x ρ) (rest.map (·.2.2)) (fun is => g (x :: is)) := by
      conv => lhs; unfold holeFam
      exact app_lamR_pos (v := 1) (by decide) hx
    rw [hholeApp]
    exact foldl_app_member_eq_holeVal_go (fun d hd => hpos d (.tail _ hd)) hax fun is hsp => by
      have h := hfg (x :: is) ⟨hx, hsp⟩
      simpa only [List.foldl_cons] using h

/-- Applying member `mm`'s former leaf to fitting parameters `ps` equals `D.holeVal`
at `D.carrier`. -/
private theorem foldl_app_member_eq_holeVal {env : Env md} {m : EnvModel V env}
    {D : LfpDatum V md} (hL : LfpClause m.acval D) (hR : LfpReads m.acval env D)
    (hMemTy : ∀ mm, mm < D.k → ∀ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) →
      ∀ ψ ta, denoteMeta m.acval env ψ 0 cv.type = some ta →
      ∀ ρ : Nat → V, interp V ρ (m.acval (D.member mm) ψ) ∈ˢ interp V ρ ta)
    {mm : Nat} (hmm : mm < D.k) {ψ : LevelParam → Nat} {ρ : Nat → V} {ps : List V}
    (hspP : SpineFit ρ (D.params ψ) ps) :
    ps.foldl SetTheory.app (interp V ρ (m.acval (D.member mm) ψ)) =
      D.holeVal ψ (consList ps ρ) (D.carrier ψ (consList ps ρ)) mm := by
  obtain ⟨cv, caps, hf, hRψ⟩ := hR mm hmm
  obtain ⟨ta, ab, hta, htaEq, habMap, habPos, _⟩ := hRψ ψ
  have hmem0 : interp V ρ (m.acval (D.member mm) ψ) ∈ˢ interp V ρ (mkPisAV ab (.sort (D.w ψ))) := by
    rw [← htaEq ρ]
    exact hMemTy mm hmm cv caps hf ψ ta hta ρ
  have hlenP : ps.length = (D.pars mm ψ).length := by
    rw [hspP.length_eq, hL.parsLen mm hmm ψ]
  have hsatP : Sat V (D.params ψ).reverse (consList ps ρ) := by
    simpa using sat_of_spineFit (Sat_nil V ρ) hspP
  have hsatPars : Sat V (D.pars mm ψ).reverse (consList ps ρ) := hL.parsSat mm hmm ψ _ hsatP
  have hspPars : SpineFit ρ (D.pars mm ψ) ps :=
    spineFit_of_sat_reverse hlenP hsatPars
  have htakeMap : (ab.take ps.length).map (·.2.2) = D.pars mm ψ := by
    have h := congrArg (List.take (D.pars mm ψ).length) habMap
    rw [← List.map_take, List.take_left, ← hlenP] at h
    exact h
  have hdropMap : (ab.drop ps.length).map (·.2.2) = D.ids mm ψ := by
    have h := congrArg (List.drop (D.pars mm ψ).length) habMap
    rw [← List.map_drop, List.drop_left, ← hlenP] at h
    exact h
  have hmemAfter : ps.foldl SetTheory.app (interp V ρ (m.acval (D.member mm) ψ)) ∈ˢ
      interp V (consList ps ρ) (mkPisAV (ab.drop ps.length) (.sort (D.w ψ))) := by
    have go : ∀ (ab1 ab2 : List (Nat × Nat × AnnotTerm)) (xs : List V) (σ : Nat → V) (f : V),
        xs.length = ab1.length →
        (∀ d ∈ ab1, d.2.1 ≠ 0) →
        f ∈ˢ interp V σ (mkPisAV (ab1 ++ ab2) (.sort (D.w ψ))) →
        SpineFit σ (ab1.map (·.2.2)) xs →
        xs.foldl SetTheory.app f ∈ˢ interp V (consList xs σ) (mkPisAV ab2 (.sort (D.w ψ))) := by
      intro ab1
      induction ab1 with
      | nil =>
        intro ab2 xs σ f hlen _ hf _
        cases xs with
        | nil => exact hf
        | cons _ _ => simp at hlen
      | cons d ab1 ih =>
        intro ab2 xs σ f hlen hpos hf hsp
        cases xs with
        | nil => simp at hlen
        | cons x xs =>
          have hv : d.2.1 ≠ 0 := hpos d (.head _)
          have hfPi : f ∈ˢ piSet (interp V σ d.2.2)
              (fun a => interp V (cons a σ) (mkPisAV (ab1 ++ ab2) (.sort (D.w ψ)))) := by
            simpa only [List.cons_append, mkPisAV, interp_pi, piR, hv, ↓reduceIte] using hf
          exact ih ab2 xs (cons x σ) (SetTheory.app f x) (by simpa using hlen)
            (fun d' hd' => hpos d' (.tail _ hd')) (app_mem_of_mem_piSet hfPi hsp.1) hsp.2
    have hsplit : ab = ab.take ps.length ++ ab.drop ps.length := (List.take_append_drop _ _).symm
    have hlen1 : ps.length = (ab.take ps.length).length := by
      have := congrArg List.length habMap
      simp only [List.length_map, List.length_append] at this
      rw [List.length_take]; omega
    rw [hsplit] at hmem0
    exact go (ab.take ps.length) (ab.drop ps.length) ps ρ _ hlen1
      (fun d hd => habPos d (List.mem_of_mem_take hd)) hmem0 (by rw [htakeMap]; exact hspPars)
  unfold LfpDatum.holeVal
  rw [← hdropMap]
  refine foldl_app_member_eq_holeVal_go (fun d hd => habPos d (List.mem_of_mem_drop hd))
    hmemAfter fun is hspI => ?_
  rw [hdropMap] at hspI
  have hleaf := hL.leaf mm hmm ψ ρ ps is hspP hspI
  rw [List.foldl_append] at hleaf
  have hmmN : mm < D.N := Nat.lt_of_lt_of_le hmm hL.kN
  have hmemCar := famSpace_app (lfpTuple_mem (D.w ψ) D.N (D.idx ψ (consList ps ρ)) (D.Φ ψ (consList ps ρ)) mm hmmN)
    (tupW_mem hspI)
  exact ⟨hleaf, hmemCar⟩

private theorem uPhApp?_renFV {nP k : Nat} :
    ∀ {n : Nat} {e : Expr md}, n ≤ nP →
      uPhApp? 0 (e.renFV (fun i => if i < nP then i else i + k)) n = uPhApp? 0 e n
  | 0, .const _ _, _ => rfl
  | 0, .bvar _, _ | 0, .fvar _ _, _ | 0, .sort _, _ | 0, .app _ _, _
  | 0, .lam _ _ _, _ | 0, .forallE _ _ _, _ | 0, .letE _ _ _ _, _
  | 0, .lit _, _ | 0, .proj _ _ _, _ => by simp [Expr.renFV, uPhApp?]
  | n + 1, .app f (.fvar j _), hn => by
    simp only [Expr.renFV, uPhApp?, Nat.zero_add]
    by_cases hlt : j < nP
    · simp only [hlt, ↓reduceIte]
      split
      · exact uPhApp?_renFV (by omega)
      · rfl
    · have hne1 : ¬ (j + k = n) := by omega
      have hne2 : ¬ (j = n) := by omega
      simp [hlt, hne1, hne2]
  | n + 1, .app _ (.bvar _), _ | n + 1, .app _ (.sort _), _ | n + 1, .app _ (.const _ _), _
  | n + 1, .app _ (.app _ _), _ | n + 1, .app _ (.lam _ _ _), _ | n + 1, .app _ (.forallE _ _ _), _
  | n + 1, .app _ (.letE _ _ _ _), _ | n + 1, .app _ (.lit _), _ | n + 1, .app _ (.proj _ _ _), _
  | n + 1, .bvar _, _ | n + 1, .fvar _ _, _ | n + 1, .sort _, _ | n + 1, .const _ _, _
  | n + 1, .lam _ _ _, _ | n + 1, .forallE _ _ _, _ | n + 1, .letE _ _ _ _, _
  | n + 1, .lit _, _ | n + 1, .proj _ _ _, _ => by simp [Expr.renFV, uPhApp?]

private theorem uPhApp?_instantiate1_ge {nP idx : Nat} (hge : nP ≤ idx) (ty : Expr md) :
    ∀ {n : Nat} (e : Expr md) (lvl : Nat), n ≤ nP →
      uPhApp? 0 (e.instantiate1 (.fvar idx ty) lvl) n = uPhApp? 0 e n
  | 0, .bvar j, lvl, _ => by
    unfold Expr.instantiate1; split
    · rfl
    · split <;> rfl
  | 0, .const _ _, _, _ | 0, .fvar _ _, _, _ | 0, .sort _, _, _ | 0, .app _ _, _, _
  | 0, .lam _ _ _, _, _ | 0, .forallE _ _ _, _, _ | 0, .letE _ _ _ _, _, _
  | 0, .lit _, _, _ | 0, .proj _ _ _, _, _ => by simp [Expr.instantiate1, uPhApp?]
  | n + 1, .app f a, lvl, hn => by
    cases a with
    | fvar j _ =>
      simp only [Expr.instantiate1, uPhApp?]
      split
      · exact uPhApp?_instantiate1_ge hge ty f lvl (by omega)
      · rfl
    | bvar j =>
      simp only [Expr.instantiate1]
      split
      · simp only [uPhApp?, Nat.zero_add]
        have hne : ¬ (idx = n) := by omega
        simp [hne]
      · split <;> rfl
    | _ => simp [Expr.instantiate1, uPhApp?]
  | n + 1, .bvar j, lvl, _ => by
    unfold Expr.instantiate1; split
    · rfl
    · split <;> rfl
  | n + 1, .fvar _ _, _, _ | n + 1, .sort _, _, _ | n + 1, .const _ _, _, _
  | n + 1, .lam _ _ _, _, _ | n + 1, .forallE _ _ _, _, _ | n + 1, .letE _ _ _ _, _, _
  | n + 1, .lit _, _, _ | n + 1, .proj _ _ _, _, _ => by simp [Expr.instantiate1, uPhApp?]

private theorem uReplaceApps_instantiate1_ge {f : Key md → List Level → Option (Expr md)}
    {nP idx : Nat} (hge : nP ≤ idx) (ty : Expr md)
    (hfClosed : ∀ c us r, f c us = some r → r.looseBVarsBounded 0 = true) :
    ∀ (e : Expr md) (lvl : Nat),
      uReplaceApps f 0 nP (e.instantiate1 (.fvar idx ty) lvl) =
      (uReplaceApps f 0 nP e).instantiate1 (.fvar idx ty) lvl
  | .bvar j, lvl => by
    simp only [uReplaceApps, Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .lit _, _ => rfl
  | .const c us, lvl => by
    simp only [Expr.instantiate1, uReplaceApps]
    cases hh : uAppHole? f 0 nP (.const c us) with
    | none => rfl
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at hh
      obtain ⟨⟨c', us'⟩, _, hfr⟩ := hh
      exact (instantiate1_of_looseBVarsBounded r (Expr.looseBVarsBounded_mono (Nat.zero_le lvl) (hfClosed c' us' r hfr))).symm
  | .app a x, lvl => by
    have hhEq : uAppHole? f 0 nP ((Expr.app a x).instantiate1 (.fvar idx ty) lvl) =
        uAppHole? f 0 nP (.app a x) := by
      unfold uAppHole?
      rw [uPhApp?_instantiate1_ge hge ty (.app a x) lvl (Nat.le_refl _)]
    simp only [Expr.instantiate1, uReplaceApps]
    rw [show uAppHole? f 0 nP (.app (a.instantiate1 (.fvar idx ty) lvl) (x.instantiate1 (.fvar idx ty) lvl)) =
        uAppHole? f 0 nP (.app a x) from hhEq]
    cases hh : uAppHole? f 0 nP (.app a x) with
    | none =>
      simp only [Option.getD_none, Expr.instantiate1,
        uReplaceApps_instantiate1_ge hge ty hfClosed a lvl,
        uReplaceApps_instantiate1_ge hge ty hfClosed x lvl]
    | some r =>
      simp only [Option.getD_some]
      simp only [uAppHole?, Option.bind_eq_some_iff] at hh
      obtain ⟨⟨c', us'⟩, _, hfr⟩ := hh
      exact (instantiate1_of_looseBVarsBounded r (Expr.looseBVarsBounded_mono (Nat.zero_le lvl) (hfClosed c' us' r hfr))).symm
  | .lam t b _, lvl => by
    simp only [Expr.instantiate1, uReplaceApps,
      uReplaceApps_instantiate1_ge hge ty hfClosed t lvl,
      uReplaceApps_instantiate1_ge hge ty hfClosed b (lvl + 1)]
  | .forallE t b _, lvl => by
    simp only [Expr.instantiate1, uReplaceApps,
      uReplaceApps_instantiate1_ge hge ty hfClosed t lvl,
      uReplaceApps_instantiate1_ge hge ty hfClosed b (lvl + 1)]
  | .letE t v b _, lvl => by
    simp only [Expr.instantiate1, uReplaceApps,
      uReplaceApps_instantiate1_ge hge ty hfClosed t lvl,
      uReplaceApps_instantiate1_ge hge ty hfClosed v lvl,
      uReplaceApps_instantiate1_ge hge ty hfClosed b (lvl + 1)]
  | .proj _ _ e, lvl => by
    simp only [Expr.instantiate1, uReplaceApps,
      uReplaceApps_instantiate1_ge hge ty hfClosed e lvl]

private theorem denoteMeta_uPhApp? {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {ψ : LevelParam → Nat} :
    ∀ {n d : Nat} {e : Expr md} {c : Key md} {us : List Level} {ea : AnnotTerm},
      uPhApp? 0 e n = some (c, us) →
      denoteMeta acval env ψ (n + d) e = some ea →
      ∃ ci, env.find? c = some ci ∧ us.length = ci.toConstantVal.levelParams.length ∧
        ea = AnnotTerm.mkAppN (acval c (Level.substFn ψ ci.toConstantVal.levelParams us))
          ((List.range n).map fun k => .bvar (n + d - 1 - k))
  | 0, d, .const c' us', c, us, ea, hp, hden => by
    simp only [uPhApp?, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp only [denoteMeta] at hden
    cases hf : env.find? c' with
    | none => simp [hf] at hden
    | some ci =>
      have hden' := hden
      simp only [hf] at hden'
      split at hden'
      · rename_i hlen
        obtain rfl := Option.some.inj hden'
        exact ⟨ci, rfl, hlen, rfl⟩
      · exact nomatch hden'
  | n + 1, d, .app f (.fvar j ty), c, us, ea, hp, hden => by
    simp only [uPhApp?] at hp
    split at hp
    · rename_i hj
      obtain ⟨fa, aa, hfa, haa, rfl⟩ := denoteMeta_app_inv hden
      rw [denoteMeta_fvar] at haa
      obtain rfl := Option.some.inj haa
      obtain ⟨ci, hf, hlen, rfl⟩ := denoteMeta_uPhApp? (d := d + 1) hp
        (by rwa [show n + (d + 1) = n + 1 + d by omega])
      refine ⟨ci, hf, hlen, ?_⟩
      rw [List.range_succ, List.map_append, List.map_singleton, AnnotTerm.mkAppN_append]
      simp only [AnnotTerm.mkAppN]
      have hargEq : n + 1 + d - 1 - j = n + 1 + d - 1 - n := by omega
      rw [hargEq]
      congr 1
      congr 1
      refine List.map_congr_left fun k _ => ?_
      congr 1; omega
    · exact nomatch hp
  | 0, _, .bvar _, _, _, _, hp, _ | 0, _, .fvar _ _, _, _, _, hp, _ | 0, _, .sort _, _, _, _, hp, _
  | 0, _, .app _ _, _, _, _, hp, _ | 0, _, .lam _ _ _, _, _, _, hp, _
  | 0, _, .forallE _ _ _, _, _, _, hp, _ | 0, _, .letE _ _ _ _, _, _, _, hp, _
  | 0, _, .lit _, _, _, _, hp, _ | 0, _, .proj _ _ _, _, _, _, hp, _
  | _ + 1, _, .bvar _, _, _, _, hp, _ | _ + 1, _, .fvar _ _, _, _, _, hp, _
  | _ + 1, _, .sort _, _, _, _, hp, _ | _ + 1, _, .const _ _, _, _, _, hp, _
  | _ + 1, _, .lam _ _ _, _, _, _, hp, _ | _ + 1, _, .forallE _ _ _, _, _, _, hp, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, hp, _ | _ + 1, _, .lit _, _, _, _, hp, _
  | _ + 1, _, .proj _ _ _, _, _, _, hp, _
  | _ + 1, _, .app _ (.bvar _), _, _, _, hp, _ | _ + 1, _, .app _ (.sort _), _, _, _, hp, _
  | _ + 1, _, .app _ (.const _ _), _, _, _, hp, _ | _ + 1, _, .app _ (.app _ _), _, _, _, hp, _
  | _ + 1, _, .app _ (.lam _ _ _), _, _, _, hp, _ | _ + 1, _, .app _ (.forallE _ _ _), _, _, _, hp, _
  | _ + 1, _, .app _ (.letE _ _ _ _), _, _, _, hp, _ | _ + 1, _, .app _ (.lit _), _, _, _, hp, _
  | _ + 1, _, .app _ (.proj _ _ _), _, _, _, hp, _ => by simp [uPhApp?] at hp

/-- Exact expression equality modulo `.fvar` type annotations. -/
private def ExprEqFvarTy : Expr md → Expr md → Prop
  | .bvar i, .bvar j => i = j
  | .fvar i _, .fvar j _ => i = j
  | .sort u, .sort v => u = v
  | .const n₁ us₁, .const n₂ us₂ => n₁ = n₂ ∧ us₁ = us₂
  | .app f₁ a₁, .app f₂ a₂ => ExprEqFvarTy f₁ f₂ ∧ ExprEqFvarTy a₁ a₂
  | .lam t₁ b₁ m₁, .lam t₂ b₂ m₂ => ExprEqFvarTy t₁ t₂ ∧ ExprEqFvarTy b₁ b₂ ∧ m₁ = m₂
  | .forallE t₁ b₁ m₁, .forallE t₂ b₂ m₂ => ExprEqFvarTy t₁ t₂ ∧ ExprEqFvarTy b₁ b₂ ∧ m₁ = m₂
  | .letE t₁ v₁ b₁ m₁, .letE t₂ v₂ b₂ m₂ =>
      ExprEqFvarTy t₁ t₂ ∧ ExprEqFvarTy v₁ v₂ ∧ ExprEqFvarTy b₁ b₂ ∧ m₁ = m₂
  | .lit l₁, .lit l₂ => l₁ = l₂
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ => s₁ = s₂ ∧ i₁ = i₂ ∧ ExprEqFvarTy e₁ e₂
  | _, _ => False

private theorem ExprEqFvarTy.refl : ∀ e : Expr md, ExprEqFvarTy e e
  | .bvar _ | .fvar _ _ | .sort _ | .lit _ => rfl
  | .const _ _ => ⟨rfl, rfl⟩
  | .app f a => ⟨ExprEqFvarTy.refl f, ExprEqFvarTy.refl a⟩
  | .lam t b _ => ⟨ExprEqFvarTy.refl t, ExprEqFvarTy.refl b, rfl⟩
  | .forallE t b _ => ⟨ExprEqFvarTy.refl t, ExprEqFvarTy.refl b, rfl⟩
  | .letE t v b _ => ⟨ExprEqFvarTy.refl t, ExprEqFvarTy.refl v, ExprEqFvarTy.refl b, rfl⟩
  | .proj _ _ e => ⟨rfl, rfl, ExprEqFvarTy.refl e⟩

private theorem ExprEqFvarTy.instantiate1 {v₁ v₂ : Expr md} (hv : ExprEqFvarTy v₁ v₂) :
    ∀ {e₁ e₂ : Expr md} (k : Nat), ExprEqFvarTy e₁ e₂ →
      ExprEqFvarTy (e₁.instantiate1 v₁ k) (e₂.instantiate1 v₂ k) := by
  intro e₁
  induction e₁ with
  | bvar j₁ =>
    intro e₂ k h
    cases e₂ with
    | bvar j₂ =>
      obtain rfl : j₁ = j₂ := h
      unfold Expr.instantiate1
      split
      · exact hv
      · split <;> rfl
    | _ => exact h.elim
  | fvar i₁ _ =>
    intro e₂ k h
    cases e₂ with
    | fvar i₂ _ => exact h
    | _ => exact h.elim
  | sort u₁ =>
    intro e₂ k h
    cases e₂ with
    | sort u₂ => exact h
    | _ => exact h.elim
  | const n₁ us₁ =>
    intro e₂ k h
    cases e₂ with
    | const n₂ us₂ => exact h
    | _ => exact h.elim
  | lit l₁ =>
    intro e₂ k h
    cases e₂ with
    | lit l₂ => exact h
    | _ => exact h.elim
  | app f₁ a₁ ihf iha =>
    intro e₂ k h
    cases e₂ with
    | app f₂ a₂ => exact ⟨ihf k h.1, iha k h.2⟩
    | _ => exact h.elim
  | lam t₁ b₁ m₁ iht ihb =>
    intro e₂ k h
    cases e₂ with
    | lam t₂ b₂ m₂ => exact ⟨iht k h.1, ihb (k + 1) h.2.1, h.2.2⟩
    | _ => exact h.elim
  | forallE t₁ b₁ m₁ iht ihb =>
    intro e₂ k h
    cases e₂ with
    | forallE t₂ b₂ m₂ => exact ⟨iht k h.1, ihb (k + 1) h.2.1, h.2.2⟩
    | _ => exact h.elim
  | letE t₁ v₁ b₁ m₁ iht ihv ihb =>
    intro e₂ k h
    cases e₂ with
    | letE t₂ v₂ b₂ m₂ => exact ⟨iht k h.1, ihv k h.2.1, ihb (k + 1) h.2.2.1, h.2.2.2⟩
    | _ => exact h.elim
  | proj s₁ i₁ e₁ ihe =>
    intro e₂ k h
    cases e₂ with
    | proj s₂ i₂ e₂ => exact ⟨h.1, h.2.1, ihe k h.2.2⟩
    | _ => exact h.elim

private theorem denoteMeta_eq_of_exprEqFvarTy {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {ψ : LevelParam → Nat} :
    ∀ {e₁ e₂ : Expr md} (d : Nat), ExprEqFvarTy e₁ e₂ →
      denoteMeta acval env ψ d e₁ = denoteMeta acval env ψ d e₂ := by
  have go : ∀ (sz : Nat) (e₁ e₂ : Expr md), e₁.sizeB ≤ sz →
      ∀ (d : Nat), ExprEqFvarTy e₁ e₂ →
        denoteMeta acval env ψ d e₁ = denoteMeta acval env ψ d e₂ := by
    intro sz
    induction sz with
    | zero =>
      intro e₁ _ hsz
      have : 0 < e₁.sizeB := by cases e₁ <;> simp [Expr.sizeB]
      omega
    | succ sz ih =>
      intro e₁ e₂ hsz d h
      cases e₁ with
      | bvar j₁ =>
        cases e₂ with
        | bvar j₂ => obtain rfl : j₁ = j₂ := h; rfl
        | _ => exact h.elim
      | fvar i₁ _ =>
        cases e₂ with
        | fvar i₂ _ => obtain rfl : i₁ = i₂ := h; simp [denoteMeta_fvar]
        | _ => exact h.elim
      | sort u₁ =>
        cases e₂ with
        | sort u₂ => obtain rfl : u₁ = u₂ := h; rfl
        | _ => exact h.elim
      | const n₁ us₁ =>
        cases e₂ with
        | const n₂ us₂ => obtain ⟨rfl, rfl⟩ := h; rfl
        | _ => exact h.elim
      | lit l₁ =>
        cases e₂ with
        | lit l₂ => obtain rfl : l₁ = l₂ := h; rfl
        | _ => exact h.elim
      | app f₁ a₁ =>
        cases e₂ with
        | app f₂ a₂ =>
          simp only [Expr.sizeB] at hsz
          simp only [denoteMeta_app, ih f₁ f₂ (by omega) d h.1, ih a₁ a₂ (by omega) d h.2]
        | _ => exact h.elim
      | lam t₁ b₁ m₁ =>
        cases e₂ with
        | lam t₂ b₂ m₂ =>
          obtain ⟨ht, hb, rfl⟩ := h
          simp only [Expr.sizeB] at hsz
          simp only [denoteMeta_lam, ih t₁ t₂ (by omega) d ht,
            ih (b₁.instantiate1 (.fvar d t₁)) (b₂.instantiate1 (.fvar d t₂))
              (by rw [Ix.Kernel.Expr.sizeB_instantiate1 (.fvar d t₁) rfl]; omega) (d + 1)
              (ExprEqFvarTy.instantiate1 (v₁ := .fvar d t₁) (v₂ := .fvar d t₂) rfl 0 hb)]
        | _ => exact h.elim
      | forallE t₁ b₁ m₁ =>
        cases e₂ with
        | forallE t₂ b₂ m₂ =>
          obtain ⟨ht, hb, rfl⟩ := h
          simp only [Expr.sizeB] at hsz
          simp only [denoteMeta_forallE, ih t₁ t₂ (by omega) d ht,
            ih (b₁.instantiate1 (.fvar d t₁)) (b₂.instantiate1 (.fvar d t₂))
              (by rw [Ix.Kernel.Expr.sizeB_instantiate1 (.fvar d t₁) rfl]; omega) (d + 1)
              (ExprEqFvarTy.instantiate1 (v₁ := .fvar d t₁) (v₂ := .fvar d t₂) rfl 0 hb)]
        | _ => exact h.elim
      | letE _ _ _ _ =>
        cases e₂ with
        | letE _ _ _ _ => simp [denoteMeta]
        | _ => exact h.elim
      | proj s₁ i₁ e₁ =>
        cases e₂ with
        | proj s₂ i₂ e₂ =>
          obtain ⟨rfl, rfl, he⟩ := h
          simp only [Expr.sizeB] at hsz
          simp only [denoteMeta, ih e₁ e₂ (by omega) d he]
        | _ => exact h.elim
  exact fun {e₁ e₂} d h => go e₁.sizeB e₁ e₂ (Nat.le_refl _) d h

private theorem denoteMeta_uReplaceApps_canon_interp {env : Env md} {m : EnvModel V env}
    {D : LfpDatum V md} {lps : List LevelParam} {nP : Nat} {ψ : LevelParam → Nat}
    {ρ : Nat → V} {ps : List V}
    (hL : LfpClause m.acval D) (hR : LfpReads m.acval env D)
    (hMemTy : ∀ mm, mm < D.k → ∀ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) →
      ∀ ψ ta, denoteMeta m.acval env ψ 0 cv.type = some ta →
      ∀ ρ : Nat → V, interp V ρ (m.acval (D.member mm) ψ) ∈ˢ interp V ρ ta)
    (hMemLps : ∀ mm, mm < D.k → ∀ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) →
      cv.levelParams = lps)
    (hDlen : D.names.length = D.k)
    (hspP : SpineFit ρ (D.params ψ) ps) (hlenP : ps.length = nP) :
    let ρp := consList ps ρ
    let sub := uNestCanonSub D.names (lps.map .param) nP
    let ren := fun i => if i < nP then i else i + D.k
    ∀ (e : Expr md) (d : Nat) (ea ea' : AnnotTerm) (vs : List V),
      vs.length = d →
      Expr.WScoped (nP + d) e →
      denoteMeta m.acval env ψ (nP + d) e = some ea →
      denoteMeta m.acval env ψ (nP + D.k + d) (uReplaceApps sub 0 nP (e.renFV ren)) = some ea' →
      interp V (consList vs ρp) ea = interp V (consList vs (D.frame ψ ρp (D.carrier ψ ρp))) ea' := by
  intro ρp sub ren e
  -- Induction on `e.sizeB`
  have go : ∀ (sz : Nat) (e : Expr md), e.sizeB ≤ sz →
      ∀ (d : Nat) (ea ea' : AnnotTerm) (vs : List V),
        vs.length = d →
        Expr.WScoped (nP + d) e →
        denoteMeta m.acval env ψ (nP + d) e = some ea →
        denoteMeta m.acval env ψ (nP + D.k + d) (uReplaceApps sub 0 nP (e.renFV ren)) = some ea' →
        interp V (consList vs ρp) ea = interp V (consList vs (D.frame ψ ρp (D.carrier ψ ρp))) ea' := by
    intro sz
    induction sz with
    | zero =>
      intro e hsz
      have hpos : 0 < e.sizeB := by cases e <;> simp [Expr.sizeB]
      omega
    | succ sz ih =>
      intro e hsz d ea ea' vs hvs hws hden hden'
      have hClosed : ∀ c us r, sub c us = some r → r.looseBVarsBounded 0 = true := by
        intro c us r hr
        simp only [sub, uNestCanonSub] at hr
        split at hr
        · simp only [Option.map_eq_some_iff] at hr
          obtain ⟨_, _, rfl⟩ := hr; rfl
        · exact nomatch hr
      cases e with
      | bvar _ => simp [denoteMeta] at hden
      | sort _ =>
        simp only [Expr.renFV, uReplaceApps, denoteMeta_sort, Option.some.injEq] at hden hden'
        subst hden; subst hden'; rfl
      | lit l =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        cases l with
        | natVal n =>
          have hden0 : denoteMeta m.acval env ψ 0 (.lit (.natVal n)) = some ea := by
            simpa [denoteMeta] using hden
          have heaEq : ea = ea' := by
            have h1 : denoteMeta m.acval env ψ (nP + d) (.lit (.natVal n)) =
                denoteMeta m.acval env ψ (nP + D.k + d) (.lit (.natVal n)) := by simp [denoteMeta]
            rw [h1, hden'] at hden; exact (Option.some.inj hden).symm
          subst heaEq
          exact interp_eq_of_closed
            (denote_closed m.cval_closed (e := .lit (.natVal n)) rfl rfl
              (denoteMeta_erase m.acval_erase 0 _ hden0)) _ _
        | strVal s =>
          have hden0 : denoteMeta m.acval env ψ 0 (.lit (.strVal s)) = some ea := by
            simpa [denoteMeta] using hden
          have heaEq : ea = ea' := by
            have h1 : denoteMeta m.acval env ψ (nP + d) (.lit (.strVal s)) =
                denoteMeta m.acval env ψ (nP + D.k + d) (.lit (.strVal s)) := by simp [denoteMeta]
            rw [h1, hden'] at hden; exact (Option.some.inj hden).symm
          subst heaEq
          exact interp_eq_of_closed
            (denote_closed m.cval_closed (e := .lit (.strVal s)) rfl rfl
              (denoteMeta_erase m.acval_erase 0 _ hden0)) _ _
      | fvar idx ty =>
        have hlt : idx < nP + d := (by simpa only [Expr.WScoped] using hws : idx < nP + d ∧ _).1
        simp only [Expr.renFV, uReplaceApps, denoteMeta_fvar, Option.some.injEq] at hden hden'
        subst hden; subst hden'
        simp only [interp_bvar, ren]
        by_cases hi : idx < nP
        · simp only [hi, ↓reduceIte]
          rw [consList_get_ge vs ρp (nP + d - 1 - idx) (by omega),
              consList_get_ge vs (D.frame ψ ρp (D.carrier ψ ρp)) (nP + D.k + d - 1 - idx) (by omega)]
          have h1 : nP + D.k + d - 1 - idx - vs.length = (nP + d - 1 - idx - vs.length) + D.k := by omega
          rw [h1]
          unfold LfpDatum.frame
          rw [consList_get_ge _ ρp _ (by simp only [List.length_map, List.length_range]; omega)]
          simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
        · simp only [hi, ↓reduceIte]
          have hposEq : nP + D.k + d - 1 - (idx + D.k) = nP + d - 1 - idx := by omega
          rw [hposEq]
          exact consList_get_lt vs _ _ _ (by omega)
      | const c us =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        cases hh : uAppHole? sub 0 nP (.const c us) with
        | none =>
          rw [hh] at hden'
          simp only [Option.getD_none] at hden'
          have heaEq : ea = ea' := by
            have h1 : denoteMeta m.acval env ψ (nP + d) (.const c us) =
                denoteMeta m.acval env ψ (nP + D.k + d) (.const c us) := by simp [denoteMeta]
            rw [h1, hden'] at hden; exact (Option.some.inj hden).symm
          subst heaEq
          cases hf : env.find? c with
          | none => simp [denoteMeta, hf] at hden
          | some ci =>
            simp only [denoteMeta, hf] at hden
            split at hden
            · cases hden; exact interp_eq_of_closed (m.cval_closed c _) _ _
            · exact nomatch hden
        | some r =>
          rw [hh] at hden'
          simp only [Option.getD_some] at hden'
          simp only [uAppHole?, Option.bind_eq_some_iff] at hh
          obtain ⟨⟨c', us'⟩, hp, hsub⟩ := hh
          simp only [sub, uNestCanonSub] at hsub
          split at hsub
          · rename_i husEq
            simp only [Option.map_eq_some_iff] at hsub
            obtain ⟨mm, hmmFind, rfl⟩ := hsub
            have hmmK : mm < D.k := by
              rw [← hDlen]; exact List.findIdx?_eq_some_iff_getElem.mp hmmFind |>.1
            have hDmem : D.member mm = c' := by
              unfold LfpDatum.member
              have hget := List.findIdx?_eq_some_iff_getElem.mp hmmFind
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hget.1, Option.getD_some]
              exact beq_iff_eq.mp hget.2.1
            obtain ⟨ci, hf, _, rfl⟩ := denoteMeta_uPhApp? (d := d) hp hden
            have hnP0 : nP = 0 := by cases nP with | zero => rfl | succ _ => simp [uPhApp?] at hp
            subst hnP0
            have hpsNil : ps = [] := List.eq_nil_of_length_eq_zero hlenP
            subst hpsNil
            rw [denoteMeta_fvar] at hden'; obtain rfl := Option.some.inj hden'
            obtain ⟨cvM, capsM, hfM, _⟩ := hR mm hmmK
            rw [hDmem] at hfM; rw [hfM] at hf
            obtain rfl := Option.some.inj hf
            have hlpsEq := hMemLps mm hmmK cvM capsM (hDmem.symm ▸ hfM)
            have husEq' : us' = lps.map .param := beq_iff_eq.mp husEq
            have hacEq : m.acval c' (Level.substFn ψ cvM.levelParams us') = m.acval (D.member mm) ψ := by
              rw [hDmem]
              refine m.acval_params c' _ hfM _ _ fun p hp' => ?_
              rw [husEq', hlpsEq]
              exact congrFun (Level.substFn_param_self ψ lps) p
            simp only [ConstantInfo.toConstantVal, List.range_zero, List.map_nil, AnnotTerm.mkAppN, hacEq, interp_bvar]
            rw [interp_eq_of_closed (m.cval_closed _ _) (consList vs ρp) ρ]
            rw [consList_get_ge vs (D.frame ψ ρp (D.carrier ψ ρp)) (0 + D.k + d - 1 - (0 + mm)) (by omega)]
            have hpos : 0 + D.k + d - 1 - (0 + mm) - vs.length = D.k - 1 - mm := by omega
            rw [hpos]
            unfold LfpDatum.frame
            rw [consList_range_map_get _ ρp D.k mm hmmK]
            simpa [List.foldl_nil, ρp] using foldl_app_member_eq_holeVal hL hR hMemTy hmmK hspP
          · exact nomatch hsub
      | app a x =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        have hhEq : uAppHole? sub 0 nP (.app (a.renFV ren) (x.renFV ren)) =
            uAppHole? sub 0 nP (.app a x) := by
          unfold uAppHole?
          have hren := uPhApp?_renFV (nP := nP) (k := D.k) (e := .app a x) (Nat.le_refl nP)
          exact congrArg (Option.bind · fun p => sub p.1 p.2) hren
        rw [hhEq] at hden'
        cases hh : uAppHole? sub 0 nP (.app a x) with
        | none =>
          rw [hh] at hden'
          simp only [Option.getD_none] at hden'
          obtain ⟨aa, xa, ha, hx, rfl⟩ := denoteMeta_app_inv hden
          obtain ⟨aa', xa', ha', hx', rfl⟩ := denoteMeta_app_inv hden'
          have hws' : Expr.WScoped (nP + d) a ∧ Expr.WScoped (nP + d) x := by
            simpa only [Expr.WScoped] using hws
          simp only [Expr.sizeB] at hsz
          rw [interp_app, interp_app,
            ih a (by omega) d aa aa' vs hvs hws'.1 ha ha',
            ih x (by omega) d xa xa' vs hvs hws'.2 hx hx']
        | some r =>
          rw [hh] at hden'
          simp only [Option.getD_some] at hden'
          simp only [uAppHole?, Option.bind_eq_some_iff] at hh
          obtain ⟨⟨c', us'⟩, hp, hsub⟩ := hh
          simp only [sub, uNestCanonSub] at hsub
          split at hsub
          · rename_i husEq
            simp only [Option.map_eq_some_iff] at hsub
            obtain ⟨mm, hmmFind, rfl⟩ := hsub
            have hmmK : mm < D.k := by
              rw [← hDlen]; exact List.findIdx?_eq_some_iff_getElem.mp hmmFind |>.1
            have hDmem : D.member mm = c' := by
              unfold LfpDatum.member
              have hget := List.findIdx?_eq_some_iff_getElem.mp hmmFind
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hget.1, Option.getD_some]
              exact beq_iff_eq.mp hget.2.1
            obtain ⟨ci, hf, _, rfl⟩ := denoteMeta_uPhApp? (d := d) hp hden
            rw [denoteMeta_fvar] at hden'; obtain rfl := Option.some.inj hden'
            obtain ⟨cvM, capsM, hfM, _⟩ := hR mm hmmK
            rw [hDmem] at hfM; rw [hfM] at hf
            obtain rfl := Option.some.inj hf
            have hlpsEq := hMemLps mm hmmK cvM capsM (hDmem.symm ▸ hfM)
            have husEq' : us' = lps.map .param := beq_iff_eq.mp husEq
            have hacEq : m.acval c' (Level.substFn ψ cvM.levelParams us') = m.acval (D.member mm) ψ := by
              rw [hDmem]
              refine m.acval_params c' _ hfM _ _ fun p hp' => ?_
              rw [husEq', hlpsEq]
              exact congrFun (Level.substFn_param_self ψ lps) p
            rw [ConstantInfo.toConstantVal, hacEq, interp_mkAppN_foldl, interp_eq_of_closed (m.cval_closed _ _) (consList vs ρp) ρ]
            have hargsMap : (((List.range nP).map fun k => AnnotTerm.bvar (nP + d - 1 - k)).map
                (interp V (consList vs ρp))) = ps := by
              apply List.ext_getElem
              · simp [hlenP]
              · intro k hk1 hk2
                simp only [List.getElem_map, List.getElem_range, interp_bvar]
                rw [consList_get_ge vs ρp (nP + d - 1 - k) (by omega)]
                have hpos : nP + d - 1 - k - vs.length = nP - 1 - k := by omega
                rw [hpos]
                have hrangePs : ps = (List.range nP).map fun j => ps.getD j pt := by
                  apply List.ext_getElem
                  · simp [hlenP]
                  · intro j hj1 _
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
                have hρpEq : ρp = consList ((List.range nP).map fun j => ps.getD j pt) ρ := by
                  show consList ps ρ = _; rw [← hrangePs]
                conv => lhs; rw [hρpEq]
                rw [consList_range_map_get _ ρ nP k (by simp at hk1; exact hk1)]
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
            rw [hargsMap, interp_bvar,
              consList_get_ge vs (D.frame ψ ρp (D.carrier ψ ρp)) (nP + D.k + d - 1 - (nP + mm)) (by omega)]
            have hpos : nP + D.k + d - 1 - (nP + mm) - vs.length = D.k - 1 - mm := by omega
            rw [hpos]
            unfold LfpDatum.frame
            rw [consList_range_map_get _ ρp D.k mm hmmK]
            exact foldl_app_member_eq_holeVal hL hR hMemTy hmmK hspP
          · exact nomatch hsub
      | lam t b mb =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        obtain ⟨ta, ba, ht, hb, rfl⟩ := denoteMeta_lam_inv hden
        obtain ⟨ta', ba', ht', hb', rfl⟩ := denoteMeta_lam_inv hden'
        have hws' : Expr.WScoped (nP + d) t ∧ Expr.WScoped (nP + d) b := by
          simpa only [Expr.WScoped] using hws
        simp only [Expr.sizeB] at hsz
        have htEq := ih t (by omega) d ta ta' vs hvs hws'.1 ht ht'
        rw [interp_lam, interp_lam, htEq]
        refine lamR_congr fun v _ => ?_
        have hhb' : denoteMeta m.acval env ψ (nP + D.k + (d + 1))
            (uReplaceApps sub 0 nP ((b.instantiate1 (.fvar (nP + d) t)).renFV ren)) = some ba' := by
          rw [Expr.renFV_instantiate1]
          have hfvEq : (Expr.fvar (nP + d) t).renFV ren = .fvar (nP + D.k + d) (t.renFV ren) := by
            simp only [Expr.renFV, ren, show ¬ (nP + d < nP) by omega, ↓reduceIte]
            congr 1; omega
          rw [hfvEq, uReplaceApps_instantiate1_ge (by omega) _ hClosed,
            show nP + D.k + (d + 1) = nP + D.k + d + 1 by omega]
          rw [denoteMeta_eq_of_exprEqFvarTy (nP + D.k + d + 1)
            (ExprEqFvarTy.instantiate1 (v₁ := .fvar (nP + D.k + d) (t.renFV ren))
              (v₂ := .fvar (nP + D.k + d) (uReplaceApps sub 0 nP (t.renFV ren)))
              rfl 0 (ExprEqFvarTy.refl _))]
          exact hb'
        have hcons : ∀ (σ : Nat → V), cons v (consList vs σ) = consList (vs ++ [v]) σ := by
          intro σ; rw [consList_append]; rfl
        rw [hcons, hcons]
        exact ih (b.instantiate1 (.fvar (nP + d) t)) (by rw [Ix.Kernel.Expr.sizeB_instantiate1 (.fvar (nP + d) t) rfl]; omega)
          (d + 1) ba ba' (vs ++ [v]) (by simp [hvs])
          (by rw [show nP + (d + 1) = nP + d + 1 by omega]; exact hws'.1.instantiate1 0 hws'.2)
          (by rwa [show nP + (d + 1) = nP + d + 1 by omega]) hhb'
      | forallE t b mb =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        obtain ⟨ta, ba, ht, hb, rfl⟩ := denoteMeta_forallE_inv hden
        obtain ⟨ta', ba', ht', hb', rfl⟩ := denoteMeta_forallE_inv hden'
        have hws' : Expr.WScoped (nP + d) t ∧ Expr.WScoped (nP + d) b := by
          simpa only [Expr.WScoped] using hws
        simp only [Expr.sizeB] at hsz
        have htEq := ih t (by omega) d ta ta' vs hvs hws'.1 ht ht'
        rw [interp_pi, interp_pi, htEq]
        refine piR_congr fun v _ => ?_
        have hhb' : denoteMeta m.acval env ψ (nP + D.k + (d + 1))
            (uReplaceApps sub 0 nP ((b.instantiate1 (.fvar (nP + d) t)).renFV ren)) = some ba' := by
          rw [Expr.renFV_instantiate1]
          have hfvEq : (Expr.fvar (nP + d) t).renFV ren = .fvar (nP + D.k + d) (t.renFV ren) := by
            simp only [Expr.renFV, ren, show ¬ (nP + d < nP) by omega, ↓reduceIte]
            congr 1; omega
          rw [hfvEq, uReplaceApps_instantiate1_ge (by omega) _ hClosed,
            show nP + D.k + (d + 1) = nP + D.k + d + 1 by omega]
          rw [denoteMeta_eq_of_exprEqFvarTy (nP + D.k + d + 1)
            (ExprEqFvarTy.instantiate1 (v₁ := .fvar (nP + D.k + d) (t.renFV ren))
              (v₂ := .fvar (nP + D.k + d) (uReplaceApps sub 0 nP (t.renFV ren)))
              rfl 0 (ExprEqFvarTy.refl _))]
          exact hb'
        have hcons : ∀ (σ : Nat → V), cons v (consList vs σ) = consList (vs ++ [v]) σ := by
          intro σ; rw [consList_append]; rfl
        rw [hcons, hcons]
        exact ih (b.instantiate1 (.fvar (nP + d) t)) (by rw [Ix.Kernel.Expr.sizeB_instantiate1 (.fvar (nP + d) t) rfl]; omega)
          (d + 1) ba ba' (vs ++ [v]) (by simp [hvs])
          (by rw [show nP + (d + 1) = nP + d + 1 by omega]; exact hws'.1.instantiate1 0 hws'.2)
          (by rwa [show nP + (d + 1) = nP + d + 1 by omega]) hhb'
      | letE _ _ _ _ => simp [denoteMeta] at hden
      | proj sn j subE =>
        simp only [Expr.renFV, uReplaceApps] at hden'
        obtain ⟨sa, hsa, hcaseA⟩ := denoteMeta_proj_inv hden
        obtain ⟨sb, hsb, hcaseB⟩ := denoteMeta_proj_inv hden'
        have hwsSub : Expr.WScoped (nP + d) subE := by simpa only [Expr.WScoped] using hws
        simp only [Expr.sizeB] at hsz
        have hsubEq := ih subE (by omega) d sa sb vs hvs hwsSub hsa hsb
        rcases hcaseA with ⟨entryA, hfpA, hprojA⟩ | ⟨hfpA, hprojA⟩
        · rcases hcaseB with ⟨entryB, hfpB, hprojB⟩ | ⟨hfpB, _⟩
          · rw [hfpA] at hfpB; cases hfpB
            simp only [projNodeAV?] at hprojA hprojB
            split at hprojA
            · rename_i hle
              simp only [hle, ↓reduceIte, Option.some.injEq] at hprojA hprojB
              rw [← hprojA, ← hprojB, projAV_interp, projAV_interp, hsubEq]
            · rename_i hgt
              simp only [hgt, ↓reduceIte] at hprojA hprojB
              split at hprojA
              · rename_i hsome
                simp only [hsome, ↓reduceIte, Option.some.injEq] at hprojA hprojB
                rw [← hprojA, ← hprojB, interp_chain, interp_chain, hsubEq]
                congr 1; funext n
                exact interp_eq_of_closed (m.cval_closed _ _) _ _
              · exact nomatch hprojA
          · rw [hfpA] at hfpB; exact nomatch hfpB
        · rcases hcaseB with ⟨_, hfpB, _⟩ | ⟨_, hprojB⟩
          · rw [hfpA] at hfpB; exact nomatch hfpB
          · rcases j with _ | _ | j
            · simp only [AnnotTerm.projPair?, Option.some.injEq] at hprojA hprojB
              rw [← hprojA, ← hprojB, interp_fst, interp_fst, hsubEq]
            · simp only [AnnotTerm.projPair?, Option.some.injEq] at hprojA hprojB
              rw [← hprojA, ← hprojB, interp_snd, interp_snd, hsubEq]
            · simp [AnnotTerm.projPair?] at hprojA
  exact go e.sizeB e (Nat.le_refl _)

private theorem denoteMeta_uInstPisWith_phs {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {ψ : LevelParam → Nat} :
    ∀ (k d : Nat) {e e0 : Expr md} {ds : List (Nat × Nat × AnnotTerm)} {bodyA : AnnotTerm},
      denoteMeta acval env ψ d e = some (mkPisAV ds bodyA) →
      k ≤ ds.length →
      uInstPisWith ((List.range k).map fun j => .fvar (d + j) (.sort .zero)) e = some e0 →
      denoteMeta acval env ψ (d + k) e0 = some (mkPisAV (ds.drop k) bodyA)
  | 0, d, _, _, _, _, hden, _, hinst => by
    simp only [List.range_zero, List.map_nil, uInstPisWith, Option.some.injEq] at hinst
    subst hinst; simpa using hden
  | k + 1, d, .forallE dom body mb, e0, ds, bodyA, hden, hle, hinst => by
    cases ds with
    | nil => simp at hle
    | cons d0 ds' =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map] at hinst
      simp only [uInstPisWith, Function.comp_def, Nat.add_zero] at hinst
      obtain ⟨ta, ba, _, hb, hpi⟩ := denoteMeta_forallE_inv hden
      obtain ⟨_, _, _, hbaEq⟩ := AnnotTerm.pi.inj hpi
      have hb' : denoteMeta acval env ψ (d + 1) (body.instantiate1 (.fvar d (.sort .zero))) =
          some (mkPisAV ds' bodyA) := by
        rw [denoteMeta_eq_of_exprEqFvarTy (d + 1)
          (ExprEqFvarTy.instantiate1 (v₁ := .fvar d (.sort .zero)) (v₂ := .fvar d dom)
            rfl 0 (ExprEqFvarTy.refl body)), hb, hbaEq]
      have hmapEq : (List.range k).map (fun x => Expr.fvar (md := md) (d + x.succ) (.sort .zero)) =
          (List.range k).map (fun j => Expr.fvar (md := md) (d + 1 + j) (.sort .zero)) :=
        List.map_congr_left fun j _ => by congr 1; omega
      rw [hmapEq] at hinst
      have ih := denoteMeta_uInstPisWith_phs k (d + 1) hb' (by simpa using hle) hinst
      simpa only [show d + 1 + k = d + (k + 1) by omega, List.drop_succ_cons] using ih
  | _ + 1, _, .bvar _, _, _, _, _, _, hinst | _ + 1, _, .fvar _ _, _, _, _, _, _, hinst
  | _ + 1, _, .sort _, _, _, _, _, _, hinst | _ + 1, _, .const _ _, _, _, _, _, _, hinst
  | _ + 1, _, .app _ _, _, _, _, _, _, hinst | _ + 1, _, .lam _ _ _, _, _, _, _, _, hinst
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, _, hinst | _ + 1, _, .lit _, _, _, _, _, _, hinst
  | _ + 1, _, .proj _ _ _, _, _, _, _, _, hinst => by
    rw [List.range_succ_eq_map, List.map_cons] at hinst
    cases hinst

private theorem renFV_eq_self_of_wscoped {nP : Nat} {ren : Nat → Nat}
    (hren : ∀ i, i < nP → ren i = i) :
    ∀ {e : Expr md}, Expr.WScoped nP e → e.renFV ren = e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar idx ty, hws => by
    have h' : idx < nP ∧ Expr.WScoped idx ty := by simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, hren idx h'.1,
      renFV_eq_self_of_wscoped hren (h'.2.mono (Nat.le_of_lt h'.1))]
  | .app f a, hws => by
    have h' : Expr.WScoped nP f ∧ Expr.WScoped nP a := by simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, renFV_eq_self_of_wscoped hren h'.1, renFV_eq_self_of_wscoped hren h'.2]
  | .lam t b _, hws => by
    have h' : Expr.WScoped nP t ∧ Expr.WScoped nP b := by simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, renFV_eq_self_of_wscoped hren h'.1, renFV_eq_self_of_wscoped hren h'.2]
  | .forallE t b _, hws => by
    have h' : Expr.WScoped nP t ∧ Expr.WScoped nP b := by simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, renFV_eq_self_of_wscoped hren h'.1, renFV_eq_self_of_wscoped hren h'.2]
  | .letE t v b _, hws => by
    have h' : Expr.WScoped nP t ∧ Expr.WScoped nP v ∧ Expr.WScoped nP b := by
      simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, renFV_eq_self_of_wscoped hren h'.1,
      renFV_eq_self_of_wscoped hren h'.2.1, renFV_eq_self_of_wscoped hren h'.2.2]
  | .proj _ _ e, hws => by
    have h' : Expr.WScoped nP e := by simpa only [Expr.WScoped] using hws
    simp only [Expr.renFV, renFV_eq_self_of_wscoped hren h']

private theorem uInstPisWith_wscoped {n : Nat} :
    ∀ {args : List (Expr md)} {e res : Expr md},
      (∀ a ∈ args, Expr.WScoped n a) → Expr.WScoped n e →
      uInstPisWith args e = some res → Expr.WScoped n res
  | [], _, _, _, he, h => by cases h; exact he
  | a :: as, .forallE dom b _, _, ha, he, h => by
    have he' : Expr.WScoped n dom ∧ Expr.WScoped n b := by simpa only [Expr.WScoped] using he
    exact uInstPisWith_wscoped (fun x hx => ha x (.tail _ hx))
      ((ha a (.head _)).instantiate1_gen 0 he'.2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => by cases h

private theorem uInstPisWith_stripPis {args : List (Expr md)} {n : Nat} :
    ∀ {e res : Expr md} {bs : List (Expr md × BinderMeta)} {body : Expr md},
      e.stripPis (args.length + n) = some (bs, body) →
      uInstPisWith args e = some res →
      ∃ bs' body', res.stripPis n = some (bs', body') := by
  induction args with
  | nil =>
    intro e res bs body hst hi
    cases hi; exact ⟨bs, body, by simpa using hst⟩
  | cons a as ih =>
    intro e res bs body hst hi
    cases e with
    | forallE t b m =>
      simp only [List.length_cons, Nat.succ_add, Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs0, body0⟩, hb, heq⟩ := hst
      cases heq
      have hbInst : ∃ bs1 body1, (b.instantiate1 a 0).stripPis (as.length + n) = some (bs1, body1) := by
        have go : ∀ (k : Nat) (e0 : Expr md) (lvl : Nat) (bs2 : List (Expr md × BinderMeta)) (bd2 : Expr md),
            e0.stripPis k = some (bs2, bd2) →
            ∃ bs3 bd3, (e0.instantiate1 a lvl).stripPis k = some (bs3, bd3) := by
          intro k
          induction k with
          | zero => intro e0 lvl _ _ _; exact ⟨[], e0.instantiate1 a lvl, rfl⟩
          | succ k ihk =>
            intro e0 lvl bs2 bd2 h2
            cases e0 with
            | forallE t0 b0 m0 =>
              simp only [Expr.stripPis, Option.map_eq_some_iff] at h2
              obtain ⟨⟨bs4, bd4⟩, hb4, _⟩ := h2
              obtain ⟨bs3, bd3, h3⟩ := ihk b0 (lvl + 1) bs4 bd4 hb4
              exact ⟨(t0.instantiate1 a lvl, m0) :: bs3, bd3, by simp [Expr.instantiate1, Expr.stripPis, h3]⟩
            | _ => simp [Expr.stripPis] at h2
        exact go (as.length + n) b 0 bs0 body0 hb
      obtain ⟨bs1, body1, hb1⟩ := hbInst
      exact ih hb1 hi
    | _ => simp [uInstPisWith] at hi

private theorem uReplaceApps_mkPisAV_fields_eq {env : Env md} {m : EnvModel V env}
    {D : LfpDatum V md} {lps : List LevelParam} {nP : Nat} {ψ : LevelParam → Nat}
    {ρ : Nat → V} {ps : List V}
    (hL : LfpClause m.acval D) (hR : LfpReads m.acval env D)
    (hMemTy : ∀ mm, mm < D.k → ∀ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) →
      ∀ ψ ta, denoteMeta m.acval env ψ 0 cv.type = some ta →
      ∀ ρ : Nat → V, interp V ρ (m.acval (D.member mm) ψ) ∈ˢ interp V ρ ta)
    (hMemLps : ∀ mm, mm < D.k → ∀ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) →
      cv.levelParams = lps)
    (hDlen : D.names.length = D.k)
    (hspP : SpineFit ρ (D.params ψ) ps) (hlenP : ps.length = nP) :
    let ρp := consList ps ρ
    let sub := uNestCanonSub D.names (lps.map .param) nP
    let ren := fun i => if i < nP then i else i + D.k
    ∀ (n d : Nat) {e0 : Expr md} {bs : List (Expr md × BinderMeta)} {bodyE : Expr md}
      {ds' ab : List (Nat × Nat × AnnotTerm)} {body0 body1 : AnnotTerm},
      e0.stripPis n = some (bs, bodyE) →
      Expr.WScoped (nP + d) e0 →
      denoteMeta m.acval env ψ (nP + d) e0 = some (mkPisAV ds' body0) →
      denoteMeta m.acval env ψ (nP + D.k + d) (uReplaceApps sub 0 nP (e0.renFV ren)) =
        some (mkPisAV ab body1) →
      ds'.length = n → ab.length = n →
      ∀ (j : Nat), j < n → ∀ (vs : List V), vs.length = d + j →
        interp V (consList vs ρp) ((ds'.getD j default).2.2) =
        interp V (consList vs (D.frame ψ ρp (D.carrier ψ ρp))) ((ab.getD j default).2.2) := by
  intro ρp sub ren n
  have hClosed : ∀ c us r, sub c us = some r → r.looseBVarsBounded 0 = true := by
    intro c us r hr
    simp only [sub, uNestCanonSub] at hr
    split at hr
    · simp only [Option.map_eq_some_iff] at hr
      obtain ⟨_, _, rfl⟩ := hr; rfl
    · exact nomatch hr
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj; exact nomatch hj
  | succ n ih =>
    intro d e0 bs bodyE ds' ab body0 body1 hst hws hden hden' hdsL habL j hj vs hvs
    cases e0 with
    | forallE dom b mb =>
      cases ds' with
      | nil => simp at hdsL
      | cons d0 ds1 =>
        cases ab with
        | nil => simp at habL
        | cons a0 ab1 =>
          simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
          obtain ⟨⟨bs0, body0'⟩, hstB, _⟩ := hst
          have hws' : Expr.WScoped (nP + d) dom ∧ Expr.WScoped (nP + d) b := by
            simpa only [Expr.WScoped] using hws
          obtain ⟨ta, ba, ht, hb, hpi⟩ := denoteMeta_forallE_inv hden
          obtain ⟨_, _, htaEq, hbaEq⟩ := AnnotTerm.pi.inj hpi
          simp only [Expr.renFV, uReplaceApps] at hden'
          obtain ⟨ta', ba', ht', hb', hpi'⟩ := denoteMeta_forallE_inv hden'
          obtain ⟨_, _, hta'Eq, hba'Eq⟩ := AnnotTerm.pi.inj hpi'
          cases j with
          | zero =>
            simp only [List.getD_cons_zero]
            rw [htaEq, hta'Eq]
            exact denoteMeta_uReplaceApps_canon_interp hL hR hMemTy hMemLps hDlen hspP hlenP
              dom d ta ta' vs (by omega) hws'.1 ht ht'
          | succ j =>
            simp only [List.getD_cons_succ]
            have hstInst : ∃ bs1 bd1, (b.instantiate1 (.fvar (nP + d) dom) 0).stripPis n = some (bs1, bd1) := by
              have go : ∀ (k : Nat) (e1 : Expr md) (lvl : Nat) (bs2 : List (Expr md × BinderMeta)) (bd2 : Expr md),
                  e1.stripPis k = some (bs2, bd2) →
                  ∃ bs3 bd3, (e1.instantiate1 (.fvar (nP + d) dom) lvl).stripPis k = some (bs3, bd3) := by
                intro k
                induction k with
                | zero => intro e1 lvl _ _ _; exact ⟨[], e1.instantiate1 (.fvar (nP + d) dom) lvl, rfl⟩
                | succ k ihk =>
                  intro e1 lvl bs2 bd2 h2
                  cases e1 with
                  | forallE t1 b1 m1 =>
                    simp only [Expr.stripPis, Option.map_eq_some_iff] at h2
                    obtain ⟨⟨bs4, bd4⟩, hb4, _⟩ := h2
                    obtain ⟨bs3, bd3, h3⟩ := ihk b1 (lvl + 1) bs4 bd4 hb4
                    exact ⟨(t1.instantiate1 (.fvar (nP + d) dom) lvl, m1) :: bs3, bd3,
                      by simp [Expr.instantiate1, Expr.stripPis, h3]⟩
                  | _ => simp [Expr.stripPis] at h2
              exact go n b 0 bs0 body0' hstB
            obtain ⟨bs1, bd1, hst1⟩ := hstInst
            have hhb' : denoteMeta m.acval env ψ (nP + D.k + (d + 1))
                (uReplaceApps sub 0 nP ((b.instantiate1 (.fvar (nP + d) dom)).renFV ren)) =
                some (mkPisAV ab1 body1) := by
              rw [Expr.renFV_instantiate1]
              have hfvEq : (Expr.fvar (nP + d) dom).renFV ren = .fvar (nP + D.k + d) (dom.renFV ren) := by
                simp only [Expr.renFV, ren, show ¬ (nP + d < nP) by omega, ↓reduceIte]
                congr 1; omega
              rw [hfvEq, uReplaceApps_instantiate1_ge (by omega) _ hClosed,
                show nP + D.k + (d + 1) = nP + D.k + d + 1 by omega]
              rw [denoteMeta_eq_of_exprEqFvarTy (nP + D.k + d + 1)
                (ExprEqFvarTy.instantiate1 (v₁ := .fvar (nP + D.k + d) (dom.renFV ren))
                  (v₂ := .fvar (nP + D.k + d) (uReplaceApps sub 0 nP (dom.renFV ren)))
                  rfl 0 (ExprEqFvarTy.refl _))]
              rw [hb', hba'Eq]
            exact ih (d + 1) hst1
              (by rw [show nP + (d + 1) = nP + d + 1 by omega]; exact hws'.1.instantiate1 0 hws'.2)
              (by rw [show nP + (d + 1) = nP + d + 1 by omega, hb, hbaEq])
              hhb' (by simpa using hdsL) (by simpa using habL) j (by omega) vs (by omega)
    | _ => simp [Expr.stripPis] at hst

private theorem sat_frame_params_tys
    {D : LfpDatum V md} {ψ : LevelParam → Nat} {ρp X : Nat → V} {Tys : List AnnotTerm}
    (hTlen : Tys.length = D.k)
    (hρp : Sat V (D.params ψ).reverse ρp)
    (hmem : ∀ mm, mm < D.k →
      D.holeVal ψ ρp X mm ∈ˢ
        interp V (consList ((List.range mm).map (D.holeVal ψ ρp X)) ρp) (Tys.getD mm default)) :
    Sat V (D.params ψ ++ Tys).reverse (D.frame ψ ρp X) := by
  have go : ∀ (r : Nat), r ≤ D.k →
      Sat V (D.params ψ ++ Tys.take r).reverse
        (consList ((List.range r).map (D.holeVal ψ ρp X)) ρp) := by
    intro r
    induction r with
    | zero => intro _; simpa using hρp
    | succ r ih =>
      intro hr
      have hrLt : r < Tys.length := by omega
      rw [List.take_succ, List.getElem?_eq_getElem hrLt, Option.toList_some, ← List.append_assoc,
        List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.range_succ, List.map_append, List.map_singleton, consList_append]
      exact Sat_cons V (ih (by omega)) (by
        have h := hmem r (by omega)
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrLt, Option.getD_some] at h)
  have h := go D.k (Nat.le_refl _)
  rw [show Tys.take D.k = Tys from List.take_of_length_le (by omega)] at h
  exact h

private theorem spineFit_iff_of_pointwise {ρ₁ ρ₂ : Nat → V} {Fs₁ Fs₂ : List AnnotTerm}
    (hlen : Fs₁.length = Fs₂.length)
    (heq : ∀ j, j < Fs₁.length → ∀ vs : List V, vs.length = j →
      SpineFit ρ₁ (Fs₁.take j) vs →
      interp V (consList vs ρ₁) (Fs₁.getD j default) =
      interp V (consList vs ρ₂) (Fs₂.getD j default)) :
    ∀ vs : List V, SpineFit ρ₁ Fs₁ vs ↔ SpineFit ρ₂ Fs₂ vs := by
  have go : ∀ (k : Nat), k ≤ Fs₁.length → ∀ vs : List V, vs.length = k →
      (SpineFit ρ₁ (Fs₁.take k) vs ↔ SpineFit ρ₂ (Fs₂.take k) vs) := by
    intro k
    induction k with
    | zero =>
      intro _ vs hvs
      obtain rfl := List.eq_nil_of_length_eq_zero hvs
      simp [SpineFit]
    | succ k ih =>
      intro hk vs hvs
      have hne : vs ≠ [] := by intro h; subst h; simp at hvs
      have hsplit : vs = vs.dropLast ++ [vs.getLast hne] := list_eq_dropLast_append_getLast hne
      have hdlLen : vs.dropLast.length = k := by simp [List.length_dropLast, hvs]
      rw [hsplit, List.take_succ, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.take_succ, List.getElem?_eq_getElem (by omega), Option.toList_some]
      have hiff1 : ∀ (ρ : Nat → V) (A : List AnnotTerm) (B : AnnotTerm) (as : List V) (v : V),
          as.length = A.length →
          (SpineFit ρ (A ++ [B]) (as ++ [v]) ↔ SpineFit ρ A as ∧ v ∈ˢ interp V (consList as ρ) B) := by
        intro ρ A B as v hal
        constructor
        · intro h
          obtain ⟨h1, h2⟩ := Ix.Kernel.Model.Uniform.spineFit_append_inv hal h
          exact ⟨h1, h2.1⟩
        · intro ⟨h1, h2⟩
          exact h1.append ⟨h2, trivial⟩
      rw [hiff1 ρ₁ _ _ _ _ (by simp; omega), hiff1 ρ₂ _ _ _ _ (by simp; omega)]
      have hpre := ih (by omega) vs.dropLast hdlLen
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨hpre.mp h1, ?_⟩
        have hstep := heq k (by omega) vs.dropLast hdlLen h1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < Fs₁.length by omega),
          List.getElem?_eq_getElem (show k < Fs₂.length by omega), Option.getD_some] at hstep
        rwa [← hstep]
      · intro ⟨h1, h2⟩
        have h1' := hpre.mpr h1
        refine ⟨h1', ?_⟩
        have hstep := heq k (by omega) vs.dropLast hdlLen h1'
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < Fs₁.length by omega),
          List.getElem?_eq_getElem (show k < Fs₂.length by omega), Option.getD_some] at hstep
        rwa [hstep]
  intro vs
  by_cases hvs : vs.length = Fs₁.length
  · have h := go Fs₁.length (Nat.le_refl _) vs hvs
    rwa [List.take_length, show Fs₂.take Fs₁.length = Fs₂ from by rw [hlen]; exact List.take_length] at h
  · constructor
    · intro h; exact absurd h.length_eq hvs
    · intro h; exact absurd (h.length_eq.trans hlen.symm) hvs

private theorem carrier_eq_sumSet_single {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {D : LfpDatum V md} {ψ : LevelParam → Nat} {ρp : Nat → V} {mm : Nat}
    {Fs_decl : List AnnotTerm}
    (hL : LfpClause acval D) (hmm : mm < D.k)
    (h1c : D.nctors mm = 1) (h0i : D.ids mm ψ = [])
    (hρp : Sat V (D.params ψ).reverse ρp)
    (hDinj : ∀ fs : List V, D.inj ψ mm 0 fs =
      injW (D.w ψ) 0 (if D.w ψ = 0 then pt else mkTower (fs ++ [pt])))
    (hspIff : ∀ fs : List V,
      SpineFit ρp Fs_decl fs ↔ SpineFit (D.frame ψ ρp (D.carrier ψ ρp)) (D.fields ψ mm 0) fs) :
    app (D.carrier ψ ρp mm) pt =
      sumSet (D.w ψ) (sumFibre (D.w ψ) ρp [Fs_decl ++ [idxEqAV []]]) := by
  have hmmN : mm < D.N := Nat.lt_of_lt_of_le hmm hL.kN
  have hptIdx : pt ∈ˢ D.idx ψ ρp mm := by
    unfold LfpDatum.idx idxSet; rw [h0i]; exact pt_mem_unitSet
  refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨j, fs, hfit, rfl⟩ := hL.carrier_case hρp hmmN hptIdx hx
    have hj0 : j = 0 := by have := hfit.1; omega
    subst hj0
    have hspD : SpineFit ρp Fs_decl fs := (hspIff fs).mpr hfit.2.1
    have hspExt : SpineFit ρp (Fs_decl ++ [idxEqAV []]) (fs ++ [pt]) :=
      spineFit_append_idxEq.mpr ⟨fs, rfl, hspD, fun _ hm => nomatch hm⟩
    have hfitsS : FitsS (teleOfFields ρp (Fs_decl ++ [idxEqAV []])) (fs ++ [pt]) :=
      fitsS_teleOfFields.mpr hspExt
    by_cases hw : D.w ψ = 0
    · rw [hL.mkZero ψ hw mm 0 fs, hw]
      exact pt_mem_sumSet_zero (i := 0) (by
        rw [sumFibre_of_getElem? rfl]
        exact pt_mem_tower hfitsS)
    · simp only [hDinj fs, hw, ↓reduceIte, injW_pos hw]
      exact inj_mem hw (i := 0) (by
        rw [sumFibre_of_getElem? rfl]
        exact mkTower_mem hw hfitsS)
  · rw [← hL.carrier_eq hρp hmmN]
    refine (hL.fibre_holes hρp (lfpTuple_mem _ _ _ _) hmmN hptIdx x).mpr ?_
    by_cases hw : D.w ψ = 0
    · rw [hw] at hx
      obtain ⟨rfl, fs, hspD⟩ := fixFibre_zero_elim hx
      refine ⟨0, fs, ⟨by omega, (hspIff fs).mp hspD, fun l hl => by rw [h0i] at hl; exact nomatch hl⟩, ?_⟩
      exact (hL.mkZero ψ hw mm 0 fs).symm
    · obtain ⟨fs, rfl, hspD, _⟩ := fixFibre_elim hw hx
      refine ⟨0, fs, ⟨by omega, (hspIff fs).mp hspD, fun l hl => by rw [h0i] at hl; exact nomatch hl⟩, ?_⟩
      simp only [hDinj fs, hw, ↓reduceIte, injW_pos hw]

private theorem mkPisAV_sort_nonempty :
    ∀ (ab : List (Nat × Nat × AnnotTerm)) (w : Nat) (ρ : Nat → V),
      ∃ f : V, f ∈ˢ interp V ρ (mkPisAV ab (.sort w))
  | [], w, _ => ⟨empty, empty_mem_univ w⟩
  | (u, v, A) :: ab, w, ρ => by
    simp only [mkPisAV, interp_pi, piR]
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte]
      have hall : ∀ a, a ∈ˢ interp V ρ A →
          ∃ y, y ∈ˢ interp V (cons a ρ) (mkPisAV ab (.sort w)) :=
        fun a _ => mkPisAV_sort_nonempty ab w (cons a ρ)
      exact ⟨pt, mem_truthVal.mpr ⟨hall, rfl⟩⟩
    · simp only [hv, ↓reduceIte]
      classical
      exact ⟨lamR 1 (interp V ρ A) (fun a => Classical.choose (mkPisAV_sort_nonempty ab w (cons a ρ))),
        lamR_mem fun a _ => Classical.choose_spec (mkPisAV_sort_nonempty ab w (cons a ρ))⟩

private theorem piSet_eq_inv {A₁ A₂ : V} {B₁ B₂ : V → V}
    (hne₁ : ∀ a, a ∈ˢ A₁ → ∃ y, y ∈ˢ B₁ a)
    (hne₂ : ∀ a, a ∈ˢ A₂ → ∃ y, y ∈ˢ B₂ a)
    (heq : piSet A₁ B₁ = piSet A₂ B₂) :
    A₁ = A₂ ∧ ∀ a, a ∈ˢ A₁ → B₁ a = B₂ a := by
  classical
  let g₁ : V := lamR 1 A₁ fun a => if h : a ∈ˢ A₁ then Classical.choose (hne₁ a h) else empty
  have hg₁ : g₁ ∈ˢ piSet A₁ B₁ := lamR_mem fun a ha => by
    simp only [ha, ↓reduceDIte]
    exact Classical.choose_spec (hne₁ a ha)
  have hg₁' : g₁ ∈ˢ piSet A₂ B₂ := heq ▸ hg₁
  have hAeq : A₁ = A₂ := by
    refine ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨y, hy, _⟩ := (mem_piSet.mp hg₁).2 a ha
      obtain ⟨a', ha', y', _, hpair⟩ := mem_sigmaPairs.mp ((mem_piSet.mp hg₁').1 _ hy)
      obtain ⟨rfl, _⟩ := kpair_inj hpair
      exact ha'
    · obtain ⟨y, hy, _⟩ := (mem_piSet.mp hg₁').2 a ha
      obtain ⟨a', ha', y', _, hpair⟩ := mem_sigmaPairs.mp ((mem_piSet.mp hg₁).1 _ hy)
      obtain ⟨rfl, _⟩ := kpair_inj hpair
      exact ha'
  refine ⟨hAeq, fun a ha => ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · let hfun : V := lamR 1 A₁ fun x =>
      if x = a then y else if hx : x ∈ˢ A₁ then Classical.choose (hne₁ x hx) else empty
    have hh : hfun ∈ˢ piSet A₁ B₁ := lamR_mem fun x hx => by
      by_cases hxa : x = a
      · subst hxa; simpa using hy
      · simp only [hxa, ↓reduceIte, hx, ↓reduceDIte]
        exact Classical.choose_spec (hne₁ x hx)
    have hh' : hfun ∈ˢ piSet A₂ B₂ := heq ▸ hh
    have happ : SetTheory.app hfun a = y := by
      rw [app_lamR_pos (by decide) ha]; simp
    rw [← happ]
    exact app_mem_of_mem_piSet hh' (hAeq ▸ ha)
  · let hfun : V := lamR 1 A₂ fun x =>
      if x = a then y else if hx : x ∈ˢ A₂ then Classical.choose (hne₂ x hx) else empty
    have hh : hfun ∈ˢ piSet A₂ B₂ := lamR_mem fun x hx => by
      by_cases hxa : x = a
      · subst hxa; simpa using hy
      · simp only [hxa, ↓reduceIte, hx, ↓reduceDIte]
        exact Classical.choose_spec (hne₂ x hx)
    have hh' : hfun ∈ˢ piSet A₁ B₁ := heq.symm ▸ hh
    have happ : SetTheory.app hfun a = y := by
      rw [app_lamR_pos (by decide) (hAeq ▸ ha)]; simp
    rw [← happ]
    exact app_mem_of_mem_piSet hh' ha

private theorem spineFit_iff_of_mkPisAV_sort_eq :
    ∀ {ab₁ ab₂ : List (Nat × Nat × AnnotTerm)} {w₁ w₂ : Nat} {ρ : Nat → V},
      ab₁.length = ab₂.length →
      (∀ d ∈ ab₁, d.2.1 ≠ 0) →
      (∀ d ∈ ab₂, d.2.1 ≠ 0) →
      interp V ρ (mkPisAV ab₁ (.sort w₁)) = interp V ρ (mkPisAV ab₂ (.sort w₂)) →
      ∀ vs : List V, SpineFit ρ (ab₁.map (·.2.2)) vs ↔ SpineFit ρ (ab₂.map (·.2.2)) vs
  | [], [], _, _, _, _, _, _, _, _ => Iff.rfl
  | [], _ :: _, _, _, _, hl, _, _, _, _ | _ :: _, [], _, _, _, hl, _, _, _, _ => by simp at hl
  | (u₁, v₁, A₁) :: ab₁, (u₂, v₂, A₂) :: ab₂, w₁, w₂, ρ, hlen, hp1, hp2, heq, vs => by
    have hv1 : v₁ ≠ 0 := hp1 _ (.head _)
    have hv2 : v₂ ≠ 0 := hp2 _ (.head _)
    simp only [mkPisAV, interp_pi, piR, hv1, hv2, ↓reduceIte] at heq
    obtain ⟨hAeq, hBeq⟩ := piSet_eq_inv
      (fun a _ => mkPisAV_sort_nonempty ab₁ w₁ (cons a ρ))
      (fun a _ => mkPisAV_sort_nonempty ab₂ w₂ (cons a ρ)) heq
    cases vs with
    | nil => simp [SpineFit]
    | cons v vs =>
      simp only [List.map_cons, SpineFit, hAeq]
      exact and_congr_right fun hv =>
        spineFit_iff_of_mkPisAV_sort_eq (by simpa using hlen)
          (fun d hd => hp1 d (.tail _ hd)) (fun d hd => hp2 d (.tail _ hd))
          (hBeq v (hAeq ▸ hv)) vs

end FibreIdentity

/-! ## Section 4: `TowerEntryLaw` for every uniform projection table -/

section TowerLaws

variable {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}

private theorem constsBound_cons_fresh {env : Env md} {c₀ : ConstantInfo md}
    (hfr : env.find? c₀.name = none) :
    ∀ {e : Expr md}, ConstsBound env e → ConstsBound ⟨c₀ :: env.consts⟩ e
  | .bvar _, _ => constsBound_bvar
  | .sort _, _ => constsBound_sort
  | .lit _, _ => constsBound_lit
  | .fvar _ _, h => constsBound_fvar.mpr (constsBound_cons_fresh hfr (constsBound_fvar.mp h))
  | .const _ _, h => by
    rw [constsBound_const] at h ⊢
    obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp h
    rw [Ix.Kernel.Env.find?_cons_of_fresh hfr hf]; rfl
  | .app _ _, h =>
    have h' := constsBound_app.mp h
    constsBound_app.mpr ⟨constsBound_cons_fresh hfr h'.1, constsBound_cons_fresh hfr h'.2⟩
  | .lam _ _ _, h =>
    have h' := constsBound_lam.mp h
    constsBound_lam.mpr ⟨constsBound_cons_fresh hfr h'.1, constsBound_cons_fresh hfr h'.2⟩
  | .forallE _ _ _, h =>
    have h' := constsBound_forallE.mp h
    constsBound_forallE.mpr ⟨constsBound_cons_fresh hfr h'.1, constsBound_cons_fresh hfr h'.2⟩
  | .letE _ _ _ _, h =>
    have h' := constsBound_letE.mp h
    constsBound_letE.mpr ⟨constsBound_cons_fresh hfr h'.1, constsBound_cons_fresh hfr h'.2.1,
      constsBound_cons_fresh hfr h'.2.2⟩
  | .proj _ _ _, h =>
    constsBound_proj.mpr (constsBound_cons_fresh hfr (constsBound_proj.mp h))

private theorem denoteMeta_consTables_mono :
    ∀ {env : Env md} {ac : Key md → (LevelParam → Nat) → AnnotTerm}
      {ts : List (ProjTable md)} {ψ : LevelParam → Nat} {d : Nat} {e : Expr md} {ea : AnnotTerm},
      (∀ t ∈ ts, env.find? (ConstantInfo.projInfo t).name = none) →
      ((ts.map fun t => (ConstantInfo.projInfo t).name).Nodup) →
      ConstsBound env e →
      (∀ t ∈ ts, ∀ j, Expr.NoProjAt t.structName j e) →
      denoteMeta ac env ψ d e = some ea →
      denoteMeta (acvalWithList ac (ts.map fun t => ((ConstantInfo.projInfo t).name, fun _ => .sort 0)))
        (consInfos env (ts.map ConstantInfo.projInfo)) ψ d e = some ea
  | _, _, [], _, _, _, _, _, _, _, _, hden => hden
  | env, ac, t :: rest, ψ, d, e, ea, hfr, hnd, hcb, hnp, hden => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr0 : env.find? (ConstantInfo.projInfo t).name = none := hfr t (.head _)
    have hcross0 : ConsCrossAt (.projInfo t) e := fun t' heq j => by
      obtain rfl := ConstantInfo.projInfo.inj heq
      exact hnp t (.head _) j
    have hden0 := denoteMeta_cons_mono (A := fun _ => .sort 0) hfr0 hcross0 ψ d hcb hden
    have hcb0 : ConstsBound ⟨.projInfo t :: env.consts⟩ e := constsBound_cons_fresh hfr0 hcb
    exact denoteMeta_consTables_mono
      (env := ⟨.projInfo t :: env.consts⟩)
      (ac := acvalWith ac (ConstantInfo.projInfo t).name (fun _ => .sort 0))
      (ts := rest)
      (fun t' ht' => by
        rw [Ix.Kernel.Env.find?_cons]
        split
        · next heq =>
          exact absurd (by show (ConstantInfo.projInfo t).name ∈ _; rw [heq]; exact List.mem_map_of_mem ht') hnd.1
        · exact hfr t' (.tail _ ht'))
      hnd.2 hcb0 (fun t' ht' => hnp t' (.tail _ ht')) hden0

private theorem find?_consTables_of_ne {env : Env md} :
    ∀ {ts : List (ProjTable md)} {k : Key md},
      (∀ t ∈ ts, (ConstantInfo.projInfo t).name ≠ k) →
      (consInfos env (ts.map ConstantInfo.projInfo)).find? k = env.find? k
  | [], _, _ => rfl
  | t :: rest, k, hne => by
    simp only [List.map_cons, consInfos]
    rw [find?_consTables_of_ne (fun t' ht' => hne t' (.tail _ ht')), Ix.Kernel.Env.find?_cons]
    split
    · next heq => exact absurd heq (hne t (.head _))
    · rfl

private theorem blockFieldSortsJ_weaken {env env' : Env md} (hext : EnvExt env env')
    {isProp : Bool} {s : Level} {nP n : Nat} {fvs idxArgs : List (Expr md)}
    {sorts : List Level} {sub : Bool}
    (h : BlockFieldSortsJ (rulesJW (md := md)).toJudgements env isProp s nP fvs idxArgs n sorts sub) :
    BlockFieldSortsJ (rulesJW (md := md)).toJudgements env' isProp s nP fvs idxArgs n sorts sub := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hs, hinf, hsort, hle, hsub⟩ := h.2 i hi
  exact ⟨fv, ty, u, hfv, hs, judgementsWeaken_rulesJ.infer hext hinf,
    judgementsWeaken_rulesJ.sort hext hsort, hle, hsub⟩

private theorem structDomsJ_weaken {env env' : Env md} (hext : EnvExt env env')
    {off n : Nat} {fvs doms : List (Expr md)}
    (h : StructDomsJ (rulesJW (md := md)).toJudgements env off fvs doms n) :
    StructDomsJ (rulesJW (md := md)).toJudgements env' off fvs doms n :=
  fun i hi =>
    let ⟨a, b, ha, hb, hd⟩ := h i hi
    ⟨a, b, ha, hb, Ix.Kernel.Rules.DefEq.weaken hext hd⟩

private theorem sharedStructDomsJ_weaken {env env' : Env md} (hext : EnvExt env env')
    {n : Nat} {fvs tfvs : List (Expr md)}
    (h : SharedStructDomsJ (rulesJW (md := md)).toJudgements env fvs tfvs n) :
    SharedStructDomsJ (rulesJW (md := md)).toJudgements env' fvs tfvs n :=
  fun i hi =>
    let ⟨a, b, a', ha, hb, heq, hd, hleaves⟩ := h i hi
    ⟨a, b, a', ha, hb, heq, Ix.Kernel.Rules.DefEq.weaken hext hd, hleaves⟩

private theorem tupW_nil (u : Nat) : tupW (V := V) u [] = pt := by
  unfold tupW; split <;> rfl

/-- Helper for `towerEntryLaw_uniform`: extracts field universe bounds (`hsorts`),
`FieldsOkB`, and `FieldsValid` from `BlockFieldSortsJ` at `envR`. -/
private theorem towerEntryLaw_fieldsProps
    {envR : Env md} (u₃ : EnvModelU V μ envR)
    {spec : UniformBlockSpec md} {c0 : UniformCtorSpec md} {sorts : List Level}
    {cq xq : List (Expr md) × Expr md}
    (hisp : spec.isProp = (Level.isEquiv spec.resSort .zero == some true))
    (hCf : c0.cv.type.hasFvar = false) (hCb : c0.cv.type.looseBVarsBounded 0 = true)
    (hopCq : openPisAtFvars spec.nP c0.cv.type 0 = some cq)
    (hopXq : openPisAtFvars c0.nF cq.2 spec.nP = some xq)
    (hbfsR : BlockFieldSortsJ (rulesJW (md := md)).toJudgements envR
      spec.isProp spec.resSort spec.nP xq.1 (xq.2.getAppArgs.drop spec.nP) c0.nF sorts false)
    {ψ : LevelParam → Nat} {ds : List (Nat × Nat × AnnotTerm)} {bodyC : AnnotTerm}
    (hta : denoteMeta u₃.mp.base2.acval envR ψ 0 c0.cv.type = some (mkPisAV ds bodyC))
    (hlenDs : ds.length = spec.nP + c0.nF)
    (hwdC : ∀ ρ : Nat → V, WellDenotedV V ρ (mkPisAV ds bodyC)) :
    (∀ ρ : Nat → V, Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ →
      ∀ j, j < c0.nF → ∀ as : List V,
        SpineFit ρ (((ds.drop spec.nP).map (·.2.2)).take j) as →
        WellDenotedV V (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).getD j default) ∧
        interp V (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).getD j default) ∈ˢ
          (univ ((sorts.getD j .zero).eval ψ) : V)) ∧
    (∀ ρ : Nat → V, Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ →
      FieldsOkB (spec.resSort.eval ψ) ρ ((ds.drop spec.nP).map (·.2.2)) ∧
      FieldsValid ρ ((ds.drop spec.nP).map (·.2.2))) := by
  have hS3 : SortClaimJ (rulesJW (md := md)).toJudgements u₃.mp.base2 ψ :=
    sortClaim_rulesJ_of u₃.mp ψ
  have hopAll := openPisAtFvars_add spec.nP hopCq (by rw [Nat.zero_add]; exact hopXq)
  have hlenCq : cq.1.length = spec.nP := openPisAtFvars_length _ hopCq
  have hO := opened_of_peel hopAll hCf hCb hta hlenDs hwdC
  have hrow : ∀ ρ : Nat → V, Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ →
      ∀ j, j < c0.nF → ∀ as : List V,
        SpineFit ρ (((ds.drop spec.nP).map (·.2.2)).take j) as →
        WellDenotedV V (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).getD j default) ∧
        interp V (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).getD j default) ∈ˢ
          (univ ((sorts.getD j .zero).eval ψ) : V) := by
    intro ρ hsat j hj as hsp
    obtain ⟨fv, ty, uLvl, hfv, hsu, hinf, hsort, _, _⟩ := hbfsR.2 j hj
    have hgetAll : (cq.1 ++ xq.1)[spec.nP + j]? = some fv := by
      rw [List.getElem?_append_right (by omega), hlenCq, Nat.add_sub_cancel_left]
      exact hfv
    obtain ⟨_, hW, hB, hL_fv, hleaves⟩ := hO.var (spec.nP + j) fv hgetAll
    have hC_fv0 := hO.ctx (show spec.nP + j ≤ spec.nP + c0.nF by omega) hW hleaves
    have hdropEq : ((ds.map (·.2.2)).reverse).drop (spec.nP + c0.nF - (spec.nP + j)) =
        ((ds.take (spec.nP + j)).map (·.2.2)).reverse := by
      rw [List.drop_reverse, List.length_map, hlenDs, List.map_take]
      congr 2; omega
    rw [hdropEq] at hC_fv0
    have hqread := hO.doms (spec.nP + j) fv hgetAll
    have hgetRev : ((ds.map (·.2.2)).reverse).getD (spec.nP + c0.nF - 1 - (spec.nP + j)) default =
        ((ds.drop spec.nP).map (·.2.2)).getD j default := by
      have hlenM : (ds.map (·.2.2)).length = spec.nP + c0.nF := by simp [hlenDs]
      rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega),
        List.getElem?_map, hlenM, show spec.nP + c0.nF - 1 - (spec.nP + c0.nF - 1 - (spec.nP + j)) =
          spec.nP + j by omega,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
    rw [hgetRev] at hqread
    have hsatAll : Sat V ((ds.take (spec.nP + j)).map (·.2.2)).reverse (consList as ρ) := by
      have hspEq : ds.take (spec.nP + j) = ds.take spec.nP ++ (ds.drop spec.nP).take j := by
        rw [List.take_add]
      rw [hspEq, List.map_append, List.reverse_append]
      exact sat_of_spineFit hsat (by simpa [List.map_take] using hsp)
    have hsr := sortRowJ hS3 hinf hsort hW hB hL_fv hC_fv0 hqread (consList as ρ) hsatAll
    have hsj : sorts.getD j .zero = uLvl := by rw [List.getD_eq_getElem?_getD, hsu]; rfl
    rw [hsj]
    exact hsr
  refine ⟨hrow, fun ρ hsat => ?_⟩
  have hdown : ∀ (rem k : Nat), k + rem = c0.nF →
      ∀ as : List V, SpineFit ρ (((ds.drop spec.nP).map (·.2.2)).take k) as →
      FieldsOkB (spec.resSort.eval ψ) (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).drop k) ∧
      FieldsValid (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).drop k) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk as _
      have hlenF : ((ds.drop spec.nP).map (·.2.2)).length = c0.nF := by simp [hlenDs]
      rw [List.drop_of_length_le (by omega)]
      exact ⟨trivial, trivial⟩
    | succ rem ih =>
      intro k hk as hsp
      have hkLt : k < ((ds.drop spec.nP).map (·.2.2)).length := by simp [hlenDs]; omega
      rw [List.drop_eq_getElem_cons hkLt]
      have hget : ((ds.drop spec.nP).map (·.2.2))[k] = ((ds.drop spec.nP).map (·.2.2)).getD k default :=
        (getD_eq_of_lt hkLt).symm
      rw [hget]
      obtain ⟨hwd, hmemU⟩ := hrow ρ hsat k (by omega) as hsp
      have hstep : ∀ a, a ∈ˢ interp V (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).getD k default) →
          FieldsOkB (spec.resSort.eval ψ) (cons a (consList as ρ))
            (((ds.drop spec.nP).map (·.2.2)).drop (k + 1)) ∧
          FieldsValid (cons a (consList as ρ))
            (((ds.drop spec.nP).map (·.2.2)).drop (k + 1)) := by
        intro a ha
        have hcons : cons a (consList as ρ) = consList (as ++ [a]) ρ := by
          rw [consList_append]; rfl
        rw [hcons]
        refine ih (k + 1) (by omega) (as ++ [a]) ?_
        rw [List.take_succ, List.getElem?_eq_getElem hkLt, Option.toList_some]
        exact hsp.append ⟨hget ▸ ha, trivial⟩
      refine ⟨⟨hwd.1, fun hw => ?_, fun a ha => (hstep a ha).1⟩,
        ⟨hwd.2, fun a ha => (hstep a ha).2⟩⟩
      have hispF : spec.isProp = false := by
        cases hp : spec.isProp with
        | false => rfl
        | true =>
          exfalso; apply hw
          have hEq := hisp; rw [hp] at hEq
          exact Level.isEquiv_sound (beq_iff_eq.mp hEq.symm) ψ
      obtain ⟨_, _, uLvl, _, hsu, _, _, hle, _⟩ := hbfsR.2 k (by omega)
      have hsj : sorts.getD k .zero = uLvl := by rw [List.getD_eq_getElem?_getD, hsu]; rfl
      rw [hsj] at hmemU
      exact univ_mono (hle hispF ψ) _ hmemU
  simpa using hdown c0.nF 0 (Nat.zero_add _) [] trivial

/-- Helper for `towerEntryLaw_uniform`: equates `Sat V (D.params ψ).reverse ρ`
with `Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ` (supporting both direct
and alias formers). -/
private theorem towerEntryLaw_parIff
    {env env₂ envR : Env md} {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (u₃ : EnvModelU V μ envR) {D : LfpDatum V md}
    (hL : LfpClause u₃.mp.base2.acval D) (hR : LfpReads u₃.mp.base2.acval envR D)
    (hCR : LfpCtorReads u₃.mp.base2.acval envR D)
    {m : Nat} {mem : UniformMemberSpec md} {c0 : UniformCtorSpec md}
    {synM : Expr md} {cq tq : List (Expr md) × Expr md}
    {bsT : List (Expr md × BinderMeta)} {sT : Level}
    (hm : spec.members[m]? = some mem) (hmLt : m < spec.members.length) (hmDk : m < D.k)
    (hDmem : D.member m = mem.cv.name) (hDctor0 : D.ctorName m 0 = c0.cv.name)
    (hDnctors : D.nctors m = 1) (hDparamsLen : ∀ ψ, (D.params ψ).length = spec.nP)
    (hfT_R : envR.find? mem.cv.name = some (.indInfo mem.cv mem.caps))
    (hfC_R : envR.find? c0.cv.name = some (.ctorInfo c0.cv spec.nP c0.nF))
    (hTf : mem.cv.type.hasFvar = false) (hTb : mem.cv.type.looseBVarsBounded 0 = true)
    (hCf : c0.cv.type.hasFvar = false) (hCb : c0.cv.type.looseBVarsBounded 0 = true)
    (hnIdx0 : mem.nIdx = 0) (hsynM : w.memberSynTys[m]? = some synM)
    (hstripT' : mem.cv.type.stripPis spec.nP = some (bsT, .sort sT))
    (hopCq : openPisAtFvars spec.nP c0.cv.type 0 = some cq)
    (hopTq : openPisAtFvars spec.nP synM 0 = some tq)
    (hdomsR : StructDomsJ (rulesJW (md := md)).toJudgements envR 0 cq.1
      (tq.1.map Expr.fvarTypeD) spec.nP ∨
      SharedStructDomsJ (rulesJW (md := md)).toJudgements envR cq.1 tq.1 spec.nP)
    (hExt0R : EnvExt env envR)
    {ψ : LevelParam → Nat} {ds : List (Nat × Nat × AnnotTerm)} {bodyC : AnnotTerm}
    (hta : denoteMeta u₃.mp.base2.acval envR ψ 0 c0.cv.type = some (mkPisAV ds bodyC))
    (hlenDs : ds.length = spec.nP + c0.nF)
    (h0i : D.ids m ψ = []) :
    ∀ ρ : Nat → V, Sat V (D.params ψ).reverse ρ ↔ Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ := by
  have hJ3 : JudgeSound (rulesJW (md := md)).toJudgements u₃.mp.base2 := judgeSound_rulesJ_of u₃.mp
  intro ρ
  constructor
  · intro hsat
    obtain ⟨cvC', nPc', nF', hfC', _, _, hpar, _⟩ := hCR.2 m hmDk 0 (by omega)
    rw [hDctor0, hfC_R] at hfC'
    obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hfC')
    exact hpar ψ ds bodyC hta (by omega) ρ hsat
  · intro hsat
    obtain ⟨cvT', capsT', hfT', hRψ⟩ := hR m hmDk
    rw [hDmem, hfT_R] at hfT'
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfT')
    obtain ⟨taT, abT, htaT, _, habTmap, habTpos, habTstrip⟩ := hRψ ψ
    have htaTEq : taT = mkPisAV abT (.sort (D.w ψ)) := habTstrip spec.nP bsT sT hstripT'
    rw [htaTEq] at htaT
    have habTmap' : abT.map (·.2.2) = D.pars m ψ := by rw [habTmap, h0i, List.append_nil]
    obtain ⟨mem0, synTy0, _, _, _, _, hm0, hsyn0, _, _, hsynDisj, hstripSyn, _, _, _, _⟩ :=
      h.formers_ok m hmLt
    rw [hm] at hm0; obtain rfl := Option.some.inj hm0
    rw [hsynM] at hsyn0; obtain rfl := Option.some.inj hsyn0
    have hwdT := u₃.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hfT_R) ψ _ htaT
    have hsynRead : ∃ abS wS,
        denoteMeta u₃.mp.base2.acval envR ψ 0 synM = some (mkPisAV abS (.sort wS)) ∧
        abS.length = spec.nP ∧
        (∀ d ∈ abS, d.2.1 ≠ 0) ∧
        synM.hasFvar = false ∧ synM.looseBVarsBounded 0 = true ∧
        (∀ ρ' : Nat → V, WellDenotedV V ρ' (mkPisAV abS (.sort wS))) ∧
        (∀ ρ' : Nat → V, interp V ρ' (mkPisAV abT (.sort (D.w ψ))) =
          interp V ρ' (mkPisAV abS (.sort wS))) := by
      rcases hsynDisj with heq | ⟨_, _, synRaw, hsynRun, hdefeq⟩
      · subst heq
        have habTlen : abT.length = spec.nP := by
          have := congrArg List.length habTmap'
          rw [List.length_map, hL.parsLen m hmDk ψ, hDparamsLen ψ] at this
          exact this
        exact ⟨abT, D.w ψ, htaT, habTlen, habTpos, hTf, hTb, hwdT, fun _ => rfl⟩
      · obtain ⟨_, _, _, _, hslb0, hsfv0, hann0, _, _, stS, vS, hinfS0, hsortS0⟩ := hsynRun
        obtain ⟨hsfv, hslb⟩ := (judgeFrames_rulesJ env).annot_syntax hann0 hsfv0 hslb0
        have hinfS := judgementsWeaken_rulesJ.infer hExt0R hinfS0
        have hsortS := judgementsWeaken_rulesJ.sort hExt0R hsortS0
        have hwsS : Expr.WScoped 0 synM := Expr.WScoped.of_not_hasFvar hsfv
        have hLS := Expr.LeavesBounded.of_not_hasFvar hsfv
        obtain ⟨taS, htaS⟩ := hJ3.accepted ψ hinfS hwsS hslb hLS
        obtain ⟨_, _, hokS, _, _⟩ := inferRowJ hJ3 hinfS hwsS hslb hLS
          (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hsfv)) htaS
        obtain ⟨bsS, sS, hstripS⟩ : ∃ bsS sS, synM.stripPis spec.nP = some (bsS, .sort sS) :=
          ⟨_, _, by simpa [hnIdx0] using hstripSyn⟩
        obtain ⟨abS, bS, hstS, hbodyS, hlenAbS, _⟩ := denoteMeta_openPis spec.nP hopTq htaS
        obtain ⟨heqS, _⟩ := stripPisAV_eq_mkPis hstS
        have htq2 : tq.2 = .sort sS := by
          have go : ∀ (k d : Nat) (e : Expr md) (bs : List (Expr md × BinderMeta)) (s : Level)
              (fvs : List (Expr md)) (r : Expr md),
              e.stripPis k = some (bs, .sort s) → openPisAtFvars k e d = some (fvs, r) → r = .sort s := by
            intro k
            induction k with
            | zero =>
              intro d e bs s fvs r hst hop
              cases e <;> simp [Expr.stripPis] at hst
              obtain ⟨rfl, rfl⟩ := hst; simp [openPisAtFvars] at hop; exact hop.2.symm
            | succ k ihk =>
              intro d e bs s fvs r hst hop
              cases e with
              | forallE dom b mb =>
                simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
                obtain ⟨⟨bs0, r0⟩, hb, heq'⟩ := hst
                cases heq'
                simp only [openPisAtFvars] at hop
                split at hop
                · rename_i fvs' r' hop'
                  simp only [Option.some.injEq, Prod.mk.injEq] at hop
                  obtain ⟨_, rfl⟩ := hop
                  obtain ⟨bs1, hb1⟩ := stripPis_instantiate1 (a := .fvar d dom) (k := 0) hb
                  exact ihk (d + 1) _ bs1 s fvs' r' hb1 hop'
                · exact nomatch hop
              | _ => simp [Expr.stripPis] at hst
          exact go spec.nP 0 synM bsS sS tq.1 tq.2 hstripS hopTq
        rw [htq2, denoteMeta_sort, Option.some.injEq] at hbodyS
        subst hbodyS; rw [heqS] at htaS hokS hstS
        have hbitsS : ∀ d ∈ abS, d.2.1 ≠ 0 := by
          obtain ⟨tbS, vbS, hinfB, hsortB, _, hpiB⟩ := piBitsJ judgeInv_rulesJ spec.nP hopTq hinfS hsortS
          rw [htq2] at hinfB
          have htbSort : tbS = .sort (.succ sS) := by cases hinfB; rfl
          rw [htbSort] at hsortB
          have hvbEq := judgeInv_rulesJ.sort_sort hsortB
          intro d hd
          have hiffB := stripPisAV_bits spec.nP (hpiB ψ) htaS hstS d hd
          rw [hvbEq] at hiffB
          intro h0
          have hsucc0 := hiffB.mp h0
          simp [Level.eval] at hsucc0
        have hdeR := Ix.Kernel.Rules.DefEq.weaken hExt0R hdefeq
        have heqInterp := defEqRowJ hJ3 hdeR (Expr.WScoped.of_not_hasFvar hTf) hTb
          (Expr.LeavesBounded.of_not_hasFvar hTf) hwsS hslb hLS
          (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hTf))
          (CtxOk.nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hsfv))
          htaT htaS (fun ρ' _ => hwdT ρ') (fun ρ' _ => hokS ρ' (Sat_nil V ρ'))
        exact ⟨abS, sS.eval ψ, htaS, hlenAbS, hbitsS, hsfv, hslb,
          fun ρ' => hokS ρ' (Sat_nil V ρ'), fun ρ' => heqInterp ρ' (Sat_nil V ρ')⟩
    obtain ⟨abS, wS, htaS, hlenAbS, hbitsS, hsfv, hslb, hwdS, hInterpEq⟩ := hsynRead
    have hwdC := u₃.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hfC_R) ψ _ hta
    have htaTake : denoteMeta u₃.mp.base2.acval envR ψ 0 c0.cv.type =
        some (mkPisAV (ds.take spec.nP) (mkPisAV (ds.drop spec.nP) bodyC)) := by
      rw [← mkPisAV_append, List.take_append_drop]; exact hta
    have hwdTake : ∀ ρ' : Nat → V,
        WellDenotedV V ρ' (mkPisAV (ds.take spec.nP) (mkPisAV (ds.drop spec.nP) bodyC)) := by
      rw [← mkPisAV_append, List.take_append_drop]; exact hwdC
    have hOC := opened_of_peel hopCq hCf hCb htaTake (by simp [hlenDs]) hwdTake
    have hOS := opened_of_peel hopTq hsfv hslb htaS hlenAbS hwdS
    have hsatS : Sat V (abS.map (·.2.2)).reverse ρ := by
      rcases hdomsR with hdomsR | hsh
      · have hspCtoS : ∀ k (_hk : k ≤ spec.nP),
          (∀ ρ' : Nat → V, Sat V ((ds.take k).map (·.2.2)).reverse ρ' →
            Sat V ((abS.take k).map (·.2.2)).reverse ρ') ∧
          (∀ p (hp : p < k) (ρ' : Nat → V), Sat V ((ds.take p).map (·.2.2)).reverse ρ' →
            interp V ρ' (ds[p]'(by omega)).2.2 = interp V ρ' (abS[p]'(by omega)).2.2) := by
          intro k
          induction k with
          | zero => intro _; exact ⟨fun ρ' _ => Sat_nil V ρ', fun _ hp => nomatch hp⟩
          | succ k ih =>
            intro hk
            obtain ⟨ihSat, ihEq⟩ := ih (by omega)
            have hstepEq : ∀ (ρ' : Nat → V), Sat V ((ds.take k).map (·.2.2)).reverse ρ' →
                interp V ρ' (ds[k]'(by omega)).2.2 = interp V ρ' (abS[k]'(by omega)).2.2 := by
              intro ρ' hsatk
              obtain ⟨a, b, ha, hb, hde⟩ := hdomsR k (by omega)
              have hb' : ∃ fvS, tq.1[k]? = some fvS ∧ fvS.fvarTypeD = b := by
                rw [List.getElem?_map] at hb
                cases hq : tq.1[k]? with
                | none => rw [hq] at hb; exact nomatch hb
                | some fvS => rw [hq] at hb; exact ⟨fvS, rfl, Option.some.inj hb⟩
              obtain ⟨fvS, hfvS, rfl⟩ := hb'
              obtain ⟨_, hWC, hBC, hLC, hleavesC⟩ := hOC.var k a ha
              obtain ⟨_, hWS, hBS, hLS, hleavesS⟩ := hOS.var k fvS hfvS
              have hCC0 := hOC.ctx (show k ≤ spec.nP by omega) hWC hleavesC
              have hCS0 := hOS.ctx (show k ≤ spec.nP by omega) hWS hleavesS
              have hdropC : (((ds.take spec.nP).map (·.2.2)).reverse).drop (spec.nP - k) =
                  ((ds.take k).map (·.2.2)).reverse := by
                rw [List.drop_reverse, List.length_map, List.length_take, Nat.min_eq_left (by omega),
                  ← List.map_take, List.take_take, show min (spec.nP - (spec.nP - k)) spec.nP = k by omega]
              have hdropS : ((abS.map (·.2.2)).reverse).drop (spec.nP - k) =
                  ((abS.take k).map (·.2.2)).reverse := by
                rw [List.drop_reverse, List.length_map, hlenAbS, List.map_take]
                congr 2; omega
              rw [hdropC] at hCC0
              rw [hdropS] at hCS0
              have hCS' : CtxOk u₃.mp.base2 ψ k ((ds.take k).map (·.2.2)).reverse fvS.fvarTypeD := by
                refine ⟨by simp [Nat.min_eq_left (show k ≤ ds.length by omega)], fun l hl => ?_⟩
                obtain ⟨hl1, hfb, tya, AaS, htya, hgetS, hintS, hwdl⟩ := hCS0.2 l hl
                have hgetS' : AaS = (abS[l.1]'(by omega)).2.2 := by
                  rw [List.getElem?_reverse (by simp [Nat.min_eq_left (show k ≤ abS.length by omega)]; omega),
                    List.length_map, List.length_take, Nat.min_eq_left (show k ≤ abS.length by omega),
                    List.getElem?_map, List.getElem?_take_of_lt (by omega),
                    show k - 1 - (k - 1 - l.1) = l.1 by omega,
                    List.getElem?_eq_getElem (by omega)] at hgetS
                  exact (Option.some.inj hgetS).symm
                have hgetC : ((ds.take k).map (·.2.2)).reverse[k - 1 - l.1]? =
                    some (ds[l.1]'(by omega)).2.2 := by
                  rw [List.getElem?_reverse (by simp [Nat.min_eq_left (show k ≤ ds.length by omega)]; omega),
                    List.length_map, List.length_take, Nat.min_eq_left (show k ≤ ds.length by omega),
                    List.getElem?_map, List.getElem?_take_of_lt (by omega),
                    show k - 1 - (k - 1 - l.1) = l.1 by omega,
                    List.getElem?_eq_getElem (by omega)]
                  rfl
                refine ⟨hl1, hfb, tya, (ds[l.1]'(by omega)).2.2, htya, hgetC, fun σ hsatσ => ?_,
                  fun σ hsatσ => hwdl σ (ihSat σ hsatσ)⟩
                rw [hintS σ (ihSat σ hsatσ), hgetS']
                have hsatDrop : Sat V ((ds.take l.1).map (·.2.2)).reverse
                    (fun j => σ (j + (k - 1 - l.1) + 1)) := by
                  have hsd := Sat_drop hsatσ (k - 1 - l.1 + 1)
                  have hdropL : ((ds.take k).map (·.2.2)).reverse.drop (k - 1 - l.1 + 1) =
                      ((ds.take l.1).map (·.2.2)).reverse := by
                    rw [List.drop_reverse, List.length_map, List.length_take,
                      Nat.min_eq_left (show k ≤ ds.length by omega), ← List.map_take, List.take_take,
                      show min (k - (k - 1 - l.1 + 1)) k = l.1 by omega]
                  rw [hdropL] at hsd
                  simpa [Nat.add_assoc] using hsd
                exact (ihEq l.1 hl1 _ hsatDrop).symm
              have hreadC := hOC.doms k a ha
              have hreadS := hOS.doms k fvS hfvS
              have hgetC : (((ds.take spec.nP).map (·.2.2)).reverse).getD (spec.nP - 1 - k) default =
                  (ds[k]'(by omega)).2.2 := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_reverse (by simp [Nat.min_eq_left (show spec.nP ≤ ds.length by omega)]; omega),
                  List.length_map, List.length_take, Nat.min_eq_left (show spec.nP ≤ ds.length by omega),
                  List.getElem?_map, List.getElem?_take_of_lt (by omega),
                  show spec.nP - 1 - (spec.nP - 1 - k) = k by omega,
                  List.getElem?_eq_getElem (by omega)]
                rfl
              have hgetS : ((abS.map (·.2.2)).reverse).getD (spec.nP - 1 - k) default =
                  (abS[k]'(by omega)).2.2 := by
                conv =>
                  lhs
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_reverse (by simp [hlenAbS]; omega),
                    List.length_map, hlenAbS, List.getElem?_map,
                    show spec.nP - 1 - (spec.nP - 1 - k) = k by omega,
                    List.getElem?_eq_getElem (by omega)]
                rfl
              rw [hgetC] at hreadC
              rw [hgetS] at hreadS
              have hokC : ∀ σ, Sat V ((ds.take k).map (·.2.2)).reverse σ →
                  WellDenotedV V σ (ds[k]'(by omega)).2.2 := fun σ hσ => by
                have := hOC.okΓ k (by omega) σ (by rwa [hdropC])
                rwa [hgetC] at this
              have hokS' : ∀ σ, Sat V ((ds.take k).map (·.2.2)).reverse σ →
                  WellDenotedV V σ (abS[k]'(by omega)).2.2 := fun σ hσ => by
                have := hOS.okΓ k (by omega) σ (by rw [hdropS]; exact ihSat σ hσ)
                rwa [hgetS] at this
              rw [Nat.zero_add] at hde
              exact defEqRowJ hJ3 hde hWC hBC hLC hWS hBS hLS hCC0 hCS' hreadC hreadS hokC hokS' ρ' hsatk
            refine ⟨fun ρ' hs' => ?_, fun p hp ρ' hs' => ?_⟩
            · have htkC : ds.take (k + 1) = ds.take k ++ [ds[k]'(by omega)] := by
                rw [List.take_succ, List.getElem?_eq_getElem (by omega), Option.toList_some]
              have htkS : abS.take (k + 1) = abS.take k ++ [abS[k]'(by omega)] := by
                rw [List.take_succ, List.getElem?_eq_getElem (by omega), Option.toList_some]
              rw [htkC, List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
                List.singleton_append] at hs'
              rw [htkS, List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
                List.singleton_append]
              have htailC := Sat_tail hs'
              have htailS := ihSat _ htailC
              have h0C : ρ' 0 ∈ˢ interp V (fun j => ρ' (j + 1)) (ds[k]'(by omega)).2.2 := by
                have := hs' 0 _ rfl; simpa using this
              have hcons : cons (ρ' 0) (fun j => ρ' (j + 1)) = ρ' := by funext x; cases x <;> rfl
              have hsOut := Sat_cons V htailS (by rwa [← hstepEq _ htailC])
              rwa [hcons] at hsOut
            · by_cases hlt : p < k
              · exact ihEq p hlt ρ' hs'
              · have hpeq : p = k := by omega
                subst hpeq
                exact hstepEq ρ' hs'
        have h1 := (hspCtoS spec.nP (Nat.le_refl _)).1 ρ hsat
        rwa [show abS.take spec.nP = abS from List.take_of_length_le (by omega)] at h1
      · have hpf := paramFramesShared hJ3 hOS (nF := 0) (by simpa only [Nat.add_zero] using hOC) hsh
        have h1 := (hpf spec.nP (Nat.le_refl _)).1 ρ
        simp only [Nat.add_zero, Nat.sub_self, List.drop_zero] at h1
        exact h1.mp hsat
    have hspS := spineFit_frameIdx_of_sat (Ds := abS.map (·.2.2)) hsatS
    have habTlen : abT.length = spec.nP := by
      have := congrArg List.length habTmap'
      rw [List.length_map, hL.parsLen m hmDk ψ, hDparamsLen ψ] at this
      exact this
    have hspT : SpineFit (shiftE (abS.map (·.2.2)).length 0 ρ) (abT.map (·.2.2))
        (Ix.Kernel.Semantics.frameIdx (abS.map (·.2.2)).length ρ) :=
      (spineFit_iff_of_mkPisAV_sort_eq (by omega) habTpos hbitsS (hInterpEq _) _).mpr hspS
    have hsatT : Sat V (D.pars m ψ).reverse ρ := by
      rw [← habTmap']
      have h1 := sat_of_spineFit (Sat_nil V (shiftE (abS.map (·.2.2)).length 0 ρ)) hspT
      rw [List.append_nil, consList_frameIdx] at h1
      exact h1
    exact hL.parsSatInv m hmDk ψ ρ hsatT

private theorem towerEntryLaw_uniform
    {env env₂ : Env md} {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (_u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (u₃ : EnvModelU V μ (envAfterRecs spec env))
    {D : LfpDatum V md}
    (hDin : D ∈ u₃.lfpBlocks)
    (hDnames : D.names = spec.memberNames)
    (hDinj : ∀ ψ c j fs, D.inj ψ c j fs =
      injW (D.w ψ) j (if D.w ψ = 0 then pt else mkTower (fs ++ [pt])))
    {pre suf : List (ProjTable md)} {tbl : ProjTable md}
    (hsplit : spec.tables = pre ++ tbl :: suf)
    (hnpAll : ∀ t ∈ spec.tables, ∀ j, NoProjEnv (envAfterRecs spec env) t.structName j)
    {m₂ : EnvModel V ⟨.projInfo tbl :: (consInfos (envAfterRecs spec env) (pre.map ConstantInfo.projInfo)).consts⟩}
    (hac : m₂.acval = acvalWith
      (acvalWithList u₃.mp.base2.acval (pre.map fun t => ((ConstantInfo.projInfo t).name, fun _ => .sort 0)))
      (ConstantInfo.projInfo tbl).name (fun _ => .sort 0))
    (φ : LevelParam → Nat) {i : Nat} (hi : i < tbl.numFields) :
    TowerEntryLaw m₂ φ tbl.structName i (tbl.entry i) := by
  have htblMem : tbl ∈ spec.tables := by rw [hsplit]; simp
  have hpreSub : ∀ t ∈ pre, t ∈ spec.tables := fun t ht => by rw [hsplit]; exact List.mem_append_left _ ht
  have hptSub : ∀ t ∈ pre ++ [tbl], t ∈ spec.tables := fun t ht => by
    rcases List.mem_append.mp ht with h1 | h2
    · exact hpreSub t h1
    · rw [List.mem_singleton] at h2; subst h2; exact htblMem
  obtain ⟨⟨m, mem, c0, sorts, hm, hmemName, hnIdx0, hctors0, htlps, htnP, htctor, htnF,
      htsort, htoff, hsortsAt, hbodies, hguards⟩,
      hbodSz, _, _, hheadO5⟩ := h.tables_ok tbl htblMem
  obtain ⟨hHeadRecs, hO5⟩ := hheadO5 i hi
  have hmLt : m < spec.members.length := (List.getElem?_eq_some_iff.mp hm).1
  have hmemIn : mem ∈ spec.members := List.mem_of_getElem? hm
  obtain ⟨hL, hSt, hR, hCR⟩ := u₃.lfp_ok D hDin
  have hOwn := u₃.lfpCover.own D hDin
  have hDk : D.k = spec.members.length := by
    rw [← hSt.1, hDnames, UniformBlockSpec.memberNames, List.length_map]
  have hmDk : m < D.k := by omega
  have hDmem : D.member m = tbl.structName := by
    unfold LfpDatum.member
    rw [hDnames, UniformBlockSpec.memberNames, List.getD_eq_getElem?_getD, List.getElem?_map, hm]
    simpa using hmemName
  -- Environments and `EnvExt` helpers
  let envR := envAfterRecs spec env
  let envPre := consInfos envR (pre.map ConstantInfo.projInfo)
  let envNow : Env md := ⟨.projInfo tbl :: envPre.consts⟩
  have henvNowEq : envNow = consInfos envR ((pre ++ [tbl]).map ConstantInfo.projInfo) := by
    simp only [envNow, envPre, List.map_append, List.map_singleton, consInfos_append, consInfos]
  have hacEq : m₂.acval = acvalWithList u₃.mp.base2.acval
      ((pre ++ [tbl]).map fun t => ((ConstantInfo.projInfo t).name, fun _ => .sort 0)) := by
    rw [hac]
    have go : ∀ (xs : List (Key md × ((LevelParam → Nat) → AnnotTerm)))
        (k : Key md) (A : (LevelParam → Nat) → AnnotTerm)
        (base : Key md → (LevelParam → Nat) → AnnotTerm),
        acvalWith (acvalWithList base xs) k A = acvalWithList base (xs ++ [(k, A)]) := by
      intro xs
      induction xs with
      | nil => intros; rfl
      | cons x xs ih => intro k A base; exact ih k A (acvalWith base x.1 x.2)
    rw [List.map_append, List.map_singleton]
    exact go _ _ _ _
  have hndBlock := h.names_nodup
  have htblsNodup : (spec.tables.map fun t => (ConstantInfo.projInfo t).name).Nodup := by
    unfold blockInfos at hndBlock
    rw [List.map_append, List.nodup_append] at hndBlock
    simpa [List.map_map, Function.comp_def] using hndBlock.2.1
  have hptNodup : ((pre ++ [tbl]).map fun t => (ConstantInfo.projInfo t).name).Nodup := by
    rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at htblsNodup
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨htblsNodup.1, by simp, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy
    exact htblsNodup.2.2 x hx _ List.mem_cons_self
  have htblFreshR : ∀ t ∈ spec.tables, envR.find? (ConstantInfo.projInfo t).name = none := by
    intro t ht
    have hfrEnv : env.find? (ConstantInfo.projInfo t).name = none :=
      h.names_fresh (.projInfo t) (by simp only [blockInfos, List.mem_append]; exact Or.inr (List.mem_map_of_mem ht))
    unfold envR envAfterRecs consRecs envAfterCtors envAfterFormers
    rw [← consInfos_append, ← consInfos_append, ← List.append_assoc]
    refine consInfos_find?_fresh env _ _ hfrEnv fun c hc heq => ?_
    unfold blockInfos at hndBlock
    rw [List.map_append, List.nodup_append] at hndBlock
    exact hndBlock.2.2 c.name (List.mem_map_of_mem hc) (ConstantInfo.projInfo t).name
      (List.mem_map_of_mem (f := ConstantInfo.name) (List.mem_map_of_mem ht)) heq
  have hneTable : ∀ k, (∃ c ∈
      (spec.members.map UniformBlockSpec.memberInfo ++
       spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) ++
       spec.recs.map UniformBlockSpec.recInfo), c.name = k) →
      ∀ t ∈ pre ++ [tbl], (ConstantInfo.projInfo t).name ≠ k := by
    intro k ⟨c, hc, hck⟩ t ht heq
    unfold blockInfos at hndBlock
    rw [List.map_append, List.nodup_append] at hndBlock
    exact hndBlock.2.2 c.name (List.mem_map_of_mem hc) (ConstantInfo.projInfo t).name
      (List.mem_map_of_mem (f := ConstantInfo.name) (List.mem_map_of_mem (hptSub t ht)))
      (hck.trans heq.symm)
  have hneMember : ∀ mm, mm < D.k → ∀ t ∈ pre ++ [tbl], (ConstantInfo.projInfo t).name ≠ D.member mm := by
    intro mm hmm
    refine hneTable (D.member mm) ?_
    have hmmS : mm < spec.members.length := by omega
    refine ⟨UniformBlockSpec.memberInfo spec.members[mm],
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hmmS))), ?_⟩
    unfold LfpDatum.member UniformBlockSpec.memberInfo
    rw [hDnames, UniformBlockSpec.memberNames, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hmmS]; rfl
  -- Lookup of `mem` and `c0` in `envR` and `envNow`
  have hfT_R : envR.find? tbl.structName = some (.indInfo mem.cv mem.caps) := by
    unfold envR envAfterRecs consRecs envAfterCtors envAfterFormers
    rw [← consInfos_append, ← consInfos_append, ← List.append_assoc, ← hmemName]
    have hndPre : ((spec.members.map UniformBlockSpec.memberInfo ++
        spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) ++
        spec.recs.map UniformBlockSpec.recInfo).map ConstantInfo.name).Nodup := by
      unfold blockInfos at hndBlock
      rw [List.map_append, List.nodup_append] at hndBlock
      exact hndBlock.1
    exact consInfos_find?_mem env _ hndPre (UniformBlockSpec.memberInfo mem)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hmemIn)))
  have hc0InFlat : (m, 0, c0) ∈ spec.flatCtors := by
    unfold UniformBlockSpec.flatCtors
    rw [List.mem_flatten]
    refine ⟨mem.ctors.mapIdx fun j c => (m, j, c), ?_, ?_⟩
    · rw [List.mem_mapIdx]
      exact ⟨m, hmLt, by rw [(List.getElem_of_getElem? hm).2]⟩
    · rw [hctors0]; simp
  have hfC_R : envR.find? c0.cv.name = some (.ctorInfo c0.cv spec.nP c0.nF) := by
    unfold envR envAfterRecs consRecs envAfterCtors envAfterFormers
    rw [← consInfos_append, ← consInfos_append, ← List.append_assoc]
    have hndPre : ((spec.members.map UniformBlockSpec.memberInfo ++
        spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) ++
        spec.recs.map UniformBlockSpec.recInfo).map ConstantInfo.name).Nodup := by
      unfold blockInfos at hndBlock
      rw [List.map_append, List.nodup_append] at hndBlock
      exact hndBlock.1
    exact consInfos_find?_mem env _ hndPre (UniformBlockSpec.ctorInfo spec.nP c0)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) hc0InFlat)))
  have hneC0 : ∀ t ∈ pre ++ [tbl], (ConstantInfo.projInfo t).name ≠ c0.cv.name :=
    hneTable c0.cv.name ⟨UniformBlockSpec.ctorInfo spec.nP c0,
      List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (f := fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) hc0InFlat)), rfl⟩
  have hfT_Now : envNow.find? tbl.structName = some (.indInfo mem.cv mem.caps) := by
    rw [henvNowEq, find?_consTables_of_ne (fun t ht => hDmem ▸ hneMember m hmDk t ht)]
    exact hfT_R
  have hfC_Now : envNow.find? c0.cv.name = some (.ctorInfo c0.cv spec.nP c0.nF) := by
    rw [henvNowEq, find?_consTables_of_ne hneC0]
    exact hfC_R
  have hacT : ∀ ψ, m₂.acval tbl.structName ψ = u₃.mp.base2.acval tbl.structName ψ := fun ψ => by
    rw [hacEq]
    exact congrFun (acvalWithList_ne u₃.mp.base2.acval _ fun p hp => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      exact hDmem ▸ hneMember m hmDk t ht) ψ
  have hacC : ∀ ψ, m₂.acval c0.cv.name ψ = u₃.mp.base2.acval c0.cv.name ψ := fun ψ => by
    rw [hacEq]
    exact congrFun (acvalWithList_ne u₃.mp.base2.acval _ fun p hp => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      exact hneC0 t ht) ψ
  -- `D`'s constructor count, name, and parameter count at `m`
  obtain ⟨hcapAll, hcapNP, hcapCtors, _, hcapEta⟩ := h.members_caps_ok mem hmemIn
  obtain ⟨hDncLen, hDncGet, hDparLen⟩ := hOwn.capsCtors m hmDk mem.cv mem.caps (hDmem.symm ▸ hfT_R)
  have hDnctors : D.nctors m = 1 := by
    rw [← hDncLen, hcapCtors, hctors0]; rfl
  have hDctor0 : D.ctorName m 0 = c0.cv.name := by
    have h0 := hDncGet 0 (by omega)
    rw [hcapCtors, hctors0] at h0
    exact h0.symm
  have hDparamsLen : ∀ ψ, (D.params ψ).length = spec.nP := fun ψ => by
    rw [hDparLen ψ, hcapNP]
  have hmemLps : mem.cv.levelParams = spec.lps := h.member_lps mem hmemIn
  have hc0Lps : c0.cv.levelParams = spec.lps := h.ctor_lps (m, 0, c0) hc0InFlat
  -- Extract `stripPis` of `mem.cv.type` and `c0.cv.type` from `hHeadRecs`
  obtain ⟨_, _, _, ⟨cvT0, caps0, hfT0, _, bsT, sT, hstripT, hsTeq⟩,
      ⟨cvC0, hfC0, _, bsC, hstripC_res⟩, _⟩ := hHeadRecs
  have hfT0' : envR.find? tbl.structName = some (.indInfo cvT0 caps0) := by
    simpa [ProjTable.entry] using hfT0
  rw [hfT_R] at hfT0'
  obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfT0')
  have hfC0' : envR.find? c0.cv.name = some (.ctorInfo cvC0 tbl.numParams tbl.numFields) := by
    simpa [ProjTable.entry, htctor] using hfC0
  rw [hfC_R] at hfC0'
  obtain ⟨rfl, _, _⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hfC0')
  have hstripT' : mem.cv.type.stripPis spec.nP = some (bsT, .sort sT) := by
    simpa [ProjTable.entry, htnP] using hstripT
  have hstripC : c0.cv.type.stripPis (spec.nP + c0.nF) = some (bsC,
      Expr.mkAppN (.const tbl.structName (spec.lps.map .param))
        ((List.range spec.nP).map fun k => .bvar (c0.nF + spec.nP - 1 - k))) := by
    simpa [ProjTable.entry, htnP, htnF, htlps] using hstripC_res
  -- `D.w` and `D.ids m` at every level instantiation `Level.substFn φ spec.lps us`
  have hDwIds : ∀ us : List Level, us.length = spec.lps.length →
      let ψ := Level.substFn φ spec.lps us
      D.w ψ = Level.eval ψ spec.resSort ∧ D.ids m ψ = [] := by
    intro us hus
    dsimp only
    obtain ⟨bs1, hsp1⟩ := stripPis_instantiateLevelParams (lps := spec.lps) (us := us) hstripT'
    have hsp1' : (mem.cv.type.instantiateLevelParams spec.lps us).stripPis ((uNestPhs (md := md) spec.nP).length + 0) =
        some (bs1, .sort (Level.subst spec.lps us sT)) := by
      simpa [uNestPhs] using hsp1
    have hinstEx : ∃ instTy, uInstPisWith (uNestPhs spec.nP) (mem.cv.type.instantiateLevelParams spec.lps us) = some instTy := by
      have go : ∀ (args : List (Expr md)) (e : Expr md) (bs : List (Expr md × BinderMeta)) (r : Expr md),
          e.stripPis args.length = some (bs, r) → ∃ res, uInstPisWith args e = some res := by
        intro args
        induction args with
        | nil => intro e _ _ _; exact ⟨e, rfl⟩
        | cons a as ih =>
          intro e bs r hsp
          cases e with
          | forallE _ b _ =>
            simp only [List.length_cons, Expr.stripPis, Option.map_eq_some_iff] at hsp
            obtain ⟨⟨bs0, r0⟩, hb, _⟩ := hsp
            have hinst1 : ∃ bs1 r1, (b.instantiate1 a 0).stripPis as.length = some (bs1, r1) := by
              have go2 : ∀ (k : Nat) (e0 : Expr md) (lvl : Nat) (bs2 : List (Expr md × BinderMeta)) (r2 : Expr md),
                  e0.stripPis k = some (bs2, r2) →
                  ∃ bs3 r3, (e0.instantiate1 a lvl).stripPis k = some (bs3, r3) := by
                intro k
                induction k with
                | zero => intro e0 lvl _ _ _; exact ⟨[], e0.instantiate1 a lvl, rfl⟩
                | succ k ihk =>
                  intro e0 lvl bs2 r2 h2
                  cases e0 with
                  | forallE t0 b0 m0 =>
                    simp only [Expr.stripPis, Option.map_eq_some_iff] at h2
                    obtain ⟨⟨bs4, r4⟩, hb4, _⟩ := h2
                    obtain ⟨bs3, r3, h3⟩ := ihk b0 (lvl + 1) bs4 r4 hb4
                    exact ⟨(t0.instantiate1 a lvl, m0) :: bs3, r3, by simp [Expr.instantiate1, Expr.stripPis, h3]⟩
                  | _ => simp [Expr.stripPis] at h2
              exact go2 as.length b 0 bs0 r0 hb
            obtain ⟨bs1, r1, hb1⟩ := hinst1
            exact ih (b.instantiate1 a 0) bs1 r1 hb1
          | _ => simp [Expr.stripPis] at hsp
      exact go (uNestPhs spec.nP) _ bs1 _ (by simpa using hsp1')
    obtain ⟨instTy, hinstTy⟩ := hinstEx
    obtain ⟨ibs, hsp0⟩ := stripPis_uInstPisWith hsp1' hinstTy
    have hfs := (hOwn.formerSort m hmDk mem.cv mem.caps (hDmem.symm ▸ hfT_R)
      spec.lps us (uNestPhs spec.nP) instTy 0 ibs (Level.subst spec.lps us sT)
      hmemLps.symm hus (by simp [uNestPhs, hcapNP]) hinstTy hsp0).2 φ
    refine ⟨?_, List.eq_nil_of_length_eq_zero hfs.2.symm⟩
    have h1 := hfs.1.symm
    rw [Level.eval_subst] at h1
    rw [h1, hsTeq]
    simp [ProjTable.entry, htsort]
  -- Extract `ctors_ok` data for `(m, 0)` (constructor `c0`)
  obtain ⟨mem', synM, ss', hm', hsynM, hss', hssLen, hctorsM⟩ := h.ctors_ok m hmLt
  rw [hm] at hm'; obtain rfl := Option.some.inj hm'
  rw [hsortsAt] at hss'; obtain rfl := Option.some.inj hss'
  obtain ⟨c0', sorts', _, _, cq, tq, xq, _, _, hc0', hs0', hrunC0, _, _, hopCq, hopTq, hdomsP,
      hopXq, hxFn, hxTake, hxLen, _, _, hbfs, _, _, _, _, _, _, _⟩ := hctorsM 0 (by rw [hctors0]; simp)
  rw [hctors0] at hc0'; simp only [List.getElem?_cons_zero, Option.some.injEq] at hc0'
  subst hc0'
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hs0'
  subst hs0'
  -- `EnvExt` from `env` and `envAfterFormers` to `envR`
  have hExt0R : EnvExt env envR := by
    unfold envR envAfterRecs consRecs envAfterCtors envAfterFormers
    rw [← consInfos_append, ← consInfos_append, ← List.append_assoc]
    refine consInfos_envExt env _ (fun c hc => h.names_fresh c ?_)
      (fun c hc _ _ _ hT' => h.names_noOldTables c ?_ hT')
    · unfold blockInfos; exact List.mem_append_left _ hc
    · unfold blockInfos; exact List.mem_append_left _ hc
  have hExt1R : EnvExt (envAfterFormers spec env) envR := by
    unfold envR envAfterRecs consRecs envAfterCtors
    rw [← consInfos_append]
    refine consInfos_envExt (envAfterFormers spec env) _ (fun c hc => ?_) (fun c hc T' cv' caps' hT' => ?_)
    · have hfr0 : env.find? c.name = none := h.names_fresh c (by
        simp only [blockInfos, List.mem_append]
        rcases List.mem_append.mp hc with h1 | h2
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inl (Or.inr h2))
      refine consInfos_find?_fresh env _ _ hfr0 fun c' hc' heq => ?_
      unfold blockInfos at hndBlock
      rw [List.map_append, List.map_append, List.map_append, List.nodup_append] at hndBlock
      have hnd1 := hndBlock.1
      rw [List.nodup_append] at hnd1
      rcases List.mem_append.mp hc with h1 | h2
      · have hnd2 := hnd1.1
        rw [List.nodup_append] at hnd2
        exact hnd2.2.2 c'.name (List.mem_map_of_mem hc') c.name (List.mem_map_of_mem h1) heq
      · exact hnd1.2.2 c'.name (List.mem_append_left _ (List.mem_map_of_mem hc'))
          c.name (List.mem_map_of_mem h2) heq
    · rw [envAfterFormers, consInfos_eq_append] at hT'
      have hfCases : (∃ mem' ∈ spec.members, mem'.cv.name = T') ∨ env.find? T' = some (.indInfo cv' caps') := by
        cases h0 : env.find? T' with
        | some ci =>
          have h1 := (consInfos_envExt env (spec.members.map UniformBlockSpec.memberInfo)
            (fun x hx => h.names_fresh x (by simp only [blockInfos, List.mem_append]; exact Or.inl (Or.inl (Or.inl hx))))
            (fun x hx _ _ _ h' => h.names_noOldTables x (by simp only [blockInfos, List.mem_append]; exact Or.inl (Or.inl (Or.inl hx))) h')).find h0
          rw [consInfos_eq_append] at h1
          rw [h1] at hT'
          exact Or.inr hT'
        | none =>
          left
          have hfindMem := Ix.Kernel.Semantics.Env.find?_mem hT'
          rcases List.mem_append.mp hfindMem with h1 | h2
          · obtain ⟨mem', hmem', hEq⟩ := List.mem_map.mp (List.mem_reverse.mp h1)
            obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj hEq
            exact ⟨mem', hmem', Ix.Kernel.Semantics.Env.find?_name hT'⟩
          · exfalso
            have hfindNe : ∀ (cs : List (ConstantInfo md)) (c0' : ConstantInfo md),
                c0' ∈ cs → (⟨cs⟩ : Env md).find? c0'.name ≠ none := by
              intro cs c0' hc0'
              induction cs with
              | nil => exact nomatch hc0'
              | cons a rest ih =>
                rw [Ix.Kernel.Env.find?_cons]
                rcases List.mem_cons.mp hc0' with rfl | hc0''
                · simp
                · split
                  · simp
                  · exact ih hc0''
            have hnm := Ix.Kernel.Semantics.Env.find?_name hT'
            exact hfindNe env.consts _ h2 (by simpa [hnm] using h0)
      rcases hfCases with ⟨mem', hmem', rfl⟩ | hfEnv
      · intro heq
        have hpsC : c.name.isProjFnShape = false := by
          rcases List.mem_append.mp hc with h1 | h2
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
            unfold UniformBlockSpec.flatCtors at he
            rw [List.mem_flatten] at he
            obtain ⟨l, hl, hel⟩ := he
            obtain ⟨m', hm', rfl⟩ := List.mem_mapIdx.mp hl
            obtain ⟨j', hj', heqE⟩ := List.mem_mapIdx.mp hel
            obtain ⟨_, _, _, hm'', _, _, _, hcs⟩ := h.ctors_ok m' hm'
            rw [List.getElem?_eq_getElem hm'] at hm''; obtain rfl := Option.some.inj hm''
            obtain ⟨cS, _, _, _, _, _, _, _, _, hcS, _, hrunS, _⟩ := hcs j' hj'
            rw [List.getElem?_eq_getElem hj'] at hcS; obtain rfl := Option.some.inj hcS
            rw [← heqE]; exact hrunS.2.2.1
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h2
            rcases h.recs_ok with ⟨hnil, _⟩ | ⟨_, _, hrw⟩
            · rw [hnil] at hr; exact nomatch hr
            · exact hrw.recs_notProjShape r hr
        have hpt := projTableName_isProjFnShape mem'.cv.name
        rw [heq, hpt] at hpsC; exact nomatch hpsC
      · exact h.names_noOldTables c (by
          simp only [blockInfos, List.mem_append]
          rcases List.mem_append.mp hc with h1 | h2
          · exact Or.inl (Or.inl (Or.inr h1))
          · exact Or.inl (Or.inr h2)) hfEnv
  -- Constructor type scoping and crossing
  obtain ⟨hCf, _, hCresR, hCb, _⟩ := u₃.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfC_R)
  simp only [ConstantInfo.toConstantVal] at hCf hCresR hCb
  obtain ⟨hTf, _, hTresR, hTb, _⟩ := u₃.mp.base2.wf _ (Ix.Kernel.Semantics.Env.find?_mem hfT_R)
  simp only [ConstantInfo.toConstantVal] at hTf hTresR hTb
  have hcbC : ConstsBound envR c0.cv.type := constsBound_of_constsResolve _ hCresR
  have hcbT : ConstsBound envR mem.cv.type := constsBound_of_constsResolve _ hTresR
  have hnpC : ∀ t ∈ pre ++ [tbl], ∀ j, Expr.NoProjAt t.structName j c0.cv.type :=
    fun t ht j => (hnpAll t (hptSub t ht) j).type _ (Ix.Kernel.Semantics.Env.find?_mem hfC_R)
  have hnpT : ∀ t ∈ pre ++ [tbl], ∀ j, Expr.NoProjAt t.structName j mem.cv.type :=
    fun t ht j => (hnpAll t (hptSub t ht) j).type _ (Ix.Kernel.Semantics.Env.find?_mem hfT_R)
  -- `c0.cv.type` reads to `mkPisAV (ds ψ) (bodyC ψ)` at every `ψ`
  have hCDreadR : ∀ ψ, ∃ ds bodyC,
      denoteMeta u₃.mp.base2.acval envR ψ 0 c0.cv.type = some (mkPisAV ds bodyC) ∧
      ds.length = spec.nP + c0.nF ∧
      DomsBelow 0 ds ∧
      (∀ ρ, WellDenotedV V ρ (mkPisAV ds bodyC)) := by
    intro ψ
    obtain ⟨ta, hta⟩ := u₃.mp.type_reads _ (Ix.Kernel.Semantics.Env.find?_mem hfC_R) ψ
    have hwdTa := u₃.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hfC_R) ψ ta hta
    have hopAll := openPisAtFvars_add spec.nP hopCq (by rw [Nat.zero_add]; exact hopXq)
    obtain ⟨ds, bodyC, hstA, _, hlenDs, _⟩ := denoteMeta_openPis (spec.nP + c0.nF) hopAll hta
    obtain ⟨heqTa, _⟩ := stripPisAV_eq_mkPis hstA
    rw [heqTa] at hta hwdTa
    have hcl := denote_closed u₃.mp.base2.cval_closed hCf hCb
      (denoteMeta_erase u₃.mp.base2.acval_erase 0 _ hta)
    exact ⟨ds, bodyC, hta, hlenDs, (bvarsBelow_mkPisAV_inv hcl).1, hwdTa⟩
  -- `BlockFieldSortsJ` weakened to `envR` gives `FieldsOkB`, `FieldsValid`, and `hsorts`
  have hbfsR := blockFieldSortsJ_weaken hExt1R hbfs
  have hdomsR := hdomsP.elim (fun h' => Or.inl (structDomsJ_weaken hExt1R h'))
    (fun h' => Or.inr (sharedStructDomsJ_weaken hExt1R h'))
  have hFieldsProps : ∀ (ψ : LevelParam → Nat) (ds : List (Nat × Nat × AnnotTerm)) (bodyC : AnnotTerm),
      denoteMeta u₃.mp.base2.acval envR ψ 0 c0.cv.type = some (mkPisAV ds bodyC) →
      ds.length = spec.nP + c0.nF →
      (∀ ρ : Nat → V, Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ →
        ∀ j, j < c0.nF → ∀ as : List V,
          SpineFit ρ (((ds.drop spec.nP).map (·.2.2)).take j) as →
          WellDenotedV V (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).getD j default) ∧
          interp V (consList as ρ) (((ds.drop spec.nP).map (·.2.2)).getD j default) ∈ˢ
            (univ ((sorts.getD j .zero).eval ψ) : V)) ∧
      (∀ ρ : Nat → V, Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ →
        FieldsOkB (spec.resSort.eval ψ) ρ ((ds.drop spec.nP).map (·.2.2)) ∧
        FieldsValid ρ ((ds.drop spec.nP).map (·.2.2))) :=
    fun ψ ds bodyC hta hlenDs =>
      towerEntryLaw_fieldsProps u₃ h.isProp_ok hCf hCb hopCq hopXq hbfsR hta hlenDs
        (u₃.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hfC_R) ψ _ hta)
  have hParIff : ∀ (ψ : LevelParam → Nat) (ds : List (Nat × Nat × AnnotTerm)) (bodyC : AnnotTerm),
      denoteMeta u₃.mp.base2.acval envR ψ 0 c0.cv.type = some (mkPisAV ds bodyC) →
      ds.length = spec.nP + c0.nF →
      D.ids m ψ = [] →
      ∀ ρ : Nat → V, Sat V (D.params ψ).reverse ρ ↔ Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ :=
    fun ψ ds bodyC hta hlenDs h0i =>
      towerEntryLaw_parIff h u₃ hL hR hCR hm hmLt hmDk (hDmem.trans hmemName.symm) hDctor0
        hDnctors hDparamsLen (hmemName.symm ▸ hfT_R) hfC_R hTf hTb hCf hCb hnIdx0 hsynM
        hstripT' hopCq hopTq hdomsR hExt0R hta hlenDs h0i
  -- Guard semantics and unused-field invariance (identical to `FixStageTable`)
  have hguardSem : ∀ k, k < c0.nF → ∀ ψ : LevelParam → Nat,
      ((Ix.Kernel.structProjGuards c0.cv.type spec.nP c0.nF sorts).getD k .zero).eval ψ = 0 →
      (sorts.getD k .zero).eval ψ = 0 ∧
      ∀ j, j < k → Ix.Kernel.structUsedLater c0.cv.type spec.nP j = true →
        (sorts.getD j .zero).eval ψ = 0 := by
    intro k hk ψ h0
    rw [Ix.Kernel.structProjGuards_getD _ _ _ _ hk,
      eval_foldl_max_if_zero_iff ψ (Ix.Kernel.structUsedLater c0.cv.type spec.nP)
        (fun j => sorts.getD j .zero)] at h0
    exact ⟨h0.1, fun j hj hu => h0.2 j (List.mem_range.mpr hj) hu⟩
  have hstripC_isSome : (c0.cv.type.stripPis (spec.nP + c0.nF)).isSome = true := by
    rw [hstripC]; rfl
  obtain ⟨fvsA, oA, hopAll⟩ := openPisAtFvars_of_stripPis_isSome (spec.nP + c0.nF) 0 hstripC_isSome
  have hlenA : fvsA.length = spec.nP + c0.nF := openPisAtFvars_length _ hopAll
  have hfree : ∀ (ψ : LevelParam → Nat) (ds : List (Nat × Nat × AnnotTerm)) (bodyC : AnnotTerm),
      denoteMeta u₃.mp.base2.acval envR ψ 0 c0.cv.type = some (mkPisAV ds bodyC) →
      ds.length = spec.nP + c0.nF →
      ∀ (k : Nat), k < c0.nF → ∀ (j : Nat), j < k →
        Ix.Kernel.structUsedLater c0.cv.type spec.nP j = false →
        ∃ X : AnnotTerm, ((ds.drop spec.nP).map (·.2.2)).getD k default = X.liftN 1 (k - 1 - j) := by
    intro ψ ds bodyC hta hlenDs k hk j hj hun
    have hsome : (c0.cv.type.stripPis (spec.nP + j + 1)).isSome = true :=
      Ix.Kernel.stripPis_isSome_of_le (by omega) hstripC_isSome
    obtain ⟨⟨bs, rest⟩, hst⟩ := Option.isSome_iff_exists.mp hsome
    have hrest : rest.hasLooseBVar 0 = false := by
      unfold Ix.Kernel.structUsedLater at hun
      rw [hst] at hun
      have hun' : rest.hasLooseBVarB 0 = false := hun
      rw [Ix.Kernel.Expr.hasLooseBVarB_eq] at hun'
      exact hun'
    obtain ⟨hleavesK, _⟩ := openPisAtFvars_leaf_free (spec.nP + c0.nF) (spec.nP + j) hopAll (by omega)
      hst hrest (fun l hl => by
        rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hCf] at hl; exact nomatch hl)
    obtain ⟨ds', _, hstA, _, _, hbind⟩ := denoteMeta_openPis (spec.nP + c0.nF) hopAll hta
    have hdsEq : ds' = ds := by
      have h2 := stripPisAV_mkPisAV ds bodyC
      rw [hlenDs] at h2
      exact (Prod.mk.inj (Option.some.inj (hstA.symm.trans h2))).1
    obtain ⟨x, hx⟩ : ∃ x, fvsA[spec.nP + k]? = some x :=
      ⟨fvsA[spec.nP + k]'(by rw [hlenA]; omega), List.getElem?_eq_getElem (by rw [hlenA]; omega)⟩
    obtain ⟨q, hq, _, hqread⟩ := hbind (spec.nP + k) x hx
    rw [hdsEq] at hq
    have hW : Expr.WScoped (0 + (spec.nP + k)) (Expr.fvarTypeD x) :=
      openPisAtFvars_typeWScoped (spec.nP + c0.nF) hopAll (Expr.WScoped.of_not_hasFvar hCf) _ x hx
    have hleaf : ∀ l ∈ (Expr.fvarTypeD x).fvarLeaves, l.1 ≠ spec.nP + j := by
      intro l hl
      have hsub : l ∈ x.fvarLeaves := by
        cases x with
        | fvar _ _ => simp only [Expr.fvarLeaves, Expr.fvarTypeD] at hl ⊢; exact List.mem_cons_of_mem _ hl
        | _ => exact hl
      simpa using hleavesK (spec.nP + k) (by omega) x hx l hsub
    obtain ⟨X, hX⟩ := denoteMeta_liftN_of_leaf_free u₃.mp.base2 (0 + (spec.nP + k)) (Expr.fvarTypeD x) hW
      (q := spec.nP + j) (by omega) hleaf hqread
    refine ⟨X, ?_⟩
    have hFk : ((ds.drop spec.nP).map (·.2.2)).getD k default = q.2.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop, hq]; rfl
    rw [hFk, hX, show 0 + (spec.nP + k) - 1 - (spec.nP + j) = k - 1 - j from by omega]
  -- Constructor binder bits for `hctor0` (in Clause C)
  have hCtorBits : ∀ ψ, PiBitsOpen ψ (Level.eval ψ spec.resSort = 0) (spec.nP + c0.nF) 0 c0.cv.type := by
    have hopCAll := openPisAtFvars_add spec.nP hopCq (by rw [Nat.zero_add]; exact hopXq)
    obtain ⟨_, _, _, _, _, _, _, _, _, st0, v0, hinf0, hsort0⟩ := hrunC0
    obtain ⟨tb, vb, hib, hensb, _, hbits⟩ := piBitsJ judgeInv_rulesJ (spec.nP + c0.nF) hopCAll hinf0 hsort0
    rw [Nat.zero_add] at hib hensb
    have hshape : xq.2 = Expr.mkAppN (.const mem.cv.name (spec.lps.map .param)) cq.1 := by
      conv => lhs; rw [← Expr.mkAppN_getApp xq.2]
      rw [hxFn, ← hxTake, List.take_of_length_le (by omega)]
    rw [hshape] at hib
    have hfT_1 : (envAfterFormers spec env).find? mem.cv.name = some (.indInfo mem.cv mem.caps) := by
      have hndF : ((spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name).Nodup := by
        unfold blockInfos at hndBlock
        rw [List.map_append, List.map_append, List.map_append, List.nodup_append] at hndBlock
        have h1 := hndBlock.1; rw [List.nodup_append] at h1
        have h2 := h1.1; rw [List.nodup_append] at h2
        exact h2.1
      exact consInfos_find?_mem env _ hndF (UniformBlockSpec.memberInfo mem) (List.mem_map_of_mem hmemIn)
    have hstripI : ((ConstantInfo.indInfo mem.cv mem.caps).toConstantVal.type.instantiateLevelParams
        (ConstantInfo.indInfo mem.cv mem.caps).toConstantVal.levelParams (spec.lps.map .param)).stripPis
        cq.1.length = some (bsT, .sort sT) := by
      rw [show (ConstantInfo.indInfo mem.cv mem.caps).toConstantVal = mem.cv from rfl,
        hmemLps, Expr.instantiateLevelParams_self, openPisAtFvars_length _ hopCq]
      exact hstripT'
    obtain rfl := judgeInv_rulesJ.infer_spine_sort hib hfT_1 hstripI
    have hvb := judgeInv_rulesJ.sort_sort hensb
    intro ψ
    have hb := hbits ψ
    rw [hvb, show Level.eval ψ sT = Level.eval ψ spec.resSort from by
      have := hsTeq ψ; simpa [ProjTable.entry, htsort] using this] at hb
    exact hb
  -- `tbl.entry i` head fields and η record
  have hi' : i < c0.nF := by rwa [htnF] at hi
  obtain ⟨cds, bodyB, mbB, hcf⟩ := Ix.Kernel.structProjBody_open hbodies hstripC_isSome hCb hi'
  have hPrevNow : ∀ j, j < c0.nF →
      ∃ entry, envNow.findProj? tbl.structName j = some entry ∧ entry.off = 1 := by
    intro j hj
    have hfTbl : envNow.find? (Ix.Kernel.projTableName tbl.structName) = some (.projInfo tbl) :=
      Ix.Kernel.Env.find?_cons_self _ _
    exact ⟨tbl.entry j, Ix.Kernel.Env.findProj?_of_table hfTbl (by rwa [htnF]), htoff⟩
  -- Assemble `TowerEntryLaw`
  refine ⟨rfl, rfl, hi, ⟨mem.cv, mem.caps, hfT_Now, hmemLps.trans htlps.symm, fun heta => ?_⟩,
    hO5, c0.cv, by simpa [ProjTable.entry, htctor, htnP, htnF] using hfC_Now,
    hc0Lps.trans htlps.symm, ?_, ?_⟩
  · obtain ⟨_, hispF, _, c0', hct', hEC, hEP, hEF⟩ := hcapEta heta
    rw [hctors0] at hct'; obtain rfl := List.cons.inj hct' |>.1
    have hispEq := h.isProp_ok; rw [hispF] at hispEq
    exact ⟨by simpa [ProjTable.entry, htsort] using hispEq.symm,
      by simpa [ProjTable.entry, htctor] using hEC,
      by simpa [ProjTable.entry, htnP] using hEP,
      by simpa [ProjTable.entry, htnF] using hEF,
      by simp [ProjTable.entry, htoff]⟩
  · -- Clauses (A) and (B) at each level instantiation `us`
    intro us hus
    have husLps : us.length = spec.lps.length := by simpa [ProjTable.entry, htlps] using hus
    let ψ : LevelParam → Nat := Level.substFn φ spec.lps us
    obtain ⟨hDw, hDids0⟩ := hDwIds us husLps
    obtain ⟨ds, bodyC, hCD_R, hCDlen, hCDbelow, hCDwd⟩ := hCDreadR ψ
    have hCD_Now : denoteMeta m₂.acval envNow ψ 0 c0.cv.type = some (mkPisAV ds bodyC) := by
      rw [hacEq, henvNowEq]
      exact denoteMeta_consTables_mono (fun t ht => htblFreshR t (hptSub t ht)) hptNodup hcbC hnpC hCD_R
    obtain ⟨hsortsF, hokFV⟩ := hFieldsProps ψ ds bodyC hCD_R hCDlen
    have hiffP : ∀ ρ : Nat → V, Sat V (D.params ψ).reverse ρ ↔
        Sat V ((ds.take spec.nP).map (·.2.2)).reverse ρ :=
      hParIff ψ ds bodyC hCD_R hCDlen hDids0
    -- Establish `SpineFit ρp ((ds.drop spec.nP).map (·.2.2)) fs ↔ SpineFit (D.frame ψ ρp (D.carrier ψ ρp)) (D.fields ψ m 0) fs`
    have hspDeclIff : ∀ (ρ : Nat → V) (ps : List V),
        SpineFit ρ (D.params ψ) ps →
        ∀ fs : List V,
          SpineFit (consList ps ρ) ((ds.drop spec.nP).map (·.2.2)) fs ↔
          SpineFit (D.frame ψ (consList ps ρ) (D.carrier ψ (consList ps ρ))) (D.fields ψ m 0) fs := by
      intro ρ ps hspP
      have hpsLen : ps.length = spec.nP := hspP.length_eq.trans (hDparamsLen ψ)
      have hsatP : Sat V (D.params ψ).reverse (consList ps ρ) := by
        have := sat_of_spineFit (Sat_nil V ρ) hspP
        rwa [List.append_nil] at this
      obtain ⟨cvC', nPc', nF', hfC', _, hMemLpsAll, _, A, hCanon, _, hAψ⟩ := hCR.2 m hmDk 0 (by omega)
      rw [hDctor0, hfC_R] at hfC'
      obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hfC')
      obtain ⟨_, hFieldsLen, ab, Tys, hAden, habLen, hTysLen, hTysOk, hFeqOn⟩ := hAψ ψ
      simp only [uNestCanonCrest, Option.map_eq_some_iff] at hCanon
      obtain ⟨e0, he0Inst, rfl⟩ := hCanon
      have hphsEq : uNestPhs (md := md) spec.nP =
          (List.range spec.nP).map fun j => Expr.fvar (md := md) (0 + j) (.sort .zero) := by
        unfold uNestPhs; exact List.map_congr_left fun j _ => by rw [Nat.zero_add]
      have he0Den : denoteMeta u₃.mp.base2.acval envR ψ spec.nP e0 =
          some (mkPisAV (ds.drop spec.nP) bodyC) := by
        have := denoteMeta_uInstPisWith_phs spec.nP 0 hCD_R (by omega) (hphsEq ▸ he0Inst)
        rwa [Nat.zero_add] at this
      have he0Ws : Expr.WScoped spec.nP e0 :=
        uInstPisWith_wscoped (fun a ha => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
          simpa [Expr.WScoped] using List.mem_range.mp hj)
          (Expr.WScoped.of_not_hasFvar hCf) he0Inst
      have he0Ren : e0.renFV (fun i => if i < spec.nP then i else i + D.k) = e0 :=
        renFV_eq_self_of_wscoped (fun i hi => by simp [hi]) he0Ws
      obtain ⟨bs0', bd0', hst0⟩ := uInstPisWith_stripPis (by simpa [uNestPhs] using hstripC) he0Inst
      have hMemTyR : ∀ mm, mm < D.k → ∀ cv caps, envR.find? (D.member mm) = some (.indInfo cv caps) →
          ∀ ψ' ta, denoteMeta u₃.mp.base2.acval envR ψ' 0 cv.type = some ta →
          ∀ ρ' : Nat → V, interp V ρ' (u₃.mp.base2.acval (D.member mm) ψ') ∈ˢ interp V ρ' ta := by
        intro mm _ cv caps hfM ψ' ta hta ρ'
        have hm := u₃.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hfM) ψ' ta hta ρ'
        rwa [Ix.Kernel.Semantics.Env.find?_name hfM] at hm
      have hMemLpsR : ∀ mm, mm < D.k → ∀ cv caps, envR.find? (D.member mm) = some (.indInfo cv caps) →
          cv.levelParams = spec.lps := by
        intro mm hmm cv caps hfM
        obtain ⟨cvm, capsm, hfm, hlps⟩ := hMemLpsAll mm hmm
        rw [hfM] at hfm
        obtain ⟨rfl, _⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfm)
        exact hlps.trans hc0Lps
      have hAden' : denoteMeta u₃.mp.base2.acval envR ψ (spec.nP + D.k + 0)
          (uReplaceApps (uNestCanonSub D.names (spec.lps.map .param) spec.nP) 0 spec.nP
            (e0.renFV (fun i => if i < spec.nP then i else i + D.k))) =
          some (mkPisAV ab (AnnotTerm.mkAppN (.bvar (c0.nF + (D.k - 1 - m))) (D.resIdx ψ m 0))) := by
        rw [Nat.add_zero, he0Ren, ← hc0Lps]; exact hAden
      have hStep1 := uReplaceApps_mkPisAV_fields_eq hL hR hMemTyR hMemLpsR hSt.1 hspP hpsLen
        c0.nF 0 hst0 (by simpa using he0Ws) (by simpa using he0Den) hAden'
        (by simp [hCDlen]) habLen
      have hsatFrame : Sat V (D.params ψ ++ Tys).reverse (D.frame ψ (consList ps ρ) (D.carrier ψ (consList ps ρ))) :=
        sat_frame_params_tys hTysLen hsatP fun mm hmm => by
          obtain ⟨_, _, _, _, hhole⟩ := hTysOk mm hmm
          exact hhole (consList ps ρ) (D.carrier ψ (consList ps ρ)) hsatP (lfpTuple_mem _ _ _ _)
      have hiff1 : ∀ fs, SpineFit (consList ps ρ) ((ds.drop spec.nP).map (·.2.2)) fs ↔
          SpineFit (D.frame ψ (consList ps ρ) (D.carrier ψ (consList ps ρ))) (ab.map (·.2.2)) fs :=
        spineFit_iff_of_pointwise (by simp [hCDlen, habLen]) fun j hj vs hvs _ => by
          have hjF : j < c0.nF := by simp [hCDlen] at hj; exact hj
          have h := hStep1 j hjF vs (by omega)
          have h1 : ((ds.drop spec.nP).map (·.2.2)).getD j default = ((ds.drop spec.nP).getD j default).2.2 := by
            rw [getD_eq_of_lt (show j < ((ds.drop spec.nP).map (·.2.2)).length by simp [hCDlen]; omega),
              List.getElem_map, getD_eq_of_lt (show j < (ds.drop spec.nP).length by simp [hCDlen]; omega)]
          have h2 : (ab.map (·.2.2)).getD j default = (ab.getD j default).2.2 := by
            rw [getD_eq_of_lt (show j < (ab.map (·.2.2)).length by simp [habLen]; omega),
              List.getElem_map, getD_eq_of_lt (show j < ab.length by omega)]
          rw [h1, h2]; exact h
      have hiff2 : ∀ fs, SpineFit (D.frame ψ (consList ps ρ) (D.carrier ψ (consList ps ρ))) (ab.map (·.2.2)) fs ↔
          SpineFit (D.frame ψ (consList ps ρ) (D.carrier ψ (consList ps ρ))) (D.fields ψ m 0) fs :=
        spineFit_iff_of_pointwise (by simp [habLen, hFieldsLen]) fun j hj vs hvs hsp => by
          have hjF : j < c0.nF := by simp [habLen] at hj; exact hj
          have hA : (ab.map (·.2.2))[j]? = some ((ab.map (·.2.2)).getD j default) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          have hB : (D.fields ψ m 0)[j]? = some ((D.fields ψ m 0).getD j default) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < (D.fields ψ m 0).length by omega)]
          exact FieldsEqOn.interp_eq_of_spineFit hFeqOn hsatFrame j _ _ vs hA hB hsp
      exact fun fs => (hiff1 fs).trans (hiff2 fs)
    -- Member fibre equality at every fitting parameter spine
    have hFold : ∀ (ρ : Nat → V) (ps : List V),
        SpineFit ρ (D.params ψ) ps →
        ps.foldl SetTheory.app (interp V ρ (m₂.acval tbl.structName ψ)) =
          sumSet (spec.resSort.eval ψ) (sumFibre (spec.resSort.eval ψ) (consList ps ρ)
            [((ds.drop spec.nP).map (·.2.2)) ++ [idxEqAV []]]) := by
      intro ρ ps hspP
      have hsatP : Sat V (D.params ψ).reverse (consList ps ρ) := by
        have := sat_of_spineFit (Sat_nil V ρ) hspP
        rwa [List.append_nil] at this
      rw [hacT ψ, ← hDmem]
      have hleaf := hL.leaf m hmDk ψ ρ ps [] hspP (by rw [hDids0]; trivial)
      rw [List.append_nil] at hleaf
      rw [hleaf, tupW_nil, ← hDw]
      exact carrier_eq_sumSet_single hL hmDk hDnctors hDids0 hsatP (hDinj ψ m 0) (hspDeclIff ρ ps hspP)
    -- `bodyFrames` at `m₂`
    obtain ⟨fdomA, hfdA, hokFd, hresFd⟩ := bodyFrames m₂ (off := 1) (hoff := Nat.le_refl 1) hcf hCf hCb
      (fun j hj => hmemName ▸ hPrevNow j (by omega)) hi' hCDlen hCDbelow hCD_Now
      hokFV (fun ρ hsat j hj as hsp => (hsortsF ρ hsat j hj as hsp).2)
      (used := Ix.Kernel.structUsedLater c0.cv.type spec.nP) (hfree ψ ds bodyC hCD_R hCDlen i hi')
      (fun ρ => ρ 0 ∈ˢ sumSet (spec.resSort.eval ψ)
        (sumFibre (spec.resSort.eval ψ) (fun j => ρ (j + 1))
          [((ds.drop spec.nP).map (·.2.2)) ++ [idxEqAV []]]))
      (fun ρ hx _ hw => by rw [hw] at hx; exact fixFibre_zero_elim hx)
      (fun ρ hx _ hw => by
        obtain ⟨fs, heq, hsp, _⟩ := fixFibre_elim hw hx
        have hlenF : fs.length = c0.nF := by
          rw [hsp.length_eq, List.length_map, List.length_drop, hCDlen, Nat.add_sub_cancel_left]
        rw [heq, dropS_one_inj, ← hlenF, projList_mkTower_take (Nat.le_refl _), List.take_length]
        exact hsp)
      (fun ρ hx hsat j hj => by
        refine wellDenoted_projAV_succ_fibre (fun _ => (hokFV _ hsat).1) trivial ?_ ?_
        · rw [interp_bvar]; exact hx
        · rw [List.length_map, List.length_drop, hCDlen, Nat.add_sub_cancel_left]; exact hj)
    have hreadBody : denoteMeta m₂.acval envNow φ 0
        (Ix.Kernel.projTele ((tbl.entry i).numParams + 1)
          ((tbl.entry i).body.instantiateLevelParams (tbl.entry i).levelParams us)) =
        some (mkPisAV (List.replicate (spec.nP + 1) (0, 1, .sort 0)) fdomA) := by
      have hentP : (tbl.entry i).numParams = spec.nP := htnP
      have hentL : (tbl.entry i).levelParams = spec.lps := htlps
      have hentB : (tbl.entry i).body = tbl.bodies.getD i default := rfl
      rw [hentP, hentL, hentB, ← Ix.Kernel.projTele_instantiateLevelParams,
        denotePInstLevels m₂ φ spec.lps us 0]
      exact denoteMeta_projTele_zero hfdA
    -- Clause (A): Typing
    refine ⟨⟨_, hreadBody, ?_⟩, ?_⟩
    · intro hguardAt ρ vs x rest hlenVs hokApp hokx hmem hpeel
      have hlenVs' : vs.length = spec.nP := by simpa [ProjTable.entry, htnP] using hlenVs
      have hguard' : spec.resSort.eval ψ = 0 →
          (sorts.getD i .zero).eval ψ = 0 ∧
          ∀ j, j < i → Ix.Kernel.structUsedLater c0.cv.type spec.nP j = true →
            (sorts.getD j .zero).eval ψ = 0 := fun h0 => by
        have hg := hguardAt (by simpa [ProjTable.entry, htlps, htsort] using h0)
        have hfs : (tbl.entry i).fieldSort = tbl.guards.getD i .zero := rfl
        rw [hfs, hguards] at hg
        exact hguardSem i hi' ψ (by simpa [ProjTable.entry, htlps] using hg)
      -- Parameter fit from `u₃.mp.mem_type` + `LfpReads` + `spineFit_of_wellDenoted_mkAppN_pi`
      obtain ⟨cvT', capsT', hfT', hRψ⟩ := hR m hmDk
      rw [hDmem, hfT_R] at hfT'
      obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfT')
      obtain ⟨taT, abT, htaT, _, habTmap, habTpos, habTstrip⟩ := hRψ ψ
      rw [habTstrip spec.nP bsT sT hstripT'] at htaT
      have habTmap' : abT.map (·.2.2) = D.pars m ψ := by rw [habTmap, hDids0, List.append_nil]
      have habTlen : abT.length = spec.nP := by
        have := congrArg List.length habTmap'
        rw [List.length_map, hL.parsLen m hmDk ψ, hDparamsLen ψ] at this; exact this
      have hmemT : interp V ρ (m₂.acval tbl.structName ψ) ∈ˢ interp V ρ (mkPisAV abT (.sort (D.w ψ))) := by
        rw [hacT ψ]
        have hm := u₃.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hfT_R) ψ _ htaT ρ
        rwa [Ix.Kernel.Semantics.Env.find?_name hfT_R] at hm
      have hokApp' : WellDenotedV V ρ (AnnotTerm.mkAppN (m₂.acval tbl.structName ψ) vs) := by
        simpa [ProjTable.entry, htlps] using hokApp
      have hspPars : SpineFit ρ (D.pars m ψ) (vs.map (interp V ρ)) := by
        rw [← habTmap']
        exact spineFit_of_wellDenoted_mkAppN_pi (by omega) habTpos hokApp'.1 hmemT
      have hsatPars : Sat V (D.pars m ψ).reverse (consList (vs.map (interp V ρ)) ρ) := by
        have := sat_of_spineFit (Sat_nil V ρ) hspPars
        rwa [List.append_nil] at this
      have hspP : SpineFit ρ (D.params ψ) (vs.map (interp V ρ)) := by
        have hsatP := hL.parsSatInv m hmDk ψ _ hsatPars
        have h := spineFit_frameIdx_of_sat (Ds := D.params ψ) hsatP
        have hlenD : (D.params ψ).length = (vs.map (interp V ρ)).length := by rw [hDparamsLen ψ]; simp [hlenVs']
        rw [hlenD, shiftE_consList, frameIdx_consList rfl] at h
        exact h
      have hx : interp V ρ x ∈ˢ sumSet (spec.resSort.eval ψ)
          (sumFibre (spec.resSort.eval ψ) (consList (vs.map (interp V ρ)) ρ)
            [((ds.drop spec.nP).map (·.2.2)) ++ [idxEqAV []]]) := by
        have hmem' : interp V ρ x ∈ˢ interp V ρ (AnnotTerm.mkAppN (m₂.acval tbl.structName ψ) vs) := by
          simpa [ProjTable.entry, htlps] using hmem
        rw [interp_mkAppN_foldl, hFold ρ _ hspP] at hmem'
        exact hmem'
      have hsatP : Sat V (D.params ψ).reverse (consList (vs.map (interp V ρ)) ρ) := by
        have := sat_of_spineFit (Sat_nil V ρ) hspP; rwa [List.append_nil] at this
      have hsatC : Sat V ((ds.take spec.nP).map (·.2.2)).reverse (consList (vs.map (interp V ρ)) ρ) :=
        (hiffP _).mp hsatP
      have hchain : chain V ρ (vs ++ [x]) = cons (interp V ρ x) (consList (vs.map (interp V ρ)) ρ) := by
        unfold chain; rw [consN_eq_consList, List.map_append, consList_append]; rfl
      have hrest : rest = AnnotTerm.instSeq (vs ++ [x]) spec.nP fdomA := by
        have h := peelPis_of_piTeleAV (spec.nP + 1)
          (by rw [← List.length_replicate (n := spec.nP + 1) (a := (0, 1, AnnotTerm.sort 0))]; exact piTeleAV_mkPisAV _ fdomA)
          (ws := vs ++ [x]) (by simp [hlenVs'])
        rw [hpeel] at h
        have := Option.some.inj h; rwa [Nat.add_sub_cancel] at this
      have hlen' : AnnotTerm.instSeq (vs ++ [x]) spec.nP fdomA =
          AnnotTerm.instSeq (vs ++ [x]) ((vs ++ [x]).length - 1) fdomA := by simp [hlenVs']
      have hinterpRest : interp V ρ rest =
          interp V (consList (projList i (dropS 1 (interp V ρ x))) (consList (vs.map (interp V ρ)) ρ))
            (((ds.drop spec.nP).map (·.2.2)).getD i default) := by
        rw [hrest, hlen', interp_instSeq, hchain]
        exact hresFd (cons (interp V ρ x) (consList (vs.map (interp V ρ)) ρ)) hx hsatC
      have hlenFs : ((ds.drop spec.nP).map (·.2.2)).length = c0.nF := by simp [hCDlen]
      rw [projNodeAV_of_le_one (by simp [ProjTable.entry, htoff])]
      show WellDenotedV V ρ (projAV (i + (tbl.entry i).off) x) ∧ WellDenotedV V ρ rest ∧
        interp V ρ (projAV (i + (tbl.entry i).off) x) ∈ˢ interp V ρ rest
      rw [show (tbl.entry i).off = 1 from htoff]
      refine ⟨⟨wellDenoted_projAV_succ_fibre (fun _ => (hokFV _ hsatC).1) hokx.1 hx (by omega),
          projAV_validV hokx.2⟩, ?_, ?_⟩
      · rw [hrest, hlen']
        refine wellDenotedV_instSeq _ (fun w' hw' => ?_) (by
          rw [hchain]
          exact hokFd (fun h0 => (hguard' h0).2) _ hx hsatC)
        rcases List.mem_append.mp hw' with hw1 | hw2
        · exact WellDenotedV_mkAppN_args vs hokApp' w' hw1
        · rw [List.mem_singleton] at hw2; subst hw2; exact hokx
      · rw [hinterpRest, projAV_interp]
        by_cases hw : spec.resSort.eval ψ = 0
        · obtain ⟨hpt, as', hspAs⟩ := fixFibre_zero_elim (hw ▸ hx)
          obtain ⟨hpre, hnext⟩ := spineFit_prefix_next hspAs (by rw [hlenFs]; exact hi')
          have hz := (hsortsF _ hsatC i hi' _ hpre).2
          rw [(hguard' hw).1] at hz
          have hval := mem_univ_zero hz hnext
          rw [hval] at hnext
          rw [hpt, projS_pt, dropS_pt, projList_pt]
          have hlenTake : (as'.take i).length = i := spineFit_take_length hspAs (by rw [hlenFs]; exact Nat.le_of_lt hi')
          rw [interp_congr_lifts i
            (free_of_diff hCDlen hi' (fun j hj as hsp => (hsortsF _ hsatC j hj as hsp).2)
              (hguard' hw).2 (hfree ψ ds bodyC hCD_R hCDlen i hi') hspAs)
            (consList_prefix_agree hlenTake _).2]
          exact hnext
        · obtain ⟨fs, heq, _, hmem'⟩ := fixFibre_elim hw hx
          rw [heq, projS_succ_inj, dropS_one_inj]
          have hpm := projS_mem_teleOfFields (fun h0 => absurd h0 hw) hmem' (i := i)
            (by rw [List.length_append, List.length_singleton, hlenFs]; omega)
          rw [List.getElem_append_left (by omega)] at hpm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact hpm
    · -- Clause (B): Iota
      refine ⟨mkPisAV ds bodyC, ?_, ?_⟩
      · rw [denotePInstLevels m₂ φ c0.cv.levelParams us 0 c0.cv.type, hc0Lps]
        exact hCD_Now
      · intro hguardAt ρ ys rest hlenYs _ hfit
        have hlenYs' : ys.length = spec.nP + c0.nF := by simpa [ProjTable.entry, htnP, htnF] using hlenYs
        have hspAll : SpineFit ρ (ds.map (·.2.2)) (ys.map (interp V ρ)) :=
          spineFit_of_teleFit (by simp [hlenYs', hCDlen]) hfit
        have hdsSplit : ds.map (·.2.2) = (ds.take spec.nP).map (·.2.2) ++ (ds.drop spec.nP).map (·.2.2) := by
          rw [← List.map_append, List.take_append_drop]
        rw [hdsSplit] at hspAll
        have hysSplit : ys.map (interp V ρ) = (ys.map (interp V ρ)).take spec.nP ++ (ys.map (interp V ρ)).drop spec.nP :=
          (List.take_append_drop _ _).symm
        rw [hysSplit] at hspAll
        obtain ⟨hspC, hspF⟩ := Ix.Kernel.Model.Uniform.spineFit_append_inv (by simp [hlenYs', hCDlen]) hspAll
        let ps := (ys.map (interp V ρ)).take spec.nP
        let fs := (ys.map (interp V ρ)).drop spec.nP
        have hpsLen : ps.length = spec.nP := by simp [ps, hlenYs']
        have hfsLen : fs.length = c0.nF := by simp [fs, hlenYs']
        have hsatC : Sat V ((ds.take spec.nP).map (·.2.2)).reverse (consList ps ρ) := by
          have := sat_of_spineFit (Sat_nil V ρ) hspC; rwa [List.append_nil] at this
        have hsatP : Sat V (D.params ψ).reverse (consList ps ρ) := (hiffP _).mpr hsatC
        have hspP : SpineFit ρ (D.params ψ) ps := by
          have h := spineFit_frameIdx_of_sat (Ds := D.params ψ) hsatP
          have hlenD : (D.params ψ).length = ps.length := by rw [hDparamsLen ψ, hpsLen]
          rw [hlenD, shiftE_consList, frameIdx_consList rfl] at h
          exact h
        have hspFields : SpineFit (D.frame ψ (consList ps ρ) (D.carrier ψ (consList ps ρ)))
            (D.fields ψ m 0) fs := (hspDeclIff ρ ps hspP fs).mp hspF
        have hptIdx : pt ∈ˢ D.idx ψ (consList ps ρ) m := by
          unfold LfpDatum.idx idxSet; rw [hDids0]; exact pt_mem_unitSet
        have hHFits : D.HFits ψ (consList ps ρ) (D.carrier ψ (consList ps ρ)) pt m 0 fs :=
          ⟨by omega, hspFields, fun l hl => by rw [hDids0] at hl; exact nomatch hl⟩
        have hctorEq : interp V ρ (AnnotTerm.mkAppN (m₂.acval c0.cv.name ψ) ys) = D.inj ψ m 0 fs := by
          rw [interp_mkAppN_foldl, hysSplit, hacC ψ, ← hDctor0]
          exact hL.ctor m (Nat.lt_of_lt_of_le hmDk hL.kN) 0 ψ ρ ps fs pt hspP hptIdx hHFits
        have hfsGet : fs.getD i pt = interp V ρ (ys.getD (spec.nP + i) default) := by
          simp only [fs, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map,
            List.getElem?_eq_getElem (show spec.nP + i < ys.length by omega), Option.map_some,
            Option.getD_some]
        rw [projNodeAV_of_le_one (by simp [ProjTable.entry, htoff])]
        show interp V ρ (projAV (i + (tbl.entry i).off)
            (AnnotTerm.mkAppN (m₂.acval (tbl.entry i).ctor (Level.substFn φ (tbl.entry i).levelParams us)) ys)) =
          interp V ρ (ys.getD ((tbl.entry i).numParams + i) default)
        have hctE : (tbl.entry i).ctor = c0.cv.name := htctor
        have hlpE : (tbl.entry i).levelParams = spec.lps := htlps
        have hnpE : (tbl.entry i).numParams = spec.nP := htnP
        have hoffE : (tbl.entry i).off = 1 := htoff
        rw [hctE, hlpE, hnpE, hoffE, projAV_interp, hctorEq]
        by_cases hw : D.w ψ = 0
        · rw [hL.mkZero ψ hw m 0 fs, projS_pt]
          have hwS : spec.resSort.eval ψ = 0 := by rw [← hDw]; exact hw
          have hg := hguardAt (by simpa [ProjTable.entry, htlps, htsort] using hwS)
          have hfsG : (tbl.entry i).fieldSort = tbl.guards.getD i .zero := rfl
          rw [hfsG, hguards] at hg
          have hsort0 := (hguardSem i hi' ψ (by simpa [ProjTable.entry, htlps] using hg)).1
          obtain ⟨hpre, hnext⟩ := spineFit_prefix_next hspF (by simp [hCDlen]; exact hi')
          have hz := (hsortsF _ hsatC i hi' _ hpre).2
          rw [hsort0] at hz
          have hEqPt := mem_univ_zero hz hnext
          rw [← hfsGet, hEqPt]
        · simp only [hDinj ψ m 0 fs, hw, ↓reduceIte, injW_pos hw,
            projS_succ_inj_zero_mkTower fs (by rw [hfsLen]; exact hi')]
          exact hfsGet
  · -- Clause (C): `TowerEtaLaw`
    intro _ cvT capsT hfT us hus
    rw [hfT_Now] at hfT
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfT)
    have husLps : us.length = spec.lps.length := by simpa [ProjTable.entry, htlps] using hus
    let ψ : LevelParam → Nat := Level.substFn φ spec.lps us
    obtain ⟨hDw, hDids0⟩ := hDwIds us husLps
    obtain ⟨cvT', capsT', hfT', hRψ⟩ := hR m hmDk
    rw [hDmem, hfT_R] at hfT'
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfT')
    obtain ⟨taT, abT, htaT, _, habTmap, _, habTstrip⟩ := hRψ ψ
    rw [habTstrip spec.nP bsT sT hstripT'] at htaT
    have habTmap' : abT.map (·.2.2) = D.pars m ψ := by rw [habTmap, hDids0, List.append_nil]
    have habTlen : abT.length = spec.nP := by
      have := congrArg List.length habTmap'
      rw [List.length_map, hL.parsLen m hmDk ψ, hDparamsLen ψ] at this; exact this
    have htaT_Now : denoteMeta m₂.acval envNow φ 0
        (mem.cv.type.instantiateLevelParams mem.cv.levelParams us) =
        some (mkPisAV abT (.sort (D.w ψ))) := by
      rw [denotePInstLevels m₂ φ mem.cv.levelParams us 0 mem.cv.type, hmemLps, hacEq]
      change denoteMeta _ envNow ψ 0 mem.cv.type = _
      rw [henvNowEq]
      exact denoteMeta_consTables_mono (fun t ht => htblFreshR t (hptSub t ht)) hptNodup hcbT hnpT htaT
    have hwdT := u₃.mp.type_wellDenotedV _ (Ix.Kernel.Semantics.Env.find?_mem hfT_R) ψ _ htaT
    refine ⟨mkPisAV abT (.sort (D.w ψ)), htaT_Now, hwdT, fun ρ ts rest x hlents hfit hmem => ?_⟩
    have hlents' : ts.length = spec.nP := by simpa [ProjTable.entry, htnP] using hlents
    have hspPars : SpineFit ρ (D.pars m ψ) ts := by
      rw [← habTmap']
      exact spineFit_of_teleFit (by omega) hfit
    have hsatPars : Sat V (D.pars m ψ).reverse (consList ts ρ) := by
      have := sat_of_spineFit (Sat_nil V ρ) hspPars; rwa [List.append_nil] at this
    have hsatP : Sat V (D.params ψ).reverse (consList ts ρ) := hL.parsSatInv m hmDk ψ _ hsatPars
    have hspP : SpineFit ρ (D.params ψ) ts := by
      have h := spineFit_frameIdx_of_sat (Ds := D.params ψ) hsatP
      have hlenD : (D.params ψ).length = ts.length := by rw [hDparamsLen ψ, hlents']
      rw [hlenD, shiftE_consList, frameIdx_consList rfl] at h
      exact h
    have hmemCar : x ∈ˢ app (D.carrier ψ (consList ts ρ) m) pt := by
      have hmem' : x ∈ˢ ts.foldl SetTheory.app (interp V ρ (m₂.acval tbl.structName ψ)) := by
        simpa [ProjTable.entry, htlps] using hmem
      rw [hacT ψ, ← hDmem] at hmem'
      have hleaf := hL.leaf m hmDk ψ ρ ts [] hspP (by rw [hDids0]; trivial)
      rw [List.append_nil, tupW_nil] at hleaf
      rwa [← hleaf]
    -- `hctor0`: when `D.w ψ = 0`, `m₂.acval c0.cv.name ψ` evaluates to `pt` on any argument spine
    have hctor0 : D.w ψ = 0 → ∀ xs : List V,
        (ts ++ xs).foldl SetTheory.app (interp V ρ (u₃.mp.base2.acval (D.ctorName m 0) ψ)) = pt := by
      intro hw0 xs
      obtain ⟨ds, bodyC, hCD_R, hCDlen, _, _⟩ := hCDreadR ψ
      have hmemC : interp V ρ (u₃.mp.base2.acval c0.cv.name ψ) ∈ˢ interp V ρ (mkPisAV ds bodyC) := by
        have hm := u₃.mp.mem_type _ (Ix.Kernel.Semantics.Env.find?_mem hfC_R) ψ _ hCD_R ρ
        rwa [Ix.Kernel.Semantics.Env.find?_name hfC_R] at hm
      have hvalPt : interp V ρ (u₃.mp.base2.acval c0.cv.name ψ) = pt := by
        cases ds with
        | nil =>
          simp only [List.length_nil] at hCDlen
          have hnP0 : spec.nP = 0 := by omega
          have hnF0 : c0.nF = 0 := by omega
          have hst0 : c0.cv.type = Expr.mkAppN (.const tbl.structName (spec.lps.map .param)) [] := by
            rw [hnP0, hnF0] at hstripC
            exact (by simpa [Expr.stripPis] using hstripC : bsC = [] ∧ _).2
          rw [hst0] at hCD_R
          have hconst := denoteMeta_const (acval := u₃.mp.base2.acval) (env := envR) (φ := ψ) (d := 0)
            (us := spec.lps.map .param) hfT_R (by simp [ConstantInfo.toConstantVal, hmemLps])
          have hsub : Level.substFn ψ mem.cv.levelParams (spec.lps.map .param) = ψ := by
            rw [hmemLps]; exact Level.substFn_param_self ψ spec.lps
          rw [ConstantInfo.toConstantVal, hsub] at hconst
          have hbdEq : bodyC = u₃.mp.base2.acval tbl.structName ψ := by
            simp only [Expr.mkAppN, mkPisAV] at hCD_R
            exact (Option.some.inj (hconst.symm.trans hCD_R)).symm
          rw [mkPisAV, hbdEq, ← hDmem] at hmemC
          have hleaf0 := hL.leaf m hmDk ψ ρ [] []
            (by rw [List.eq_nil_of_length_eq_zero (show (D.params ψ).length = 0 by rw [hDparamsLen ψ, hnP0])]; trivial)
            (by rw [hDids0]; trivial)
          simp only [List.append_nil, List.foldl_nil, tupW_nil] at hleaf0
          rw [hleaf0] at hmemC
          unfold LfpDatum.carrier at hmemC
          simp only [consList, hw0] at hmemC
          have hcarMem := famSpace_app (lfpTuple_mem (D.w ψ) D.N (D.idx ψ ρ) (D.Φ ψ ρ) m
            (Nat.lt_of_lt_of_le hmDk hL.kN)) (by unfold LfpDatum.idx idxSet; rw [hDids0]; exact pt_mem_unitSet)
          rw [hw0] at hcarMem
          exact mem_univ_zero hcarMem hmemC
        | cons d0 ds' =>
          have hopCAll := openPisAtFvars_add spec.nP hopCq (by rw [Nat.zero_add]; exact hopXq)
          obtain ⟨ds'', _, hstA, _, _, _⟩ := denoteMeta_openPis (spec.nP + c0.nF) hopCAll hCD_R
          have hdsEq : ds'' = d0 :: ds' := by
            have h2 := stripPisAV_mkPisAV (d0 :: ds') bodyC
            rw [hCDlen] at h2
            exact (Prod.mk.inj (Option.some.inj (hstA.symm.trans h2))).1
          rw [hdsEq] at hstA
          have hbit0 := stripPisAV_bits (spec.nP + c0.nF) (hCtorBits ψ) hCD_R hstA d0 (.head _)
          have hd0z : d0.2.1 = 0 := hbit0.mpr (by rw [← hDw]; exact hw0)
          simp only [mkPisAV, interp_pi, piR, hd0z, ↓reduceIte] at hmemC
          exact mem_univ_zero (by rw [univ_zero]; exact truthVal_mem_univZero _) hmemC
      rw [hDctor0, hvalPt]
      exact foldl_app_pt (ts ++ xs)
    have hfieldsLen : (D.fields ψ m 0).length = c0.nF := by
      obtain ⟨cvC', nPc', nF', hfC', _, _, _, A, _, _, hAψ⟩ := hCR.2 m hmDk 0 (by omega)
      rw [hDctor0, hfC_R] at hfC'
      obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hfC')
      exact (hAψ ψ).2.1
    have heta := uniform_eta_of_lfpClause hL hmDk hDnctors hDids0 (hDinj ψ m 0)
      hspP hsatP hctor0 hmemCar
    have hctE : (tbl.entry i).ctor = c0.cv.name := htctor
    have hlpE : (tbl.entry i).levelParams = spec.lps := htlps
    have hnfE : (tbl.entry i).numFields = c0.nF := htnF
    have hoffE : (tbl.entry i).off = 1 := htoff
    rw [hctE, hlpE, hnfE, hoffE, hacC ψ, ← hDctor0, ← hfieldsLen]
    exact heta

end TowerLaws

/-! ## Section 5: Stage-4 checked soundness (`stageUniformTables_checked[_noThm]`) -/

section TopLevel

variable {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}

private theorem stageUniformTables_premises
    {env env₂ : Env md} {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (_u₃ : EnvModelU V μ (envAfterRecs spec env)) :
    (∀ tbl ∈ spec.tables, (envAfterRecs spec env).find? (ConstantInfo.projInfo tbl).name = none) ∧
    ((spec.tables.map fun tbl => (ConstantInfo.projInfo tbl).name).Nodup) ∧
    (∀ tbl ∈ spec.tables, Ix.Kernel.reservedBasisNames.contains (ConstantInfo.projInfo tbl).name = false) ∧
    (∀ tbl ∈ spec.tables,
      tbl.bodies.size = tbl.numFields ∧
      (∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b →
        b.hasFvar = false ∧
        b.allLevelParamsDefined tbl.levelParams = true ∧
        b.constsResolve (envAfterRecs spec env) = true ∧
        b.looseBVarsBounded (tbl.numParams + 1) = true) ∧
      (∀ i, i < tbl.numFields → Ix.Kernel.TowerHead (envAfterRecs spec env) (tbl.entry i))) ∧
    (∀ tbl ∈ spec.tables, ∀ i, NoProjEnv (envAfterRecs spec env) tbl.structName i) ∧
    (∀ tbl ∈ spec.tables, ∀ tbl' ∈ spec.tables, tbl ≠ tbl' →
      ∀ j, j < tbl'.numFields → ∀ i, Expr.NoProjAt tbl.structName i (tbl'.bodies.getD j default)) := by
  have hndBlock := h.names_nodup
  have htblsNodup : (spec.tables.map fun tbl => (ConstantInfo.projInfo tbl).name).Nodup := by
    unfold blockInfos at hndBlock
    rw [List.map_append, List.nodup_append] at hndBlock
    simpa [List.map_map, Function.comp_def] using hndBlock.2.1
  have hfr : ∀ tbl ∈ spec.tables, (envAfterRecs spec env).find? (ConstantInfo.projInfo tbl).name = none := by
    intro tbl htbl
    have hfr0 := h.names_fresh (.projInfo tbl) (by
      simp only [blockInfos, List.mem_append]; exact Or.inr (List.mem_map_of_mem htbl))
    unfold envAfterRecs consRecs envAfterCtors envAfterFormers
    rw [← consInfos_append, ← consInfos_append]
    refine consInfos_find?_fresh env _ _ hfr0 fun c hc heq => ?_
    unfold blockInfos at hndBlock
    rw [List.map_append, List.nodup_append] at hndBlock
    rw [← List.append_assoc] at hc
    exact hndBlock.2.2 c.name (List.mem_map_of_mem hc) (ConstantInfo.projInfo tbl).name
      (List.mem_map_of_mem (f := ConstantInfo.name) (List.mem_map_of_mem (f := ConstantInfo.projInfo) htbl)) heq
  have hnres : ∀ tbl ∈ spec.tables, Ix.Kernel.reservedBasisNames.contains (ConstantInfo.projInfo tbl).name = false :=
    fun tbl htbl => h.names_notReserved (.projInfo tbl) (by
      simp only [blockInfos, List.mem_append]; exact Or.inr (List.mem_map_of_mem htbl))
  have hwfT : ∀ tbl ∈ spec.tables,
      tbl.bodies.size = tbl.numFields ∧
      (∀ (i : Nat) (b : Expr md), tbl.bodies[i]? = some b →
        b.hasFvar = false ∧
        b.allLevelParamsDefined tbl.levelParams = true ∧
        b.constsResolve (envAfterRecs spec env) = true ∧
        b.looseBVarsBounded (tbl.numParams + 1) = true) ∧
      (∀ i, i < tbl.numFields → Ix.Kernel.TowerHead (envAfterRecs spec env) (tbl.entry i)) := by
    intro tbl htbl
    obtain ⟨_, hsz, hbod, _, hho⟩ := h.tables_ok tbl htbl
    exact ⟨hsz, hbod, fun i hi => (hho i hi).1⟩
  have hnp : ∀ tbl ∈ spec.tables, ∀ i, NoProjEnv (envAfterRecs spec env) tbl.structName i :=
    fun tbl htbl i => noProjEnv_envAfterRecs h u.mp.base2.wf htbl i
  have hcross : ∀ tbl ∈ spec.tables, ∀ tbl' ∈ spec.tables, tbl ≠ tbl' →
      ∀ j, j < tbl'.numFields → ∀ i, Expr.NoProjAt tbl.structName i (tbl'.bodies.getD j default) := by
    intro tbl htbl tbl' htbl' hne j hj i
    obtain ⟨⟨m', mem', c0', _, hm', hname', _, hctors', _, _, _, hnf', _, _, _, hbod', _⟩, hsz', _, _, _⟩ :=
      h.tables_ok tbl' htbl'
    have hnameNe : tbl'.structName ≠ tbl.structName := by
      intro heq
      have hkeyEq : (ConstantInfo.projInfo tbl').name = (ConstantInfo.projInfo tbl).name := by
        show Ix.Kernel.projTableName tbl'.structName = Ix.Kernel.projTableName tbl.structName
        rw [heq]
      -- `tbl ≠ tbl'` with distinct indices in `spec.tables` contradicts `htblsNodup`
      obtain ⟨idx1, hidx1, rfl⟩ := List.getElem_of_mem htbl
      obtain ⟨idx2, hidx2, rfl⟩ := List.getElem_of_mem htbl'
      have hidxNe : idx2 ≠ idx1 := fun he => hne (by subst he; rfl)
      have hnd := List.pairwise_iff_getElem.mp htblsNodup
      rcases Nat.lt_or_gt_of_ne hidxNe with hlt | hgt
      · exact hnd idx2 idx1 (by simp [hidx2]) (by simp [hidx1]) hlt (by simpa using hkeyEq)
      · exact hnd idx1 idx2 (by simp [hidx1]) (by simp [hidx2]) hgt (by simpa using hkeyEq.symm)
    have hc0InFlat : (m', 0, c0') ∈ spec.flatCtors := by
      unfold UniformBlockSpec.flatCtors
      rw [List.mem_flatten]
      refine ⟨mem'.ctors.mapIdx fun j c => (m', j, c), ?_, ?_⟩
      · rw [List.mem_mapIdx]
        exact ⟨m', (List.getElem?_eq_some_iff.mp hm').1, by rw [(List.getElem_of_getElem? hm').2]⟩
      · rw [hctors']; simp
    have hfC' : (envAfterRecs spec env).find? c0'.cv.name = some (.ctorInfo c0'.cv spec.nP c0'.nF) := by
      unfold envAfterRecs consRecs envAfterCtors envAfterFormers
      rw [← consInfos_append, ← consInfos_append, ← List.append_assoc]
      have hndPre : ((spec.members.map UniformBlockSpec.memberInfo ++
          spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) ++
          spec.recs.map UniformBlockSpec.recInfo).map ConstantInfo.name).Nodup := by
        unfold blockInfos at hndBlock
        rw [List.map_append, List.nodup_append] at hndBlock
        exact hndBlock.1
      exact consInfos_find?_mem env _ hndPre (UniformBlockSpec.ctorInfo spec.nP c0')
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (f := fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) hc0InFlat)))
    have hctyNP : Expr.NoProjAt tbl.structName i c0'.cv.type :=
      (hnp tbl htbl i).type _ (Ix.Kernel.Semantics.Env.find?_mem hfC')
    rw [hname'] at hbod'
    exact noProjAt_structProjBodies hnameNe hctyNP hbod' j (by omega)
  exact ⟨hfr, htblsNodup, hnres, hwfT, hnp, hcross⟩

/-- **Stage-4 soundness (with `ThmValOk` and `ModelExt`)**: folds all optional
projection tables (`spec.tables`) from `envAfterRecs spec env` to `env₂`. -/
theorem stageUniformTables_checked
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (u : EnvModelU V μ env) (hthm : ThmValOk u.mp)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (u₃ : EnvModelU V μ (envAfterRecs spec env))
    (hDinj : ∃ D ∈ u₃.lfpBlocks, D.names = spec.memberNames ∧
      ∀ ψ c j fs, D.inj ψ c j fs =
        injW (D.w ψ) j (if D.w ψ = 0 then pt else mkTower (fs ++ [pt]))) :
    ∃ u₄ : EnvModelU V μ env₂, ModelExt u₃.mp u₄.mp := by
  obtain ⟨D, hDin, hDnames, hDinj'⟩ := hDinj
  obtain ⟨hfr, hnd, hnres, hwfT, hnp, hcross⟩ := stageUniformTables_premises u h u₃
  have hthmR : ∀ tbl ∈ spec.tables, ∀ (cv : ConstantVal md) (v : Expr md),
      ConstantInfo.thmInfo cv v ∈ (envAfterRecs spec env).consts →
      ∀ i, Expr.NoProjAt tbl.structName i v := by
    intro tbl htbl cv v hmemR i
    have hmemEnv : ConstantInfo.thmInfo cv v ∈ env.consts := by
      unfold envAfterRecs consRecs envAfterCtors envAfterFormers at hmemR
      rw [← consInfos_append, ← consInfos_append, ← List.append_assoc, consInfos_eq_append] at hmemR
      rcases List.mem_append.mp hmemR with hpre | henv
      · have hpre' := List.mem_reverse.mp hpre
        rcases List.mem_append.mp hpre' with h1 | hrec
        · rcases List.mem_append.mp h1 with hmem | hctor
          · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hmem; exact nomatch hEq
          · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hctor; exact nomatch hEq
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hrec; exact nomatch hEq
      · exact henv
    obtain ⟨⟨m, mem, _, _, hm, hname, _⟩, _, _, _, _⟩ := h.tables_ok tbl htbl
    have hTfresh : env.find? tbl.structName = none := by
      rw [← hname]
      exact h.names_fresh (UniformBlockSpec.memberInfo mem) (by
        simp only [blockInfos, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (List.mem_map_of_mem (List.mem_of_getElem? hm)))))
    exact Ix.Kernel.Expr.noProjAt_of_constsResolve hTfresh v (hthm.resolve cv v hmemEnv)
  obtain ⟨u₄, _, hext, _⟩ := stageUniformTables u₃ spec.tables hfr hnd hnres hwfT hnp hcross hthmR
    (fun pre tbl suf hsp m₂ hac φ i hi =>
      towerEntryLaw_uniform u h u₃ hDin hDnames hDinj' hsp hnp hac φ hi)
  rw [h.env_eq, envAfterTables]
  exact ⟨u₄, hext⟩

/-- **Stage-4 soundness (`ThmValOk`-free host fold variant)**: folds all optional
projection tables (`spec.tables`) from `envAfterRecs spec env` to `env₂`,
preserving `lfpBlocks`. -/
theorem stageUniformTables_checked_noThm
    {V : Type w} [SetTheory V] {md : Mode} {μ : CheckMode}
    {env env₂ : Env md} {spec : UniformBlockSpec md} {w : UniformBlockWitness md}
    (u : EnvModelU V μ env)
    (h : UniformBlockProof (rulesJW (md := md)) env spec env₂ w)
    (u₃ : EnvModelU V μ (envAfterRecs spec env))
    (hDinj : ∃ D ∈ u₃.lfpBlocks, D.names = spec.memberNames ∧
      ∀ ψ c j fs, D.inj ψ c j fs =
        injW (D.w ψ) j (if D.w ψ = 0 then pt else mkTower (fs ++ [pt]))) :
    ∃ u₄ : EnvModelU V μ env₂, u₄.lfpBlocks = u₃.lfpBlocks := by
  obtain ⟨D, hDin, hDnames, hDinj'⟩ := hDinj
  obtain ⟨hfr, hnd, hnres, hwfT, hnp, hcross⟩ := stageUniformTables_premises u h u₃
  obtain ⟨u₄, _, hlfp⟩ := stageUniformTablesNoExt u₃ spec.tables hfr hnd hnres hwfT hnp hcross
    (fun pre tbl suf hsp m₂ hac φ i hi =>
      towerEntryLaw_uniform u h u₃ hDin hDnames hDinj' hsp hnp hac φ hi)
  rw [h.env_eq, envAfterTables]
  exact ⟨u₄, hlfp⟩

end TopLevel

end Ix.Kernel.Model.Uniform
