module

public import IxCK.Kernel.Semantics.DeclJ
public import IxCK.Kernel.Model.JudgeRules
public import IxCK.Kernel.Model.JudgeSound
public import IxCK.Kernel.Model.DeclWeakenRules
public import IxCK.Kernel.Model.PartitionCoherence
public import IxCK.Kernel.Verify.CoreFastThmBlind
public import IxCK.Kernel.Verify.Rules.Bridge
public import IxCK.Kernel.Verify.Silent
import IxCK.Kernel.Rules.Inversion
import IxCK.Kernel.Rules.Transport
import IxCK.Kernel.Rules.ThmBlind
import IxCK.Kernel.Verify.InferLemmas

@[expose] public section

/-!
# Additive `JudgementsW`: `Judgements` extended with `whnf` (D13 §1–§2)

`Semantics.Judgements md` (`Semantics/DeclJ.lean`) carries the five relations
used by non-uniform declaration records (`annot`, `infer`, `defeq`, `sort`,
`isZero`). The uniform inductive installer and positivity walk also call `whnf`.

To stay 100% strictly additive (zero modifications to existing `Judgements`,
`DeclRunJ`, `CoreFastThmBlind`, or any existing route), this module defines
`JudgementsW md` extending `Judgements md` with a `whnf` relation, together with:

* `rulesJW` (where `whnf := Rules.Red`),
* `rulesJNDW` (where `whnf := Rules.RedND`, for `CoreFastThmBlind` / `IxVM-C`),
* `runJW μ F` (where `whnf := fun env d e w => whnf μ env F d e = .ok w`),
* `JudgementsWHom` + `rulesJNDW_to_rulesJW`,
* `JudgementsWWeaken` + `judgementsWWeaken_rulesJW` / `judgementsWWeaken_rulesJNDW`,
* `WhnfClaimJ` (exact `Rules.RedSem` shape: frame preservation + `LeavesSub` +
  reduct reads + graded + `interp` equality), `JudgeSoundW`, and `JudgeInvW`
  (carrying the D13 §1.2 class `I0` inversions `infer_fvar`, `infer_const`,
  `infer_app`, `whnf_rigid` plus derived `mkAppN`/`openPis` lemmas),
* complete instances for both `rulesJW` and `runJW`.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam ConstantInfo ConstantVal
  BinderMeta EnvExt openPisAtFvars)
open Ix.Kernel.Rules (Annot Infer DefEq Red InferND DefEqND RedND isSortOrPi)

universe w

/-! ## The extended judgement package -/

/-- **A judgement package with `whnf`**: extends `Judgements md` additively. -/
structure JudgementsW (md : Mode) extends Judgements md where
  /-- `w` is a weak head normal form reduct of `e` at depth `d`. -/
  whnf : Env md → Nat → Expr md → Expr md → Prop

/-- The kernel's fueled runs at fuel `F`, with `whnf`. -/
def runJW (μ : CheckMode) (F : Nat) : JudgementsW md where
  toJudgements := runJ μ F
  whnf env d e w := Ix.Kernel.whnf μ env F d e = .ok w

/-- The rules-tier derivation package, with `whnf := Rules.Red`. -/
def rulesJW : JudgementsW md where
  toJudgements := rulesJ
  whnf env d e w := Red env d e w

/-- The theorem-blind (`Red.deltaThm`-free) rules package, with `whnf := Rules.RedND`. -/
def rulesJNDW : JudgementsW md where
  toJudgements := rulesJND
  whnf env d e w := RedND env d e w

/-! ## Morphisms and environment weakening -/

/-- A covariant morphism between `JudgementsW` packages (all six relational
judgements used by inductive blocks and positivity derivations, without
requiring `thmValue` agreement since inductive blocks introduce no theorems). -/
structure JudgementsWHom (J₁ J₂ : JudgementsW md) : Prop where
  annot : ∀ {env d e e'}, J₁.annot env d e e' → J₂.annot env d e e'
  infer : ∀ {env d e t}, J₁.infer env d e t → J₂.infer env d e t
  defeq : ∀ {env d a b}, J₁.defeq env d a b → J₂.defeq env d a b
  sort : ∀ {env d t u}, J₁.sort env d t u → J₂.sort env d t u
  isZero : ∀ {u}, J₁.isZero u → J₂.isZero u
  whnf : ∀ {env d e w}, J₁.whnf env d e w → J₂.whnf env d e w

/-- Build a `JudgementsWHom` from a `JudgementsHom` plus a `whnf` map. -/
theorem JudgementsWHom.ofHom {J₁ J₂ : JudgementsW md}
    (h : JudgementsHom J₁.toJudgements J₂.toJudgements)
    (hw : ∀ {env d e w}, J₁.whnf env d e w → J₂.whnf env d e w) :
    JudgementsWHom J₁ J₂ where
  annot := h.annot
  infer := h.infer
  defeq := h.defeq
  sort := h.sort
  isZero := h.isZero
  whnf := hw

/-- Every theorem-blind derivation in `rulesJNDW` embeds into `rulesJW`. -/
theorem rulesJNDW_to_rulesJW : JudgementsWHom (rulesJNDW (md := md)) (rulesJW (md := md)) :=
  JudgementsWHom.ofHom rulesJND_to_rulesJ (fun h => Ix.Kernel.Rules.redND_self h)

/-- Every `.verified` fueled run in `runJW .verified F` embeds into `rulesJW`. -/
theorem runJW_to_rulesJW (F : Nat) :
    JudgementsWHom (runJW (md := md) .verified F) (rulesJW (md := md)) where
  annot := fun {env d e _} ha =>
    Ix.Kernel.annotateSilent_rules .verified env false F d
      ((Ix.Kernel.toSilent_annotate_false .verified env F d e).symm.trans
        (congrArg Ix.Kernel.toSilent ha))
  infer := fun hi => Ix.Kernel.Rules.inferTypeCore_bridge hi
  defeq := fun hd => Ix.Kernel.Rules.isDefEqCore_bridge hd
  sort := fun {env _ _ _} hs => Ix.Kernel.Rules.ensureSort_bridge (Ix.Kernel.Rules.bridge env F).2.1 hs
  isZero := fun hz => Ix.Kernel.Rules.isEquiv_zero_sound hz
  whnf := fun hw => Ix.Kernel.Rules.whnf_bridge hw

/-- A `JudgementsW` package whose relations weaken along `EnvExt`. -/
structure JudgementsWWeaken (J : JudgementsW md) : Prop
    extends JudgementsWeaken J.toJudgements where
  whnf : ∀ {E X : Env md} {d : Nat} {e w : Expr md},
    EnvExt E X → J.whnf E d e w → J.whnf X d e w

/-- `rulesJW` weakens along every `EnvExt`. -/
theorem judgementsWWeaken_rulesJW : JudgementsWWeaken (rulesJW (md := md)) where
  toJudgementsWeaken := judgementsWeaken_rulesJ
  whnf := fun hx h => Red.weaken hx h

/-- `rulesJNDW` weakens along every `EnvExt`. -/
theorem judgementsWWeaken_rulesJNDW : JudgementsWWeaken (rulesJNDW (md := md)) where
  toJudgementsWeaken := judgementsWeaken_rulesJND
  whnf := fun hx h => RedND.weaken_thmBlind (Ix.Kernel.EnvExtThmBlind.of_envExt hx) h

/-! ## Soundness contract (`WhnfClaimJ` and `JudgeSoundW`) -/

section Sound

variable {V : Type w} [SetTheory V]

/-- **`whnf` soundness at a model** (the exact shape of `Rules.RedSem`):
a framed, graded, readable subject reduces to a framed term whose leaves are a
subset of the input's, which reads, is graded, and interprets identically. -/
def WhnfClaimJ (J : JudgementsW md) {env : Env md} (m : EnvModel V env)
    (φ : LevelParam → Nat) : Prop :=
  ∀ {d : Nat} {e w : Expr md}, J.whnf env d e w →
    Rules.Frame d e →
    ∀ {Δa : List AnnotTerm} {ea : AnnotTerm},
      CtxOk m φ d Δa e →
      denoteMeta m.acval env φ d e = some ea →
      Rules.Graded V Δa ea →
      Rules.Frame d w ∧ Rules.LeavesSub w e ∧
        ∃ wa, denoteMeta m.acval env φ d w = some wa ∧
          Rules.Graded V Δa wa ∧
          ∀ ρ : Nat → V, Sat V Δa ρ → interp V ρ ea = interp V ρ wa

/-- **Extended soundness contract**: `JudgeSound` plus `WhnfClaimJ`. -/
structure JudgeSoundW (J : JudgementsW md) {env : Env md} (m : EnvModel V env) : Prop
    extends JudgeSound J.toJudgements m where
  whnf : ∀ φ, WhnfClaimJ J m φ

/-- `rulesJW` satisfies `JudgeSoundW` at any `EnvModelM`. -/
theorem judgeSoundW_rulesJW {μ : CheckMode} {env : Env md} (mp : EnvModelM V μ env) :
    JudgeSoundW rulesJW mp.base2 where
  toJudgeSound := judgeSound_rulesJ_of mp
  whnf := fun _ _ _ _ hr => Rules.red_sound (fun ψ => Rules.RulesInputs.ofSem mp ψ) hr

/-- `runJW μ F` satisfies `JudgeSoundW` at any `EnvModelM` in verified mode. -/
theorem judgeSoundW_runJW {μ : CheckMode} (hμ : μ.verifiedChecks = true) {env : Env md}
    (mp : EnvModelM V μ env) (F : Nat) :
    JudgeSoundW (runJW μ F) mp.base2 where
  toJudgeSound := judgeSound_runJ hμ mp F
  whnf := by
    obtain rfl : μ = .verified := CheckMode.eq_verified hμ
    intro φ d e w hrun
    exact Rules.red_sound (fun ψ => Rules.RulesInputs.ofSem mp ψ)
      (Ix.Kernel.Rules.whnf_bridge hrun)

end Sound

/-! ## Inversion contract (`JudgeInvW`) and D13 §1.2 class `I0` lemmas -/

/-- **Extended syntactic inversions** for uniform inductives (`JudgeInv` plus
`fvar`, `const`, `app`, and `whnf` rigidity on sorts and `∀`). -/
structure JudgeInvW (J : JudgementsW md) : Prop extends JudgeInv J.toJudgements where
  /-- a free variable infers its annotated type -/
  infer_fvar : ∀ {env : Env md} {d i : Nat} {ty t : Expr md},
    J.infer env d (.fvar i ty) t → t = ty
  /-- a constant infers its instantiated stored type -/
  infer_const : ∀ {env : Env md} {d : Nat} {n : Key md} {us : List Level} {t : Expr md},
    J.infer env d (.const n us) t →
    ∃ ci, env.find? n = some ci ∧ ci.isTowerEntry = false ∧
      us.length = ci.toConstantVal.levelParams.length ∧
      t = ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us
  /-- an application infers via a `whnf` to a `∀` and a `defeq` on the argument -/
  infer_app : ∀ {env : Env md} {d : Nat} {f a t : Expr md},
    J.infer env d (.app f a) t →
    ∃ tf ty body mt ta, J.infer env d f tf ∧ J.whnf env d tf (.forallE ty body mt) ∧
      J.infer env d a ta ∧ J.defeq env d ta ty ∧ t = body.instantiate1 a
  /-- a sort or `∀` reduces only to itself -/
  whnf_rigid : ∀ {env : Env md} {d : Nat} {e e' : Expr md},
    J.whnf env d e e' → isSortOrPi e = true → e' = e

/-- `rulesJW` satisfies `JudgeInvW`. -/
theorem judgeInvW_rulesJW : JudgeInvW (md := md) rulesJW where
  toJudgeInv := judgeInv_rulesJ
  infer_fvar := fun h => Ix.Kernel.Rules.Infer.fvar_inv h
  infer_const := fun h => Ix.Kernel.Rules.Infer.const_inv h
  infer_app := fun h => Ix.Kernel.Rules.Infer.app_inv h
  whnf_rigid := fun h he => Ix.Kernel.Rules.Red.rigid h he

/-- `runJW μ F` satisfies `JudgeInvW` in verified mode. -/
theorem judgeInvW_runJW {μ : CheckMode} (hμ : μ.verifiedChecks = true) (F : Nat) :
    JudgeInvW (md := md) (runJW μ F) := by
  obtain rfl : μ = .verified := CheckMode.eq_verified hμ
  refine
    { toJudgeInv := judgeInv_runJ hμ F
      infer_fvar := fun h =>
        Ix.Kernel.Rules.Infer.fvar_inv (Ix.Kernel.Rules.inferTypeCore_bridge h)
      infer_const := fun h =>
        Ix.Kernel.Rules.Infer.const_inv (Ix.Kernel.Rules.inferTypeCore_bridge h)
      infer_app := ?_
      whnf_rigid := fun h he =>
        Ix.Kernel.Rules.Red.rigid (Ix.Kernel.Rules.whnf_bridge h) he }
  intro env d f a t h
  obtain ⟨tf, ty, body, mb, htf, hwf, rfl, ta, hta, hde⟩ :=
    Ix.Kernel.inferTypeCore_app_inv' h
  exact ⟨tf, ty, body, mb, ta, htf, hwf, hta, hde, rfl⟩

/-! ## Derived inversion helpers over any `JudgeInvW` (D13 §1.2 class `I0`) -/

section DerivedInv

variable {J : JudgementsW md} (hI : JudgeInvW J)
include hI

theorem JudgeInvW.whnf_sort_eq {env : Env md} {d : Nat} {u : Level} {e' : Expr md}
    (h : J.whnf env d (.sort u) e') : e' = .sort u :=
  hI.whnf_rigid h rfl

theorem JudgeInvW.whnf_forallE_eq {env : Env md} {d : Nat} {ty body e' : Expr md}
    {mb : BinderMeta} (h : J.whnf env d (.forallE ty body mb) e') :
    e' = .forallE ty body mb :=
  hI.whnf_rigid h rfl

/-- Inverting an inferred `mkAppN` spine gives an inference for the head and every argument. -/
theorem JudgeInvW.infer_mkAppN_inv {env : Env md} {d : Nat} :
    ∀ {f : Expr md} {as : List (Expr md)} {t : Expr md},
      J.infer env d (Expr.mkAppN f as) t →
      (∃ tf, J.infer env d f tf) ∧ ∀ a ∈ as, ∃ ta, J.infer env d a ta
  | f, [], t, h => ⟨⟨t, h⟩, fun _ ha => nomatch ha⟩
  | f, a :: as, t, h => by
    dsimp only [Expr.mkAppN] at h
    obtain ⟨⟨tfa, hfa⟩, hrest⟩ := infer_mkAppN_inv h
    obtain ⟨tf, _, _, _, ta, htf, _, hta, _, _⟩ := hI.infer_app hfa
    refine ⟨⟨tf, htf⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨ta, hta⟩
    · exact hrest x hx

/-- The head of a well-typed application spine is well-typed. -/
theorem JudgeInvW.infer_mkAppN_fn_inv {env : Env md} {d : Nat} {f : Expr md}
    {as : List (Expr md)} {t : Expr md} (h : J.infer env d (Expr.mkAppN f as) t) :
    ∃ tf, J.infer env d f tf :=
  (hI.infer_mkAppN_inv h).1

/-- Every argument of a well-typed application spine is well-typed. -/
theorem JudgeInvW.infer_mkAppN_args_inv {env : Env md} {d : Nat} {f : Expr md}
    {as : List (Expr md)} {t : Expr md} (h : J.infer env d (Expr.mkAppN f as) t) :
    ∀ a ∈ as, ∃ ta, J.infer env d a ta :=
  (hI.infer_mkAppN_inv h).2

/-- A well-typed `∀` has a well-typed domain of some sort `u`. -/
theorem JudgeInvW.infer_forallE_dom_sort {env : Env md} {d : Nat} {ty body t : Expr md}
    {mb : BinderMeta} (h : J.infer env d (.forallE ty body mb) t) :
    ∃ s u, J.infer env d ty s ∧ J.sort env d s u := by
  obtain ⟨s, u, _, _, hty, hsu, _, _, _, _⟩ := hI.infer_forallE h
  exact ⟨s, u, hty, hsu⟩

/-- Opening `n` `∀`-binders of a well-typed type yields a well-typed body of some sort. -/
theorem JudgeInvW.infer_openPis_body {env : Env md} :
    ∀ (n : Nat) {d : Nat} {e t : Expr md} {v₀ : Level} {fvs : List (Expr md)}
      {opened : Expr md},
      openPisAtFvars n e d = some (fvs, opened) →
      J.infer env d e t → J.sort env d t v₀ →
      ∃ (tb : Expr md) (vb : Level),
        J.infer env (d + n) opened tb ∧ J.sort env (d + n) tb vb := by
  intro n d e t v₀ fvs opened hop hi hs
  obtain ⟨tb, vb, h1, h2, _, _⟩ := piBitsJ hI.toJudgeInv n hop hi hs
  exact ⟨tb, vb, h1, h2⟩

end DerivedInv

end Ix.Kernel.Model.Uniform
