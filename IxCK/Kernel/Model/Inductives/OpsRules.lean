module

public import IxCK.Kernel.Model.JudgeRules
public import IxCK.Kernel.Semantics.JudgeInRules
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJ
public import IxCK.Kernel.Verify.Inductives.PosDerivInv
public import IxCK.Kernel.Verify.Inductives.PosDerivFun
import IxCK.Kernel.Verify.Rules.RedScoped

public section

/-!
# Operations judged by the rules

The uniform block's model step reads its record's operations through the
derivation package: `OpsJudged ops rulesJ` says every accepted call of `ops` is a
derivation of the rules. A record over any package inside the rules
(`JudgeInRules`) gives it, and the kernel's verified runs are one such package.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics (Judgements)

variable {md : Mode}

/-- A derivation at the rules tier whose record is the run's table, from a
derivation at any package that maps into the rules tier. -/
theorem posD_to_rulesJ {J : Judgements md} {env : Env md} {ctx : NestCtx md}
    {tbl : List (NestCtorNf md)}
    (hw : ∀ {d e w}, J.whnf env d e w → Rules.Red env d e w)
    (hi : ∀ {d e t}, J.infer env d e t → Rules.Infer env .full d e t)
    (hs : ∀ {d t u}, J.sort env d t u → (Model.rulesJ (md := md)).sort env d t u)
    {j : PosJ md} {ts : List (PosTree md)} (h : PosD J env ctx (· ∈ tbl) j ts) :
    PosD (Model.rulesJ (md := md)) env ctx (· ∈ tbl) j ts :=
  PosD.map hw hi hs (fun _ hx => hx) h

end Ix.Kernel

namespace Ix.Kernel.Model

open Ix.Kernel (CheckMode CheckerOps CheckM Env Expr NestCtx NestCtorNf NestFieldKind PosTree
  MemberCtorD PosD opsJ fueledOps)
open Ix.Kernel.Semantics (Judgements JudgeInRules OpsJudged runJ judgeInRules_runJ
  opsJudged_fueledOps)

theorem judgeInRules_rulesJ : JudgeInRules (rulesJ (md := md)) where
  annot h := h
  infer h := h
  defeq h := h
  sort h := h
  whnf h := h

/-- Operations judged by a package inside the rules are judged by the rules. -/
theorem _root_.Ix.Kernel.Semantics.OpsJudged.rules {ops : CheckerOps md (CheckM md)} {J : Judgements md}
    (hO : OpsJudged ops J) (hR : JudgeInRules J) : OpsJudged ops rulesJ :=
  hO.mono (fun _ _ _ _ h => hR.annot h) (fun _ _ _ _ h => hR.infer h)
    (fun _ _ _ _ h => hR.defeq h) (fun _ _ _ _ h => hR.sort h) (fun _ _ _ _ h => hR.whnf h)

/-- The verified runs are judged by the rules, at every fuel. -/
theorem opsJudged_fueledOps_rulesJ {μ : CheckMode} (hμ : μ.verifiedChecks = true) (F : Nat) :
    OpsJudged (fueledOps (md := md) μ F) rulesJ :=
  (opsJudged_fueledOps μ F).rules (judgeInRules_runJ hμ F)

/-- **Operations judged by the rules**, bundled: the model step's lemmas take one
implicit `O : RulesOps md` where the run tier took a fuel, and read every accepted
call of `O.ops` as a derivation through `O.judged`. -/
structure RulesOps (md : Ix.Kernel.Mode) where
  ops : CheckerOps md (CheckM md)
  judged : OpsJudged ops rulesJ

/-- The verified runs at fuel `F`, as operations judged by the rules. -/
@[expose, reducible] def runOps (F : Nat) : RulesOps md :=
  ⟨fueledOps .verified F, opsJudged_fueledOps_rulesJ rfl F⟩

/-- **A positivity derivation over judged operations is one over the rules.** -/
theorem memberCtorD_rulesJ_of_ops {ops : CheckerOps md (CheckM md)}
    (hO : OpsJudged ops rulesJ) {env : Env md} {ctx : NestCtx md}
    {R : NestCtorNf md → Prop} {nF : Nat} {crest tyN : Expr md}
    {ks : List NestFieldKind} {ts : List (PosTree md)}
    (hd : MemberCtorD (opsJ ops) env ctx R nF crest ks tyN ts) :
    MemberCtorD rulesJ env ctx R nF crest ks tyN ts := by
  obtain ⟨nds, cur, htele, rest⟩ := hd
  exact ⟨nds, cur, PosD.map (fun h => hO.whnf _ _ _ _ h) (fun h => hO.infer _ _ _ _ h)
    (fun h => hO.sort _ _ _ _ h) (fun _ h => h) htele, rest⟩

/-- Operations judged by the rules reduce within scope, at a well-formed environment. -/
theorem _root_.Ix.Kernel.Semantics.OpsJudged.whnf_wscoped {ops : CheckerOps md (CheckM md)} (hO : OpsJudged ops rulesJ)
    {env : Env md} (hwf : Ix.Kernel.EnvWF env) {d : Nat} {e w : Expr md}
    (h : ops.whnf env d e = .ok w) (hw : Expr.WScoped d e) : Expr.WScoped d w :=
  Rules.Red.wscoped hwf (hO.whnf _ _ _ _ h) hw

/-- Operations judged by the rules keep a term free of loose bound variables when
they reduce it, at a well-formed environment. -/
theorem _root_.Ix.Kernel.Semantics.OpsJudged.whnf_looseBVars {ops : CheckerOps md (CheckM md)} (hO : OpsJudged ops rulesJ)
    {env : Env md} (hwf : Ix.Kernel.EnvWF env) {d : Nat} {e w : Expr md}
    (h : ops.whnf env d e = .ok w) (hb : e.looseBVarsBounded 0 = true) :
    w.looseBVarsBounded 0 = true :=
  Rules.Red.looseBVars hwf (hO.whnf _ _ _ _ h) hb

end Ix.Kernel.Model
