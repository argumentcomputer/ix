import IxVM_A_Refinement.Decl.ModeledRecsObs
import IxCK.Kernel.Model.Inductives.Uniform.BlockChecked
import IxCK.Kernel.Inductives.SumInstall
import IxVM_A_Refinement.Assembly.FoldClause
import IxVM_A_Refinement.Assembly.FoldClauseSteps
import IxVM_A_Refinement.Assembly.LevelClauses
import IxVM_A_Refinement.Assembly.TypingRecLate
import IxVM_A_Refinement.Decl.PrefixInv
import IxCK.Kernel.Model.StoreArKeep
import IxCK.Kernel.Model.StoreRecShape
import IxCK.Kernel.Model.StoreFold
import IxCK.Kernel.Model.StoreCompanions

/-! # Modeled recursor specification bridge and store/invariant preservation

Connects the IxVM-A modeled recursor observation payload (`ModeledRecsObsData`,
`FamilyReconModel.recTypeAt`, `FamilyReconModel.ruleBody`, `FamilyReconModel.fieldsClassify`)
to the declarative uniform recursor specification (`ClassGen`, `classGenRecTy`, `classGenRule`,
`RecCtorCheckedJ`), and proves non-model store, companion, and fold-invariant preservation across
`env₂ = consRecs spec.recs env`:

1. **Section 1**: `RecCtorFieldsCheckedJ` (parameterized by the `dfvs`/`ws` link predicate) and
   `uInstPisWith_eq_instPisWith`.
2. **Section 2**: Exact de-Bruijn ↔ fvar correspondence algebra (`substBVars`, `abstractRange`,
   `closeTelescope`, `closeLams`, `openPisAtFvars`, `instPisWith`, `targetPiDomsWith`, `invPosOf`).
3. **Section 3**: `ClassGen` witness construction from `obs.flat` (`motive_slots`, `motive_count`,
   `minor_slots`, `minor_count`, `member_classes`, `g_pre`), exact correspondence theorems
   (`recTypeAt_eq_classGenRecTy`, `ruleBody_eq_classGenRule`), and K.53′ / `RecCtorCheckedJ`
   (`fieldsClassify_recCtorChecked`).
4. **Section 4**: Non-model store, companion, and fold-invariant preservation along
   `env₂ = consRecs spec.recs env` (`hashKeyed_consRecs`, `auxRootSynced_consRecs`,
   `thmLevels_consRecs`, `storeArR_consRecs`, `lvClauses_consRecs`, `coreCompanions_consRecs`,
   `etaStable_consRecs`, `scopedLoadFacts_consRecs`, `storeInv_consRecs`, `recK_consRecs`,
   `recShape_consRecs`, `foldStoreInv_consRecs`). -/

namespace IxVM.Refinement.Decl

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Refinement.Core
open IxVM.Refinement.Binding.FamilyFlat
open IxVM.Refinement.Binding.FamilyRecon
open Ix.Kernel (Mode Env Expr Key Level LevelParam BinderMeta PropWhen
  ConstantInfo ConstantVal IndCaps RecRule RecRuleFire ProjTable EnvExt
  openPisAtFvars closeTelescope instPisWith ClassKey ClassSlot ClassRead
  targetAbs targetHoles TargetMajor targetCtorAt targetPiDomsWith
  ClassField ClassCtor closeLams ClassGen classBinder classGenRecTy classGenRule)
open Ix.Kernel.Semantics (Judgements WrapRel WrapDom letFree)
open Ix.Kernel.Model (rulesJ ArRes ConstArR StoreArR BoolLvPinned RecShape RecAt HasModel
  ThmTyped EtaTowers pwBit)
open Ix.Kernel.Model.Uniform (UniformCtorSpec UniformMemberSpec UniformRecSpec UniformBlockSpec
  consInfos consInfos_nil consInfos_cons consInfos_append consInfos_eq_append consInfos_envExt
  consInfos_find?_mem consInfos_find?_fresh consRecsBare consRecs uInstPisWith
  JudgementsW JudgementsWHom exprMemberFree exprNoFvarIn
  ExprEqPW FvarLeavesMatch RecClassMatchJ RecFieldK53J RecCtorCheckedJ RecRootCtorWalkJ)

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-! ## Section 1: `uInstPisWith` Equivalence and Parameterized `RecCtorFieldsCheckedJ` -/

section UniformRecBridge

variable {md : Mode}

theorem uInstPisWith_eq_instPisWith : ∀ (args : List (Expr md)) (e : Expr md),
    uInstPisWith args e = instPisWith args e
  | [], _ => rfl
  | a :: as, .forallE _ b _ => uInstPisWith_eq_instPisWith as (b.instantiate1 a)
  | _ :: _, .bvar _ | _ :: _, .fvar _ _ | _ :: _, .sort _ | _ :: _, .const _ _
  | _ :: _, .app _ _ | _ :: _, .lam _ _ _ | _ :: _, .letE _ _ _ _ | _ :: _, .lit _
  | _ :: _, .proj _ _ _ => rfl

/-- Per-constructor field classification and K.53′ check (parameterized version of
`BlockChecked.RecCtorCheckedJ` over the `dfvs`/`ws` link predicate so both flat blocks,
outside container classes, and Pass-3 root positivity walks instantiate it directly). -/
def RecCtorFieldsCheckedJ (J : JudgementsW md) (env : Env md) (spec : UniformBlockSpec md)
    (g : ClassGen md) (memberSynTys : List (Expr md))
    (link : List (Expr md) → List (Expr md) → Prop)
    (c : Nat) (ci : TargetMajor md) (x : ClassCtor md) : Prop :=
  x.kinds.length = x.nF ∧
  instPisWith ci.ds (targetCtorAt ci x.cv) = some x.tyD ∧
  (∃ bsN resN, x.tyN.stripPis x.nF = some (bsN, resN) ∧
    ∀ (i t tl : Nat), x.kinds[i]? = some (ClassField.recursive t tl) →
      (bsN.getD i default).1.fvarsBelow spec.nP ∧
      (bsN.getD i default).1.looseBVarsBounded i = true) ∧
  ∃ dfvs dres ws,
    openPisAtFvars x.nF x.tyD spec.nP = some (dfvs, dres) ∧
    targetPiDomsWith dfvs x.tyN = some ws ∧
    ws.length = x.nF ∧
    (∃ us_r, dres.getAppFn = .const ci.ind us_r) ∧
    dres.getAppArgs.length = ci.nPc + ci.nIdx ∧
    (∀ a ∈ dres.getAppArgs.drop ci.nPc, exprMemberFree spec.memberNames a = true) ∧
    (c < spec.members.length → dres.getAppArgs.take spec.nP = g.params) ∧
    link dfvs ws ∧
    ∀ i, i < x.nF →
      let w_i := ws.getD i default
      match x.kinds.getD i .ordinary with
      | .ordinary => True
      | .recursive t tele =>
        t < g.cls.length ∧
        let ct := g.cls.getD t default
        ∃ xs leaf I' us',
          openPisAtFvars tele w_i (spec.nP + i) = some (xs, leaf) ∧
          leaf.getAppFn = .const I' us' ∧
          I' = ct.ind ∧
          us'.length = ct.lvls.length ∧
          (∀ φ : LevelParam → Nat, us'.map (Level.eval φ) = ct.lvls.map (Level.eval φ)) ∧
          leaf.getAppArgs.length = ct.nPc + ct.nIdx ∧
          (∀ xfv ∈ xs, exprMemberFree spec.memberNames xfv.fvarTypeD = true) ∧
          (∀ a ∈ leaf.getAppArgs.drop ct.nPc, exprMemberFree spec.memberNames a = true) ∧
          ∀ p, p < ct.nPc → ∃ d₁ d₂,
            ct.ds[p]? = some d₁ ∧ leaf.getAppArgs[p]? = some d₂ ∧
            (ExprEqPW d₁ d₂ ∨
             (d₁.looseBVarsBounded 0 = true ∧ FvarLeavesMatch g.params d₁ ∧
              d₂.looseBVarsBounded 0 = true ∧ FvarLeavesMatch (g.params ++ dfvs.take i ++ xs) d₂ ∧
              J.defeq env (spec.nP + i + tele) d₁ d₂) ∨
             (d₂.fvarsBelow spec.nP ∧
              ∃ d₂', ExprEqPW d₂ d₂' ∧
                d₁.looseBVarsBounded 0 = true ∧ FvarLeavesMatch g.params d₁ ∧
                d₂'.looseBVarsBounded 0 = true ∧ FvarLeavesMatch g.params d₂' ∧
                J.defeq env (spec.nP + spec.members.length)
                  (targetAbs spec.memberNames (spec.lps.map .param)
                    (targetHoles memberSynTys spec.nP) d₁)
                  (targetAbs spec.memberNames (spec.lps.map .param)
                    (targetHoles memberSynTys spec.nP) d₂')))

theorem RecCtorFieldsCheckedJ.toRecCtorCheckedJ {J : JudgementsW md} {env : Env md}
    {spec : UniformBlockSpec md} {g : ClassGen md} {memberSynTys : List (Expr md)}
    {c : Nat} {ci : TargetMajor md} {x : ClassCtor md}
    (hfn : ∀ dfvs dres, openPisAtFvars x.nF x.tyD spec.nP = some (dfvs, dres) →
      dres.getAppFn = .const ci.ind ci.lvls)
    (h : RecCtorFieldsCheckedJ J env spec g memberSynTys
      (fun dfvs ws =>
        (g.cls.length = spec.members.length ∧
          ∀ i, i < x.nF → ExprEqPW (dfvs.getD i default).fvarTypeD (ws.getD i default)) ∨
        (c < spec.members.length ∧ RecRootCtorWalkJ J env spec g memberSynTys c x dfvs ws) ∨
        spec.members.length ≤ c)
      c ci x) :
    RecCtorCheckedJ J env spec g memberSynTys c ci x := by
  obtain ⟨h1, h2, h3, dfvs, dres, ws, h4, h5, h6, _, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, by rw [uInstPisWith_eq_instPisWith]; exact h2, h3,
    dfvs, dres, ws, h4, h5, h6, hfn dfvs dres h4, h8, h9, h10, h11, h12⟩

end UniformRecBridge

/-! ## Section 2: Exact De-Bruijn ↔ Fvar Correspondence Algebra -/

section DeBruijnFvarAlgebra

variable {md : Mode}

theorem appSpine_eq_mkAppN (head : KExpr) (args : List KExpr) :
    appSpine head args = Expr.mkAppN head args := by
  unfold appSpine
  induction args generalizing head with
  | nil => rfl
  | cons a rest ih => exact ih (.app head a)

/-- Substitute loose `bvar (c + (vs.length - 1 - p))` (`p < vs.length`) by `vs[p]`
(outermost-first list `vs` of closed terms). -/
def substBVars (vs : List (Expr md)) : Nat → Expr md → Expr md
  | c, .bvar j =>
    if c ≤ j ∧ j < c + vs.length then vs.getD (c + vs.length - 1 - j) (.bvar j)
    else .bvar j
  | _, .fvar i ty => .fvar i ty
  | _, .sort u => .sort u
  | _, .const n us => .const n us
  | c, .app f a => .app (substBVars vs c f) (substBVars vs c a)
  | c, .lam ty b m => .lam (substBVars vs c ty) (substBVars vs (c + 1) b) m
  | c, .forallE ty b m => .forallE (substBVars vs c ty) (substBVars vs (c + 1) b) m
  | c, .letE ty v b l => .letE (substBVars vs c ty) (substBVars vs c v) (substBVars vs (c + 1) b) l
  | _, .lit l => .lit l
  | c, .proj s i e => .proj s i (substBVars vs c e)

theorem substBVars_nil : ∀ (c : Nat) (e : Expr md), substBVars [] c e = e
  | c, .bvar j => by simp only [substBVars, List.length_nil, Nat.add_zero]; split <;> [omega; rfl]
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f a => by simp only [substBVars, substBVars_nil c f, substBVars_nil c a]
  | c, .lam t b _ => by simp only [substBVars, substBVars_nil c t, substBVars_nil (c + 1) b]
  | c, .forallE t b _ => by simp only [substBVars, substBVars_nil c t, substBVars_nil (c + 1) b]
  | c, .letE t v b _ => by
    simp only [substBVars, substBVars_nil c t, substBVars_nil c v, substBVars_nil (c + 1) b]
  | c, .proj _ _ e => by simp only [substBVars, substBVars_nil c e]

theorem substBVars_mkAppN (vs : List (Expr md)) (c : Nat) (head : Expr md) (args : List (Expr md)) :
    substBVars vs c (Expr.mkAppN head args) =
      Expr.mkAppN (substBVars vs c head) (args.map (substBVars vs c)) := by
  induction args generalizing head with
  | nil => rfl
  | cons a rest ih => simp only [Expr.mkAppN, List.map_cons, ih, substBVars]

theorem substBVars_getAppFn (vs : List (Expr md)) (c : Nat) :
    ∀ (e : Expr md), (∀ a, e.getAppFn ≠ .bvar a) →
      (substBVars vs c e).getAppFn = substBVars vs c e.getAppFn
  | .app f a, h => substBVars_getAppFn vs c f h
  | .bvar j, h => (h j rfl).elim
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _ | .forallE _ _ _, _
  | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

theorem substBVars_getAppArgs (vs : List (Expr md)) (c : Nat) :
    ∀ (e : Expr md), (∀ a, e.getAppFn ≠ .bvar a) →
      (substBVars vs c e).getAppArgs = e.getAppArgs.map (substBVars vs c)
  | .app f a, h => by
    simp only [substBVars, Expr.getAppArgs, List.map_append, List.map_singleton,
      substBVars_getAppArgs vs c f h]
  | .bvar j, h => (h j rfl).elim
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _ | .forallE _ _ _, _
  | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

theorem substBVars_looseBVarsBounded {vs : List (Expr md)}
    (hvs : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) :
    ∀ (c : Nat) (e : Expr md), e.looseBVarsBounded (c + vs.length) = true →
      (substBVars vs c e).looseBVarsBounded c = true
  | c, .bvar j, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [substBVars]
    split
    · rename_i hcond
      have hidx : c + vs.length - 1 - j < vs.length := by omega
      have hget : vs.getD (c + vs.length - 1 - j) (.bvar j) = vs[c + vs.length - 1 - j] := by
        simp [List.getD_eq_getElem?_getD, hidx]
      rw [hget]
      exact Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le c)
        (hvs _ (List.getElem_mem hidx))
    · rename_i hcond
      simp only [Expr.looseBVarsBounded, decide_eq_true_eq]
      omega
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | c, .app f a, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [substBVars, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨substBVars_looseBVarsBounded hvs c f h.1, substBVars_looseBVarsBounded hvs c a h.2⟩
  | c, .lam t b _, h | c, .forallE t b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [substBVars, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨substBVars_looseBVarsBounded hvs c t h.1,
      substBVars_looseBVarsBounded hvs (c + 1) b (by rw [show c + 1 + vs.length = c + vs.length + 1 by omega]; exact h.2)⟩
  | c, .letE t v b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [substBVars, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨substBVars_looseBVarsBounded hvs c t h.1.1,
      substBVars_looseBVarsBounded hvs c v h.1.2⟩,
      substBVars_looseBVarsBounded hvs (c + 1) b (by rw [show c + 1 + vs.length = c + vs.length + 1 by omega]; exact h.2)⟩
  | c, .proj _ _ e, h => substBVars_looseBVarsBounded hvs c e h

theorem substBVars_fvarsBelow {vs : List (Expr md)} {bound : Nat}
    (hvs : ∀ v ∈ vs, v.fvarsBelow bound) :
    ∀ (c : Nat) (e : Expr md), e.fvarsBelow bound → (substBVars vs c e).fvarsBelow bound
  | c, .bvar j, _ => by
    simp only [substBVars]
    split
    · rename_i hcond
      have hidx : c + vs.length - 1 - j < vs.length := by omega
      have hget : vs.getD (c + vs.length - 1 - j) (.bvar j) = vs[c + vs.length - 1 - j] := by
        simp [List.getD_eq_getElem?_getD, hidx]
      rw [hget]
      exact hvs _ (List.getElem_mem hidx)
    · trivial
  | _, .fvar _ _, h => h
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => trivial
  | c, .app f a, ⟨hf, ha⟩ => ⟨substBVars_fvarsBelow hvs c f hf, substBVars_fvarsBelow hvs c a ha⟩
  | c, .lam t b _, ⟨ht, hb⟩ | c, .forallE t b _, ⟨ht, hb⟩ =>
    ⟨substBVars_fvarsBelow hvs c t ht, substBVars_fvarsBelow hvs (c + 1) b hb⟩
  | c, .letE t v b _, ⟨ht, hv, hb⟩ =>
    ⟨substBVars_fvarsBelow hvs c t ht, substBVars_fvarsBelow hvs c v hv,
      substBVars_fvarsBelow hvs (c + 1) b hb⟩
  | c, .proj _ _ e, he => substBVars_fvarsBelow hvs c e he

theorem fvarsBelow_of_hasFvar_false {bound : Nat} :
    ∀ (e : Expr md), e.hasFvar = false → e.fvarsBelow bound
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => nomatch h
  | .app f a, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨fvarsBelow_of_hasFvar_false f h.1, fvarsBelow_of_hasFvar_false a h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨fvarsBelow_of_hasFvar_false t h.1, fvarsBelow_of_hasFvar_false b h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨fvarsBelow_of_hasFvar_false t h.1.1, fvarsBelow_of_hasFvar_false v h.1.2,
      fvarsBelow_of_hasFvar_false b h.2⟩
  | .proj _ _ e, h => fvarsBelow_of_hasFvar_false e h

theorem fvarLeaves_eq_nil_of_hasFvar_false :
    ∀ (e : Expr md), e.hasFvar = false → e.fvarLeaves = []
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by simp [Expr.fvarLeaves]
  | .fvar _ _, h => nomatch h
  | .app f a, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.fvarLeaves, fvarLeaves_eq_nil_of_hasFvar_false f h.1,
      fvarLeaves_eq_nil_of_hasFvar_false a h.2]
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.fvarLeaves, fvarLeaves_eq_nil_of_hasFvar_false t h.1,
      fvarLeaves_eq_nil_of_hasFvar_false b h.2]
  | .letE t v b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.fvarLeaves, fvarLeaves_eq_nil_of_hasFvar_false t h.1.1,
      fvarLeaves_eq_nil_of_hasFvar_false v h.1.2, fvarLeaves_eq_nil_of_hasFvar_false b h.2]
  | .proj _ _ e, h => by
    simp [Expr.fvarLeaves, fvarLeaves_eq_nil_of_hasFvar_false e h]

theorem FvarLeavesMatch.of_hasFvar_false {fvs : List (Expr md)} {e : Expr md}
    (h : e.hasFvar = false) : FvarLeavesMatch fvs e := by
  intro l hl
  rw [fvarLeaves_eq_nil_of_hasFvar_false e h] at hl
  cases hl

theorem FvarLeavesMatch.mono_append {fvs extra : List (Expr md)} {e : Expr md}
    (h : FvarLeavesMatch fvs e) : FvarLeavesMatch (fvs ++ extra) e := by
  intro l hl
  obtain ⟨fv, hget, hty⟩ := h l hl
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  exact ⟨fv, by rwa [List.getElem?_append_left hlt], hty⟩

theorem substBVars_fvarLeavesMatch {fvs vs : List (Expr md)}
    (hvs : ∀ v ∈ vs, FvarLeavesMatch fvs v) :
    ∀ (c : Nat) (e : Expr md), FvarLeavesMatch fvs e → FvarLeavesMatch fvs (substBVars vs c e)
  | c, .bvar j, _ => by
    simp only [substBVars]
    split
    · rename_i hcond
      have hidx : c + vs.length - 1 - j < vs.length := by omega
      have hget : vs.getD (c + vs.length - 1 - j) (.bvar j) = vs[c + vs.length - 1 - j] := by
        simp [List.getD_eq_getElem?_getD, hidx]
      rw [hget]
      exact hvs _ (List.getElem_mem hidx)
    · exact FvarLeavesMatch.of_hasFvar_false rfl
  | _, .fvar _ _, h => h
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => FvarLeavesMatch.of_hasFvar_false rfl
  | c, .app f a, h => by
    intro l hl
    simp only [substBVars, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact substBVars_fvarLeavesMatch hvs c f (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact substBVars_fvarLeavesMatch hvs c a (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
  | c, .lam t b _, h | c, .forallE t b _, h => by
    intro l hl
    simp only [substBVars, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact substBVars_fvarLeavesMatch hvs c t (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact substBVars_fvarLeavesMatch hvs (c + 1) b (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
  | c, .letE t v b _, h => by
    intro l hl
    simp only [substBVars, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact substBVars_fvarLeavesMatch hvs c t (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact substBVars_fvarLeavesMatch hvs c v (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
    · exact substBVars_fvarLeavesMatch hvs (c + 1) b (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl
  | c, .proj _ _ e, h => by
    intro l hl
    simp only [substBVars, Expr.fvarLeaves] at hl
    exact substBVars_fvarLeavesMatch hvs c e (fun l' hl' => h l' (by simp [Expr.fvarLeaves, hl'])) l hl

theorem substBVars_constsResolve {env : Env md} {vs : List (Expr md)}
    (hvs : ∀ v ∈ vs, v.constsResolve env = true) :
    ∀ (c : Nat) (e : Expr md), e.constsResolve env = true →
      (substBVars vs c e).constsResolve env = true
  | c, .bvar j, _ => by
    simp only [substBVars]
    split
    · rename_i hcond
      have hidx : c + vs.length - 1 - j < vs.length := by omega
      have hget : vs.getD (c + vs.length - 1 - j) (.bvar j) = vs[c + vs.length - 1 - j] := by
        simp [List.getD_eq_getElem?_getD, hidx]
      rw [hget]
      exact hvs _ (List.getElem_mem hidx)
    · rfl
  | _, .fvar _ _, h | _, .sort _, h | _, .const _ _, h | _, .lit _, h => h
  | c, .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [substBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨substBVars_constsResolve hvs c f h.1, substBVars_constsResolve hvs c a h.2⟩
  | c, .lam t b _, h | c, .forallE t b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [substBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨substBVars_constsResolve hvs c t h.1, substBVars_constsResolve hvs (c + 1) b h.2⟩
  | c, .letE t v b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [substBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨substBVars_constsResolve hvs c t h.1.1, substBVars_constsResolve hvs c v h.1.2⟩,
      substBVars_constsResolve hvs (c + 1) b h.2⟩
  | c, .proj _ _ e, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [substBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, substBVars_constsResolve hvs c e h.2⟩

theorem substBVars_exprMemberFree {names : List (Key md)} {vs : List (Expr md)}
    (hvs : ∀ v ∈ vs, exprMemberFree names v = true) :
    ∀ (c : Nat) (e : Expr md), exprMemberFree names e = true →
      exprMemberFree names (substBVars vs c e) = true
  | c, .bvar j, _ => by
    simp only [substBVars]
    split
    · rename_i hcond
      have hidx : c + vs.length - 1 - j < vs.length := by omega
      have hget : vs.getD (c + vs.length - 1 - j) (.bvar j) = vs[c + vs.length - 1 - j] := by
        simp [List.getD_eq_getElem?_getD, hidx]
      rw [hget]
      exact hvs _ (List.getElem_mem hidx)
    · rfl
  | _, .fvar _ _, h | _, .sort _, h | _, .const _ _, h | _, .lit _, h => h
  | c, .app f a, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    simp only [substBVars, exprMemberFree, Bool.and_eq_true]
    exact ⟨substBVars_exprMemberFree hvs c f h.1, substBVars_exprMemberFree hvs c a h.2⟩
  | c, .lam t b _, h | c, .forallE t b _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    simp only [substBVars, exprMemberFree, Bool.and_eq_true]
    exact ⟨substBVars_exprMemberFree hvs c t h.1, substBVars_exprMemberFree hvs (c + 1) b h.2⟩
  | c, .letE t v b _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    simp only [substBVars, exprMemberFree, Bool.and_eq_true]
    exact ⟨⟨substBVars_exprMemberFree hvs c t h.1.1, substBVars_exprMemberFree hvs c v h.1.2⟩,
      substBVars_exprMemberFree hvs (c + 1) b h.2⟩
  | c, .proj _ _ e, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    simp only [substBVars, exprMemberFree, Bool.and_eq_true]
    exact ⟨h.1, substBVars_exprMemberFree hvs c e h.2⟩

theorem instantiate1_of_looseBVarsBounded {a : Expr md} :
    ∀ (c : Nat) (e : Expr md), e.looseBVarsBounded c = true → e.instantiate1 a c = e
  | c, .bvar j, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1]
    have h1 : j ≠ c := by omega
    have h2 : ¬ (j > c) := by omega
    simp [h1, h2]
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | c, .app f x, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, instantiate1_of_looseBVarsBounded c f h.1,
      instantiate1_of_looseBVarsBounded c x h.2]
  | c, .lam t b _, h | c, .forallE t b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, instantiate1_of_looseBVarsBounded c t h.1,
      instantiate1_of_looseBVarsBounded (c + 1) b h.2]
  | c, .letE t v b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, instantiate1_of_looseBVarsBounded c t h.1.1,
      instantiate1_of_looseBVarsBounded c v h.1.2, instantiate1_of_looseBVarsBounded (c + 1) b h.2]
  | c, .proj _ _ e, h => by
    simp only [Expr.instantiate1, instantiate1_of_looseBVarsBounded c e h]

theorem substBVars_instantiate1 {vs : List (Expr md)} {a : Expr md}
    (hvs : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) :
    ∀ (c : Nat) (e : Expr md), e.looseBVarsBounded (c + 1 + vs.length) = true →
      (substBVars vs (c + 1) e).instantiate1 a c = substBVars (vs ++ [a]) c e
  | c, .bvar j, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [substBVars]
    by_cases hlt : j < c
    · have h1 : ¬ (c + 1 ≤ j ∧ j < c + 1 + vs.length) := by omega
      have h2 : ¬ (c ≤ j ∧ j < c + (vs ++ [a]).length) := by omega
      simp only [h1, h2, ↓reduceIte, Expr.instantiate1]
      have hne : j ≠ c := by omega
      have hng : ¬ (j > c) := by omega
      simp [hne, hng]
    · by_cases heq : j = c
      · subst heq
        have h1 : ¬ (j + 1 ≤ j ∧ j < j + 1 + vs.length) := by omega
        have h2 : j ≤ j ∧ j < j + (vs ++ [a]).length := by simp
        simp only [h1, h2, ↓reduceIte, Expr.instantiate1, List.length_append, List.length_singleton]
        have hidx : j + (vs.length + 1) - 1 - j = vs.length := by omega
        rw [hidx]
        simp [List.getD_eq_getElem?_getD]
      · have h1 : c + 1 ≤ j ∧ j < c + 1 + vs.length := by omega
        have h2 : c ≤ j ∧ j < c + (vs ++ [a]).length := by simp; omega
        simp only [h1, h2, ↓reduceIte]
        set idx := c + 1 + vs.length - 1 - j
        have hidx_lt : idx < vs.length := by omega
        have hidx2 : c + (vs ++ [a]).length - 1 - j = idx := by
          simp only [idx, List.length_append, List.length_singleton]; omega
        have hget1 : vs.getD idx (.bvar j) = vs[idx] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; exact Option.getD_some
        have hget2 : (vs ++ [a]).getD (c + (vs ++ [a]).length - 1 - j) (.bvar j) = vs[idx] := by
          rw [hidx2, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt,
            List.getElem?_eq_getElem hidx_lt]; exact Option.getD_some
        rw [hget1, hget2]
        exact instantiate1_of_looseBVarsBounded c _
          (Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le c) (hvs _ (List.getElem_mem hidx_lt)))
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | c, .app f x, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [substBVars, Expr.instantiate1, substBVars_instantiate1 hvs c f h.1,
      substBVars_instantiate1 hvs c x h.2]
  | c, .lam t b _, h | c, .forallE t b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [substBVars, Expr.instantiate1, substBVars_instantiate1 hvs c t h.1,
      substBVars_instantiate1 hvs (c + 1) b
        (by rw [show c + 1 + 1 + vs.length = c + 1 + vs.length + 1 by omega]; exact h.2)]
  | c, .letE t v b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [substBVars, Expr.instantiate1, substBVars_instantiate1 hvs c t h.1.1,
      substBVars_instantiate1 hvs c v h.1.2,
      substBVars_instantiate1 hvs (c + 1) b
        (by rw [show c + 1 + 1 + vs.length = c + 1 + vs.length + 1 by omega]; exact h.2)]
  | c, .proj _ _ e, h => by
    simp only [substBVars, Expr.instantiate1, substBVars_instantiate1 hvs c e h]

theorem substBVars_liftLooseBVars_drop {vs₁ vs₂ : List (Expr md)} :
    ∀ (c : Nat) (e : Expr md), e.looseBVarsBounded (c + vs₁.length) = true →
      substBVars (vs₁ ++ vs₂) c (e.liftLooseBVars vs₂.length c) = substBVars vs₁ c e
  | c, .bvar j, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.liftLooseBVars]
    by_cases hge : j ≥ c
    · simp only [hge, ↓reduceIte, substBVars]
      have hcond1 : c ≤ j + vs₂.length ∧ j + vs₂.length < c + (vs₁ ++ vs₂).length := by simp; omega
      have hcond2 : c ≤ j ∧ j < c + vs₁.length := by omega
      simp only [hcond1, hcond2, ↓reduceIte]
      set idx := c + vs₁.length - 1 - j
      have hidx : idx < vs₁.length := by omega
      have hidx' : c + (vs₁ ++ vs₂).length - 1 - (j + vs₂.length) = idx := by simp [idx]; omega
      rw [hidx', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
      simp
    · simp only [hge, ↓reduceIte, substBVars]
      have h1 : ¬ (c ≤ j ∧ j < c + (vs₁ ++ vs₂).length) := by omega
      have h2 : ¬ (c ≤ j ∧ j < c + vs₁.length) := by omega
      simp [h1, h2]
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | c, .app f a, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, substBVars, substBVars_liftLooseBVars_drop c f h.1,
      substBVars_liftLooseBVars_drop c a h.2]
  | c, .lam t b _, h | c, .forallE t b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, substBVars, substBVars_liftLooseBVars_drop c t h.1,
      substBVars_liftLooseBVars_drop (c + 1) b
        (by rw [show c + 1 + vs₁.length = c + vs₁.length + 1 by omega]; exact h.2)]
  | c, .letE t v b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, substBVars, substBVars_liftLooseBVars_drop c t h.1.1,
      substBVars_liftLooseBVars_drop c v h.1.2,
      substBVars_liftLooseBVars_drop (c + 1) b
        (by rw [show c + 1 + vs₁.length = c + vs₁.length + 1 by omega]; exact h.2)]
  | c, .proj _ _ e, h => by
    simp only [Expr.liftLooseBVars, substBVars, substBVars_liftLooseBVars_drop c e h]

/-! ### `Expr.abstractRange` exact algebraic laws -/

theorem abstractRange_zero : ∀ (d c : Nat) (e : Expr md), e.abstractRange d 0 c = e
  | _, _, .bvar _ | _, _, .sort _ | _, _, .const _ _ | _, _, .lit _ => rfl
  | d, c, .fvar idx ty => by
    simp only [Expr.abstractRange]
    have h : ¬ (d ≤ idx ∧ idx < d + 0) := by omega
    simp [h]
  | d, c, .app f a => by simp only [Expr.abstractRange, abstractRange_zero d c f, abstractRange_zero d c a]
  | d, c, .lam t b _ => by simp only [Expr.abstractRange, abstractRange_zero d c t, abstractRange_zero d (c + 1) b]
  | d, c, .forallE t b _ => by simp only [Expr.abstractRange, abstractRange_zero d c t, abstractRange_zero d (c + 1) b]
  | d, c, .letE t v b _ => by
    simp only [Expr.abstractRange, abstractRange_zero d c t, abstractRange_zero d c v,
      abstractRange_zero d (c + 1) b]
  | d, c, .proj _ _ e => by simp only [Expr.abstractRange, abstractRange_zero d c e]

theorem abstractRange_succ_right : ∀ (d k c : Nat) (e : Expr md),
    e.abstractRange d (k + 1) c = (e.abstract1 (d + k) c).abstractRange d k (c + 1)
  | _, _, _, .bvar _ | _, _, _, .sort _ | _, _, _, .const _ _ | _, _, _, .lit _ => rfl
  | d, k, c, .fvar idx ty => by
    simp only [Expr.abstractRange, Expr.abstract1]
    by_cases heq : idx = d + k
    · subst heq
      have h1 : d ≤ d + k ∧ d + k < d + (k + 1) := by omega
      simp only [h1, ↓reduceIte, Expr.abstractRange]
      exact congrArg Expr.bvar (by omega)
    · simp only [heq, ↓reduceIte, Expr.abstractRange]
      by_cases hlt : d ≤ idx ∧ idx < d + k
      · have h1 : d ≤ idx ∧ idx < d + (k + 1) := by omega
        simp only [hlt, h1, ↓reduceIte]
        exact congrArg Expr.bvar (by omega)
      · have h1 : ¬ (d ≤ idx ∧ idx < d + (k + 1)) := by omega
        simp [hlt, h1]
  | d, k, c, .app f a => by
    simp only [Expr.abstractRange, Expr.abstract1, abstractRange_succ_right d k c f,
      abstractRange_succ_right d k c a]
  | d, k, c, .lam t b _ => by
    simp only [Expr.abstractRange, Expr.abstract1, abstractRange_succ_right d k c t,
      abstractRange_succ_right d k (c + 1) b]
  | d, k, c, .forallE t b _ => by
    simp only [Expr.abstractRange, Expr.abstract1, abstractRange_succ_right d k c t,
      abstractRange_succ_right d k (c + 1) b]
  | d, k, c, .letE t v b _ => by
    simp only [Expr.abstractRange, Expr.abstract1, abstractRange_succ_right d k c t,
      abstractRange_succ_right d k c v, abstractRange_succ_right d k (c + 1) b]
  | d, k, c, .proj _ _ e => by
    simp only [Expr.abstractRange, Expr.abstract1, abstractRange_succ_right d k c e]

theorem abstractRange_mkAppN (d k c : Nat) (head : Expr md) (args : List (Expr md)) :
    (Expr.mkAppN head args).abstractRange d k c =
      Expr.mkAppN (head.abstractRange d k c) (args.map (·.abstractRange d k c)) := by
  induction args generalizing head with
  | nil => rfl
  | cons a rest ih => simp only [Expr.mkAppN, List.map_cons, ih, Expr.abstractRange]

theorem abstractRange_liftLooseBVars {d m : Nat} :
    ∀ (c : Nat) (e : Expr md), e.looseBVarsBounded c = true → e.fvarsBelow d →
      e.abstractRange 0 (d + m) c = (e.abstractRange 0 d c).liftLooseBVars m c
  | c, .bvar i, hlb, _ => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [Expr.abstractRange, Expr.liftLooseBVars]
    have hng : ¬ (i ≥ c) := by omega
    simp [hng]
  | c, .fvar idx ty, _, hfv => by
    simp only [Expr.fvarsBelow] at hfv
    simp only [Expr.abstractRange, Nat.zero_le, Nat.zero_add, true_and]
    have h1 : idx < d + m := by omega
    simp only [h1, hfv, ↓reduceIte, Expr.liftLooseBVars]
    have hge : c + (d - 1 - idx) ≥ c := by omega
    simp only [hge, ↓reduceIte]
    exact congrArg Expr.bvar (by omega)
  | _, .sort _, _, _ | _, .const _ _, _, _ | _, .lit _, _, _ => rfl
  | c, .app f a, hlb, ⟨hf, ha⟩ => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstractRange, Expr.liftLooseBVars,
      abstractRange_liftLooseBVars c f hlb.1 hf, abstractRange_liftLooseBVars c a hlb.2 ha]
  | c, .lam t b _, hlb, ⟨ht, hb⟩ | c, .forallE t b _, hlb, ⟨ht, hb⟩ => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstractRange, Expr.liftLooseBVars,
      abstractRange_liftLooseBVars c t hlb.1 ht, abstractRange_liftLooseBVars (c + 1) b hlb.2 hb]
  | c, .letE t v b _, hlb, ⟨ht, hv, hb⟩ => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstractRange, Expr.liftLooseBVars,
      abstractRange_liftLooseBVars c t hlb.1.1 ht, abstractRange_liftLooseBVars c v hlb.1.2 hv,
      abstractRange_liftLooseBVars (c + 1) b hlb.2 hb]
  | c, .proj _ _ e, hlb, he => by
    simp only [Expr.abstractRange, Expr.liftLooseBVars, abstractRange_liftLooseBVars c e hlb he]

theorem abstractRange_hasFvar_false {k : Nat} :
    ∀ (c : Nat) (e : Expr md), e.fvarsBelow k → (e.abstractRange 0 k c).hasFvar = false
  | _, .bvar _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | c, .fvar idx _, hfv => by
    simp only [Expr.fvarsBelow] at hfv
    simp only [Expr.abstractRange, Nat.zero_le, Nat.zero_add, true_and, hfv, ↓reduceIte,
      Expr.hasFvar]
  | c, .app f a, ⟨hf, ha⟩ => by
    simp only [Expr.abstractRange, Expr.hasFvar, abstractRange_hasFvar_false c f hf,
      abstractRange_hasFvar_false c a ha, Bool.or_self]
  | c, .lam t b _, ⟨ht, hb⟩ | c, .forallE t b _, ⟨ht, hb⟩ => by
    simp only [Expr.abstractRange, Expr.hasFvar, abstractRange_hasFvar_false c t ht,
      abstractRange_hasFvar_false (c + 1) b hb, Bool.or_self]
  | c, .letE t v b _, ⟨ht, hv, hb⟩ => by
    simp only [Expr.abstractRange, Expr.hasFvar, abstractRange_hasFvar_false c t ht,
      abstractRange_hasFvar_false c v hv, abstractRange_hasFvar_false (c + 1) b hb, Bool.or_self]
  | c, .proj _ _ e, he => abstractRange_hasFvar_false c e he

theorem abstractRange_looseBVarsBounded {d k : Nat} :
    ∀ (c : Nat) (e : Expr md), e.looseBVarsBounded c = true →
      (e.abstractRange d k c).looseBVarsBounded (c + k) = true
  | c, .bvar i, hlb => by
    simp only [Expr.abstractRange, Expr.looseBVarsBounded, decide_eq_true_eq] at hlb ⊢
    omega
  | c, .fvar idx ty, _ => by
    simp only [Expr.abstractRange]
    split
    · rename_i hcond
      simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
    · rfl
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | c, .app f a, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstractRange, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨abstractRange_looseBVarsBounded c f hlb.1, abstractRange_looseBVarsBounded c a hlb.2⟩
  | c, .lam t b _, hlb | c, .forallE t b _, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstractRange, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨abstractRange_looseBVarsBounded c t hlb.1,
      by simpa [Nat.succ_add] using abstractRange_looseBVarsBounded (c + 1) b hlb.2⟩
  | c, .letE t v b _, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstractRange, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨abstractRange_looseBVarsBounded c t hlb.1.1,
      abstractRange_looseBVarsBounded c v hlb.1.2⟩,
      by simpa [Nat.succ_add] using abstractRange_looseBVarsBounded (c + 1) b hlb.2⟩
  | c, .proj _ _ e, hlb => abstractRange_looseBVarsBounded c e hlb

theorem abstractRange_allLevelParamsDefined {lps : List LevelParam} {d k : Nat} :
    ∀ (c : Nat) (e : Expr md), e.allLevelParamsDefined lps = true →
      (e.abstractRange d k c).allLevelParamsDefined lps = true
  | _, .bvar _, h | _, .sort _, h | _, .const _ _, h | _, .lit _, h => h
  | c, .fvar idx ty, h => by
    simp only [Expr.abstractRange]
    split
    · rfl
    · exact h
  | c, .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstractRange, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨abstractRange_allLevelParamsDefined c f h.1, abstractRange_allLevelParamsDefined c a h.2⟩
  | c, .lam t b _, h | c, .forallE t b _, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstractRange, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨abstractRange_allLevelParamsDefined c t h.1.1,
      abstractRange_allLevelParamsDefined (c + 1) b h.1.2⟩, h.2⟩
  | c, .letE t v b _, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.abstractRange, Expr.allLevelParamsDefined, Bool.and_eq_true]
    exact ⟨⟨abstractRange_allLevelParamsDefined c t h.1.1, abstractRange_allLevelParamsDefined c v h.1.2⟩,
      abstractRange_allLevelParamsDefined (c + 1) b h.2⟩
  | c, .proj _ _ e, h => abstractRange_allLevelParamsDefined c e h

theorem abstractRange_constsResolve {env : Env md} {d k : Nat} :
    ∀ (c : Nat) (e : Expr md), e.constsResolve env = true →
      (e.abstractRange d k c).constsResolve env = true
  | _, .bvar _, h | _, .sort _, h | _, .const _ _, h | _, .lit _, h => h
  | c, .fvar idx ty, h => by
    simp only [Expr.abstractRange]
    split
    · rfl
    · exact h
  | c, .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.abstractRange, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨abstractRange_constsResolve c f h.1, abstractRange_constsResolve c a h.2⟩
  | c, .lam t b _, h | c, .forallE t b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.abstractRange, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨abstractRange_constsResolve c t h.1, abstractRange_constsResolve (c + 1) b h.2⟩
  | c, .letE t v b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.abstractRange, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨abstractRange_constsResolve c t h.1.1, abstractRange_constsResolve c v h.1.2⟩,
      abstractRange_constsResolve (c + 1) b h.2⟩
  | c, .proj _ _ e, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.abstractRange, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, abstractRange_constsResolve c e h.2⟩

theorem substBVars_abstractRange_gap {nP d : Nat} {params fvs : List (Expr md)}
    (hnp : params.length = nP) (hle : nP ≤ d)
    (hp : ∀ j < nP, ∃ ty, params[j]? = some (.fvar j ty))
    (hf : ∀ j < fvs.length, ∃ ty, fvs[j]? = some (.fvar (d + j) ty)) :
    ∀ (c : Nat) (e : Expr md), e.hasFvar = false → e.looseBVarsBounded (c + nP + fvs.length) = true →
      (substBVars (params ++ fvs) c e).abstractRange 0 (d + fvs.length) c =
        e.liftLooseBVars (d - nP) (c + fvs.length)
  | c, .bvar j, _, hlb => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [substBVars, Expr.liftLooseBVars]
    by_cases hlt : j < c
    · have h1 : ¬ (c ≤ j ∧ j < c + (params ++ fvs).length) := by omega
      have h2 : ¬ (j ≥ c + fvs.length) := by omega
      simp only [h1, h2, ↓reduceIte, Expr.abstractRange]
    · have h1 : c ≤ j ∧ j < c + (params ++ fvs).length := by simp [hnp]; omega
      simp only [h1, ↓reduceIte]
      by_cases hmid : j < c + fvs.length
      · have hng : ¬ (j ≥ c + fvs.length) := by omega
        simp only [hng, ↓reduceIte]
        set idx := c + fvs.length - 1 - j
        have hidx_lt : idx < fvs.length := by omega
        obtain ⟨ty, hty⟩ := hf idx hidx_lt
        have hpos : c + (params ++ fvs).length - 1 - j = params.length + idx := by simp [hnp]; omega
        have hget : (params ++ fvs).getD (c + (params ++ fvs).length - 1 - j) (.bvar j) =
            .fvar (d + idx) ty := by
          rw [hpos, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, hty]; rfl
        rw [hget]
        change (if 0 ≤ d + idx ∧ d + idx < 0 + (d + fvs.length) then
            Expr.bvar (c + (0 + (d + fvs.length) - 1 - (d + idx))) else Expr.fvar (d + idx) ty) = _
        have hcond : 0 ≤ d + idx ∧ d + idx < 0 + (d + fvs.length) := by omega
        simp only [hcond, ↓reduceIte]
        exact congrArg Expr.bvar (by omega)
      · have hge : j ≥ c + fvs.length := by omega
        simp only [hge, ↓reduceIte]
        set idx := c + nP + fvs.length - 1 - j
        have hidx_lt : idx < nP := by omega
        obtain ⟨ty, hty⟩ := hp idx hidx_lt
        have hpos : c + (params ++ fvs).length - 1 - j = idx := by simp [hnp]; omega
        have hget : (params ++ fvs).getD (c + (params ++ fvs).length - 1 - j) (.bvar j) =
            .fvar idx ty := by
          rw [hpos, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), hty]; rfl
        rw [hget]
        change (if 0 ≤ idx ∧ idx < 0 + (d + fvs.length) then
            Expr.bvar (c + (0 + (d + fvs.length) - 1 - idx)) else Expr.fvar idx ty) = _
        have hcond : 0 ≤ idx ∧ idx < 0 + (d + fvs.length) := by omega
        simp only [hcond, ↓reduceIte]
        exact congrArg Expr.bvar (by omega)
  | _, .fvar _ _, hfv, _ => nomatch hfv
  | _, .sort _, _, _ | _, .const _ _, _, _ | _, .lit _, _, _ => rfl
  | c, .app f a, hfv, hlb => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [substBVars, Expr.abstractRange, Expr.liftLooseBVars,
      substBVars_abstractRange_gap hnp hle hp hf c f hfv.1 hlb.1,
      substBVars_abstractRange_gap hnp hle hp hf c a hfv.2 hlb.2]
  | c, .lam t b _, hfv, hlb | c, .forallE t b _, hfv, hlb => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hb_eq := substBVars_abstractRange_gap hnp hle hp hf (c + 1) b hfv.2
      (by rw [show c + 1 + nP + fvs.length = c + nP + fvs.length + 1 by omega]; exact hlb.2)
    rw [show c + 1 + fvs.length = c + fvs.length + 1 by omega] at hb_eq
    simp only [substBVars, Expr.abstractRange, Expr.liftLooseBVars,
      substBVars_abstractRange_gap hnp hle hp hf c t hfv.1 hlb.1, hb_eq]
  | c, .letE t v b _, hfv, hlb => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    have hb_eq := substBVars_abstractRange_gap hnp hle hp hf (c + 1) b hfv.2
      (by rw [show c + 1 + nP + fvs.length = c + nP + fvs.length + 1 by omega]; exact hlb.2)
    rw [show c + 1 + fvs.length = c + fvs.length + 1 by omega] at hb_eq
    simp only [substBVars, Expr.abstractRange, Expr.liftLooseBVars,
      substBVars_abstractRange_gap hnp hle hp hf c t hfv.1.1 hlb.1.1,
      substBVars_abstractRange_gap hnp hle hp hf c v hfv.1.2 hlb.1.2, hb_eq]
  | c, .proj _ _ e, hfv, hlb => by
    simp only [substBVars, Expr.abstractRange, Expr.liftLooseBVars,
      substBVars_abstractRange_gap hnp hle hp hf c e hfv hlb]

theorem substBVars_abstractRange_exact {nP : Nat} {params : List (Expr md)}
    (hnp : params.length = nP)
    (hp : ∀ j < nP, ∃ ty, params[j]? = some (.fvar j ty))
    (c : Nat) (e : Expr md) (hfv : e.hasFvar = false) (hlb : e.looseBVarsBounded (c + nP) = true) :
    (substBVars params c e).abstractRange 0 nP c = e := by
  have h := substBVars_abstractRange_gap (fvs := []) hnp (Nat.le_refl nP) hp (fun _ h => nomatch h) c e hfv (by simpa using hlb)
  simpa [Nat.sub_self, Ix.Kernel.Expr.liftLooseBVars_zero] using h

/-! ### `closeTelescope` / `closeLams` ↔ `wrapForalls` / `wrapLams` -/

theorem closeTelescope_abstractRange :
    ∀ (bs : List (Expr md × BinderMeta)) (d : Nat) (body : Expr md),
      (closeTelescope bs d body).abstractRange 0 d 0 =
        bs.zipIdx.foldr (fun p acc => .forallE (p.1.1.abstractRange 0 (d + p.2) 0) acc p.1.2)
          (body.abstractRange 0 (d + bs.length) 0)
  | [], d, body => by simp [closeTelescope]
  | (dom, bm) :: rest, d, body => by
    simp only [closeTelescope, Expr.abstractRange, List.zipIdx_cons, List.foldr_cons, Nat.add_zero]
    congr 1
    have hstep := abstractRange_succ_right 0 d 0 (closeTelescope rest (d + 1) body)
    rw [Nat.zero_add] at hstep
    rw [← hstep]
    have ih := closeTelescope_abstractRange rest (d + 1) body
    rw [ih]
    have hshift : ∀ (l : List (Expr md × BinderMeta)) (k : Nat) (acc : Expr md),
        (l.zipIdx (k + 1)).foldr (fun p acc => .forallE (p.1.1.abstractRange 0 (d + p.2) 0) acc p.1.2) acc =
        (l.zipIdx k).foldr (fun p acc => .forallE (p.1.1.abstractRange 0 ((d + 1) + p.2) 0) acc p.1.2) acc := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons hd tl iht =>
        intro k acc
        simp only [List.zipIdx_cons, List.foldr_cons, iht (k + 1) acc]
        congr 2; omega
    rw [List.length_cons, show d + (rest.length + 1) = d + 1 + rest.length by omega,
      hshift rest 0 (body.abstractRange 0 (d + 1 + rest.length) 0)]

theorem closeLams_abstractRange :
    ∀ (bs : List (Expr md × BinderMeta)) (d : Nat) (body : Expr md),
      (closeLams bs d body).abstractRange 0 d 0 =
        bs.zipIdx.foldr (fun p acc => .lam (p.1.1.abstractRange 0 (d + p.2) 0) acc p.1.2)
          (body.abstractRange 0 (d + bs.length) 0)
  | [], d, body => by simp [closeLams]
  | (dom, bm) :: rest, d, body => by
    simp only [closeLams, Expr.abstractRange, List.zipIdx_cons, List.foldr_cons, Nat.add_zero]
    congr 1
    have hstep := abstractRange_succ_right 0 d 0 (closeLams rest (d + 1) body)
    rw [Nat.zero_add] at hstep
    rw [← hstep]
    have ih := closeLams_abstractRange rest (d + 1) body
    rw [ih]
    have hshift : ∀ (l : List (Expr md × BinderMeta)) (k : Nat) (acc : Expr md),
        (l.zipIdx (k + 1)).foldr (fun p acc => .lam (p.1.1.abstractRange 0 (d + p.2) 0) acc p.1.2) acc =
        (l.zipIdx k).foldr (fun p acc => .lam (p.1.1.abstractRange 0 ((d + 1) + p.2) 0) acc p.1.2) acc := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons hd tl iht =>
        intro k acc
        simp only [List.zipIdx_cons, List.foldr_cons, iht (k + 1) acc]
        congr 2; omega
    rw [List.length_cons, show d + (rest.length + 1) = d + 1 + rest.length by omega,
      hshift rest 0 (body.abstractRange 0 (d + 1 + rest.length) 0)]

theorem closeTelescope_zero_eq (bs : List (Expr md × BinderMeta)) (body : Expr md) :
    closeTelescope bs 0 body =
      bs.zipIdx.foldr (fun p acc => .forallE (p.1.1.abstractRange 0 p.2 0) acc p.1.2)
        (body.abstractRange 0 bs.length 0) := by
  have h := closeTelescope_abstractRange bs 0 body
  rw [abstractRange_zero] at h
  simpa using h

theorem closeLams_zero_eq (bs : List (Expr md × BinderMeta)) (body : Expr md) :
    closeLams bs 0 body =
      bs.zipIdx.foldr (fun p acc => .lam (p.1.1.abstractRange 0 p.2 0) acc p.1.2)
        (body.abstractRange 0 bs.length 0) := by
  have h := closeLams_abstractRange bs 0 body
  rw [abstractRange_zero] at h
  simpa using h

theorem closeTelescope_uniform_abstractRange (d : Nat) (l : KLevel)
    (doms : List KExpr) (body : KExpr) :
    (closeTelescope (doms.map (fun dom => (dom, bmeta l))) d body).abstractRange 0 d 0 =
      wrapForalls (body.abstractRange 0 (d + doms.length) 0)
        (doms.zipIdx.map fun p => p.1.abstractRange 0 (d + p.2) 0) l := by
  rw [closeTelescope_abstractRange]
  unfold wrapForalls
  have haux : ∀ (k : Nat) (ds : List KExpr) (acc : KExpr),
      ((ds.map fun dom => (dom, bmeta l)).zipIdx k).foldr
        (fun p acc => .forallE (p.1.1.abstractRange 0 (d + p.2) 0) acc p.1.2) acc =
      ((ds.zipIdx k).map fun p => p.1.abstractRange 0 (d + p.2) 0).foldr
        (fun dom acc => .forallE dom acc (bmeta l)) acc := by
    intro k ds
    induction ds generalizing k with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro acc
      simp only [List.map_cons, List.zipIdx_cons, List.foldr_cons, ih (k + 1) acc]
  simpa [List.length_map] using haux 0 doms (body.abstractRange 0 (d + doms.length) 0)

theorem closeLams_uniform_abstractRange (d : Nat) (l : KLevel)
    (doms : List KExpr) (body : KExpr) :
    (closeLams (doms.map (fun dom => (dom, bmeta l))) d body).abstractRange 0 d 0 =
      wrapLams (body.abstractRange 0 (d + doms.length) 0)
        (doms.zipIdx.map fun p => p.1.abstractRange 0 (d + p.2) 0) l := by
  rw [closeLams_abstractRange]
  unfold wrapLams
  have haux : ∀ (k : Nat) (ds : List KExpr) (acc : KExpr),
      ((ds.map fun dom => (dom, bmeta l)).zipIdx k).foldr
        (fun p acc => .lam (p.1.1.abstractRange 0 (d + p.2) 0) acc p.1.2) acc =
      ((ds.zipIdx k).map fun p => p.1.abstractRange 0 (d + p.2) 0).foldr
        (fun dom acc => .lam dom acc (bmeta l)) acc := by
    intro k ds
    induction ds generalizing k with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro acc
      simp only [List.map_cons, List.zipIdx_cons, List.foldr_cons, ih (k + 1) acc]
  simpa [List.length_map] using haux 0 doms (body.abstractRange 0 (d + doms.length) 0)

theorem stripLams_closeLams_zero (bs : List (Expr md × BinderMeta)) (body : Expr md) :
    (closeLams bs 0 body).stripLams bs.length =
      some (bs.zipIdx.map (fun p => (p.1.1.abstractRange 0 p.2 0, p.1.2)),
            body.abstractRange 0 bs.length 0) := by
  rw [closeLams_zero_eq]
  have haux : ∀ (k : Nat) (l : List (Expr md × BinderMeta)) (acc : Expr md),
      ((l.zipIdx k).foldr (fun p acc => .lam (p.1.1.abstractRange 0 p.2 0) acc p.1.2) acc).stripLams l.length =
        some ((l.zipIdx k).map (fun p => (p.1.1.abstractRange 0 p.2 0, p.1.2)), acc) := by
    intro k l
    induction l generalizing k with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro acc
      simp only [List.zipIdx_cons, List.foldr_cons, List.length_cons, Expr.stripLams,
        ih (k + 1) acc, Option.map_some, List.map_cons]
  exact haux 0 bs (body.abstractRange 0 bs.length 0)

theorem closeTelescope_append (bs₁ bs₂ : List (Expr md × BinderMeta)) (d : Nat) (body : Expr md) :
    closeTelescope (bs₁ ++ bs₂) d body = closeTelescope bs₁ d (closeTelescope bs₂ (d + bs₁.length) body) := by
  induction bs₁ generalizing d with
  | nil => simp [closeTelescope]
  | cons hd tl ih =>
    simp only [List.cons_append, closeTelescope, ih (d + 1), List.length_cons]
    rw [show d + 1 + tl.length = d + (tl.length + 1) by omega]

theorem closeLams_append (bs₁ bs₂ : List (Expr md × BinderMeta)) (d : Nat) (body : Expr md) :
    closeLams (bs₁ ++ bs₂) d body = closeLams bs₁ d (closeLams bs₂ (d + bs₁.length) body) := by
  induction bs₁ generalizing d with
  | nil => simp [closeLams]
  | cons hd tl ih =>
    simp only [List.cons_append, closeLams, ih (d + 1), List.length_cons]
    rw [show d + 1 + tl.length = d + (tl.length + 1) by omega]

theorem closeTelescope_hasFvar_false {bs : List (Expr md × BinderMeta)} {body : Expr md}
    (hbs : ∀ i (p : Expr md × BinderMeta), bs[i]? = some p → p.1.fvarsBelow i)
    (hb : body.fvarsBelow bs.length) :
    (closeTelescope bs 0 body).hasFvar = false := by
  rw [closeTelescope_zero_eq]
  have haux : ∀ (k : Nat) (l : List (Expr md × BinderMeta)) (acc : Expr md),
      (∀ (i : Nat) (p : Expr md × BinderMeta), l[i]? = some p → p.1.fvarsBelow (k + i)) →
      acc.hasFvar = false →
      ((l.zipIdx k).foldr (fun p acc => .forallE (p.1.1.abstractRange 0 p.2 0) acc p.1.2) acc).hasFvar = false := by
    intro k l
    induction l generalizing k with
    | nil => intro acc _ ha; exact ha
    | cons hd tl ih =>
      intro acc hfv ha
      simp only [List.zipIdx_cons, List.foldr_cons, Expr.hasFvar, Bool.or_eq_false_iff]
      refine ⟨abstractRange_hasFvar_false 0 hd.1 (by simpa using hfv 0 hd rfl),
        ih (k + 1) acc (fun i p hp => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hfv (i + 1) p hp) ha⟩
  exact haux 0 bs (body.abstractRange 0 bs.length 0)
    (fun i p hp => by simpa using hbs i p hp) (abstractRange_hasFvar_false 0 body hb)

theorem closeLams_hasFvar_false {bs : List (Expr md × BinderMeta)} {body : Expr md}
    (hbs : ∀ i (p : Expr md × BinderMeta), bs[i]? = some p → p.1.fvarsBelow i)
    (hb : body.fvarsBelow bs.length) :
    (closeLams bs 0 body).hasFvar = false := by
  rw [closeLams_zero_eq]
  have haux : ∀ (k : Nat) (l : List (Expr md × BinderMeta)) (acc : Expr md),
      (∀ (i : Nat) (p : Expr md × BinderMeta), l[i]? = some p → p.1.fvarsBelow (k + i)) →
      acc.hasFvar = false →
      ((l.zipIdx k).foldr (fun p acc => .lam (p.1.1.abstractRange 0 p.2 0) acc p.1.2) acc).hasFvar = false := by
    intro k l
    induction l generalizing k with
    | nil => intro acc _ ha; exact ha
    | cons hd tl ih =>
      intro acc hfv ha
      simp only [List.zipIdx_cons, List.foldr_cons, Expr.hasFvar, Bool.or_eq_false_iff]
      refine ⟨abstractRange_hasFvar_false 0 hd.1 (by simpa using hfv 0 hd rfl),
        ih (k + 1) acc (fun i p hp => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hfv (i + 1) p hp) ha⟩
  exact haux 0 bs (body.abstractRange 0 bs.length 0)
    (fun i p hp => by simpa using hbs i p hp) (abstractRange_hasFvar_false 0 body hb)

theorem closeTelescope_looseBVarsBounded {bs : List (Expr md × BinderMeta)} {body : Expr md}
    (hbs : ∀ p ∈ bs, p.1.looseBVarsBounded 0 = true) (hb : body.looseBVarsBounded 0 = true) :
    (closeTelescope bs 0 body).looseBVarsBounded 0 = true := by
  rw [closeTelescope_zero_eq]
  have haux : ∀ (k : Nat) (l : List (Expr md × BinderMeta)) (acc : Expr md),
      (∀ p ∈ l, p.1.looseBVarsBounded 0 = true) →
      acc.looseBVarsBounded (k + l.length) = true →
      ((l.zipIdx k).foldr (fun p acc => .forallE (p.1.1.abstractRange 0 p.2 0) acc p.1.2) acc).looseBVarsBounded k = true := by
    intro k l
    induction l generalizing k with
    | nil => intro acc _ ha; simpa using ha
    | cons hd tl ih =>
      intro acc hl ha
      simp only [List.zipIdx_cons, List.foldr_cons, Expr.looseBVarsBounded, Bool.and_eq_true]
      refine ⟨by simpa using abstractRange_looseBVarsBounded (d := 0) (k := k) 0 hd.1 (hl hd (List.mem_cons_self ..)),
        ih (k + 1) acc (fun p hp => hl p (List.mem_cons_of_mem _ hp))
          (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 tl.length] using ha)⟩
  exact haux 0 bs (body.abstractRange 0 bs.length 0) hbs
    (by simpa using abstractRange_looseBVarsBounded (d := 0) (k := bs.length) 0 body hb)

theorem closeLams_looseBVarsBounded {bs : List (Expr md × BinderMeta)} {body : Expr md}
    (hbs : ∀ p ∈ bs, p.1.looseBVarsBounded 0 = true) (hb : body.looseBVarsBounded 0 = true) :
    (closeLams bs 0 body).looseBVarsBounded 0 = true := by
  rw [closeLams_zero_eq]
  have haux : ∀ (k : Nat) (l : List (Expr md × BinderMeta)) (acc : Expr md),
      (∀ p ∈ l, p.1.looseBVarsBounded 0 = true) →
      acc.looseBVarsBounded (k + l.length) = true →
      ((l.zipIdx k).foldr (fun p acc => .lam (p.1.1.abstractRange 0 p.2 0) acc p.1.2) acc).looseBVarsBounded k = true := by
    intro k l
    induction l generalizing k with
    | nil => intro acc _ ha; simpa using ha
    | cons hd tl ih =>
      intro acc hl ha
      simp only [List.zipIdx_cons, List.foldr_cons, Expr.looseBVarsBounded, Bool.and_eq_true]
      refine ⟨by simpa using abstractRange_looseBVarsBounded (d := 0) (k := k) 0 hd.1 (hl hd (List.mem_cons_self ..)),
        ih (k + 1) acc (fun p hp => hl p (List.mem_cons_of_mem _ hp))
          (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 tl.length] using ha)⟩
  exact haux 0 bs (body.abstractRange 0 bs.length 0) hbs
    (by simpa using abstractRange_looseBVarsBounded (d := 0) (k := bs.length) 0 body hb)

theorem closeTelescope_allLevelParamsDefined {lps : List LevelParam}
    {bs : List (Expr md × BinderMeta)} {body : Expr md}
    (hbs : ∀ p ∈ bs, p.1.allLevelParamsDefined lps = true ∧ p.2.pw.paramsDefined lps = true)
    (hb : body.allLevelParamsDefined lps = true) :
    (closeTelescope bs 0 body).allLevelParamsDefined lps = true := by
  rw [closeTelescope_zero_eq]
  have haux : ∀ (k : Nat) (l : List (Expr md × BinderMeta)) (acc : Expr md),
      (∀ p ∈ l, p.1.allLevelParamsDefined lps = true ∧ p.2.pw.paramsDefined lps = true) →
      acc.allLevelParamsDefined lps = true →
      ((l.zipIdx k).foldr (fun p acc => .forallE (p.1.1.abstractRange 0 p.2 0) acc p.1.2) acc).allLevelParamsDefined lps = true := by
    intro k l
    induction l generalizing k with
    | nil => intro acc _ ha; exact ha
    | cons hd tl ih =>
      intro acc hl ha
      simp only [List.zipIdx_cons, List.foldr_cons, Expr.allLevelParamsDefined, Bool.and_eq_true]
      exact ⟨⟨abstractRange_allLevelParamsDefined 0 hd.1 (hl hd (List.mem_cons_self ..)).1,
        ih (k + 1) acc (fun p hp => hl p (List.mem_cons_of_mem _ hp)) ha⟩,
        (hl hd (List.mem_cons_self ..)).2⟩
  exact haux 0 bs _ hbs (abstractRange_allLevelParamsDefined 0 body hb)

theorem closeLams_allLevelParamsDefined {lps : List LevelParam}
    {bs : List (Expr md × BinderMeta)} {body : Expr md}
    (hbs : ∀ p ∈ bs, p.1.allLevelParamsDefined lps = true ∧ p.2.pw.paramsDefined lps = true)
    (hb : body.allLevelParamsDefined lps = true) :
    (closeLams bs 0 body).allLevelParamsDefined lps = true := by
  rw [closeLams_zero_eq]
  have haux : ∀ (k : Nat) (l : List (Expr md × BinderMeta)) (acc : Expr md),
      (∀ p ∈ l, p.1.allLevelParamsDefined lps = true ∧ p.2.pw.paramsDefined lps = true) →
      acc.allLevelParamsDefined lps = true →
      ((l.zipIdx k).foldr (fun p acc => .lam (p.1.1.abstractRange 0 p.2 0) acc p.1.2) acc).allLevelParamsDefined lps = true := by
    intro k l
    induction l generalizing k with
    | nil => intro acc _ ha; exact ha
    | cons hd tl ih =>
      intro acc hl ha
      simp only [List.zipIdx_cons, List.foldr_cons, Expr.allLevelParamsDefined, Bool.and_eq_true]
      exact ⟨⟨abstractRange_allLevelParamsDefined 0 hd.1 (hl hd (List.mem_cons_self ..)).1,
        ih (k + 1) acc (fun p hp => hl p (List.mem_cons_of_mem _ hp)) ha⟩,
        (hl hd (List.mem_cons_self ..)).2⟩
  exact haux 0 bs _ hbs (abstractRange_allLevelParamsDefined 0 body hb)

theorem closeTelescope_constsResolve {env : Env md}
    {bs : List (Expr md × BinderMeta)} {body : Expr md}
    (hbs : ∀ p ∈ bs, p.1.constsResolve env = true)
    (hb : body.constsResolve env = true) :
    (closeTelescope bs 0 body).constsResolve env = true := by
  rw [closeTelescope_zero_eq]
  have haux : ∀ (k : Nat) (l : List (Expr md × BinderMeta)) (acc : Expr md),
      (∀ p ∈ l, p.1.constsResolve env = true) →
      acc.constsResolve env = true →
      ((l.zipIdx k).foldr (fun p acc => .forallE (p.1.1.abstractRange 0 p.2 0) acc p.1.2) acc).constsResolve env = true := by
    intro k l
    induction l generalizing k with
    | nil => intro acc _ ha; exact ha
    | cons hd tl ih =>
      intro acc hl ha
      simp only [List.zipIdx_cons, List.foldr_cons, Expr.constsResolve, Bool.and_eq_true]
      exact ⟨abstractRange_constsResolve 0 hd.1 (hl hd (List.mem_cons_self ..)),
        ih (k + 1) acc (fun p hp => hl p (List.mem_cons_of_mem _ hp)) ha⟩
  exact haux 0 bs _ hbs (abstractRange_constsResolve 0 body hb)

theorem closeLams_constsResolve {env : Env md}
    {bs : List (Expr md × BinderMeta)} {body : Expr md}
    (hbs : ∀ p ∈ bs, p.1.constsResolve env = true)
    (hb : body.constsResolve env = true) :
    (closeLams bs 0 body).constsResolve env = true := by
  rw [closeLams_zero_eq]
  have haux : ∀ (k : Nat) (l : List (Expr md × BinderMeta)) (acc : Expr md),
      (∀ p ∈ l, p.1.constsResolve env = true) →
      acc.constsResolve env = true →
      ((l.zipIdx k).foldr (fun p acc => .lam (p.1.1.abstractRange 0 p.2 0) acc p.1.2) acc).constsResolve env = true := by
    intro k l
    induction l generalizing k with
    | nil => intro acc _ ha; exact ha
    | cons hd tl ih =>
      intro acc hl ha
      simp only [List.zipIdx_cons, List.foldr_cons, Expr.constsResolve, Bool.and_eq_true]
      exact ⟨abstractRange_constsResolve 0 hd.1 (hl hd (List.mem_cons_self ..)),
        ih (k + 1) acc (fun p hp => hl p (List.mem_cons_of_mem _ hp)) ha⟩
  exact haux 0 bs _ hbs (abstractRange_constsResolve 0 body hb)

/-! ### `openPisAtFvars`, `instPisWith`, and `targetPiDomsWith` under `abstractRange` -/

theorem abstract1_instantiate1_fvar {d : Nat} {ty : Expr md} :
    ∀ (c : Nat) (e : Expr md), e.fvarsBelow d → e.looseBVarsBounded (c + 1) = true →
      (e.instantiate1 (.fvar d ty) c).abstract1 d c = e
  | c, .bvar j, _, hlb => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [Expr.instantiate1]
    by_cases heq : j = c
    · subst heq; simp [Expr.abstract1]
    · have hng : ¬ (j > c) := by omega
      simp [heq, hng, Expr.abstract1]
  | c, .fvar idx ty', hfv, _ => by
    simp only [Expr.fvarsBelow] at hfv
    simp only [Expr.instantiate1, Expr.abstract1]
    have hne : idx ≠ d := by omega
    simp [hne]
  | _, .sort _, _, _ | _, .const _ _, _, _ | _, .lit _, _, _ => rfl
  | c, .app f a, ⟨hf, ha⟩, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar c f hf hlb.1, abstract1_instantiate1_fvar c a ha hlb.2]
  | c, .lam t b _, ⟨ht, hb⟩, hlb | c, .forallE t b _, ⟨ht, hb⟩, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar c t ht hlb.1, abstract1_instantiate1_fvar (c + 1) b hb hlb.2]
  | c, .letE t v b _, ⟨ht, hv, hb⟩, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar c t ht hlb.1.1, abstract1_instantiate1_fvar c v hv hlb.1.2,
      abstract1_instantiate1_fvar (c + 1) b hb hlb.2]
  | c, .proj _ _ e, he, hlb => by
    simp only [Expr.instantiate1, Expr.abstract1, abstract1_instantiate1_fvar c e he hlb]

theorem abstractRange_instantiate1_fvar {d : Nat} {ty : Expr md} {e : Expr md}
    (hfv : e.fvarsBelow d) (hlb : e.looseBVarsBounded 1 = true) :
    (e.instantiate1 (.fvar d ty) 0).abstractRange 0 (d + 1) 0 = e.abstractRange 0 d 1 := by
  rw [abstractRange_succ_right 0 d 0, show 0 + d = d from Nat.zero_add d,
    abstract1_instantiate1_fvar 0 e hfv hlb]

theorem instantiate1_fvarsBelow {d : Nat} {a : Expr md} (ha : a.fvarsBelow d) :
    ∀ (c : Nat) (e : Expr md), e.fvarsBelow d → (e.instantiate1 a c).fvarsBelow d
  | c, .bvar j, _ => by
    simp only [Expr.instantiate1]
    split
    · exact ha
    · split <;> trivial
  | _, .fvar _ _, h => h
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => trivial
  | c, .app f x, ⟨hf, hx⟩ => ⟨instantiate1_fvarsBelow ha c f hf, instantiate1_fvarsBelow ha c x hx⟩
  | c, .lam t b _, ⟨ht, hb⟩ | c, .forallE t b _, ⟨ht, hb⟩ =>
    ⟨instantiate1_fvarsBelow ha c t ht, instantiate1_fvarsBelow ha (c + 1) b hb⟩
  | c, .letE t v b _, ⟨ht, hv, hb⟩ =>
    ⟨instantiate1_fvarsBelow ha c t ht, instantiate1_fvarsBelow ha c v hv,
      instantiate1_fvarsBelow ha (c + 1) b hb⟩
  | c, .proj _ _ e, he => instantiate1_fvarsBelow ha c e he

theorem instantiate1_looseBVarsBounded {a : Expr md} (ha : a.looseBVarsBounded 0 = true) :
    ∀ (c : Nat) (e : Expr md), e.looseBVarsBounded (c + 1) = true →
      (e.instantiate1 a c).looseBVarsBounded c = true
  | c, .bvar j, hlb => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [Expr.instantiate1]
    split
    · exact Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le c) ha
    · split <;> simp only [Expr.looseBVarsBounded, decide_eq_true_eq] <;> omega
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | c, .app f x, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨instantiate1_looseBVarsBounded ha c f hlb.1, instantiate1_looseBVarsBounded ha c x hlb.2⟩
  | c, .lam t b _, hlb | c, .forallE t b _, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨instantiate1_looseBVarsBounded ha c t hlb.1,
      instantiate1_looseBVarsBounded ha (c + 1) b hlb.2⟩
  | c, .letE t v b _, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨instantiate1_looseBVarsBounded ha c t hlb.1.1,
      instantiate1_looseBVarsBounded ha c v hlb.1.2⟩,
      instantiate1_looseBVarsBounded ha (c + 1) b hlb.2⟩
  | c, .proj _ _ e, hlb => instantiate1_looseBVarsBounded ha c e hlb

/-- Opening `n` `∀`-binders via `openPisAtFvars` matches `stripPis n` under `abstractRange 0 d 0`. -/
theorem openPisAtFvars_abstractRange :
    ∀ (n d : Nat) {e rest : Expr md} {fvs : List (Expr md)},
      e.fvarsBelow d → e.looseBVarsBounded 0 = true →
      openPisAtFvars n e d = some (fvs, rest) →
      fvs.length = n ∧
      (∀ j < n, ∃ dom, fvs[j]? = some (.fvar (d + j) dom) ∧ dom.fvarsBelow (d + j) ∧
        dom.looseBVarsBounded 0 = true) ∧
      rest.fvarsBelow (d + n) ∧ rest.looseBVarsBounded 0 = true ∧
      ∃ bs, (e.abstractRange 0 d 0).stripPis n = some (bs, rest.abstractRange 0 (d + n) 0) ∧
        bs.map Prod.fst = fvs.zipIdx.map (fun p => p.1.fvarTypeD.abstractRange 0 (d + p.2) 0)
  | 0, d, e, rest, fvs, hfv, hlb, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ hj => (Nat.not_lt_zero _ hj).elim, hfv, hlb, [], rfl, rfl⟩
  | n + 1, d, .forallE dom body bm, rest, fvs, ⟨hfv_d, hfv_b⟩, hlb, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [openPisAtFvars] at h
    cases hop : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hop] at h; cases h
    | some p =>
      rw [hop] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hfv_inst : (body.instantiate1 (.fvar d dom)).fvarsBelow (d + 1) :=
        instantiate1_fvarsBelow (show (.fvar d dom : Expr md).fvarsBelow (d + 1) by simp [Expr.fvarsBelow])
          0 body (Expr.fvarsBelow_mono (Nat.le_succ d) hfv_b)
      have hlb_inst : (body.instantiate1 (.fvar d dom)).looseBVarsBounded 0 = true :=
        instantiate1_looseBVarsBounded rfl 0 body hlb.2
      obtain ⟨hlen, hall, hrfv, hrlb, bs, hstrip, hdoms⟩ :=
        openPisAtFvars_abstractRange n (d + 1) hfv_inst hlb_inst hop
      have hbody_eq : (body.instantiate1 (.fvar d dom)).abstractRange 0 (d + 1) 0 =
          body.abstractRange 0 d 1 :=
        abstractRange_instantiate1_fvar hfv_b hlb.2
      rw [hbody_eq] at hstrip
      refine ⟨by simp [hlen], ?_, by rwa [show d + (n + 1) = d + 1 + n by omega], hrlb,
        (dom.abstractRange 0 d 0, bm) :: bs, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => exact ⟨dom, rfl, by simpa using hfv_d, hlb.1⟩
        | succ j' =>
          obtain ⟨dom', hget', hfv', hlb'⟩ := hall j' (by omega)
          exact ⟨dom', by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hget',
            by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hfv', hlb'⟩
      · simp only [Expr.abstractRange, Expr.stripPis, show d + (n + 1) = d + 1 + n by omega,
          hstrip, Option.map_some]
      · simp only [List.map_cons, List.zipIdx_cons, Nat.add_zero, Expr.fvarTypeD, hdoms]
        congr 1
        have hshift : ∀ (k : Nat) (l : List (Expr md)),
            (l.zipIdx (k + 1)).map (fun p => p.1.fvarTypeD.abstractRange 0 (d + p.2) 0) =
            (l.zipIdx k).map (fun p => p.1.fvarTypeD.abstractRange 0 ((d + 1) + p.2) 0) := by
          intro k l
          induction l generalizing k with
          | nil => rfl
          | cons hd tl iht =>
            simp only [List.zipIdx_cons, List.map_cons, iht (k + 1)]
            congr 2; omega
        exact (hshift 0 p.1).symm
  | _ + 1, _, .bvar _, _, _, _, _, h | _ + 1, _, .fvar _ _, _, _, _, _, h
  | _ + 1, _, .sort _, _, _, _, _, h | _ + 1, _, .const _ _, _, _, _, _, h
  | _ + 1, _, .app _ _, _, _, _, _, h | _ + 1, _, .lam _ _ _, _, _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, h | _ + 1, _, .lit _, _, _, _, _, h
  | _ + 1, _, .proj _ _ _, _, _, _, _, h => nomatch h

/-- Converse: a syntactic `stripPis n` under `abstractRange 0 d 0` implies `openPisAtFvars n`
succeeds. -/
theorem openPisAtFvars_of_abstractRange_stripPis :
    ∀ (n d : Nat) {e rest_db : Expr md} {bs : List (Expr md × BinderMeta)},
      e.fvarsBelow d → e.looseBVarsBounded 0 = true →
      (e.abstractRange 0 d 0).stripPis n = some (bs, rest_db) →
      ∃ fvs rest, openPisAtFvars n e d = some (fvs, rest)
  | 0, d, e, _, _, _, _, _ => ⟨[], e, rfl⟩
  | n + 1, d, .forallE dom body _, _, _, ⟨_, hfv_b⟩, hlb, hs => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstractRange, Expr.stripPis, Option.map_eq_some_iff] at hs
    obtain ⟨⟨bs', rest'⟩, hs', _⟩ := hs
    have hfv_inst : (body.instantiate1 (.fvar d dom)).fvarsBelow (d + 1) :=
      instantiate1_fvarsBelow (show (.fvar d dom : Expr md).fvarsBelow (d + 1) by simp [Expr.fvarsBelow])
        0 body (Expr.fvarsBelow_mono (Nat.le_succ d) hfv_b)
    have hlb_inst : (body.instantiate1 (.fvar d dom)).looseBVarsBounded 0 = true :=
      instantiate1_looseBVarsBounded rfl 0 body hlb.2
    have hbody_eq : (body.instantiate1 (.fvar d dom)).abstractRange 0 (d + 1) 0 =
        body.abstractRange 0 d 1 :=
      abstractRange_instantiate1_fvar hfv_b hlb.2
    obtain ⟨fvs', rest, hop⟩ :=
      openPisAtFvars_of_abstractRange_stripPis n (d + 1) hfv_inst hlb_inst (hbody_eq ▸ hs')
    exact ⟨.fvar d dom :: fvs', rest, by simp [openPisAtFvars, hop]⟩
  | _ + 1, _, .bvar _, _, _, _, _, hs | _ + 1, _, .sort _, _, _, _, _, hs
  | _ + 1, _, .const _ _, _, _, _, _, hs | _ + 1, _, .app _ _, _, _, _, _, hs
  | _ + 1, _, .lam _ _ _, _, _, _, _, hs | _ + 1, _, .letE _ _ _ _, _, _, _, _, hs
  | _ + 1, _, .lit _, _, _, _, _, hs | _ + 1, _, .proj _ _ _, _, _, _, _, hs => nomatch hs
  | _ + 1, _, .fvar idx _, _, _, _, _, hs => by
    simp only [Expr.abstractRange] at hs
    split at hs <;> exact nomatch hs

theorem abstractRange_shift_cursor {d : Nat} :
    ∀ (k c : Nat) (e : Expr md), e.looseBVarsBounded c = true → e.fvarsBelow d →
      e.abstractRange 0 d (c + k) = (e.abstractRange 0 d c).liftLooseBVars k c
  | k, c, .bvar i, hlb, _ => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [Expr.abstractRange, Expr.liftLooseBVars]
    have hng : ¬ (i ≥ c) := by omega
    simp [hng]
  | k, c, .fvar idx ty, _, hfv => by
    simp only [Expr.fvarsBelow] at hfv
    simp only [Expr.abstractRange, Nat.zero_le, Nat.zero_add, true_and, hfv, ↓reduceIte,
      Expr.liftLooseBVars]
    have hge : c + (d - 1 - idx) ≥ c := by omega
    simp only [hge, ↓reduceIte]
    exact congrArg Expr.bvar (by omega)
  | _, _, .sort _, _, _ | _, _, .const _ _, _, _ | _, _, .lit _, _, _ => rfl
  | k, c, .app f a, hlb, ⟨hf, ha⟩ => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstractRange, Expr.liftLooseBVars,
      abstractRange_shift_cursor k c f hlb.1 hf, abstractRange_shift_cursor k c a hlb.2 ha]
  | k, c, .lam t b _, hlb, ⟨ht, hb⟩ | k, c, .forallE t b _, hlb, ⟨ht, hb⟩ => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstractRange, Expr.liftLooseBVars,
      abstractRange_shift_cursor k c t hlb.1 ht,
      show c + k + 1 = c + 1 + k by omega,
      abstractRange_shift_cursor k (c + 1) b hlb.2 hb]
  | k, c, .letE t v b _, hlb, ⟨ht, hv, hb⟩ => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstractRange, Expr.liftLooseBVars,
      abstractRange_shift_cursor k c t hlb.1.1 ht,
      abstractRange_shift_cursor k c v hlb.1.2 hv,
      show c + k + 1 = c + 1 + k by omega,
      abstractRange_shift_cursor k (c + 1) b hlb.2 hb]
  | k, c, .proj _ _ e, hlb, he => by
    simp only [Expr.abstractRange, Expr.liftLooseBVars, abstractRange_shift_cursor k c e hlb he]

theorem abstractRange_instantiate1_eq_instantiate1Lift {d : Nat} {a : Expr md}
    (ha_lb : a.looseBVarsBounded 0 = true) (ha_fv : a.fvarsBelow d) :
    ∀ (c : Nat) (e : Expr md), e.fvarsBelow d →
      (e.instantiate1 a c).abstractRange 0 d c =
        (e.abstractRange 0 d (c + 1)).instantiate1Lift (a.abstractRange 0 d 0) c
  | c, .bvar j, _ => by
    simp only [Expr.instantiate1, Expr.abstractRange, Expr.instantiate1Lift]
    by_cases heq : j = c
    · subst heq
      simp only [↓reduceIte, Expr.abstractRange]
      simpa using abstractRange_shift_cursor (d := d) j 0 a ha_lb ha_fv
    · by_cases hgt : j > c
      · simp [heq, hgt, Expr.abstractRange]
      · simp [heq, hgt, Expr.abstractRange]
  | c, .fvar idx ty, hfv => by
    simp only [Expr.fvarsBelow] at hfv
    simp only [Expr.instantiate1, Expr.abstractRange, Nat.zero_le, Nat.zero_add, true_and, hfv,
      ↓reduceIte, Expr.instantiate1Lift]
    have hne : c + 1 + (d - 1 - idx) ≠ c := by omega
    have hgt : c + 1 + (d - 1 - idx) > c := by omega
    simp only [hne, hgt, ↓reduceIte]
    exact congrArg Expr.bvar (by omega)
  | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | c, .app f x, ⟨hf, hx⟩ => by
    simp only [Expr.instantiate1, Expr.abstractRange, Expr.instantiate1Lift,
      abstractRange_instantiate1_eq_instantiate1Lift ha_lb ha_fv c f hf,
      abstractRange_instantiate1_eq_instantiate1Lift ha_lb ha_fv c x hx]
  | c, .lam t b _, ⟨ht, hb⟩ | c, .forallE t b _, ⟨ht, hb⟩ => by
    simp only [Expr.instantiate1, Expr.abstractRange, Expr.instantiate1Lift,
      abstractRange_instantiate1_eq_instantiate1Lift ha_lb ha_fv c t ht,
      abstractRange_instantiate1_eq_instantiate1Lift ha_lb ha_fv (c + 1) b hb]
  | c, .letE t v b _, ⟨ht, hv, hb⟩ => by
    simp only [Expr.instantiate1, Expr.abstractRange, Expr.instantiate1Lift,
      abstractRange_instantiate1_eq_instantiate1Lift ha_lb ha_fv c t ht,
      abstractRange_instantiate1_eq_instantiate1Lift ha_lb ha_fv c v hv,
      abstractRange_instantiate1_eq_instantiate1Lift ha_lb ha_fv (c + 1) b hb]
  | c, .proj _ _ e, he => by
    simp only [Expr.instantiate1, Expr.abstractRange, Expr.instantiate1Lift,
      abstractRange_instantiate1_eq_instantiate1Lift ha_lb ha_fv c e he]

theorem instPisWith_abstractRange {d : Nat} :
    ∀ (args : List (Expr md)) {e res : Expr md},
      e.fvarsBelow d → (∀ a ∈ args, a.looseBVarsBounded 0 = true ∧ a.fvarsBelow d) →
      instPisWith args e = some res →
      res.fvarsBelow d ∧
      Ix.Kernel.Expr.instPisAtLift (args.map (·.abstractRange 0 d 0)) (e.abstractRange 0 d 0) =
        some (res.abstractRange 0 d 0)
  | [], e, res, hfv, _, h => by
    simp only [instPisWith, Option.some.injEq] at h
    subst h
    exact ⟨hfv, rfl⟩
  | a :: rest, .forallE _ body _, res, ⟨_, hfv_b⟩, hargs, h => by
    have ⟨ha_lb, ha_fv⟩ := hargs a (List.mem_cons_self ..)
    have hfv_inst : (body.instantiate1 a 0).fvarsBelow d := instantiate1_fvarsBelow ha_fv 0 body hfv_b
    obtain ⟨hr_fv, hlift⟩ := instPisWith_abstractRange rest hfv_inst
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) h
    refine ⟨hr_fv, ?_⟩
    simp only [List.map_cons, Expr.abstractRange, Ix.Kernel.Expr.instPisAtLift]
    rw [← abstractRange_instantiate1_eq_instantiate1Lift ha_lb ha_fv 0 body hfv_b]
    exact hlift
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h =>
    nomatch h

theorem instPisWith_of_instPisAtLift {d : Nat} :
    ∀ (args : List (Expr md)) {e res_db : Expr md},
      e.fvarsBelow d → (∀ a ∈ args, a.looseBVarsBounded 0 = true ∧ a.fvarsBelow d) →
      Ix.Kernel.Expr.instPisAtLift (args.map (·.abstractRange 0 d 0)) (e.abstractRange 0 d 0) =
        some res_db →
      ∃ res, instPisWith args e = some res ∧ res.fvarsBelow d ∧ res.abstractRange 0 d 0 = res_db
  | [], e, res_db, hfv, _, h => by
    simp only [List.map_nil, Ix.Kernel.Expr.instPisAtLift, Option.some.injEq] at h
    exact ⟨e, rfl, hfv, h⟩
  | a :: rest, .forallE _ body _, res_db, ⟨_, hfv_b⟩, hargs, h => by
    have ⟨ha_lb, ha_fv⟩ := hargs a (List.mem_cons_self ..)
    have hfv_inst : (body.instantiate1 a 0).fvarsBelow d := instantiate1_fvarsBelow ha_fv 0 body hfv_b
    simp only [List.map_cons, Expr.abstractRange, Ix.Kernel.Expr.instPisAtLift] at h
    rw [← abstractRange_instantiate1_eq_instantiate1Lift ha_lb ha_fv 0 body hfv_b] at h
    obtain ⟨res, hinst, hrfv, hreq⟩ := instPisWith_of_instPisAtLift rest hfv_inst
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) h
    exact ⟨res, hinst, hrfv, hreq⟩
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .sort _, _, _, _, h | _ :: _, .const _ _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h | _ :: _, .letE _ _ _ _, _, _, _, h
  | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h => nomatch h
  | _ :: _, .fvar _ _, _, _, _, h => by
    simp only [List.map_cons, Expr.abstractRange] at h
    split at h <;> exact nomatch h

theorem instPisWith_looseBVarsBounded :
    ∀ (args : List (Expr md)) {e res : Expr md},
      e.looseBVarsBounded 0 = true → (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
      instPisWith args e = some res → res.looseBVarsBounded 0 = true
  | [], _, _, hlb, _, h => by simp only [instPisWith, Option.some.injEq] at h; exact h ▸ hlb
  | a :: rest, .forallE _ body _, _, hlb, hargs, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    exact instPisWith_looseBVarsBounded rest
      (instantiate1_looseBVarsBounded (hargs a (List.mem_cons_self ..)) 0 body hlb.2)
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h =>
    nomatch h

/-- `targetPiDomsWith` on a `substBVars`-built normalized constructor type `tyN`. -/
theorem targetPiDomsWith_wrapForalls_substBVars_aux (ret : KExpr) (l : KLevel) :
    ∀ (ds fvs acc : List KExpr),
      fvs.length = ds.length →
      (∀ v ∈ acc, v.looseBVarsBounded 0 = true) →
      (∀ v ∈ fvs, v.looseBVarsBounded 0 = true) →
      (∀ (i : Nat) (d : KExpr), ds[i]? = some d → d.looseBVarsBounded (acc.length + i) = true) →
      ret.looseBVarsBounded (acc.length + ds.length) = true →
      targetPiDomsWith fvs
        (wrapForalls (substBVars acc ds.length ret)
          (ds.zipIdx.map fun p => substBVars acc p.2 p.1) l) =
        some (ds.zipIdx.map fun p => substBVars (acc ++ fvs.take p.2) 0 p.1)
  | [], [], _, _, _, _, _, _ => rfl
  | d :: rest, fv :: fvs, acc, hlen, hacc, hfvs, hds, hret => by
    have hfv_lb : fv.looseBVarsBounded 0 = true := hfvs fv (List.mem_cons_self ..)
    simp only [List.zipIdx_cons, List.map_cons, wrapForalls, List.foldr_cons, targetPiDomsWith,
      List.take_zero, List.append_nil]
    have hinst_wrap : ∀ (k : Nat) (es : List KExpr) (b : KExpr),
        (∀ (i : Nat) (e : KExpr), es[i]? = some e → e.looseBVarsBounded (acc.length + (k + 1 + i)) = true) →
        b.looseBVarsBounded (acc.length + (k + 1 + es.length)) = true →
        (((es.zipIdx (k + 1)).map fun p => substBVars acc p.2 p.1).foldr
            (fun dom body => .forallE dom body (bmeta l))
            (substBVars acc (k + 1 + es.length) b)).instantiate1 fv k =
        ((es.zipIdx k).map fun p => substBVars (acc ++ [fv]) p.2 p.1).foldr
            (fun dom body => .forallE dom body (bmeta l))
            (substBVars (acc ++ [fv]) (k + es.length) b) := by
      intro k es
      induction es generalizing k with
      | nil =>
        intro b _ hb
        simp only [List.zipIdx_nil, List.map_nil, List.foldr_nil, List.length_nil, Nat.add_zero]
        exact substBVars_instantiate1 hacc k b
          (by rw [show k + 1 + acc.length = acc.length + (k + 1) by omega]; exact hb)
      | cons hd tl ih =>
        intro b hes hb
        simp only [List.zipIdx_cons, List.map_cons, List.foldr_cons, Expr.instantiate1, List.length_cons]
        congr 1
        · exact substBVars_instantiate1 hacc k hd
            (by rw [show k + 1 + acc.length = acc.length + (k + 1 + 0) by omega]; exact hes 0 hd rfl)
        · have hrec := ih (k + 1) b
            (fun i e he => by
              rw [show acc.length + (k + 1 + 1 + i) = acc.length + (k + 1 + (i + 1)) by omega]
              exact hes (i + 1) e he)
            (by
              rw [show acc.length + (k + 1 + 1 + tl.length) = acc.length + (k + 1 + (tl.length + 1)) by omega]
              exact hb)
          rw [show k + 1 + 1 + tl.length = k + 1 + (tl.length + 1) by omega,
            show k + 1 + tl.length = k + (tl.length + 1) by omega] at hrec
          exact hrec
    have hbody_eq : (List.foldr (fun d b => d.forallE b (bmeta l))
          (substBVars acc (d :: rest).length ret)
          (List.map (fun p => substBVars acc p.2 p.1) (rest.zipIdx (0 + 1)))).instantiate1 fv 0 =
        wrapForalls (substBVars (acc ++ [fv]) rest.length ret)
          (rest.zipIdx.map fun p => substBVars (acc ++ [fv]) p.2 p.1) l := by
      unfold wrapForalls
      have h0 := hinst_wrap 0 rest ret
        (fun i e he => by
          rw [show acc.length + (0 + 1 + i) = acc.length + (i + 1) by omega]
          exact hds (i + 1) e he)
        (by
          rw [show acc.length + (0 + 1 + rest.length) = acc.length + (d :: rest).length by simp; omega]
          exact hret)
      simpa [List.length_cons, Nat.zero_add, Nat.add_comm 1 rest.length] using h0
    rw [hbody_eq]
    have hih := targetPiDomsWith_wrapForalls_substBVars_aux ret l rest fvs (acc ++ [fv])
      (by simpa using hlen)
      (fun v hv => by
        rcases List.mem_append.mp hv with h1 | h2
        · exact hacc v h1
        · rw [List.mem_singleton.mp h2]; exact hfv_lb)
      (fun v hv => hfvs v (List.mem_cons_of_mem _ hv))
      (fun i e he => by
        simp only [List.length_append, List.length_singleton]
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hds (i + 1) e he)
      (by
        simp only [List.length_append, List.length_singleton]
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hret)
    rw [hih]
    change some (substBVars acc 0 d :: _) = some (substBVars acc 0 d :: _)
    simp only [Option.some.injEq, List.cons.injEq, true_and]
    have hshift : ∀ (k : Nat) (es : List KExpr),
        (es.zipIdx k).map (fun p => substBVars ((acc ++ [fv]) ++ fvs.take p.2) 0 p.1) =
        (es.zipIdx (k + 1)).map (fun p => substBVars (acc ++ (fv :: fvs).take p.2) 0 p.1) := by
      intro k es
      induction es generalizing k with
      | nil => rfl
      | cons hd tl iht =>
        simp only [List.zipIdx_cons, List.map_cons, List.take_succ_cons]
        congr 1
        · rw [List.append_assoc, List.singleton_append]
        · exact iht (k + 1)
    exact hshift 0 rest
  | [], _ :: _, _, hlen, _, _, _, _ | _ :: _, [], _, hlen, _, _, _, _ => by simp at hlen

/-- `invPosOf` commutation with `wrapForalls`, `wrapLams`, `mkAppN`, `liftLooseBVars`,
`instantiate1Lift`, `peelAll`, `getAppFn`, `getAppArgs`, and `exprInstLevels`. -/
theorem binderMeta_eq_of_pw {m₁ m₂ : BinderMeta}
    (hpw : ∀ φ : LevelParam → Nat, pwBit φ m₁.pw = pwBit φ m₂.pw) : m₁ = m₂ := by
  cases m₁ with | mk pw₁ d₁ =>
  cases m₂ with | mk pw₂ d₂ =>
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  have hp : pw₁ = pw₂ := Ix.Kernel.PropWhen.eq_of_holds fun φ => by
    have h := hpw φ
    unfold pwBit at h
    cases h1 : pw₁.holds φ <;> cases h2 : pw₂.holds φ <;> simp [h1, h2] at h ⊢
  subst hd hp; rfl

theorem invPosOf_bmeta (lps : List LevelParam) (l : KLevel) :
    ({ pw := Level.substPW (List.range lps.length) (lps.map .param) (bmeta l).pw } : BinderMeta) =
      bmeta (invPosLevel lps l) := by
  apply binderMeta_eq_of_pw
  intro φ
  unfold pwBit bmeta invPosLevel
  have h1 : (Level.substPW (List.range lps.length) (lps.map .param) l.zeronessOf).holds φ =
      (Level.subst (List.range lps.length) (lps.map .param) l).zeronessOf.holds φ := by
    rw [Ix.Kernel.Level.holds_substPW, Ix.Kernel.PropWhen.zeronessOf_sound,
      Ix.Kernel.PropWhen.zeronessOf_sound, ← Ix.Kernel.Level.eval_subst]
  simp [h1]

theorem invPosOf_wrapForalls (lps : List LevelParam) (body : KExpr) (doms : List KExpr)
    (l : KLevel) :
    invPosOf lps (wrapForalls body doms l) =
      wrapForalls (invPosOf lps body) (doms.map (invPosOf lps)) (invPosLevel lps l) := by
  induction doms with
  | nil => rfl
  | cons d ds ih =>
    simp only [wrapForalls, List.foldr_cons, List.map_cons]
    change Expr.forallE (invPosOf lps d) (invPosOf lps (wrapForalls body ds l))
      { pw := Level.substPW (List.range lps.length) (lps.map .param) (bmeta l).pw } = _
    rw [ih, invPosOf_bmeta lps l]; rfl

theorem invPosOf_wrapLams (lps : List LevelParam) (body : KExpr) (doms : List KExpr)
    (l : KLevel) :
    invPosOf lps (wrapLams body doms l) =
      wrapLams (invPosOf lps body) (doms.map (invPosOf lps)) (invPosLevel lps l) := by
  induction doms with
  | nil => rfl
  | cons d ds ih =>
    simp only [wrapLams, List.foldr_cons, List.map_cons]
    change Expr.lam (invPosOf lps d) (invPosOf lps (wrapLams body ds l))
      { pw := Level.substPW (List.range lps.length) (lps.map .param) (bmeta l).pw } = _
    rw [ih, invPosOf_bmeta lps l]; rfl

theorem invPosOf_mkAppN (lps : List LevelParam) (head : KExpr) (args : List KExpr) :
    invPosOf lps (Expr.mkAppN head args) =
      Expr.mkAppN (invPosOf lps head) (args.map (invPosOf lps)) := by
  induction args generalizing head with
  | nil => rfl
  | cons a rest ih =>
    simp only [Expr.mkAppN, List.map_cons, ih]
    rfl

theorem invPosOf_liftLooseBVars (lps : List LevelParam) (amt : Nat) :
    ∀ (c : Nat) (e : KExpr),
      invPosOf lps (e.liftLooseBVars amt c) = (invPosOf lps e).liftLooseBVars amt c
  | c, .bvar i => by
    change invPosOf lps (if i ≥ c then .bvar (i + amt) else .bvar i) =
      if i ≥ c then .bvar (i + amt) else .bvar i
    split <;> rfl
  | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | _, .fvar _ _ => rfl
  | c, .app f a => by
    change Expr.app (invPosOf lps (f.liftLooseBVars amt c)) (invPosOf lps (a.liftLooseBVars amt c)) = _
    rw [invPosOf_liftLooseBVars lps amt c f, invPosOf_liftLooseBVars lps amt c a]; rfl
  | c, .lam t b m => by
    change Expr.lam (invPosOf lps (t.liftLooseBVars amt c)) (invPosOf lps (b.liftLooseBVars amt (c + 1))) _ = _
    rw [invPosOf_liftLooseBVars lps amt c t, invPosOf_liftLooseBVars lps amt (c + 1) b]; rfl
  | c, .forallE t b m => by
    change Expr.forallE (invPosOf lps (t.liftLooseBVars amt c)) (invPosOf lps (b.liftLooseBVars amt (c + 1))) _ = _
    rw [invPosOf_liftLooseBVars lps amt c t, invPosOf_liftLooseBVars lps amt (c + 1) b]; rfl
  | c, .letE t v b _ => by
    change Expr.letE (invPosOf lps (t.liftLooseBVars amt c)) (invPosOf lps (v.liftLooseBVars amt c))
      (invPosOf lps (b.liftLooseBVars amt (c + 1))) _ = _
    rw [invPosOf_liftLooseBVars lps amt c t, invPosOf_liftLooseBVars lps amt c v,
      invPosOf_liftLooseBVars lps amt (c + 1) b]; rfl
  | c, .proj _ _ e => by
    change Expr.proj _ _ (invPosOf lps (e.liftLooseBVars amt c)) = _
    rw [invPosOf_liftLooseBVars lps amt c e]; rfl

theorem invPosOf_instantiate1Lift (lps : List LevelParam) (v : KExpr) :
    ∀ (c : Nat) (e : KExpr),
      invPosOf lps (e.instantiate1Lift v c) = (invPosOf lps e).instantiate1Lift (invPosOf lps v) c
  | c, .bvar i => by
    change invPosOf lps (if i = c then v.liftLooseBVars c 0 else if i > c then .bvar (i - 1) else .bvar i) =
      if i = c then (invPosOf lps v).liftLooseBVars c 0 else if i > c then .bvar (i - 1) else .bvar i
    by_cases h1 : i = c
    · simp only [h1, ↓reduceIte, invPosOf_liftLooseBVars]
    · by_cases h2 : i > c
      · simp only [h1, h2, ↓reduceIte]; rfl
      · simp only [h1, h2, ↓reduceIte]; rfl
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f a => by
    change Expr.app (invPosOf lps (f.instantiate1Lift v c)) (invPosOf lps (a.instantiate1Lift v c)) = _
    rw [invPosOf_instantiate1Lift lps v c f, invPosOf_instantiate1Lift lps v c a]; rfl
  | c, .lam t b _ => by
    change Expr.lam (invPosOf lps (t.instantiate1Lift v c)) (invPosOf lps (b.instantiate1Lift v (c + 1))) _ = _
    rw [invPosOf_instantiate1Lift lps v c t, invPosOf_instantiate1Lift lps v (c + 1) b]; rfl
  | c, .forallE t b _ => by
    change Expr.forallE (invPosOf lps (t.instantiate1Lift v c)) (invPosOf lps (b.instantiate1Lift v (c + 1))) _ = _
    rw [invPosOf_instantiate1Lift lps v c t, invPosOf_instantiate1Lift lps v (c + 1) b]; rfl
  | c, .letE t val b _ => by
    change Expr.letE (invPosOf lps (t.instantiate1Lift v c)) (invPosOf lps (val.instantiate1Lift v c))
      (invPosOf lps (b.instantiate1Lift v (c + 1))) _ = _
    rw [invPosOf_instantiate1Lift lps v c t, invPosOf_instantiate1Lift lps v c val,
      invPosOf_instantiate1Lift lps v (c + 1) b]; rfl
  | c, .proj _ _ e => by
    change Expr.proj _ _ (invPosOf lps (e.instantiate1Lift v c)) = _
    rw [invPosOf_instantiate1Lift lps v c e]; rfl

theorem invPosOf_getAppFn (lps : List LevelParam) :
    ∀ (e : KExpr), (invPosOf lps e).getAppFn = invPosOf lps e.getAppFn
  | .app f _ => invPosOf_getAppFn lps f
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem invPosOf_getAppArgs (lps : List LevelParam) :
    ∀ (e : KExpr), (invPosOf lps e).getAppArgs = e.getAppArgs.map (invPosOf lps)
  | .app f a => by
    change (invPosOf lps f).getAppArgs ++ [invPosOf lps a] = (f.getAppArgs ++ [a]).map (invPosOf lps)
    rw [invPosOf_getAppArgs lps f, List.map_append, List.map_singleton]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

theorem invPosOf_peelAll (lps : List LevelParam) :
    ∀ (e : KExpr),
      (peelAll (invPosOf lps e)).1 = (peelAll e).1.map (invPosOf lps) ∧
      (peelAll (invPosOf lps e)).2 = invPosOf lps (peelAll e).2
  | .forallE d b _ => by
    have ⟨h1, h2⟩ := invPosOf_peelAll lps b
    exact ⟨by change invPosOf lps d :: (peelAll (invPosOf lps b)).1 = _; rw [h1]; rfl, h2⟩
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => ⟨rfl, rfl⟩

theorem invPosLevel_never (lps : List LevelParam) :
    invPosLevel lps (.succ .zero) = .succ .zero := by
  simp [invPosLevel, Ix.Kernel.Level.subst]

theorem bmeta_never_eq_default : bmeta (.succ .zero) = (default : BinderMeta) := by
  apply binderMeta_eq_of_pw
  intro φ; rfl

/-! ### Additional lifting, `peelAll`, `stripPis`, `wrapForalls`, and `fieldsClassify` lemmas -/

theorem liftLooseBVars_add (a b : Nat) :
    ∀ (c : Nat) (e : Expr md),
      (e.liftLooseBVars a c).liftLooseBVars b c = e.liftLooseBVars (a + b) c
  | c, .bvar i => by
    by_cases h : i ≥ c
    · have h2 : i + a ≥ c := by omega
      simp only [Expr.liftLooseBVars, h, h2, ↓reduceIte]
      exact congrArg Expr.bvar (by omega)
    · simp only [Expr.liftLooseBVars, h, ↓reduceIte]
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f x => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_add a b c f, liftLooseBVars_add a b c x]
  | c, .lam t bo _ | c, .forallE t bo _ => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_add a b c t, liftLooseBVars_add a b (c + 1) bo]
  | c, .letE t v bo _ => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_add a b c t, liftLooseBVars_add a b c v,
      liftLooseBVars_add a b (c + 1) bo]
  | c, .proj _ _ e => by simp only [Expr.liftLooseBVars, liftLooseBVars_add a b c e]

theorem liftLooseBVars_comm_above (a b m : Nat) :
    ∀ (c : Nat) (e : Expr md),
      (e.liftLooseBVars a (c + m)).liftLooseBVars b c =
        (e.liftLooseBVars b c).liftLooseBVars a (c + m + b)
  | c, .bvar i => by
    by_cases h1 : i ≥ c + m
    · have h2 : i + a ≥ c := by omega
      have h3 : i ≥ c := by omega
      have h4 : i + b ≥ c + m + b := by omega
      simp only [Expr.liftLooseBVars, h1, h2, h3, h4, ↓reduceIte]
      exact congrArg Expr.bvar (by omega)
    · by_cases h3 : i ≥ c
      · have h4 : ¬ (i + b ≥ c + m + b) := by omega
        simp only [Expr.liftLooseBVars, h1, h3, h4, ↓reduceIte]
      · have h4 : ¬ (i ≥ c + m + b) := by omega
        simp only [Expr.liftLooseBVars, h1, h3, h4, ↓reduceIte]
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f x => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_comm_above a b m c f,
      liftLooseBVars_comm_above a b m c x]
  | c, .lam t bo _ | c, .forallE t bo _ => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_comm_above a b m c t]
    congr 1
    have h := liftLooseBVars_comm_above a b m (c + 1) bo
    rw [show c + 1 + m = c + m + 1 by omega] at h
    rwa [show c + m + 1 + b = c + m + b + 1 by omega] at h
  | c, .letE t v bo _ => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_comm_above a b m c t,
      liftLooseBVars_comm_above a b m c v]
    congr 1
    have h := liftLooseBVars_comm_above a b m (c + 1) bo
    rw [show c + 1 + m = c + m + 1 by omega] at h
    rwa [show c + m + 1 + b = c + m + b + 1 by omega] at h
  | c, .proj _ _ e => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_comm_above a b m c e]

theorem liftLooseBVars_zero_eq : ∀ (c : Nat) (e : Expr md), e.liftLooseBVars 0 c = e
  | c, .bvar i => by simp only [Expr.liftLooseBVars]; split <;> simp
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f x => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_zero_eq c f, liftLooseBVars_zero_eq c x]
  | c, .lam t bo _ | c, .forallE t bo _ => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_zero_eq c t, liftLooseBVars_zero_eq (c + 1) bo]
  | c, .letE t v bo _ => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_zero_eq c t, liftLooseBVars_zero_eq c v,
      liftLooseBVars_zero_eq (c + 1) bo]
  | c, .proj _ _ e => by simp only [Expr.liftLooseBVars, liftLooseBVars_zero_eq c e]

theorem liftLooseBVars_of_looseBVarsBounded (amt : Nat) :
    ∀ (c : Nat) (e : Expr md), e.looseBVarsBounded c = true → e.liftLooseBVars amt c = e
  | c, .bvar i, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    have hng : ¬ (i ≥ c) := by omega
    simp [Expr.liftLooseBVars, hng]
  | _, .fvar _ _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | c, .app f x, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, liftLooseBVars_of_looseBVarsBounded amt c f h.1,
      liftLooseBVars_of_looseBVarsBounded amt c x h.2]
  | c, .lam t bo _, h | c, .forallE t bo _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, liftLooseBVars_of_looseBVarsBounded amt c t h.1,
      liftLooseBVars_of_looseBVarsBounded amt (c + 1) bo h.2]
  | c, .letE t v bo _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.liftLooseBVars, liftLooseBVars_of_looseBVarsBounded amt c t h.1.1,
      liftLooseBVars_of_looseBVarsBounded amt c v h.1.2,
      liftLooseBVars_of_looseBVarsBounded amt (c + 1) bo h.2]
  | c, .proj _ _ e, h => by
    simp only [Expr.liftLooseBVars, liftLooseBVars_of_looseBVarsBounded amt c e h]

/-- Two-gap de-Bruijn ↔ fvar correspondence: substituting `params ++ fvs1 ++ xs` (whose fvar
indices live in `0 ..< nP`, `d1 ..< d1 + m1`, and `d2 ..< d2 + m2`) and abstracting `0 ..< d2 + m2`
yields the exact double lift matching `ihDoms` and `applyIhs`. -/
theorem substBVars_abstractRange_two_gap
    {params fvs1 xs : List (Expr md)} {d1 d2 : Nat}
    (hd1 : params.length ≤ d1) (hd2 : d1 + fvs1.length ≤ d2)
    (hp : ∀ (p : Nat) (v : Expr md), params[p]? = some v → ∃ ty, v = .fvar p ty)
    (hf1 : ∀ (i : Nat) (v : Expr md), fvs1[i]? = some v → ∃ ty, v = .fvar (d1 + i) ty)
    (hxs : ∀ (q : Nat) (v : Expr md), xs[q]? = some v → ∃ ty, v = .fvar (d2 + q) ty) :
    ∀ (c : Nat) (e : Expr md),
      e.hasFvar = false →
      e.looseBVarsBounded (c + params.length + fvs1.length + xs.length) = true →
      (substBVars (params ++ fvs1 ++ xs) c e).abstractRange 0 (d2 + xs.length) c =
        (e.liftLooseBVars (d2 - (d1 + fvs1.length)) (c + xs.length)).liftLooseBVars
          (d1 - params.length) (c + xs.length + (d2 - d1))
  | c, .bvar j, _, hlb => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp only [substBVars, List.length_append]
    by_cases hlt_c : j < c
    · have h1 : ¬ (c ≤ j ∧ j < c + (params.length + fvs1.length + xs.length)) := by omega
      have h2 : ¬ (j ≥ c + xs.length) := by omega
      have h3 : ¬ (j ≥ c + xs.length + (d2 - d1)) := by omega
      simp [h1, h2, h3, Expr.abstractRange, Expr.liftLooseBVars]
    · have hcond : c ≤ j ∧ j < c + (params.length + fvs1.length + xs.length) := by omega
      simp only [hcond, ↓reduceIte]
      set idx := c + (params.length + fvs1.length + xs.length) - 1 - j
      by_cases hcase1 : j < c + xs.length
      · -- `xs` range
        set q := c + xs.length - 1 - j
        have hq : q < xs.length := by omega
        have hidx : idx = params.length + fvs1.length + q := by omega
        obtain ⟨ty, hxq⟩ := hxs q (xs[q]'hq) (List.getElem?_eq_getElem hq)
        have hget : (params ++ fvs1 ++ xs).getD idx (.bvar j) = .fvar (d2 + q) ty := by
          rw [List.getD_eq_getElem?_getD, hidx, List.getElem?_append_right (by simp)]
          simp only [List.length_append, Nat.add_sub_cancel_left]
          rw [List.getElem?_eq_getElem hq, hxq]; exact Option.getD_some
        rw [hget]
        have hf_in : 0 ≤ d2 + q ∧ d2 + q < 0 + (d2 + xs.length) := by omega
        have h2 : ¬ (j ≥ c + xs.length) := by omega
        have h3 : ¬ (j ≥ c + xs.length + (d2 - d1)) := by omega
        simp only [Expr.abstractRange, hf_in, and_self, ↓reduceIte, Expr.liftLooseBVars, h2, h3]
        exact congrArg Expr.bvar (by omega)
      · by_cases hcase2 : j < c + xs.length + fvs1.length
        · -- `fvs1` range
          set i := c + xs.length + fvs1.length - 1 - j
          have hi : i < fvs1.length := by omega
          have hidx : idx = params.length + i := by omega
          obtain ⟨ty, hfi⟩ := hf1 i (fvs1[i]'hi) (List.getElem?_eq_getElem hi)
          have hget : (params ++ fvs1 ++ xs).getD idx (.bvar j) = .fvar (d1 + i) ty := by
            rw [List.getD_eq_getElem?_getD, hidx, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
              List.getElem?_eq_getElem hi, hfi]
            exact Option.getD_some
          rw [hget]
          have hf_in : 0 ≤ d1 + i ∧ d1 + i < 0 + (d2 + xs.length) := by omega
          have h2 : j ≥ c + xs.length := by omega
          have h3 : ¬ (j + (d2 - (d1 + fvs1.length)) ≥ c + xs.length + (d2 - d1)) := by omega
          simp only [Expr.abstractRange, hf_in, and_self, ↓reduceIte, Expr.liftLooseBVars, h2, h3]
          exact congrArg Expr.bvar (by omega)
        · -- `params` range
          set p := c + xs.length + fvs1.length + params.length - 1 - j
          have hpl : p < params.length := by omega
          have hidx : idx = p := by omega
          obtain ⟨ty, hpp⟩ := hp p (params[p]'hpl) (List.getElem?_eq_getElem hpl)
          have hget : (params ++ fvs1 ++ xs).getD idx (.bvar j) = .fvar p ty := by
            rw [List.getD_eq_getElem?_getD, hidx, List.getElem?_append_left (by simp; omega),
              List.getElem?_append_left hpl, List.getElem?_eq_getElem hpl, hpp]
            exact Option.getD_some
          rw [hget]
          have hf_in : 0 ≤ p ∧ p < 0 + (d2 + xs.length) := by omega
          have h2 : j ≥ c + xs.length := by omega
          have h3 : j + (d2 - (d1 + fvs1.length)) ≥ c + xs.length + (d2 - d1) := by omega
          simp only [Expr.abstractRange, hf_in, and_self, ↓reduceIte, Expr.liftLooseBVars, h2, h3]
          exact congrArg Expr.bvar (by omega)
  | _, .fvar _ _, hfv, _ => by simp [Expr.hasFvar] at hfv
  | _, .sort _, _, _ | _, .const _ _, _, _ | _, .lit _, _, _ => rfl
  | c, .app f x, hfv, hlb => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff, Expr.looseBVarsBounded, Bool.and_eq_true] at hfv hlb
    simp only [substBVars, Expr.abstractRange, Expr.liftLooseBVars,
      substBVars_abstractRange_two_gap hd1 hd2 hp hf1 hxs c f hfv.1 hlb.1,
      substBVars_abstractRange_two_gap hd1 hd2 hp hf1 hxs c x hfv.2 hlb.2]
  | c, .lam t bo _, hfv, hlb | c, .forallE t bo _, hfv, hlb => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff, Expr.looseBVarsBounded, Bool.and_eq_true] at hfv hlb
    simp only [substBVars, Expr.abstractRange, Expr.liftLooseBVars,
      substBVars_abstractRange_two_gap hd1 hd2 hp hf1 hxs c t hfv.1 hlb.1]
    congr 1
    have hrec := substBVars_abstractRange_two_gap hd1 hd2 hp hf1 hxs (c + 1) bo hfv.2
      (by rw [show c + 1 + params.length + fvs1.length + xs.length =
        c + params.length + fvs1.length + xs.length + 1 by omega]; exact hlb.2)
    rwa [show c + 1 + xs.length = c + xs.length + 1 by omega,
      show c + xs.length + 1 + (d2 - d1) = c + xs.length + (d2 - d1) + 1 by omega] at hrec
  | c, .letE t v bo _, hfv, hlb => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff, Expr.looseBVarsBounded, Bool.and_eq_true] at hfv hlb
    simp only [substBVars, Expr.abstractRange, Expr.liftLooseBVars,
      substBVars_abstractRange_two_gap hd1 hd2 hp hf1 hxs c t hfv.1.1 hlb.1.1,
      substBVars_abstractRange_two_gap hd1 hd2 hp hf1 hxs c v hfv.1.2 hlb.1.2]
    congr 1
    have hrec := substBVars_abstractRange_two_gap hd1 hd2 hp hf1 hxs (c + 1) bo hfv.2
      (by rw [show c + 1 + params.length + fvs1.length + xs.length =
        c + params.length + fvs1.length + xs.length + 1 by omega]; exact hlb.2)
    rwa [show c + 1 + xs.length = c + xs.length + 1 by omega,
      show c + xs.length + 1 + (d2 - d1) = c + xs.length + (d2 - d1) + 1 by omega] at hrec
  | c, .proj _ _ e, hfv, hlb => by
    simp only [substBVars, Expr.abstractRange, Expr.liftLooseBVars,
      substBVars_abstractRange_two_gap hd1 hd2 hp hf1 hxs c e hfv hlb]

theorem peelAll_liftLooseBVars (amt : Nat) :
    ∀ (c : Nat) (e : KExpr),
      (peelAll (e.liftLooseBVars amt c)).1 =
        (peelAll e).1.zipIdx.map (fun p => p.1.liftLooseBVars amt (c + p.2)) ∧
      (peelAll (e.liftLooseBVars amt c)).2 =
        (peelAll e).2.liftLooseBVars amt (c + (peelAll e).1.length)
  | c, .forallE d b _ => by
    have ⟨h1, h2⟩ := peelAll_liftLooseBVars amt (c + 1) b
    refine ⟨?_, ?_⟩
    · simp only [Expr.liftLooseBVars, peelAll, List.zipIdx_cons, List.map_cons, Nat.add_zero, h1]
      congr 1
      have hshift : ∀ (k : Nat) (l : List KExpr),
          (l.zipIdx k).map (fun p => p.1.liftLooseBVars amt (c + 1 + p.2)) =
          (l.zipIdx (k + 1)).map (fun p => p.1.liftLooseBVars amt (c + p.2)) := by
        intro k l
        induction l generalizing k with
        | nil => rfl
        | cons hd tl iht =>
          simp only [List.zipIdx_cons, List.map_cons, iht (k + 1)]
          congr 2; omega
      exact hshift 0 (peelAll b).1
    · simp only [Expr.liftLooseBVars, peelAll, List.length_cons, h2]
      congr 1; omega
  | c, .bvar i => by
    by_cases h : i ≥ c <;> simp [Expr.liftLooseBVars, peelAll, h]
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .app _ _ | _, .lam _ _ _
  | _, .letE _ _ _ _ | _, .lit _ | _, .proj _ _ _ => ⟨rfl, rfl⟩

theorem peelAll_looseBVarsBounded :
    ∀ (c : Nat) (e : KExpr), e.looseBVarsBounded c = true →
      (∀ (q : Nat) (d : KExpr), (peelAll e).1[q]? = some d → d.looseBVarsBounded (c + q) = true) ∧
      (peelAll e).2.looseBVarsBounded (c + (peelAll e).1.length) = true
  | c, .forallE d b _, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := peelAll_looseBVarsBounded (c + 1) b h.2
    refine ⟨fun q dq hq => ?_, ?_⟩
    · simp only [peelAll] at hq
      cases q with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
        subst hq; simpa using h.1
      | succ q' =>
        simp only [List.getElem?_cons_succ] at hq
        have hq' := h1 q' dq hq
        rwa [show c + 1 + q' = c + (q' + 1) by omega] at hq'
    · simp only [peelAll, List.length_cons]
      rwa [show c + 1 + (peelAll b).1.length = c + ((peelAll b).1.length + 1) by omega] at h2
  | c, .bvar _, h | c, .fvar _ _, h | c, .sort _, h | c, .const _ _, h | c, .app _ _, h
  | c, .lam _ _ _, h | c, .letE _ _ _ _, h | c, .lit _, h | c, .proj _ _ _, h =>
    ⟨fun _ _ hq => by simp [peelAll] at hq, by simpa [peelAll] using h⟩

theorem peelAll_hasFvar_false :
    ∀ (e : KExpr), e.hasFvar = false →
      (∀ d ∈ (peelAll e).1, d.hasFvar = false) ∧ (peelAll e).2.hasFvar = false
  | .forallE d b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    obtain ⟨h1, h2⟩ := peelAll_hasFvar_false b h.2
    exact ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact h1 x hx', h2⟩
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h
  | .lam _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h =>
    ⟨fun _ hx => by simp [peelAll] at hx, h⟩

theorem stripPis_eq_of_peelAll :
    ∀ (e : KExpr), ∃ bs, e.stripPis (peelAll e).1.length = some (bs, (peelAll e).2) ∧
      bs.map Prod.fst = (peelAll e).1
  | .forallE d b m => by
    obtain ⟨bs, hs, hm⟩ := stripPis_eq_of_peelAll b
    exact ⟨(d, m) :: bs, by simp [peelAll, Expr.stripPis, hs], by simp [peelAll, hm]⟩
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => ⟨[], rfl, rfl⟩

theorem stripPis_liftLooseBVars_idx (amt : Nat) :
    ∀ (n c : Nat) {e rest : Expr md} {bs : List (Expr md × BinderMeta)},
      e.stripPis n = some (bs, rest) →
      (e.liftLooseBVars amt c).stripPis n =
        some (bs.zipIdx.map (fun p => (p.1.1.liftLooseBVars amt (c + p.2), p.1.2)),
              rest.liftLooseBVars amt (c + n))
  | 0, c, e, rest, bs, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, c, .forallE d b m, rest, bs, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', rest'⟩, hs', hp⟩ := h
    injection hp with hbs hr; subst hbs hr
    have hrec := stripPis_liftLooseBVars_idx amt n (c + 1) hs'
    simp only [Expr.liftLooseBVars, Expr.stripPis, hrec, Option.map_some, List.zipIdx_cons,
      List.map_cons, Nat.add_zero]
    congr 2
    · congr 1
      have hshift : ∀ (k : Nat) (l : List (Expr md × BinderMeta)),
          (l.zipIdx k).map (fun p => (p.1.1.liftLooseBVars amt (c + 1 + p.2), p.1.2)) =
          (l.zipIdx (k + 1)).map (fun p => (p.1.1.liftLooseBVars amt (c + p.2), p.1.2)) := by
        intro k l
        induction l generalizing k with
        | nil => rfl
        | cons hd tl iht =>
          simp only [List.zipIdx_cons, List.map_cons, iht (k + 1)]
          congr 3; omega
      exact hshift 0 bs'
    · congr 1; omega
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h =>
    nomatch h

/-- Opening `(peelAll dom).1.length` `∀`-binders of `substBVars vs 0 dom` at `d2` ALWAYS succeeds
and produces exact `xs` and `leaf = substBVars (vs ++ xs) 0 (peelAll dom).2`. -/
theorem openPisAtFvars_substBVars_peelAll :
    ∀ (dom : KExpr) (vs : List KExpr) (d2 : Nat),
      (∀ v ∈ vs, v.looseBVarsBounded 0 = true) →
      dom.looseBVarsBounded vs.length = true →
      ∃ xs,
        openPisAtFvars (peelAll dom).1.length (substBVars vs 0 dom) d2 =
          some (xs, substBVars (vs ++ xs) 0 (peelAll dom).2) ∧
        xs.length = (peelAll dom).1.length ∧
        ∀ (q : Nat) (dq : KExpr), (peelAll dom).1[q]? = some dq →
          xs[q]? = some (.fvar (d2 + q) (substBVars (vs ++ xs.take q) 0 dq))
  | .forallE d b m, vs, d2, hvs, hlb => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    set fv : KExpr := .fvar d2 (substBVars vs 0 d)
    have hfv_lb : fv.looseBVarsBounded 0 = true := rfl
    have hinst : (substBVars vs 1 b).instantiate1 fv 0 = substBVars (vs ++ [fv]) 0 b :=
      substBVars_instantiate1 hvs 0 b (by simpa [Nat.add_comm] using hlb.2)
    have hvs' : ∀ v ∈ vs ++ [fv], v.looseBVarsBounded 0 = true := fun v hv => by
      rcases List.mem_append.mp hv with h1 | h2
      · exact hvs v h1
      · rw [List.mem_singleton.mp h2]; exact hfv_lb
    obtain ⟨xs', hop', hlen', hall'⟩ := openPisAtFvars_substBVars_peelAll b (vs ++ [fv]) (d2 + 1)
      hvs' (by simpa [List.length_append] using hlb.2)
    refine ⟨fv :: xs', ?_, by simp [peelAll, hlen'], ?_⟩
    · simp only [peelAll, List.length_cons, substBVars, openPisAtFvars, Nat.zero_add]
      have hfv_eq : Expr.fvar d2 (substBVars vs 0 d) = fv := rfl
      rw [hfv_eq, hinst, hop', List.append_assoc, List.singleton_append]
    · intro q dq hq
      simp only [peelAll] at hq
      cases q with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
        subst hq
        simp [fv]
      | succ q' =>
        simp only [List.getElem?_cons_succ] at hq
        have hq' := hall' q' dq hq
        simp only [List.getElem?_cons_succ, List.take_succ_cons]
        rwa [List.append_assoc, List.singleton_append, show d2 + 1 + q' = d2 + (q' + 1) by omega] at hq'
  | .bvar _, vs, d2, _, _ | .fvar _ _, vs, d2, _, _ | .sort _, vs, d2, _, _
  | .const _ _, vs, d2, _, _ | .app _ _, vs, d2, _, _ | .lam _ _ _, vs, d2, _, _
  | .letE _ _ _ _, vs, d2, _, _ | .lit _, vs, d2, _, _ | .proj _ _ _, vs, d2, _, _ =>
    ⟨[], by simp [peelAll, openPisAtFvars], rfl, fun _ _ hq => by simp [peelAll] at hq⟩

theorem wrapForalls_append (body : KExpr) (ds₁ ds₂ : List KExpr) (l : KLevel) :
    wrapForalls body (ds₁ ++ ds₂) l = wrapForalls (wrapForalls body ds₂ l) ds₁ l := by
  induction ds₁ with
  | nil => rfl
  | cons d rest ih =>
    change Expr.forallE d (wrapForalls body (rest ++ ds₂) l) (bmeta l) =
      Expr.forallE d (wrapForalls (wrapForalls body ds₂ l) rest l) (bmeta l)
    rw [ih]

theorem wrapLams_append (body : KExpr) (ds₁ ds₂ : List KExpr) (l : KLevel) :
    wrapLams body (ds₁ ++ ds₂) l = wrapLams (wrapLams body ds₂ l) ds₁ l := by
  induction ds₁ with
  | nil => rfl
  | cons d rest ih =>
    change Expr.lam d (wrapLams body (rest ++ ds₂) l) (bmeta l) =
      Expr.lam d (wrapLams (wrapLams body ds₂ l) rest l) (bmeta l)
    rw [ih]

theorem stripPis_wrapForalls (body : KExpr) (l : KLevel) :
    ∀ (ds : List KExpr),
      (wrapForalls body ds l).stripPis ds.length = some (ds.map (·, bmeta l), body)
  | [] => rfl
  | d :: ds => by
    change (Expr.forallE d (wrapForalls body ds l) (bmeta l)).stripPis (ds.length + 1) = _
    simp only [Expr.stripPis, stripPis_wrapForalls body l ds, Option.map_some, List.map_cons]

theorem peelForalls_wrapForalls (body : KExpr) (l : KLevel) :
    ∀ (ds : List KExpr), peelForalls ds.length (wrapForalls body ds l) = some body
  | [] => rfl
  | d :: ds => by
    simp only [wrapForalls, List.foldr_cons, List.length_cons, peelForalls]
    exact peelForalls_wrapForalls body l ds

theorem peelForalls_append :
    ∀ (m n : Nat) (e : KExpr),
      peelForalls (m + n) e = (peelForalls m e).bind (peelForalls n)
  | 0, n, e => by simp [peelForalls]
  | m + 1, n, .forallE _ b _ => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    exact peelForalls_append m n b
  | m + 1, n, .bvar _ | m + 1, n, .fvar _ _ | m + 1, n, .sort _ | m + 1, n, .const _ _
  | m + 1, n, .app _ _ | m + 1, n, .lam _ _ _ | m + 1, n, .letE _ _ _ _
  | m + 1, n, .lit _ | m + 1, n, .proj _ _ _ => by
    rw [show m + 1 + n = (m + n) + 1 by omega]; rfl

theorem peelForalls_wrapForalls_lt (body : KExpr) (l : KLevel) :
    ∀ (ds : List KExpr) (i : Nat) (hi : i < ds.length),
      peelForalls i (wrapForalls body ds l) =
        some (.forallE (ds[i]'hi) (wrapForalls body (ds.drop (i + 1)) l) (bmeta l))
  | [], i, hi => (Nat.not_lt_zero _ hi).elim
  | d :: ds, 0, _ => rfl
  | d :: ds, i + 1, hi => by
    simp only [wrapForalls, List.foldr_cons, peelForalls]
    exact peelForalls_wrapForalls_lt body l ds i (Nat.lt_of_succ_lt_succ hi)

theorem wrapLamsAlong_wrapForalls (elim l : KLevel) (body rbody : KExpr) :
    ∀ (ds : List KExpr),
      wrapLamsAlong elim ds.length (wrapForalls body ds l) rbody = some (wrapLams rbody ds elim)
  | [] => rfl
  | d :: ds => by
    change wrapLamsAlong elim (ds.length + 1) (Expr.forallE d (wrapForalls body ds l) (bmeta l)) rbody =
      some (Expr.lam d (wrapLams rbody ds elim) (bmeta elim))
    simp only [wrapLamsAlong, wrapLamsAlong_wrapForalls elim l body rbody ds, Option.map_some]

theorem peelMotiveParams_eq_instPisAtLift (nrp : Nat) (aux : Bool) (sp : List KExpr) :
    ∀ (n j : Nat) (ty : KExpr),
      peelMotiveParams nrp aux sp n j ty =
        Ix.Kernel.Expr.instPisAtLift
          ((List.range n).map fun i => substParamFor (j + i) nrp aux sp) ty
  | 0, _, _ => rfl
  | n + 1, j, .forallE d b m => by
    simp only [peelMotiveParams, isForall, List.range_succ_eq_map, List.map_cons,
      Nat.add_zero, Ix.Kernel.Expr.instPisAtLift]
    rw [peelMotiveParams_eq_instPisAtLift nrp aux sp n (j + 1)]
    congr 1
    simp only [List.map_map]
    apply List.map_congr_left
    intro i _; simp only [Function.comp_apply]; congr 1; omega
  | _ + 1, _, .bvar _ | _ + 1, _, .fvar _ _ | _ + 1, _, .sort _ | _ + 1, _, .const _ _
  | _ + 1, _, .app _ _ | _ + 1, _, .lam _ _ _ | _ + 1, _, .letE _ _ _ _
  | _ + 1, _, .lit _ | _ + 1, _, .proj _ _ _ => by
    simp [peelMotiveParams, isForall, List.range_succ_eq_map, Ix.Kernel.Expr.instPisAtLift]

theorem ctorSubstParamFor_eq_substParamFor_lt {j depth nrp : Nat} {aux : Bool} {sp : List KExpr}
    (hf : aux = false → depth = nrp) (ht : aux = true → j < sp.length) :
    ctorSubstParamFor j depth 0 aux sp = substParamFor j nrp aux sp := by
  cases aux with
  | false => simp [ctorSubstParamFor, substParamFor, hf rfl]
  | true =>
    have hj : j < sp.length := ht rfl
    simp only [ctorSubstParamFor, substParamFor, List.getElem?_eq_getElem hj]
    exact liftLooseBVars_zero_eq 0 (sp[j]'hj)

theorem peelCtorParams_eq_peelMotiveParams {V : ReconView} {f depth nrp : Nat}
    {aux : Bool} {sp : List KExpr}
    (hf : aux = false → depth = nrp) :
    ∀ (n j : Nat) {ty after : KExpr},
      (aux = true → j + n ≤ sp.length) →
      peelMotiveParams nrp aux sp n j ty = some after →
      peelCtorParams V f depth 0 aux sp n j ty = some after
  | 0, _, _, _, _, h => h
  | n + 1, j, .forallE d b m, after, ht, h => by
    simp only [peelMotiveParams, isForall] at h
    simp only [peelCtorParams, binderOf, isForall]
    rw [ctorSubstParamFor_eq_substParamFor_lt hf (fun ha => by have := ht ha; omega)]
    exact peelCtorParams_eq_peelMotiveParams hf n (j + 1) (fun ha => by have := ht ha; omega) h
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [peelMotiveParams, isForall] at h

theorem collectDoms_of_stripPis {V : ReconView} {f : Nat} :
    ∀ (n : Nat) {ty rest : KExpr} {bs : List (KExpr × BinderMeta)},
      ty.stripPis n = some (bs, rest) →
      collectDoms V f n ty = some (bs.map Prod.fst, rest)
  | 0, _, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, .forallE d b m, rest, bs, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', rest'⟩, hs', hp⟩ := h
    injection hp with hbs hr; subst hbs hr
    simp only [collectDoms, binderOf, isForall, collectDoms_of_stripPis n hs', Option.map_some,
      List.map_cons]
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h =>
    nomatch h

theorem liftIndices_eq_zipIdx_map (doms : List KExpr) (shift : Nat) :
    liftIndices doms shift = doms.zipIdx.map (fun p => p.1.liftLooseBVars shift p.2) := rfl

theorem invPosOf_liftIndices (lps : List LevelParam) (doms : List KExpr) (shift : Nat) :
    (liftIndices doms shift).map (invPosOf lps) =
      liftIndices (doms.map (invPosOf lps)) shift := by
  unfold liftIndices
  have hgo : ∀ (k : Nat) (l : List KExpr),
      (l.zipIdx k).map (fun p => invPosOf lps (p.1.liftLooseBVars shift p.2)) =
      ((l.map (invPosOf lps)).zipIdx k).map (fun p => p.1.liftLooseBVars shift p.2) := by
    intro k l
    induction l generalizing k with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.zipIdx_cons, List.map_cons]
      rw [invPosOf_liftLooseBVars, ih (k + 1)]
  rw [List.map_map]
  exact hgo 0 doms

theorem invPosOf_instPisAtLift (lps : List LevelParam) :
    ∀ (args : List KExpr) (ty res : KExpr),
      Ix.Kernel.Expr.instPisAtLift args ty = some res →
      Ix.Kernel.Expr.instPisAtLift (args.map (invPosOf lps)) (invPosOf lps ty) =
        some (invPosOf lps res)
  | [], _, _, h => by
    simp only [Ix.Kernel.Expr.instPisAtLift, Option.some.injEq] at h; subst h; rfl
  | a :: as, .forallE d b m, res, h => by
    simp only [Ix.Kernel.Expr.instPisAtLift] at h
    have hrec := invPosOf_instPisAtLift lps as (b.instantiate1Lift a 0) res h
    rw [invPosOf_instantiate1Lift] at hrec
    exact hrec
  | _ :: _, .bvar _, _, h | _ :: _, .fvar _ _, _, h | _ :: _, .sort _, _, h
  | _ :: _, .const _ _, _, h | _ :: _, .app _ _, _, h | _ :: _, .lam _ _ _, _, h
  | _ :: _, .letE _ _ _ _, _, h | _ :: _, .lit _, _, h | _ :: _, .proj _ _ _, _, h => nomatch h

/-- Field kinds extracted from `fieldsClassify`'s normalized field list `pfNorm`. -/
def kindsOfFields (V : ReconView) (es : List FlatEntry) (liftBy : Nat) (pfNorm : List KExpr) :
    List ClassField :=
  pfNorm.zipIdx.map fun p =>
    match isRecField V es (liftBy + p.2) p.1 with
    | some t => .recursive t (peelAll p.1).1.length
    | none => .ordinary

theorem kindsOfFields_length (V : ReconView) (es : List FlatEntry) (liftBy : Nat)
    (pfNorm : List KExpr) :
    (kindsOfFields V es liftBy pfNorm).length = pfNorm.length := by
  simp [kindsOfFields]

theorem kindsOfFields_getElem? (V : ReconView) (es : List FlatEntry) (liftBy : Nat)
    (pfNorm : List KExpr) {i : Nat} {nd : KExpr} (hnd : pfNorm[i]? = some nd) :
    (kindsOfFields V es liftBy pfNorm)[i]? =
      some (match isRecField V es (liftBy + i) nd with
        | some t => .recursive t (peelAll nd).1.length
        | none => .ordinary) := by
  have hi : i < pfNorm.length := (List.getElem?_eq_some_iff.mp hnd).1
  have hnd_eq : pfNorm[i]'hi = nd := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hnd)
  simp [kindsOfFields, hi, hnd_eq]

/-- Complete structural characterization of `fieldsClassify`. -/
theorem fieldsClassify_spec {V : ReconView} {f : Nat} {es : List FlatEntry} {liftBy : Nat} :
    ∀ (start : Nat) {after pfRet : KExpr} {pfDoms pfNorm : List KExpr} {ri rm : List Nat},
      fieldsClassify V f es liftBy start after = some (pfDoms, ri, rm, pfRet, pfNorm) →
      pfDoms = (peelAll after).1 ∧
      pfRet = (peelAll after).2 ∧
      pfNorm.length = pfDoms.length ∧
      ri.length = rm.length ∧
      (∀ (i : Nat) (d nd : KExpr), pfDoms[i]? = some d → pfNorm[i]? = some nd →
        whnfTele V f f d = some nd) ∧
      (pfNorm.zipIdx start).filterMap (fun p =>
        match isRecField V es (liftBy + p.2) p.1 with
        | some t => some (p.2, t, (peelAll p.1).1.length)
        | none => none) =
      List.zipWith (fun i t => (i, t, (peelAll (pfNorm.getD (i - start) default)).1.length)) ri rm ∧
      ∀ r ∈ ri, start ≤ r ∧ r < start + pfDoms.length
  | start, .forallE d b m, pfRet, pfDoms, pfNorm, ri, rm, h => by
    simp only [fieldsClassify] at h
    cases hw : whnfTele V f f d with
    | none => rw [hw] at h; cases h
    | some nd =>
      rw [hw] at h
      cases hfc : fieldsClassify V f es liftBy (start + 1) b with
      | none => rw [hfc] at h; cases h
      | some res =>
        rcases res with ⟨ds, ri', rm', ret', ns⟩
        rw [hfc] at h
        obtain ⟨hds, hret, hns_len, hrm_len, hwhnf, hfm, hbounds⟩ :=
          fieldsClassify_spec (start + 1) hfc
        have hzip_shift : List.zipWith
              (fun i t => (i, t, (peelAll ((nd :: ns).getD (i - start) default)).1.length)) ri' rm' =
            List.zipWith
              (fun i t => (i, t, (peelAll (ns.getD (i - (start + 1)) default)).1.length)) ri' rm' := by
          have hgo : ∀ (l1 l2 : List Nat), (∀ r ∈ l1, start + 1 ≤ r) →
              List.zipWith (fun i t => (i, t, (peelAll ((nd :: ns).getD (i - start) default)).1.length)) l1 l2 =
              List.zipWith (fun i t => (i, t, (peelAll (ns.getD (i - (start + 1)) default)).1.length)) l1 l2 := by
            intro l1
            induction l1 with
            | nil => intro _ _; rfl
            | cons a as iha =>
              intro l2 hge
              cases l2 with
              | nil => rfl
              | cons b bs =>
                simp only [List.zipWith_cons_cons]
                congr 1
                · have ha := hge a (List.mem_cons_self ..)
                  have heq : a - start = (a - (start + 1)) + 1 := by omega
                  rw [heq]; rfl
                · exact iha bs (fun r hr => hge r (List.mem_cons_of_mem _ hr))
          exact hgo ri' rm' (fun r hr => (hbounds r hr).1)
        cases hir : isRecField V es (liftBy + start) nd with
        | some t =>
          dsimp only at h; rw [hir] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          refine ⟨by simp [peelAll, hds], by simp [peelAll, hret], by simp [hns_len],
            by simp [hrm_len], ?_, ?_, ?_⟩
          · intro i di ndi hdi hndi
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hdi hndi
              subst hdi hndi; exact hw
            | succ i' => exact hwhnf i' di ndi hdi hndi
          · simp only [List.zipIdx_cons, List.filterMap_cons, hir, List.zipWith_cons_cons,
              Nat.sub_self, List.getD_cons_zero]
            congr 1
            rw [hzip_shift]; exact hfm
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · simp
            · have hb := hbounds r hr'; simp; omega
        | none =>
          dsimp only at h; rw [hir] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          refine ⟨by simp [peelAll, hds], by simp [peelAll, hret], by simp [hns_len],
            hrm_len, ?_, ?_, ?_⟩
          · intro i di ndi hdi hndi
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hdi hndi
              subst hdi hndi; exact hw
            | succ i' => exact hwhnf i' di ndi hdi hndi
          · simp only [List.zipIdx_cons, List.filterMap_cons, hir]
            rw [hzip_shift]; exact hfm
          · intro r hr
            have hb := hbounds r hr; simp; omega
  | start, .bvar _, pfRet, pfDoms, pfNorm, ri, rm, h
  | start, .fvar _ _, pfRet, pfDoms, pfNorm, ri, rm, h
  | start, .sort _, pfRet, pfDoms, pfNorm, ri, rm, h
  | start, .const _ _, pfRet, pfDoms, pfNorm, ri, rm, h
  | start, .app _ _, pfRet, pfDoms, pfNorm, ri, rm, h
  | start, .lam _ _ _, pfRet, pfDoms, pfNorm, ri, rm, h
  | start, .letE _ _ _ _, pfRet, pfDoms, pfNorm, ri, rm, h
  | start, .lit _, pfRet, pfDoms, pfNorm, ri, rm, h
  | start, .proj _ _ _, pfRet, pfDoms, pfNorm, ri, rm, h => by
    simp only [fieldsClassify, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ h1 _ => by simp at h1, rfl, fun _ h1 => nomatch h1⟩

theorem filterMap_range_kindsOfFields (V : ReconView) (es : List FlatEntry) (liftBy : Nat)
    (pfNorm : List KExpr) :
    ((List.range pfNorm.length).filterMap fun i =>
      match (kindsOfFields V es liftBy pfNorm).getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none) =
    (pfNorm.zipIdx 0).filterMap fun p =>
      match isRecField V es (liftBy + p.2) p.1 with
      | some t => some (p.2, t, (peelAll p.1).1.length)
      | none => none := by
  have hgo : ∀ (k : Nat) (l : List KExpr),
      ((List.range l.length).map (· + k)).filterMap (fun i =>
        match (l.zipIdx k).find? (fun p => p.2 == i) with
        | some p =>
          match isRecField V es (liftBy + p.2) p.1 with
          | some t => some (p.2, t, (peelAll p.1).1.length)
          | none => none
        | none => none) =
      (l.zipIdx k).filterMap (fun p =>
        match isRecField V es (liftBy + p.2) p.1 with
        | some t => some (p.2, t, (peelAll p.1).1.length)
        | none => none) := by
    intro k l
    induction l generalizing k with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.zero_add,
        List.zipIdx_cons, List.filterMap_cons]
      have hhd_find : ((hd, k) :: tl.zipIdx (k + 1)).find? (fun p => p.2 == k) = some (hd, k) := by
        simp
      have htl_find : ∀ i ∈ (List.range tl.length).map (fun x => Nat.succ x + k),
          ((hd, k) :: tl.zipIdx (k + 1)).find? (fun p => p.2 == i) =
          (tl.zipIdx (k + 1)).find? (fun p => p.2 == i) := by
        intro i hi
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
        have hne : (k == Nat.succ x + k) = false := beq_false_of_ne (by omega)
        simp [List.find?_cons, hne]
      have hmap_eq : List.map (· + k) (List.map Nat.succ (List.range tl.length)) =
          List.map (· + (k + 1)) (List.range tl.length) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro x _; simp only [Function.comp_apply]; omega
      have hfm_tail : (List.map (· + k) (List.map Nat.succ (List.range tl.length))).filterMap
            (fun i => match ((hd, k) :: tl.zipIdx (k + 1)).find? (fun p => p.2 == i) with
              | some p => match isRecField V es (liftBy + p.2) p.1 with
                | some t => some (p.2, t, (peelAll p.1).1.length) | none => none
              | none => none) =
          (List.map (· + (k + 1)) (List.range tl.length)).filterMap
            (fun i => match (tl.zipIdx (k + 1)).find? (fun p => p.2 == i) with
              | some p => match isRecField V es (liftBy + p.2) p.1 with
                | some t => some (p.2, t, (peelAll p.1).1.length) | none => none
              | none => none) := by
        rw [hmap_eq]
        have hfc : ∀ {β : Type} {l : List Nat} {f g : Nat → Option β}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
          intro β l f g h; induction l with | nil => rfl | cons a as ih => rw [List.filterMap_cons, List.filterMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]
        apply hfc
        intro i hi
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
        have hi' : x + (k + 1) ∈ (List.range tl.length).map (fun y => Nat.succ y + k) :=
          List.mem_map.mpr ⟨x, hx, by omega⟩
        rw [htl_find _ hi']
      rw [hhd_find]
      cases hrec_hd : isRecField V es (liftBy + k) hd with
      | none =>
        simp only [hrec_hd, hfm_tail, ih (k + 1)]
      | some t =>
        simp only [hrec_hd, hfm_tail, ih (k + 1)]
  rw [← hgo 0 pfNorm]
  have hmid : List.map (fun x => x + 0) (List.range pfNorm.length) = List.range pfNorm.length := by
    simp
  rw [hmid]
  have hfc : ∀ {β : Type} {l : List Nat} {f g : Nat → Option β}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
    intro β l f g h; induction l with | nil => rfl | cons a as ih => rw [List.filterMap_cons, List.filterMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]
  apply hfc
  intro i hi
  have hi_lt : i < pfNorm.length := List.mem_range.mp hi
  have hfind : (pfNorm.zipIdx 0).find? (fun p => p.2 == i) = some (pfNorm[i]'hi_lt, i) := by
    have haux : ∀ (k : Nat) (l : List KExpr) (j : Nat) (hj : j < l.length),
        (l.zipIdx k).find? (fun p => p.2 == k + j) = some (l[j]'hj, k + j) := by
      intro k l
      induction l generalizing k with
      | nil => intro _ hj; exact (Nat.not_lt_zero _ hj).elim
      | cons a as iha =>
        intro j hj
        cases j with
        | zero => simp [List.zipIdx_cons]
        | succ j' =>
          have hne : (k == k + (j' + 1)) = false := beq_false_of_ne (by omega)
          simp only [List.zipIdx_cons, List.find?_cons, hne]
          have hrec := iha (k + 1) j' (Nat.lt_of_succ_lt_succ hj)
          rwa [show k + 1 + j' = k + (j' + 1) by omega] at hrec
    simpa using haux 0 pfNorm i hi_lt
  rw [hfind, List.getD_eq_getElem?_getD,
    kindsOfFields_getElem? V es liftBy pfNorm (List.getElem?_eq_getElem hi_lt)]
  simp only [Option.getD_some]
  cases isRecField V es (liftBy + i) (pfNorm[i]'hi_lt) <;> rfl

end DeBruijnFvarAlgebra

/-! ## Section 3: `ClassGen` Construction, Slot Layout, Exact Correspondences, and K.53′ -/

section ModeledClassGenBridge

variable {md : Mode}

/-! ### Part 3A: Canonical flat-family slot layout (`buildFlatSlots`) -/

/-- Recursive `(fieldIdx, targetCls)` list extracted from a `ClassCtor`. -/
def ctorIhs (x : ClassCtor md) : List (Nat × Nat) :=
  (List.range x.nF).filterMap fun i =>
    match x.kinds.getD i .ordinary with
    | .recursive t _ => some (i, t)
    | .ordinary => none

/-- Motive slots for all classes `0 ..< cls.length`. -/
def motiveSlotsOf (cls : List (TargetMajor md)) : List (ClassSlot md) :=
  cls.map fun ci => .motive ⟨ci.ind, ci.lvls, ci.ds⟩

/-- Minor slots for all constructors `(c, j)` in class/constructor order. -/
def minorSlotsOf (ctors : List (List (ClassCtor md))) : List (ClassSlot md) :=
  (ctors.zipIdx.map fun p => p.1.map fun x => ClassSlot.minor p.2 x.cv.name (ctorIhs x)).flatten

/-- Canonical flat-family slot list: all motive slots first, then all minor slots in `(c, j)` order. -/
def buildFlatSlots (cls : List (TargetMajor md)) (ctors : List (List (ClassCtor md))) :
    List (ClassSlot md) :=
  motiveSlotsOf cls ++ minorSlotsOf ctors

theorem motiveSlotsOf_length (cls : List (TargetMajor md)) :
    (motiveSlotsOf cls).length = cls.length := by
  simp [motiveSlotsOf]

theorem minorSlotsOf_length (ctors : List (List (ClassCtor md))) :
    (minorSlotsOf ctors).length = (ctors.map List.length).sum := by
  unfold minorSlotsOf
  have hgo : ∀ (k : Nat) (cs : List (List (ClassCtor md))),
      ((cs.zipIdx k).map fun p => p.1.map fun x => ClassSlot.minor p.2 x.cv.name (ctorIhs x)).flatten.length =
        (cs.map List.length).sum := by
    intro k cs
    induction cs generalizing k with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons, List.length_append,
        List.length_map, List.sum_cons, ih (k + 1)]
  exact hgo 0 ctors

theorem buildFlatSlots_length (cls : List (TargetMajor md)) (ctors : List (List (ClassCtor md))) :
    (buildFlatSlots cls ctors).length = cls.length + (ctors.map List.length).sum := by
  simp [buildFlatSlots, motiveSlotsOf_length, minorSlotsOf_length]

theorem minorSlotsOf_all_isMinor (ctors : List (List (ClassCtor md))) :
    ∀ sl ∈ minorSlotsOf ctors, sl.isMinor = true := by
  intro sl hsl
  unfold minorSlotsOf at hsl
  obtain ⟨l, hl, hsl'⟩ := List.mem_flatten.mp hsl
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hsl'
  rfl

theorem buildFlatSlots_getElem?_motive {cls : List (TargetMajor md)}
    {ctors : List (List (ClassCtor md))} {c : Nat} {ci : TargetMajor md} (hci : cls[c]? = some ci) :
    (buildFlatSlots cls ctors)[c]? = some (.motive ⟨ci.ind, ci.lvls, ci.ds⟩) := by
  have hc : c < cls.length := (List.getElem?_eq_some_iff.mp hci).1
  rw [buildFlatSlots, List.getElem?_append_left (by simp [motiveSlotsOf_length, hc])]
  simp [motiveSlotsOf, hci]

theorem buildFlatSlots_getElem?_ge_isMinor {cls : List (TargetMajor md)}
    {ctors : List (List (ClassCtor md))} {s : Nat} {sl : ClassSlot md}
    (hge : cls.length ≤ s) (hsl : (buildFlatSlots cls ctors)[s]? = some sl) :
    sl.isMinor = true := by
  rw [buildFlatSlots, List.getElem?_append_right (by simp [motiveSlotsOf_length, hge])] at hsl
  exact minorSlotsOf_all_isMinor ctors sl (List.mem_of_getElem? hsl)

theorem buildFlatSlots_motiveIndices (cls : List (TargetMajor md))
    (ctors : List (List (ClassCtor md))) :
    ((List.range (buildFlatSlots cls ctors).length).filter fun s =>
      match (buildFlatSlots cls ctors)[s]? with | some (.motive _) => true | _ => false) =
    List.range cls.length := by
  rw [buildFlatSlots_length, List.range_add, List.filter_append]
  have h1 : ((List.range cls.length).filter fun s =>
      match (buildFlatSlots cls ctors)[s]? with | some (.motive _) => true | _ => false) =
      List.range cls.length := by
    apply List.filter_eq_self.mpr
    intro s hs
    have hslt : s < cls.length := List.mem_range.mp hs
    rw [buildFlatSlots_getElem?_motive (List.getElem?_eq_getElem hslt)]
  have h2 : (((List.range (ctors.map List.length).sum).map (cls.length + ·)).filter fun s =>
      match (buildFlatSlots cls ctors)[s]? with | some (.motive _) => true | _ => false) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro s hs
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    cases hget : (buildFlatSlots cls ctors)[cls.length + j]? with
    | none => simp
    | some sl =>
      have hm := buildFlatSlots_getElem?_ge_isMinor (Nat.le_add_right cls.length j) hget
      cases sl <;> simp [ClassSlot.isMinor] at hm ⊢
  rw [h1, h2, List.append_nil]

theorem buildFlatSlots_motiveSlot (cls : List (TargetMajor md)) (ctors : List (List (ClassCtor md)))
    {c : Nat} (hc : c < cls.length) :
    ClassRead.motiveSlot ⟨buildFlatSlots cls ctors, []⟩ c = some c := by
  unfold ClassRead.motiveSlot
  dsimp only
  have hgen : ∀ (p : Nat → Bool),
      (∀ s, p s = match (buildFlatSlots cls ctors)[s]? with | some (.motive _) => true | _ => false) →
      ((List.range (buildFlatSlots cls ctors).length).filter p)[c]? = some c := by
    intro p hp
    have hpeq : p = fun s => match (buildFlatSlots cls ctors)[s]? with | some (.motive _) => true | _ => false :=
      funext hp
    rw [hpeq, buildFlatSlots_motiveIndices, List.getElem?_range hc]
  exact hgen _ fun s => by
    cases (buildFlatSlots cls ctors)[s]? with
    | none => rfl
    | some sl => cases sl <;> rfl

theorem buildFlatSlots_motiveSlot_eq_some {cls : List (TargetMajor md)}
    {ctors : List (List (ClassCtor md))} {c s : Nat}
    (h : ClassRead.motiveSlot ⟨buildFlatSlots cls ctors, []⟩ c = some s) :
    c < cls.length ∧ s = c := by
  unfold ClassRead.motiveSlot at h
  dsimp only at h
  have hgen : ∀ (p : Nat → Bool),
      (∀ i, p i = match (buildFlatSlots cls ctors)[i]? with | some (.motive _) => true | _ => false) →
      ((List.range (buildFlatSlots cls ctors).length).filter p)[c]? = some s →
      c < cls.length ∧ s = c := by
    intro p hp h'
    have hpeq : p = fun i => match (buildFlatSlots cls ctors)[i]? with | some (.motive _) => true | _ => false :=
      funext hp
    rw [hpeq, buildFlatSlots_motiveIndices] at h'
    have hc : c < cls.length := by
      have := (List.getElem?_eq_some_iff.mp h').1; simpa using this
    rw [List.getElem?_range hc, Option.some.injEq] at h'
    exact ⟨hc, h'.symm⟩
  exact hgen _ (fun i => by
    cases (buildFlatSlots cls ctors)[i]? with
    | none => rfl
    | some sl => cases sl <;> rfl) h

theorem buildFlatSlots_motive_slots (cls : List (TargetMajor md))
    (ctors : List (List (ClassCtor md))) :
    ∀ c, c < cls.length →
      ∃ s, ClassRead.motiveSlot ⟨buildFlatSlots cls ctors, []⟩ c = some s ∧
        s < (buildFlatSlots cls ctors).length ∧
        ∃ k, (buildFlatSlots cls ctors)[s]? = some (.motive k) := by
  intro c hc
  refine ⟨c, buildFlatSlots_motiveSlot cls ctors hc,
    by rw [buildFlatSlots_length]; omega,
    ⟨⟨(cls[c]'hc).ind, (cls[c]'hc).lvls, (cls[c]'hc).ds⟩,
      buildFlatSlots_getElem?_motive (List.getElem?_eq_getElem hc)⟩⟩

theorem buildFlatSlots_motive_count (cls : List (TargetMajor md))
    (ctors : List (List (ClassCtor md))) :
    ((buildFlatSlots cls ctors).filter fun | .motive _ => true | .minor .. => false).length =
      cls.length := by
  rw [buildFlatSlots, List.filter_append]
  have h1 : (motiveSlotsOf cls).filter (fun | .motive _ => true | .minor .. => false) =
      motiveSlotsOf cls := by
    apply List.filter_eq_self.mpr
    intro sl hsl
    obtain ⟨ci, _, rfl⟩ := List.mem_map.mp hsl; rfl
  have h2 : (minorSlotsOf ctors).filter (fun | .motive _ => true | .minor .. => false) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro sl hsl
    have hm := minorSlotsOf_all_isMinor ctors sl hsl
    cases sl <;> simp [ClassSlot.isMinor] at hm ⊢
  rw [h1, h2, List.append_nil, motiveSlotsOf_length]

theorem buildFlatSlots_minor_count (cls : List (TargetMajor md))
    (ctors : List (List (ClassCtor md))) :
    ((buildFlatSlots cls ctors).filter ClassSlot.isMinor).length = (ctors.map List.length).sum := by
  rw [buildFlatSlots, List.filter_append]
  have h1 : (motiveSlotsOf cls).filter ClassSlot.isMinor = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro sl hsl
    obtain ⟨ci, _, rfl⟩ := List.mem_map.mp hsl; simp [ClassSlot.isMinor]
  have h2 : (minorSlotsOf ctors).filter ClassSlot.isMinor = minorSlotsOf ctors :=
    List.filter_eq_self.mpr (minorSlotsOf_all_isMinor ctors)
  rw [h1, h2, List.nil_append, minorSlotsOf_length]

theorem minorSlotsOf_getElem?_at :
    ∀ (k : Nat) (ctors : List (List (ClassCtor md))) (c j : Nat) (cs : List (ClassCtor md))
      (x : ClassCtor md),
      ctors[c]? = some cs → cs[j]? = some x →
      ((ctors.zipIdx k).map fun p => p.1.map fun y => ClassSlot.minor p.2 y.cv.name (ctorIhs y)).flatten[
        ((ctors.take c).map List.length).sum + j]? =
        some (.minor (k + c) x.cv.name (ctorIhs x))
  | _, [], _, _, _, _, hc, _ => by simp at hc
  | k, hd :: tl, 0, j, cs, x, hc, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
    have hj_lt : j < hd.length := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons, List.take_zero, List.map_nil,
      List.sum_nil, Nat.zero_add, Nat.add_zero]
    rw [List.getElem?_append_left (by simp [hj_lt]), List.getElem?_map, hj]; rfl
  | k, hd :: tl, c + 1, j, cs, x, hc, hj => by
    simp only [List.getElem?_cons_succ] at hc
    simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons, List.take_succ_cons,
      List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map, Nat.add_sub_cancel_left]
    have hrec := minorSlotsOf_getElem?_at (k + 1) tl c j cs x hc hj
    rwa [show k + 1 + c = k + (c + 1) by omega] at hrec

theorem minorSlotsOf_getElem?_inv :
    ∀ (k : Nat) (ctors : List (List (ClassCtor md))) (idx : Nat) (sl : ClassSlot md),
      ((ctors.zipIdx k).map fun p => p.1.map fun y => ClassSlot.minor p.2 y.cv.name (ctorIhs y)).flatten[idx]? =
        some sl →
      ∃ c j cs x, ctors[c]? = some cs ∧ cs[j]? = some x ∧
        idx = ((ctors.take c).map List.length).sum + j ∧
        sl = .minor (k + c) x.cv.name (ctorIhs x)
  | _, [], _, _, h => by simp at h
  | k, hd :: tl, idx, sl, h => by
    simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons] at h
    by_cases hlt : idx < hd.length
    · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
        List.getElem?_eq_getElem hlt] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨0, idx, hd, hd[idx]'hlt, rfl, List.getElem?_eq_getElem hlt, by simp, h.symm⟩
    · rw [List.getElem?_append_right (by simp; omega)] at h
      simp only [List.length_map] at h
      obtain ⟨c, j, cs, x, hc, hj, hidx, hsl⟩ := minorSlotsOf_getElem?_inv (k + 1) tl (idx - hd.length) sl h
      refine ⟨c + 1, j, cs, x, hc, hj, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      · rw [hsl]; congr 1; omega

theorem buildFlatSlots_minor_at {cls : List (TargetMajor md)}
    {ctors : List (List (ClassCtor md))} {c j : Nat} {cs : List (ClassCtor md)}
    {x : ClassCtor md} (hc : ctors[c]? = some cs) (hj : cs[j]? = some x) :
    (buildFlatSlots cls ctors)[cls.length + ((ctors.take c).map List.length).sum + j]? =
      some (.minor c x.cv.name (ctorIhs x)) := by
  rw [buildFlatSlots, List.getElem?_append_right (by simp [motiveSlotsOf_length]; omega)]
  simp only [motiveSlotsOf_length, show cls.length + ((ctors.take c).map List.length).sum + j - cls.length =
    ((ctors.take c).map List.length).sum + j by omega]
  unfold minorSlotsOf
  simpa using minorSlotsOf_getElem?_at 0 ctors c j cs x hc hj

theorem buildFlatSlots_minor_slots {cls : List (TargetMajor md)}
    {ctors : List (List (ClassCtor md))}
    (hct_len : ctors.length = cls.length)
    (hnd : ∀ c < cls.length, ((ctors.getD c []).map (·.cv.name)).Nodup) :
    ∀ c, c < cls.length → ∀ x ∈ ctors.getD c [],
      ∃ (s : Nat) (ihs : List (Nat × Nat)),
        (buildFlatSlots cls ctors)[s]? = some (.minor c x.cv.name ihs) ∧
        (∀ mc, ClassRead.motiveSlot ⟨buildFlatSlots cls ctors, []⟩ c = some mc → mc < s) ∧
        (∀ (i t tl : Nat), x.kinds[i]? = some (ClassField.recursive t tl) →
          ∀ mt, ClassRead.motiveSlot ⟨buildFlatSlots cls ctors, []⟩ t = some mt → mt < s) ∧
        ∀ (s' c' : Nat) (C' : Key md) (ihs' : List (Nat × Nat)),
          (buildFlatSlots cls ctors)[s']? = some (.minor c' C' ihs') →
          c' = c → C' = x.cv.name → s' = s := by
  intro c hc x hx
  have hc_ct : c < ctors.length := by omega
  have hcs_eq : ctors.getD c [] = ctors[c]'hc_ct := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_ct]; exact Option.getD_some
  rw [hcs_eq] at hx
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
  set s := cls.length + ((ctors.take c).map List.length).sum + j
  refine ⟨s, ctorIhs x, buildFlatSlots_minor_at (List.getElem?_eq_getElem hc_ct) hj,
    fun mc hmc => ?_, fun _ _ _ _ mt hmt => ?_, fun s' c' C' ihs' hs' hceq hCeq => ?_⟩
  · have ⟨hmc_lt, hmc_eq⟩ := buildFlatSlots_motiveSlot_eq_some hmc; omega
  · have ⟨hmt_lt, hmt_eq⟩ := buildFlatSlots_motiveSlot_eq_some hmt; omega
  · rcases hceq.symm with rfl; rcases hCeq.symm with rfl
    by_cases hlt : s' < cls.length
    · rw [buildFlatSlots_getElem?_motive (List.getElem?_eq_getElem hlt)] at hs'; cases hs'
    · rw [buildFlatSlots, List.getElem?_append_right (by simp [motiveSlotsOf_length]; omega)] at hs'
      simp only [motiveSlotsOf_length] at hs'
      obtain ⟨c₂, j₂, cs₂, x₂, hc₂, hj₂, hidx₂, hmin₂⟩ :=
        minorSlotsOf_getElem?_inv 0 ctors (s' - cls.length) _ hs'
      injection hmin₂ with hc_eq2 hname_eq2 _
      have hc₂_eq : c₂ = c := by omega
      rw [hc₂_eq] at hc₂ hidx₂
      have hcs₂ : cs₂ = ctors[c]'hc_ct :=
        Option.some.inj (hc₂.symm.trans (List.getElem?_eq_getElem hc_ct))
      subst hcs₂
      have hnd_c := hnd c hc
      rw [hcs_eq] at hnd_c
      have hj_lt : j < (ctors[c]'hc_ct).length := (List.getElem?_eq_some_iff.mp hj).1
      have hj2_lt : j₂ < (ctors[c]'hc_ct).length := (List.getElem?_eq_some_iff.mp hj₂).1
      have hx_eq : (ctors[c]'hc_ct)[j]'hj_lt = x :=
        Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hj)
      have hx2_eq : (ctors[c]'hc_ct)[j₂]'hj2_lt = x₂ :=
        Option.some.inj ((List.getElem?_eq_getElem hj2_lt).symm.trans hj₂)
      have hj_eq : j₂ = j := by
        have hget : ((ctors[c]'hc_ct).map (·.cv.name))[j₂]'(by simpa using hj2_lt) =
            ((ctors[c]'hc_ct).map (·.cv.name))[j]'(by simpa using hj_lt) := by
          simp only [List.getElem_map, hx_eq, hx2_eq]; exact hname_eq2.symm
        exact (List.Nodup.getElem_inj_iff hnd_c).mp hget
      subst hj_eq
      omega

theorem buildFlatSlots_find_minor {cls : List (TargetMajor md)}
    {ctors : List (List (ClassCtor md))}
    (hct_len : ctors.length = cls.length)
    (hnd : ∀ c < cls.length, ((ctors.getD c []).map (·.cv.name)).Nodup)
    {c j : Nat} {cs : List (ClassCtor md)} {x : ClassCtor md}
    (hc : ctors[c]? = some cs) (hj : cs[j]? = some x) :
    ((List.range (buildFlatSlots cls ctors).length).zip (buildFlatSlots cls ctors)).find?
      (fun p => match p.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) =
      some (cls.length + ((ctors.take c).map List.length).sum + j, .minor c x.cv.name (ctorIhs x)) := by
  set slots := buildFlatSlots cls ctors
  set s := cls.length + ((ctors.take c).map List.length).sum + j
  set pred : Nat × ClassSlot md → Bool :=
    fun p => match p.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false
  have hs_at : slots[s]? = some (.minor c x.cv.name (ctorIhs x)) :=
    buildFlatSlots_minor_at hc hj
  have hs_lt : s < slots.length := (List.getElem?_eq_some_iff.mp hs_at).1
  have hc_lt : c < cls.length := by have := (List.getElem?_eq_some_iff.mp hc).1; omega
  have hx_mem : x ∈ ctors.getD c [] := by
    rw [List.getD_eq_getElem?_getD, hc]; exact List.mem_of_getElem? hj
  obtain ⟨s₀, ihs₀, hs₀_at, _, _, hs₀_uniq⟩ := buildFlatSlots_minor_slots hct_len hnd c hc_lt x hx_mem
  have hs_eq_s₀ : s = s₀ := hs₀_uniq s c x.cv.name (ctorIhs x) hs_at rfl rfl
  have huniq : ∀ s' sl', slots[s']? = some sl' → pred (s', sl') = true → s' = s := by
    intro s' sl' hsl' hp
    cases sl' with
    | motive _ => simp [pred] at hp
    | minor c' C' ihs' =>
      simp only [pred, Bool.and_eq_true, beq_iff_eq] at hp
      exact (hs₀_uniq s' c' C' ihs' hsl' hp.1 hp.2).trans hs_eq_s₀.symm
  -- Walk `zip (List.range slots.length) slots`
  have hzip_find : ∀ (l : List (Nat × ClassSlot md)) (hlen : l.length = slots.length),
      (∀ i (hi : i < l.length), l[i]? = some (i, slots[i]'(hlen ▸ hi))) →
      l.find? pred = some (s, .minor c x.cv.name (ctorIhs x)) := by
    intro l hlen hl
    cases hres : l.find? pred with
    | none =>
      exfalso
      have hmem : (s, ClassSlot.minor c x.cv.name (ctorIhs x)) ∈ l := by
        have hls := hl s (hlen.symm ▸ hs_lt)
        have hget : slots[s]'hs_lt = ClassSlot.minor c x.cv.name (ctorIhs x) :=
          Option.some.inj ((List.getElem?_eq_getElem hs_lt).symm.trans hs_at)
        rw [hget] at hls
        exact List.mem_of_getElem? hls
      have hf := List.find?_eq_none.mp hres _ hmem
      simp [pred] at hf
    | some p =>
      have hp_true : pred p = true := List.find?_some hres
      obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some hres)
      have hi_lt : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
      have hi_sl : i < slots.length := hlen ▸ hi_lt
      have hp_eq : p = (i, slots[i]'hi_sl) := Option.some.inj (hi.symm.trans (hl i hi_lt))
      subst hp_eq
      have hi_eq_s : i = s := huniq i _ (List.getElem?_eq_getElem hi_sl) hp_true
      subst hi_eq_s
      have hget : slots[s]'hs_lt = ClassSlot.minor c x.cv.name (ctorIhs x) :=
        Option.some.inj ((List.getElem?_eq_getElem hs_lt).symm.trans hs_at)
      rw [hget]
  exact hzip_find ((List.range slots.length).zip slots)
    (by simp)
    (fun i hi => by
      have hi' : i < slots.length := by simp at hi; exact hi
      simp [hi'])

theorem ctorsBefore_eq_take_sum {V : ReconView} :
    ∀ (flat : List FlatEntry) (ctors : List (List (ClassCtor md))) (k : Nat),
      ctors.length = flat.length →
      (∀ (i : Nat) (ei : FlatEntry) (cs : List (ClassCtor md)),
        flat[i]? = some ei → ctors[i]? = some cs →
        ∃ indD, V.ind ei.addr = some (some indD) ∧ indD.nctors = cs.length) →
      k ≤ flat.length →
      ctorsBefore V flat k = some ((ctors.take k).map List.length).sum
  | _, _, 0, _, _, _ => by simp [ctorsBefore]
  | [], _, _ + 1, _, _, hk => by simp at hk
  | e :: es, [], _ + 1, hlen, _, _ => by simp at hlen
  | e :: es, cs :: rest, k + 1, hlen, hall, hk => by
    obtain ⟨indD, hind, hnc⟩ := hall 0 e cs rfl rfl
    have hrec := ctorsBefore_eq_take_sum es rest k (by simpa using hlen)
      (fun i ei csi hei hcsi => hall (i + 1) ei csi hei hcsi) (by simpa using hk)
    simp only [ctorsBefore, hind, hrec, hnc, List.take_succ_cons, List.map_cons, List.sum_cons]

/-! ### Part 3B: `Option` `mapM` / `filterMapM` and `FamilyReconModel` list-indexing helpers -/

theorem option_mapM_eq_some {α β : Type*} (f : α → Option β) (g : α → β) :
    ∀ (l : List α), (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: as, h => by
    rw [List.mapM_cons, h a (List.mem_cons_self ..),
      option_mapM_eq_some f g as (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem option_filterMapM_eq_some {α β : Type*} (f : α → Option (Option β)) (g : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, f x = some (g x)) → l.filterMapM f = some (l.filterMap g)
  | [], _ => rfl
  | a :: as, h => by
    rw [List.filterMapM_cons, h a (List.mem_cons_self ..)]
    have hrec := option_filterMapM_eq_some f g as (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hga : g a with
    | none => simp [List.filterMap_cons, hga, hrec]
    | some b => simp [List.filterMap_cons, hga, hrec]

theorem allMotives_spec {V : ReconView} {f : Nat} {elim : KLevel} {nrp : Nat} :
    ∀ (es : List FlatEntry) (j : Nat) {motDoms : List KExpr},
      allMotives V f elim nrp es j = some motDoms →
      motDoms.length = es.length ∧
      ∀ (c : Nat) (ek : FlatEntry), es[c]? = some ek →
        ∃ indD mt, V.ind ek.addr = some (some indD) ∧
          motiveType V f ek.addr indD.ty indD.np indD.ni ek.levels elim nrp ek.aux ek.params = some mt ∧
          motDoms[c]? = some (mt.liftLooseBVars (j + c) 0)
  | [], _, motDoms, h => by
    simp only [allMotives, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ _ hc => by simp at hc⟩
  | e :: rest, j, motDoms, h => by
    simp only [allMotives] at h
    cases hi : V.ind e.addr with
    | none => rw [hi] at h; cases h
    | some opt =>
      cases opt with
      | none => rw [hi] at h; cases h
      | some indD =>
        rw [hi] at h; dsimp only at h
        cases hmt : motiveType V f e.addr indD.ty indD.np indD.ni e.levels elim nrp e.aux e.params with
        | none => rw [hmt] at h; cases h
        | some mt =>
          rw [hmt] at h; dsimp only at h
          cases hall : allMotives V f elim nrp rest (j + 1) with
          | none => rw [hall] at h; cases h
          | some mrest =>
            rw [hall] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            obtain ⟨hlen, hspec⟩ := allMotives_spec rest (j + 1) hall
            refine ⟨by simp [hlen], fun c ek hc => ?_⟩
            cases c with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
              exact ⟨indD, mt, hi, hmt, by simp⟩
            | succ c' =>
              simp only [List.getElem?_cons_succ] at hc
              obtain ⟨indD', mt', hi', hmt', hget'⟩ := hspec c' ek hc
              exact ⟨indD', mt', hi', hmt', by simpa [Nat.add_assoc, Nat.add_comm 1 c'] using hget'⟩

theorem minorDoms_spec {V : ReconView} {f : Nat} {es : List FlatEntry} {fop : List Nat}
    {aux : Bool} {sp : List KExpr} {us : List KLevel}
    {nrp nMot motiveBase selfMemIdx : Nat} {blk : _root_.Address} {idx : Nat} {elim : KLevel} :
    ∀ (cs : List Nat) (prev : Nat) {ms : List KExpr},
      minorDoms V f es fop aux sp us nrp nMot motiveBase selfMemIdx blk idx elim prev cs = some ms →
      ms.length = cs.length ∧
      ∀ (j ci : Nat), cs[j]? = some ci →
        ∃ cty np m, V.ctor blk idx ci = some (cty, np) ∧
          minorAt V f es fop (V.key (V.ctorAddr blk idx ci)) cty np aux sp us nrp nMot (prev + j)
            motiveBase selfMemIdx elim = some m ∧
          ms[j]? = some m
  | [], _, ms, h => by
    simp only [minorDoms, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ _ hj => by simp at hj⟩
  | ci :: rest, prev, ms, h => by
    simp only [minorDoms] at h
    cases hc : V.ctor blk idx ci with
    | none => rw [hc] at h; cases h
    | some p =>
      rcases p with ⟨cty, np⟩
      rw [hc] at h; dsimp only at h
      cases hm : minorAt V f es fop (V.key (V.ctorAddr blk idx ci)) cty np aux sp us nrp nMot prev
          motiveBase selfMemIdx elim with
      | none => rw [hm] at h; cases h
      | some m =>
        rw [hm] at h; dsimp only at h
        cases hrest : minorDoms V f es fop aux sp us nrp nMot motiveBase selfMemIdx blk idx elim
            (prev + 1) rest with
        | none => rw [hrest] at h; cases h
        | some mrest =>
          rw [hrest] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          obtain ⟨hlen, hspec⟩ := minorDoms_spec rest (prev + 1) hrest
          refine ⟨by simp [hlen], fun j cj hj => ?_⟩
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
            exact ⟨cty, np, m, hc, by simpa using hm, rfl⟩
          | succ j' =>
            simp only [List.getElem?_cons_succ] at hj
            obtain ⟨cty', np', m', hc', hm', hget'⟩ := hspec j' cj hj
            exact ⟨cty', np', m', hc', by rwa [show prev + (j' + 1) = prev + 1 + j' by omega], hget'⟩

theorem allMinors_spec {V : ReconView} {f : Nat} {fullEs : List FlatEntry} {fop : List Nat}
    {nrp nMot motiveBase : Nat} {elim : KLevel} :
    ∀ (es : List FlatEntry) (ctors : List (List (ClassCtor .anon))) (prev pos : Nat)
      {minDoms : List KExpr},
      ctors.length = es.length →
      (∀ (i : Nat) (ei : FlatEntry) (cs : List (ClassCtor .anon)),
        es[i]? = some ei → ctors[i]? = some cs →
        ∃ indD, V.ind ei.addr = some (some indD) ∧ indD.nctors = cs.length) →
      allMinors V f fullEs fop nrp nMot motiveBase elim es prev pos = some minDoms →
      minDoms.length = (ctors.map List.length).sum ∧
      ∀ (c j : Nat) (ek : FlatEntry) (cs : List (ClassCtor .anon)),
        es[c]? = some ek → ctors[c]? = some cs → j < cs.length →
        ∃ indD cty np m,
          V.ind ek.addr = some (some indD) ∧
          V.ctor indD.blk indD.idx j = some (cty, np) ∧
          minorAt V f fullEs fop (V.key (V.ctorAddr indD.blk indD.idx j)) cty np ek.aux ek.params
            ek.levels nrp nMot (prev + ((ctors.take c).map List.length).sum + j) motiveBase
            (pos + c) elim = some m ∧
          minDoms[((ctors.take c).map List.length).sum + j]? = some m
  | [], [], _, _, minDoms, _, _, h => by
    simp only [allMinors, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ _ _ _ hc _ _ => by simp at hc⟩
  | [], _ :: _, _, _, _, hlen, _, _ | _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | e :: erest, cs :: crest, prev, pos, minDoms, hlen, hall, h => by
    obtain ⟨indD, hind, hnc⟩ := hall 0 e cs rfl rfl
    simp only [allMinors, hind] at h
    cases hmd : minorDoms V f fullEs fop e.aux e.params e.levels nrp nMot motiveBase pos
        indD.blk indD.idx elim prev (List.range indD.nctors) with
    | none => rw [hmd] at h; cases h
    | some ms =>
      rw [hmd] at h; dsimp only at h
      cases hrest : allMinors V f fullEs fop nrp nMot motiveBase elim erest (prev + ms.length)
          (pos + 1) with
      | none => rw [hrest] at h; cases h
      | some mrest =>
        rw [hrest] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨hms_len, hms_spec⟩ := minorDoms_spec (List.range indD.nctors) prev hmd
        have hms_eq_cs : ms.length = cs.length := by rw [hms_len, List.length_range, hnc]
        obtain ⟨hrest_len, hrest_spec⟩ := allMinors_spec erest crest (prev + ms.length) (pos + 1)
          (by simpa using hlen) (fun i ei csi hei hcsi => hall (i + 1) ei csi hei hcsi) hrest
        refine ⟨by simp [hms_eq_cs, hrest_len], fun c j ek cs' hc hcs' hj => ?_⟩
        cases c with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hcs'
          subst hc hcs'
          have hj_rng : (List.range indD.nctors)[j]? = some j := by
            rw [List.getElem?_range (by omega)]
          obtain ⟨cty, np, m, hctor, hmin, hget⟩ := hms_spec j j hj_rng
          refine ⟨indD, cty, np, m, hind, hctor, ?_, ?_⟩
          · simpa using hmin
          · simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
            rw [List.getElem?_append_left (by omega)]
            exact hget
        | succ c' =>
          simp only [List.getElem?_cons_succ] at hc hcs'
          obtain ⟨indD', cty', np', m', hind', hctor', hmin', hget'⟩ :=
            hrest_spec c' j ek cs' hc hcs' hj
          refine ⟨indD', cty', np', m', hind', hctor', ?_, ?_⟩
          · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
            rw [show prev + (cs.length + (List.map List.length (crest.take c')).sum) + j =
              prev + ms.length + (List.map List.length (crest.take c')).sum + j by omega,
              show pos + (c' + 1) = pos + 1 + c' by omega]
            exact hmin'
          · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
            rw [List.getElem?_append_right (by omega)]
            simp only [show cs.length + (List.map List.length (crest.take c')).sum + j - ms.length =
              (List.map List.length (crest.take c')).sum + j by omega]
            exact hget'

theorem flatOwnParams_spec {V : ReconView} :
    ∀ (es : List FlatEntry) {fop : List Nat},
      flatOwnParams V es = some fop →
      fop.length = es.length ∧
      ∀ (c : Nat) (ek : FlatEntry), es[c]? = some ek →
        ∃ indD, V.ind ek.addr = some (some indD) ∧ fop[c]? = some indD.np
  | [], fop, h => by
    simp only [flatOwnParams, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ _ hc => by simp at hc⟩
  | e :: rest, fop, h => by
    simp only [flatOwnParams] at h
    cases hi : V.ind e.addr with
    | none => rw [hi] at h; cases h
    | some opt =>
      cases opt with
      | none => rw [hi] at h; cases h
      | some indD =>
        rw [hi] at h
        cases hrest : flatOwnParams V rest with
        | none => rw [hrest] at h; cases h
        | some ns =>
          rw [hrest] at h; simp only [Option.some.injEq] at h; subst h
          obtain ⟨hlen, hspec⟩ := flatOwnParams_spec rest hrest
          refine ⟨by simp [hlen], fun c ek hc => ?_⟩
          cases c with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
            exact ⟨indD, hi, rfl⟩
          | succ c' => exact hspec c' ek hc

/-! ### Part 3C: `FlatClassGenAligned` and exact `recTypeAt` / `ruleBody` / `fieldsClassify` correspondences -/

theorem closeTelescope_fvarsBelow :
    ∀ (d : Nat) (bs : List (Expr md × BinderMeta)) (body : Expr md),
      (∀ (k : Nat) (b : Expr md × BinderMeta), bs[k]? = some b → b.1.fvarsBelow (d + k)) →
      body.fvarsBelow (d + bs.length) →
      (closeTelescope bs d body).fvarsBelow d
  | d, [], body, _, hb => by simpa [closeTelescope] using hb
  | d, (dom, bm) :: rest, body, hbs, hb => by
    simp only [closeTelescope, Expr.fvarsBelow]
    have hdom : dom.fvarsBelow d := by simpa using hbs 0 (dom, bm) rfl
    have hrest : (closeTelescope rest (d + 1) body).fvarsBelow (d + 1) :=
      closeTelescope_fvarsBelow (d + 1) rest body
        (fun k b hk => by
          have := hbs (k + 1) b hk
          rwa [show d + (k + 1) = d + 1 + k by omega] at this)
        (by rwa [show d + 1 + rest.length = d + ((dom, bm) :: rest).length by simp; omega])
    have hab1 : ∀ (c : Nat) (e : Expr md), e.fvarsBelow (d + 1) → (e.abstract1 d c).fvarsBelow d := by
      intro c e
      induction e generalizing c with
      | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
      | fvar idx ty _ =>
        intro hfv; simp only [Expr.fvarsBelow] at hfv
        simp only [Expr.abstract1]
        by_cases heq : idx = d
        · simp [heq, Expr.fvarsBelow]
        · simp only [heq, ↓reduceIte, Expr.fvarsBelow]; omega
      | app f0 a0 ihf iha => intro ⟨hf, ha⟩; exact ⟨ihf c hf, iha c ha⟩
      | lam t0 b0 _ iht ihb | forallE t0 b0 _ iht ihb => intro ⟨ht, hb'⟩; exact ⟨iht c ht, ihb (c + 1) hb'⟩
      | letE t0 v0 b0 _ iht ihv ihb => intro ⟨ht, hv, hb'⟩; exact ⟨iht c ht, ihv c hv, ihb (c + 1) hb'⟩
      | proj _ _ e0 ihe => exact fun he => ihe c he
    exact ⟨hdom, hab1 0 _ hrest⟩

theorem closeTelescope_looseBVarsBounded_at :
    ∀ (d : Nat) (bs : List (Expr md × BinderMeta)) (body : Expr md),
      (∀ (k : Nat) (b : Expr md × BinderMeta), bs[k]? = some b → b.1.looseBVarsBounded 0 = true) →
      body.looseBVarsBounded 0 = true →
      (closeTelescope bs d body).looseBVarsBounded 0 = true
  | d, [], body, _, hb => hb
  | d, (dom, bm) :: rest, body, hbs, hb => by
    simp only [closeTelescope, Expr.looseBVarsBounded, Bool.and_eq_true]
    have hdom : dom.looseBVarsBounded 0 = true := hbs 0 (dom, bm) rfl
    have hrest : (closeTelescope rest (d + 1) body).looseBVarsBounded 0 = true :=
      closeTelescope_looseBVarsBounded_at (d + 1) rest body (fun k b hk => hbs (k + 1) b hk) hb
    have hab1 : ∀ (c : Nat) (e : Expr md), e.looseBVarsBounded c = true →
        (e.abstract1 d c).looseBVarsBounded (c + 1) = true := by
      intro c e
      induction e generalizing c with
      | bvar j =>
        intro hlb; simp only [Expr.abstract1, Expr.looseBVarsBounded, decide_eq_true_eq] at hlb ⊢; omega
      | fvar idx ty _ =>
        intro _; simp only [Expr.abstract1]
        by_cases heq : idx = d
        · simp [heq, Expr.looseBVarsBounded]
        · simp [heq, Expr.looseBVarsBounded]
      | sort _ | const _ _ | lit _ => intro _; rfl
      | app f0 a0 ihf iha =>
        intro hlb; simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true] at hlb ⊢
        exact ⟨ihf c hlb.1, iha c hlb.2⟩
      | lam t0 b0 _ iht ihb | forallE t0 b0 _ iht ihb =>
        intro hlb; simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true] at hlb ⊢
        exact ⟨iht c hlb.1, ihb (c + 1) hlb.2⟩
      | letE t0 v0 b0 _ iht ihv ihb =>
        intro hlb; simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true] at hlb ⊢
        exact ⟨⟨iht c hlb.1.1, ihv c hlb.1.2⟩, ihb (c + 1) hlb.2⟩
      | proj _ _ e0 ihe => exact fun hlb => ihe c hlb
    exact ⟨hdom, hab1 0 _ hrest⟩

theorem abstractRange_of_hasFvar_false {d k : Nat} :
    ∀ {c : Nat} {e : Expr md}, e.hasFvar = false → e.abstractRange d k c = e
  | _, .bvar _, _ | _, .sort _, _ | _, .const _ _, _ | _, .lit _, _ => rfl
  | _, .fvar _ _, h => by simp [Expr.hasFvar] at h
  | _, .app f0 a0, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.abstractRange, abstractRange_of_hasFvar_false h.1, abstractRange_of_hasFvar_false h.2]
  | _, .lam t0 b0 _, h | _, .forallE t0 b0 _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.abstractRange, abstractRange_of_hasFvar_false h.1, abstractRange_of_hasFvar_false h.2]
  | _, .letE t0 v0 b0 _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.abstractRange, abstractRange_of_hasFvar_false h.1.1,
      abstractRange_of_hasFvar_false h.1.2, abstractRange_of_hasFvar_false h.2]
  | _, .proj _ _ e0, h => by
    simp only [Expr.hasFvar] at h
    simp only [Expr.abstractRange, abstractRange_of_hasFvar_false h]

theorem closeTelescope_uniform_abstractRange_bs (d : Nat) (l : KLevel)
    (bs : List (KExpr × BinderMeta)) (body : KExpr) (hbm : ∀ b ∈ bs, b.2 = bmeta l) :
    (closeTelescope bs d body).abstractRange 0 d 0 =
      wrapForalls (body.abstractRange 0 (d + bs.length) 0)
        (bs.zipIdx.map fun p => p.1.1.abstractRange 0 (d + p.2) 0) l := by
  have hbs_eq : bs = (bs.map Prod.fst).map (fun dom => (dom, bmeta l)) := by
    induction bs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons]
      have h1 : hd = (hd.1, bmeta l) := Prod.ext rfl (hbm hd (List.mem_cons_self ..))
      exact congrArg₂ List.cons h1 (ih (fun b hb => hbm b (List.mem_cons_of_mem _ hb)))
  conv_lhs => rw [hbs_eq]
  rw [closeTelescope_uniform_abstractRange, List.length_map]
  congr 1
  have hgo : ∀ (k : Nat) (l0 : List (KExpr × BinderMeta)),
      ((l0.map Prod.fst).zipIdx k).map (fun p => p.1.abstractRange 0 (d + p.2) 0) =
      (l0.zipIdx k).map (fun p => p.1.1.abstractRange 0 (d + p.2) 0) := by
    intro k l0
    induction l0 generalizing k with
    | nil => rfl
    | cons hd tl ih => simp only [List.map_cons, List.zipIdx_cons, ih (k + 1)]
  exact hgo 0 bs

theorem closeLams_uniform_abstractRange_bs (d : Nat) (l : KLevel)
    (bs : List (KExpr × BinderMeta)) (body : KExpr) (hbm : ∀ b ∈ bs, b.2 = bmeta l) :
    (closeLams bs d body).abstractRange 0 d 0 =
      wrapLams (body.abstractRange 0 (d + bs.length) 0)
        (bs.zipIdx.map fun p => p.1.1.abstractRange 0 (d + p.2) 0) l := by
  have hbs_eq : bs = (bs.map Prod.fst).map (fun dom => (dom, bmeta l)) := by
    induction bs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons]
      have h1 : hd = (hd.1, bmeta l) := Prod.ext rfl (hbm hd (List.mem_cons_self ..))
      exact congrArg₂ List.cons h1 (ih (fun b hb => hbm b (List.mem_cons_of_mem _ hb)))
  conv_lhs => rw [hbs_eq]
  rw [closeLams_uniform_abstractRange, List.length_map]
  congr 1
  have hgo : ∀ (k : Nat) (l0 : List (KExpr × BinderMeta)),
      ((l0.map Prod.fst).zipIdx k).map (fun p => p.1.abstractRange 0 (d + p.2) 0) =
      (l0.zipIdx k).map (fun p => p.1.1.abstractRange 0 (d + p.2) 0) := by
    intro k l0
    induction l0 generalizing k with
    | nil => rfl
    | cons hd tl ih => simp only [List.map_cons, List.zipIdx_cons, ih (k + 1)]
  exact hgo 0 bs

/-- Per-class alignment between entry `c` of `flat : List FlatEntry` (from `FamilyReconModel`)
and class `c` of `g : ClassGen .anon`. -/
structure FlatClassEntryAligned (V : ReconView) (f : Nat) (flat : List FlatEntry) (fop : List Nat)
    (nP : Nat) (lpsR : List LevelParam) (g : ClassGen .anon) (c : Nat) : Type where
  ek : FlatEntry
  ek_at : flat[c]? = some ek
  ci : TargetMajor .anon
  ci_at : g.cls[c]? = some ci
  indD : IndData
  ind_at : V.ind ek.addr = some (some indD)
  fop_at : fop[c]? = some indD.np
  ind_key : ci.ind = V.key ek.addr
  lvls_eq : ci.lvls = ek.levels.map (invPosLevel lpsR)
  nPc_eq : ci.nPc = indD.np
  nIdx_eq : ci.nIdx = indD.ni
  aux_false_eq : ek.aux = false → indD.np = nP ∧ ci.ds = g.params
  aux_true_eq : ek.aux = true → ek.params.length = indD.np ∧
    (∀ s ∈ ek.params, s.hasFvar = false ∧ s.looseBVarsBounded nP = true) ∧
    ci.ds = ek.params.map (fun s => substBVars g.params 0 (invPosOf lpsR s))
  formerTy : KExpr
  formerTy_at : g.formerTys[c]? = some formerTy
  formerTy_eq : formerTy = invPosOf lpsR (exprInstLevels ek.levels indD.ty)
  formerTy_closed : (exprInstLevels ek.levels indD.ty).hasFvar = false ∧
    (exprInstLevels ek.levels indD.ty).looseBVarsBounded 0 = true
  /-- After instantiating class parameters, the index telescope is syntactic. -/
  former_after : ∃ after idxBs idxRest,
    peelMotiveParams nP ek.aux ek.params indD.np 0 (exprInstLevels ek.levels indD.ty) = some after ∧
    after.stripPis indD.ni = some (idxBs, idxRest)
  cs : List (ClassCtor .anon)
  ctors_at : g.ctors[c]? = some cs
  ctors_len : cs.length = indD.nctors
  ctors_nodup : (cs.map (·.cv.name)).Nodup
  ctor_aligned : ∀ (j : Nat) (x : ClassCtor .anon), cs[j]? = some x →
    ∃ cty np raw after pfDoms ri rm pfRet pfNorm, ∃ effNorm : List KExpr,
      V.ctor indD.blk indD.idx j = some (cty, np) ∧
      np = indD.np ∧
      x.cv.name = V.key (V.ctorAddr indD.blk indD.idx j) ∧
      targetCtorAt ci x.cv = invPosOf lpsR (exprInstLevels ek.levels cty) ∧
      (exprInstLevels ek.levels cty).hasFvar = false ∧
      (exprInstLevels ek.levels cty).looseBVarsBounded 0 = true ∧
      peelForalls np (exprInstLevels ek.levels cty) = some raw ∧
      peelMotiveParams nP ek.aux ek.params np 0 (exprInstLevels ek.levels cty) = some after ∧
      fieldsClassify V f flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm) ∧
      pfDoms.length = (peelAll raw).1.length ∧
      x.nF = pfDoms.length ∧
      x.kinds = kindsOfFields V flat 0 pfNorm ∧
      instPisWith ci.ds (targetCtorAt ci x.cv) = some x.tyD ∧
      effNorm.length = pfNorm.length ∧
      (∀ (i : Nat) (nd ed : KExpr), pfNorm[i]? = some nd → effNorm[i]? = some ed →
        ed.hasFvar = false ∧ ed.looseBVarsBounded (nP + i) = true ∧
        ((isRecField V flat i nd).isSome = true → ed = nd)) ∧
      x.tyN = wrapForalls (substBVars g.params x.nF (invPosOf lpsR pfRet))
        (effNorm.zipIdx.map fun p => substBVars g.params p.2 (invPosOf lpsR p.1)) g.elim ∧
      (∀ (i : Nat) (nd : KExpr), pfNorm[i]? = some nd →
        nd.hasFvar = false ∧ nd.looseBVarsBounded (nP + i) = true)

/-- Complete alignment bundle between a `FamilyReconModel` flattened family `(V, f, flat, fop,
off, nP, lpsR)` and a `ClassGen .anon` witness `g`. -/
structure FlatClassGenAligned (V : ReconView) (f : Nat) (flat : List FlatEntry) (fop : List Nat)
    (off nP : Nat) (lpsR : List LevelParam) (g : ClassGen .anon) : Type where
  g_nP : g.nP = nP
  g_elim : g.elim = invPosLevel lpsR (elimLevel off)
  g_cls_len : g.cls.length = flat.length
  g_formerTys_len : g.formerTys.length = flat.length
  g_ctors_len : g.ctors.length = flat.length
  fop_eq : flatOwnParams V flat = some fop
  g_slots_eq : g.slots = buildFlatSlots g.cls g.ctors
  g_params_len : g.params.length = nP
  g_params_fvar : ∀ p < nP, ∃ dom, g.params[p]? = some (.fvar p dom) ∧
    dom.fvarsBelow p ∧ dom.looseBVarsBounded 0 = true
  prim_paramDoms : ∀ e0 prim pUs paramDoms rest,
    flat[0]? = some e0 → V.ind e0.addr = some (some prim) →
    pUs = (List.range prim.nl).map (fun i => Level.param (off + i)) →
    collectDoms V f nP (exprInstLevels pUs prim.ty) = some (paramDoms, rest) →
    paramDoms.length = nP ∧
    ∀ p < nP, ∃ d v, paramDoms[p]? = some d ∧ g.params[p]? = some v ∧
      v.fvarTypeD.abstractRange 0 p 0 = invPosOf lpsR d
  entry : ∀ c < flat.length, FlatClassEntryAligned V f flat fop nP lpsR g c

/-- Constructor helper for `FlatClassGenAligned.prim_paramDoms` when `openPisAtFvars nP` opens
`invPosOf lpsR (exprInstLevels pUs prim.ty)` directly into `g.params`. -/
theorem prim_paramDoms_of_openPisAtFvars {V : ReconView} {f off nP : Nat}
    {lpsR : List LevelParam} {params : List KExpr} {e_raw rest0 : KExpr}
    (hclosed : e_raw.hasFvar = false ∧ e_raw.looseBVarsBounded 0 = true)
    (hopen : openPisAtFvars nP (invPosOf lpsR e_raw) 0 = some (params, rest0)) :
    ∀ paramDoms rest, collectDoms V f nP e_raw = some (paramDoms, rest) →
      paramDoms.length = nP ∧
      ∀ p < nP, ∃ d v, paramDoms[p]? = some d ∧ params[p]? = some v ∧
        v.fvarTypeD.abstractRange 0 p 0 = invPosOf lpsR d := by
  intro paramDoms rest hcol
  have hfv_inv : (invPosOf lpsR e_raw).fvarsBelow 0 :=
    fvarsBelow_of_hasFvar_false _ (by rw [invPosOf_hasFvar]; exact hclosed.1)
  have hlb_inv : (invPosOf lpsR e_raw).looseBVarsBounded 0 = true := by
    rw [invPosOf_looseBVarsBounded]; exact hclosed.2
  obtain ⟨hlen, hall, _, _, bs, hstrip_inv, hdoms_inv⟩ :=
    openPisAtFvars_abstractRange nP 0 hfv_inv hlb_inv hopen
  rw [abstractRange_zero] at hstrip_inv
  -- Reflect `stripPis nP` back from `invPosOf lpsR e_raw` to `e_raw`
  have hstrip_back : ∀ (n : Nat) (e : KExpr) (bs' : List (KExpr × BinderMeta)) (r' : KExpr),
      (invPosOf lpsR e).stripPis n = some (bs', r') →
      ∃ bs₀ r₀, e.stripPis n = some (bs₀, r₀) ∧
        bs₀.map (fun b => invPosOf lpsR b.1) = bs'.map Prod.fst := by
    intro n
    induction n with
    | zero =>
      intro e bs' r' hs
      simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨[], e, rfl, rfl⟩
    | succ n' ih =>
      intro e bs' r' hs
      cases e with
      | forallE d b m =>
        change ((invPosOf lpsR b).stripPis n').map (fun p => ((invPosOf lpsR d, _) :: p.1, p.2)) =
          some (bs', r') at hs
        obtain ⟨⟨bs₁, r₁⟩, hs₁, hp⟩ := Option.map_eq_some_iff.mp hs
        injection hp with hbs₁ hr₁; subst hbs₁ hr₁
        obtain ⟨bs₀, r₀, hs₀, hmap₀⟩ := ih b bs₁ r₁ hs₁
        exact ⟨(d, m) :: bs₀, r₀, by simp [Expr.stripPis, hs₀], by simp [hmap₀]⟩
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _
      | proj _ _ _ => cases hs
  obtain ⟨bs₀, r₀, hs₀, hmap₀⟩ := hstrip_back nP e_raw bs _ hstrip_inv
  have hcol_eq := collectDoms_of_stripPis (V := V) (f := f) nP hs₀
  rw [hcol] at hcol_eq
  injection Option.some.inj hcol_eq with hpd _
  subst hpd
  have hbs₀_len : bs₀.length = nP := by
    have h1 := congrArg List.length hmap₀
    have h2 := congrArg List.length hdoms_inv
    simp only [List.length_map, List.length_zipIdx, hlen] at h1 h2; omega
  refine ⟨by simp [hbs₀_len], fun p hp => ?_⟩
  have hp_bs₀ : p < bs₀.length := by omega
  have hp_par : p < params.length := by omega
  refine ⟨(bs₀[p]'hp_bs₀).1, params[p]'hp_par, by simp [hp_bs₀], List.getElem?_eq_getElem hp_par, ?_⟩
  have heq' : (bs₀.map (fun b => invPosOf lpsR b.1))[p]'(by simp [hp_bs₀]) =
      (params.zipIdx.map (fun q => q.1.fvarTypeD.abstractRange 0 (0 + q.2) 0))[p]'(by simp [hp_par]) := by
    have hfull : bs₀.map (fun b => invPosOf lpsR b.1) =
        params.zipIdx.map (fun q => q.1.fvarTypeD.abstractRange 0 (0 + q.2) 0) :=
      hmap₀.trans hdoms_inv
    exact congrArg (fun l => l.getD p default) hfull |> fun h => by
      simpa [List.getD_eq_getElem?_getD, hp_bs₀, hp_par] using h
  simpa using heq'.symm

/-- `FlatClassGenAligned` immediately yields all four slot/count fields of `UniformRecsProof`. -/
theorem FlatClassGenAligned.motive_slots {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) :
    ∀ c, c < g.cls.length →
      ∃ s, ClassRead.motiveSlot ⟨g.slots, []⟩ c = some s ∧
        s < g.slots.length ∧ ∃ k, g.slots[s]? = some (.motive k) := by
  rw [hA.g_slots_eq]; exact buildFlatSlots_motive_slots g.cls g.ctors

theorem FlatClassGenAligned.motive_count {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) :
    (g.slots.filter fun | .motive _ => true | .minor .. => false).length = g.cls.length := by
  rw [hA.g_slots_eq, ← buildFlatSlots_motive_count g.cls g.ctors]
  congr 1
  apply List.filter_congr
  intro sl _; cases sl <;> rfl

theorem FlatClassGenAligned.minor_slots {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) :
    ∀ c, c < g.cls.length → ∀ x ∈ g.ctors.getD c [],
      ∃ (s : Nat) (ihs : List (Nat × Nat)),
        g.slots[s]? = some (.minor c x.cv.name ihs) ∧
        (∀ mc, ClassRead.motiveSlot ⟨g.slots, []⟩ c = some mc → mc < s) ∧
        (∀ (i t tl : Nat), x.kinds[i]? = some (ClassField.recursive t tl) →
          ∀ mt, ClassRead.motiveSlot ⟨g.slots, []⟩ t = some mt → mt < s) ∧
        ∀ (s' c' : Nat) (C' : KKey) (ihs' : List (Nat × Nat)),
          g.slots[s']? = some (.minor c' C' ihs') →
          c' = c → C' = x.cv.name → s' = s := by
  rw [hA.g_slots_eq]
  apply buildFlatSlots_minor_slots (by rw [hA.g_ctors_len, hA.g_cls_len])
  intro c hc
  have hE := hA.entry c (by rw [← hA.g_cls_len]; exact hc)
  rw [List.getD_eq_getElem?_getD, hE.ctors_at]; exact hE.ctors_nodup

theorem FlatClassGenAligned.minor_count {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) :
    (g.slots.filter ClassSlot.isMinor).length = (g.ctors.map List.length).sum := by
  rw [hA.g_slots_eq]; exact buildFlatSlots_minor_count g.cls g.ctors

theorem FlatClassGenAligned.motVar_eq {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) {c : Nat} (hc : c < flat.length) :
    g.motVar c = .fvar (nP + c) (.sort .zero) := by
  unfold ClassGen.motVar ClassGen.slotVar
  rw [hA.g_nP, hA.g_slots_eq, buildFlatSlots_motiveSlot g.cls g.ctors (by rw [hA.g_cls_len]; exact hc)]
  rfl

theorem FlatClassGenAligned.params_fvar_only {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) :
    ∀ (p : Nat) (v : KExpr), g.params[p]? = some v → ∃ ty, v = .fvar p ty := by
  intro p v hv
  have hp : p < nP := by have := (List.getElem?_eq_some_iff.mp hv).1; rw [hA.g_params_len] at this; exact this
  obtain ⟨dom, hdom, _, _⟩ := hA.g_params_fvar p hp
  exact ⟨dom, Option.some.inj (hv.symm.trans hdom)⟩

theorem FlatClassGenAligned.params_lb {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) :
    ∀ v ∈ g.params, v.looseBVarsBounded 0 = true := by
  intro v hv
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hv
  obtain ⟨ty, rfl⟩ := hA.params_fvar_only p v hp
  rfl

theorem FlatClassGenAligned.params_fvarsBelow {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) :
    ∀ v ∈ g.params, v.fvarsBelow nP := by
  intro v hv
  obtain ⟨p, hp⟩ := List.getElem?_of_mem hv
  have hplt : p < nP := by have := (List.getElem?_eq_some_iff.mp hp).1; rw [hA.g_params_len] at this; exact this
  obtain ⟨ty, rfl⟩ := hA.params_fvar_only p v hp
  exact hplt

/-- For class `c`, `ci.ds` has `looseBVarsBounded 0`, `fvarsBelow nP`, and exact `abstractRange 0 nP 0`
matching `substParamFor` mapped by `invPosOf lpsR`. -/
theorem FlatClassGenAligned.entry_ds_abstractRange {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) {c : Nat} (hc : c < flat.length) :
    let hE := hA.entry c hc
    (∀ d ∈ hE.ci.ds, d.looseBVarsBounded 0 = true ∧ d.fvarsBelow nP) ∧
    hE.ci.ds.map (·.abstractRange 0 nP 0) =
      ((List.range hE.indD.np).map fun i => invPosOf lpsR (substParamFor i nP hE.ek.aux hE.ek.params)) := by
  intro hE
  cases haux : hE.ek.aux with
  | false =>
    obtain ⟨hnp, hds⟩ := hE.aux_false_eq haux
    rw [hds, hnp]
    refine ⟨fun d hd => ⟨hA.params_lb d hd, hA.params_fvarsBelow d hd⟩, ?_⟩
    apply List.ext_getElem
    · simp [hA.g_params_len]
    · intro i h1 h2
      simp only [List.length_map, hA.g_params_len] at h1
      simp only [List.getElem_map, List.getElem_range, substParamFor]
      obtain ⟨ty, hty⟩ := hA.params_fvar_only i (g.params[i]'(by rw [hA.g_params_len]; exact h1))
        (List.getElem?_eq_getElem (by rw [hA.g_params_len]; exact h1))
      rw [hty]
      have hin : 0 ≤ i ∧ i < 0 + nP := by omega
      simp only [Expr.abstractRange, hin, and_self, ↓reduceIte, invPosOf, Expr.instantiateLevelParams]
      exact congrArg Expr.bvar (by omega)
  | true =>
    obtain ⟨hlen, hcl, hds⟩ := hE.aux_true_eq haux
    rw [hds]
    refine ⟨fun d hd => ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
      have ⟨hs_fv, hs_lb⟩ := hcl s hs
      refine ⟨substBVars_looseBVarsBounded hA.params_lb 0 _ (by
        rw [hA.g_params_len, invPosOf_looseBVarsBounded]; simpa using hs_lb),
        substBVars_fvarsBelow hA.params_fvarsBelow 0 _
          (fvarsBelow_of_hasFvar_false _ (by rw [invPosOf_hasFvar]; exact hs_fv))⟩
    · apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp only [List.length_map, hlen] at h1
        have hi_p : i < hE.ek.params.length := by omega
        have ⟨hs_fv, hs_lb⟩ := hcl (hE.ek.params[i]'hi_p) (List.getElem_mem hi_p)
        simp only [List.getElem_map, List.getElem_range, substParamFor, List.getElem?_eq_getElem hi_p]
        exact substBVars_abstractRange_exact (nP := nP) (params := g.params) hA.g_params_len
          (fun p hp => by
            obtain ⟨dom, hdom, _, _⟩ := hA.g_params_fvar p hp
            exact ⟨dom, hdom⟩) 0
          (invPosOf lpsR (hE.ek.params[i]'hi_p))
          (by rw [invPosOf_hasFvar]; exact hs_fv)
          (by rw [invPosOf_looseBVarsBounded]; simpa using hs_lb)

/-- Exact `abstractRange` of `ci.ds` at any width `d ≥ nP`. -/
theorem FlatClassGenAligned.entry_ds_abstractRange_at {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) {c d : Nat}
    (hc : c < flat.length) (hd : nP ≤ d) :
    let hE := hA.entry c hc
    hE.ci.ds.map (·.abstractRange 0 d 0) =
      if hE.ek.aux then
        (hE.ek.params.map fun s => s.liftLooseBVars (d - nP) 0).map (invPosOf lpsR)
      else
        (List.range nP).map fun i => .bvar (d - 1 - i) := by
  intro hE
  obtain ⟨hds_ok, hds_ab⟩ := hA.entry_ds_abstractRange hc
  have hlift : hE.ci.ds.map (·.abstractRange 0 d 0) =
      (hE.ci.ds.map (·.abstractRange 0 nP 0)).map (·.liftLooseBVars (d - nP) 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    have ⟨hlb, hfv⟩ := hds_ok x hx
    have h1 := abstractRange_liftLooseBVars (d := nP) (m := d - nP) 0 x hlb hfv
    rwa [show nP + (d - nP) = d by omega] at h1
  rw [hlift, hds_ab]
  change List.map (fun x => Expr.liftLooseBVars (d - nP) 0 x)
      (List.map (fun i => invPosOf lpsR (substParamFor i nP hE.ek.aux hE.ek.params)) (List.range hE.indD.np)) = _
  cases haux : hE.ek.aux with
  | false =>
    obtain ⟨hnp, _⟩ := hE.aux_false_eq haux
    simp only [Bool.false_eq_true, ↓reduceIte, hnp, List.map_map]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, substParamFor,
        invPosOf, Expr.instantiateLevelParams, Expr.liftLooseBVars, Nat.zero_le, ↓reduceIte]
      exact congrArg Expr.bvar (by omega)
  | true =>
    obtain ⟨hlen, _, _⟩ := hE.aux_true_eq haux
    simp only [↓reduceIte, List.map_map]
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      have hi_p : i < hE.ek.params.length := by omega
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, substParamFor,
        List.getElem?_eq_getElem hi_p, invPosOf_liftLooseBVars]

/-- Exact `ClassGen.major` correspondence at any depth `d ≥ nP`. -/
theorem FlatClassGenAligned.major_eq {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) {c d : Nat}
    (hc : c < flat.length) (hd : nP ≤ d) :
    let hE := hA.entry c hc
    ∀ {after : KExpr} {idxDoms : List KExpr} {idxRest : KExpr},
      peelMotiveParams nP hE.ek.aux hE.ek.params hE.indD.np 0
        (exprInstLevels hE.ek.levels hE.indD.ty) = some after →
      collectDoms V f hE.indD.ni after = some (idxDoms, idxRest) →
      ∃ ifs maj,
        g.major c d = some (ifs, maj) ∧
        ifs.length = hE.indD.ni ∧
        (∀ q < hE.indD.ni, ∃ dom, ifs[q]? = some (.fvar (d + q) dom) ∧
          dom.fvarsBelow (d + q) ∧ dom.looseBVarsBounded 0 = true) ∧
        ifs.zipIdx.map (fun p => p.1.fvarTypeD.abstractRange 0 (d + p.2) 0) =
          (liftIndices idxDoms (d - nP)).map (invPosOf lpsR) ∧
        maj.fvarsBelow (d + hE.indD.ni) ∧
        maj.looseBVarsBounded 0 = true ∧
        maj.abstractRange 0 (d + hE.indD.ni) 0 =
          invPosOf lpsR (appBVarsDown
            (if hE.ek.aux then
              specParamsLifted (.const (V.key hE.ek.addr) hE.ek.levels) hE.ek.params
                (d - nP + hE.indD.ni)
            else
              appBVarsDec (.const (V.key hE.ek.addr) hE.ek.levels) nP (d + hE.indD.ni - 1))
            hE.indD.ni) := by
  intro hE after idxDoms idxRest hpeel hcol
  obtain ⟨after', idxBs', idxRest', hpeel', hstrip'⟩ := hE.former_after
  rcases Option.some.inj (hpeel.symm.trans hpeel') with rfl
  have hcol' := collectDoms_of_stripPis (V := V) (f := f) hE.indD.ni hstrip'
  rw [hcol] at hcol'
  injection Option.some.inj hcol' with hidx_eq _
  subst hidx_eq
  obtain ⟨hds_ok, hds_ab⟩ := hA.entry_ds_abstractRange hc
  -- Step 1: `instPisWith ci.ds formerTy` matches `peelMotiveParams`
  have hinst_lift : Ix.Kernel.Expr.instPisAtLift (hE.ci.ds.map (·.abstractRange 0 nP 0))
      (hE.formerTy.abstractRange 0 nP 0) = some (invPosOf lpsR after) := by
    rw [hds_ab, hE.formerTy_eq,
      abstractRange_of_hasFvar_false (by rw [invPosOf_hasFvar]; exact hE.formerTy_closed.1)]
    have hp_lift := peelMotiveParams_eq_instPisAtLift nP hE.ek.aux hE.ek.params hE.indD.np 0
      (exprInstLevels hE.ek.levels hE.indD.ty)
    rw [hp_lift] at hpeel
    have hinv := invPosOf_instPisAtLift lpsR _ _ _ hpeel
    simpa [List.map_map, Function.comp_def] using hinv
  have hfv_fty : hE.formerTy.fvarsBelow nP :=
    fvarsBelow_of_hasFvar_false _ (by rw [hE.formerTy_eq, invPosOf_hasFvar]; exact hE.formerTy_closed.1)
  have hlb_fty : hE.formerTy.looseBVarsBounded 0 = true := by
    rw [hE.formerTy_eq, invPosOf_looseBVarsBounded]; exact hE.formerTy_closed.2
  obtain ⟨ty, hinst_ty, hty_fv, hty_ab⟩ := instPisWith_of_instPisAtLift hE.ci.ds hfv_fty hds_ok hinst_lift
  have hty_lb : ty.looseBVarsBounded 0 = true :=
    instPisWith_looseBVarsBounded hE.ci.ds hlb_fty (fun a ha => (hds_ok a ha).1) hinst_ty
  -- Step 2: `ty.abstractRange 0 d 0 = (invPosOf lpsR after).liftLooseBVars (d - nP) 0`
  have hty_ab_d : ty.abstractRange 0 d 0 = (invPosOf lpsR after).liftLooseBVars (d - nP) 0 := by
    have h1 := abstractRange_liftLooseBVars (d := nP) (m := d - nP) 0 ty hty_lb hty_fv
    rw [show nP + (d - nP) = d by omega, hty_ab] at h1
    exact h1
  -- Step 3: `stripPis hE.indD.ni` on `ty.abstractRange 0 d 0`
  have hstrip_inv : (invPosOf lpsR after).stripPis hE.indD.ni =
      some (idxBs'.map (fun p => (invPosOf lpsR p.1,
        { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw })),
        invPosOf lpsR idxRest') := by
    have hgo : ∀ (n : Nat) (e r : KExpr) (bs : List (KExpr × BinderMeta)),
        e.stripPis n = some (bs, r) →
        (invPosOf lpsR e).stripPis n =
          some (bs.map (fun p => (invPosOf lpsR p.1,
            { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw })),
            invPosOf lpsR r) := by
      intro n
      induction n with
      | zero =>
        intro e r bs hs
        simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs; rfl
      | succ n' ih =>
        intro e r bs hs
        cases e with
        | forallE dm bo bm =>
          simp only [Expr.stripPis, Option.map_eq_some_iff] at hs
          obtain ⟨⟨bs₁, r₁⟩, hs₁, hp⟩ := hs
          injection hp with hbs₁ hr₁; subst hbs₁ hr₁
          have hrec := ih bo r₁ bs₁ hs₁
          change ((invPosOf lpsR bo).stripPis n').map (fun p => ((invPosOf lpsR dm, _) :: p.1, p.2)) = _
          rw [hrec]; rfl
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _
        | proj _ _ _ => cases hs
    exact hgo hE.indD.ni after idxRest' idxBs' hstrip'
  have hstrip_d := stripPis_liftLooseBVars_idx (d - nP) hE.indD.ni 0 hstrip_inv
  rw [← hty_ab_d] at hstrip_d
  have hty_fv_d : ty.fvarsBelow d := Expr.fvarsBelow_mono hd hty_fv
  obtain ⟨ifs, rest_ifs, hopen⟩ := openPisAtFvars_of_abstractRange_stripPis hE.indD.ni d hty_fv_d hty_lb hstrip_d
  obtain ⟨hifs_len, hifs_all, _, _, bs_op, hstrip_op, hdoms_op⟩ :=
    openPisAtFvars_abstractRange hE.indD.ni d hty_fv_d hty_lb hopen
  rw [hstrip_d] at hstrip_op
  injection Option.some.inj hstrip_op with hbs_eq _
  -- Step 4: Assemble `g.major c d`
  set maj : KExpr := Expr.mkAppN (.const hE.ci.ind hE.ci.lvls) (hE.ci.ds ++ ifs)
  have hmaj_eq : g.major c d = some (ifs, maj) := by
    unfold ClassGen.major
    dsimp only
    have hci_d : g.cls.getD c default = hE.ci := by
      rw [List.getD_eq_getElem?_getD, hE.ci_at]; exact Option.getD_some
    have hft_d : g.formerTys.getD c default = hE.formerTy := by
      rw [List.getD_eq_getElem?_getD, hE.formerTy_at]; exact Option.getD_some
    rw [hci_d, hft_d, hinst_ty]
    simp only [Bind.bind, Option.bind, Pure.pure, hE.nIdx_eq, hopen, maj]
  have hifs_fv : ∀ fv ∈ ifs, fv.fvarsBelow (d + hE.indD.ni) ∧ fv.looseBVarsBounded 0 = true := by
    intro fv hfv
    obtain ⟨q, hq⟩ := List.getElem?_of_mem hfv
    have hq_lt : q < hE.indD.ni := by have := (List.getElem?_eq_some_iff.mp hq).1; omega
    obtain ⟨dom, hq', _, _⟩ := hifs_all q hq_lt
    have hfv_eq : fv = .fvar (d + q) dom := Option.some.inj (hq.symm.trans hq')
    subst hfv_eq
    exact ⟨by simp [Expr.fvarsBelow]; omega, rfl⟩
  have hmaj_fv : maj.fvarsBelow (d + hE.indD.ni) := by
    have hmk : ∀ (hd : KExpr) (args : List KExpr), hd.fvarsBelow (d + hE.indD.ni) →
        (∀ a ∈ args, a.fvarsBelow (d + hE.indD.ni)) → (Expr.mkAppN hd args).fvarsBelow (d + hE.indD.ni) := by
      intro hd args
      induction args generalizing hd with
      | nil => intro h _; exact h
      | cons a rest ih =>
        intro hhd hargs
        exact ih (.app hd a) ⟨hhd, hargs a (List.mem_cons_self ..)⟩
          (fun x hx => hargs x (List.mem_cons_of_mem _ hx))
    refine hmk _ _ trivial fun a ha => ?_
    rcases List.mem_append.mp ha with h1 | h2
    · exact Expr.fvarsBelow_mono (by omega) (hds_ok a h1).2
    · exact (hifs_fv a h2).1
  have hmaj_lb : maj.looseBVarsBounded 0 = true := by
    have hmk : ∀ (hd : KExpr) (args : List KExpr), hd.looseBVarsBounded 0 = true →
        (∀ a ∈ args, a.looseBVarsBounded 0 = true) → (Expr.mkAppN hd args).looseBVarsBounded 0 = true := by
      intro hd args
      induction args generalizing hd with
      | nil => intro h _; exact h
      | cons a rest ih =>
        intro hhd hargs
        exact ih (.app hd a) (by simp [Expr.looseBVarsBounded, hhd, hargs a (List.mem_cons_self ..)])
          (fun x hx => hargs x (List.mem_cons_of_mem _ hx))
    refine hmk _ _ rfl fun a ha => ?_
    rcases List.mem_append.mp ha with h1 | h2
    · exact (hds_ok a h1).1
    · exact (hifs_fv a h2).2
  refine ⟨ifs, maj, hmaj_eq, hifs_len, hifs_all, ?_, hmaj_fv, hmaj_lb, ?_⟩
  · -- Index domains match `liftIndices (idxBs'.map Prod.fst) (d - nP)`
    rw [← hdoms_op, ← hbs_eq, invPosOf_liftIndices, liftIndices]
    have hgo : ∀ (k : Nat) (l : List (KExpr × BinderMeta)),
        ((l.map (fun p => (invPosOf lpsR p.1,
            { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw }))).zipIdx k).map
          (fun p => p.1.1.liftLooseBVars (d - nP) (0 + p.2)) =
        (((l.map Prod.fst).map (invPosOf lpsR)).zipIdx k).map
          (fun p => p.1.liftLooseBVars (d - nP) p.2) := by
      intro k l
      induction l generalizing k with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.zipIdx_cons]
        congr 1
        · rw [Nat.zero_add]
        · exact ih (k + 1)
    rw [List.map_map]
    exact hgo 0 idxBs'
  · -- Major domain `abstractRange 0 (d + indD.ni) 0`
    rw [abstractRange_mkAppN, List.map_append]
    have hds_d : hE.ci.ds.map (·.abstractRange 0 (d + hE.indD.ni) 0) =
        if hE.ek.aux then
          (hE.ek.params.map fun s => s.liftLooseBVars (d + hE.indD.ni - nP) 0).map (invPosOf lpsR)
        else
          (List.range nP).map fun i => .bvar (d + hE.indD.ni - 1 - i) :=
      hA.entry_ds_abstractRange_at hc (d := d + hE.indD.ni) (by omega)
    have hifs_ab : ifs.map (·.abstractRange 0 (d + hE.indD.ni) 0) =
        (List.range hE.indD.ni).map fun i => .bvar (hE.indD.ni - 1 - i) := by
      apply List.ext_getElem
      · simp [hifs_len]
      · intro q h1 h2
        simp only [List.length_map, hifs_len] at h1
        obtain ⟨dom, hq, _, _⟩ := hifs_all q h1
        have hq_eq : ifs[q]'(by omega) = .fvar (d + q) dom :=
          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hq)
        simp only [List.getElem_map, List.getElem_range, hq_eq, Expr.abstractRange]
        have hin : 0 ≤ d + q ∧ d + q < 0 + (d + hE.indD.ni) := by omega
        simp only [hin, and_self, ↓reduceIte]
        exact congrArg Expr.bvar (by omega)
    rw [hds_d, hifs_ab, show d + hE.indD.ni - nP = d - nP + hE.indD.ni by omega]
    -- Unfold `appBVarsDown`, `specParamsLifted`, `appBVarsDec` on RHS
    simp only [appBVarsDown, specParamsLifted, appBVarsDec, appSpine_eq_mkAppN]
    cases haux : hE.ek.aux with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, invPosOf_mkAppN, Ix.Kernel.mkAppN_append_eq,
        hE.ind_key, hE.lvls_eq, Expr.abstractRange]
      congr 1
      · congr 1
        apply List.ext_getElem <;> simp [invPosOf, Expr.instantiateLevelParams]
      · apply List.ext_getElem <;> simp [invPosOf, Expr.instantiateLevelParams]
    | true =>
      simp only [↓reduceIte, invPosOf_mkAppN, Ix.Kernel.mkAppN_append_eq,
        hE.ind_key, hE.lvls_eq, Expr.abstractRange]
      congr 1
      apply List.ext_getElem <;> simp [invPosOf, Expr.instantiateLevelParams]

/-- Exact `ClassGen.motiveTy` correspondence: at `d = nP + c`, `g.motiveTy c (nP + c)` produces
`mty` whose `abstractRange 0 (nP + c) 0` is literally `invPosOf lpsR (mt.liftLooseBVars c 0)`. -/
theorem FlatClassGenAligned.motiveTy_eq {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) {c : Nat} (hc : c < flat.length) :
    let hE := hA.entry c hc
    ∀ {mt : KExpr},
      motiveType V f hE.ek.addr hE.indD.ty hE.indD.np hE.indD.ni hE.ek.levels (elimLevel off)
        nP hE.ek.aux hE.ek.params = some mt →
      ∃ mty, g.motiveTy c (nP + c) = some mty ∧
        mty.fvarsBelow (nP + c) ∧ mty.looseBVarsBounded 0 = true ∧
        mty.abstractRange 0 (nP + c) 0 = invPosOf lpsR (mt.liftLooseBVars c 0) := by
  intro hE mt hmt
  unfold motiveType at hmt
  cases hp : peelMotiveParams nP hE.ek.aux hE.ek.params hE.indD.np 0
      (exprInstLevels hE.ek.levels hE.indD.ty) with
  | none => rw [hp] at hmt; cases hmt
  | some after =>
    rw [hp] at hmt; dsimp only at hmt
    cases hcol : collectDoms V f hE.indD.ni after with
    | none => rw [hcol] at hmt; cases hmt
    | some p =>
      rcases p with ⟨idxDoms, idxRest⟩
      rw [hcol] at hmt; simp only [Option.some.injEq] at hmt
      obtain ⟨ifs, maj, hmaj, hifs_len, hifs_all, hifs_doms, hmaj_fv, hmaj_lb, hmaj_ab⟩ :=
        hA.major_eq hc (d := nP + c) (Nat.le_add_right nP c) hp hcol
      change ifs.length = hE.indD.ni at hifs_len
      change ∀ q < hE.indD.ni, ∃ dom, ifs[q]? = some (.fvar (nP + c + q) dom) ∧
        dom.fvarsBelow (nP + c + q) ∧ dom.looseBVarsBounded 0 = true at hifs_all
      change maj.fvarsBelow (nP + c + hE.indD.ni) at hmaj_fv
      set mty := closeTelescope (ifs.map classBinder) (nP + c) (.forallE maj (.sort g.elim) default)
      have hmty_eq : g.motiveTy c (nP + c) = some mty := by
        unfold ClassGen.motiveTy; rw [hmaj]; rfl
      have hifs_dom_fv : ∀ (k : Nat) (b : KExpr × BinderMeta), (ifs.map classBinder)[k]? = some b →
          b.1.fvarsBelow (nP + c + k) ∧ b.1.looseBVarsBounded 0 = true := by
        intro k b hb
        rw [List.getElem?_map] at hb
        cases hq : ifs[k]? with
        | none => rw [hq] at hb; cases hb
        | some fv =>
          rw [hq] at hb; simp only [Option.map_some, Option.some.injEq] at hb; subst hb
          have hk : k < hE.indD.ni := by have := (List.getElem?_eq_some_iff.mp hq).1; omega
          obtain ⟨dom, hq', hfv', hlb'⟩ := hifs_all k hk
          have hfeq : fv = .fvar (nP + c + k) dom := Option.some.inj (hq.symm.trans hq')
          subst hfeq
          exact ⟨hfv', hlb'⟩
      have hmty_fv : mty.fvarsBelow (nP + c) :=
        closeTelescope_fvarsBelow (nP + c) (ifs.map classBinder) (.forallE maj (.sort g.elim) default)
          (fun k b hb => (hifs_dom_fv k b hb).1)
          (by simpa [Expr.fvarsBelow, List.length_map, hifs_len] using hmaj_fv)
      have hmty_lb : mty.looseBVarsBounded 0 = true :=
        closeTelescope_looseBVarsBounded_at (nP + c) (ifs.map classBinder) (.forallE maj (.sort g.elim) default)
          (fun k b hb => (hifs_dom_fv k b hb).2) (by simp [Expr.looseBVarsBounded, hmaj_lb])
      refine ⟨mty, hmty_eq, hmty_fv, hmty_lb, ?_⟩
      -- Compute `mty.abstractRange 0 (nP + c) 0`
      have hct_ab := closeTelescope_uniform_abstractRange_bs (nP + c) (.succ .zero)
        (ifs.map classBinder) (.forallE maj (.sort g.elim) default)
        (fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; exact bmeta_never_eq_default.symm)
      rw [hct_ab]
      -- Simplify LHS domains and body
      have hdoms_lhs : (ifs.map classBinder).zipIdx.map (fun p => p.1.1.abstractRange 0 (nP + c + p.2) 0) =
          (liftIndices idxDoms c).map (invPosOf lpsR) := by
        have hdoms_c : ifs.zipIdx.map (fun p => p.1.fvarTypeD.abstractRange 0 (nP + c + p.2) 0) =
            (liftIndices idxDoms c).map (invPosOf lpsR) := by
          simpa [Nat.add_sub_cancel_left] using hifs_doms
        rw [← hdoms_c]
        have hgo : ∀ (k : Nat) (l : List KExpr),
            ((l.map classBinder).zipIdx k).map (fun p => p.1.1.abstractRange 0 (nP + c + p.2) 0) =
            (l.zipIdx k).map (fun p => p.1.fvarTypeD.abstractRange 0 (nP + c + p.2) 0) := by
          intro k l
          induction l generalizing k with
          | nil => rfl
          | cons hd tl ih => simp only [List.map_cons, List.zipIdx_cons, classBinder, ih (k + 1)]
        exact hgo 0 ifs
      rw [hdoms_lhs, List.length_map, hifs_len]
      -- Now match RHS: `invPosOf lpsR (mt.liftLooseBVars c 0)`
      rw [← hmt]
      -- Push `liftLooseBVars c 0` through `wrapForalls`
      have hlift_wrap : ∀ (k : Nat) (ds : List KExpr) (bo : KExpr) (l : KLevel),
          (wrapForalls bo ds l).liftLooseBVars c k =
            wrapForalls (bo.liftLooseBVars c (k + ds.length))
              ((ds.zipIdx k).map fun p => p.1.liftLooseBVars c p.2) l := by
        intro k ds
        induction ds generalizing k with
        | nil => intro bo l; rfl
        | cons d rest ih =>
          intro bo l
          change Expr.forallE (d.liftLooseBVars c k) ((wrapForalls bo rest l).liftLooseBVars c (k + 1)) (bmeta l) = _
          rw [ih (k + 1) bo l]
          simp only [List.zipIdx_cons, List.map_cons, List.length_cons,
            show k + 1 + rest.length = k + (rest.length + 1) by omega]
          rfl
      rw [hlift_wrap 0 idxDoms _ (.succ .zero), invPosOf_wrapForalls, invPosLevel_never]
      have hidx_len : idxDoms.length = hE.indD.ni := by
        have h1 := congrArg List.length hifs_doms
        simp only [List.length_map, List.length_zipIdx, liftIndices, hifs_len] at h1
        exact h1.symm
      rw [hidx_len, Nat.zero_add]
      -- Show `wrapForalls` matches `List.foldr` with `default = bmeta (.succ .zero)`
      rw [← bmeta_never_eq_default]
      change wrapForalls _ ((liftIndices idxDoms c).map (invPosOf lpsR)) (.succ .zero) =
        wrapForalls _ _ (.succ .zero)
      congr 1
      · -- Body: `.forallE maj (.sort g.elim) (bmeta (.succ .zero))`
        change maj.abstractRange 0 (nP + c + hE.indD.ni) 0 =
          invPosOf lpsR (appBVarsDown
            (if hE.ek.aux = true then
              specParamsLifted (Expr.const (V.key hE.ek.addr) hE.ek.levels) hE.ek.params
                (nP + c - nP + hE.indD.ni)
            else
              appBVarsDec (Expr.const (V.key hE.ek.addr) hE.ek.levels) nP
                (nP + c + hE.indD.ni - 1)) hE.indD.ni) at hmaj_ab
        simp only [Expr.abstractRange, hmaj_ab, Expr.liftLooseBVars,
          invPosOf, Expr.instantiateLevelParams, hA.g_elim, Nat.add_sub_cancel_left]
        have hbm_nev : BinderMeta.mk
            (Level.substPW (List.range lpsR.length) (lpsR.map .param) (bmeta (.succ .zero)).pw)
            (bmeta (.succ .zero)).display = bmeta (.succ .zero) := by
          rw [← invPosLevel_never lpsR]
          exact binderMeta_eq_of_pw fun φ =>
            congrArg (fun m => pwBit φ m.pw) (invPosOf_bmeta lpsR (.succ .zero))
        rw [hbm_nev]
        congr 1
        change invPosOf lpsR _ = invPosOf lpsR _
        apply congrArg (invPosOf lpsR)
        -- Show `(appBVarsDown (if aux then specParamsLifted ... nIdx else majorParams ... nP nIdx) nIdx).liftLooseBVars c nIdx`
        -- equals `appBVarsDown (if aux then specParamsLifted ... (c + nIdx) else appBVarsDec ... nP (nP + c + nIdx - 1)) nIdx`
        simp only [appBVarsDown, specParamsLifted, majorParams, appBVarsDec, appSpine_eq_mkAppN]
        have hlift_mkAppN : ∀ (hd : KExpr) (args : List KExpr) (amt cut : Nat),
            (Expr.mkAppN hd args).liftLooseBVars amt cut =
              Expr.mkAppN (hd.liftLooseBVars amt cut) (args.map (·.liftLooseBVars amt cut)) := by
          intro hd args amt cut
          induction args generalizing hd with
          | nil => rfl
          | cons a rest ih => simp only [Expr.mkAppN, List.map_cons, ih, Expr.liftLooseBVars]
        have hlift_down : ((List.range hE.indD.ni).map fun i => (Expr.bvar (hE.indD.ni - 1 - i) : KExpr)).map
              (·.liftLooseBVars c hE.indD.ni) =
            (List.range hE.indD.ni).map fun i => Expr.bvar (hE.indD.ni - 1 - i) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.length_map, List.length_range] at h1
            have hng : ¬ (hE.indD.ni - 1 - i ≥ hE.indD.ni) := by omega
            simp [Expr.liftLooseBVars, hng]
        cases haux : hE.ek.aux with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hlift_mkAppN, hlift_down]
          congr 2
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.length_map, List.length_range] at h1
            have hge : nP - 1 - i + hE.indD.ni ≥ hE.indD.ni := by omega
            simp only [List.getElem_map, List.getElem_range, Expr.liftLooseBVars, hge, ↓reduceIte]
            exact congrArg Expr.bvar (by omega)
        | true =>
          simp only [↓reduceIte, hlift_mkAppN, hlift_down]
          congr 2
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.length_map] at h1
            simp only [List.getElem_map]
            have hcomm := liftLooseBVars_comm_above c hE.indD.ni 0 0 (hE.ek.params[i]'h1)
            -- Actually `(s.liftLooseBVars nIdx 0).liftLooseBVars c nIdx = s.liftLooseBVars (c + nIdx) 0`!
            have hadd_step : ∀ (k : Nat) (e : KExpr),
                (e.liftLooseBVars hE.indD.ni k).liftLooseBVars c (k + hE.indD.ni) =
                  e.liftLooseBVars (c + hE.indD.ni) k := by
              intro k e
              induction e generalizing k with
              | bvar j =>
                by_cases hge : j ≥ k
                · have hge2 : j + hE.indD.ni ≥ k + hE.indD.ni := by omega
                  simp only [Expr.liftLooseBVars, hge, hge2, ↓reduceIte]
                  exact congrArg Expr.bvar (by omega)
                · have hge2 : ¬ (j ≥ k + hE.indD.ni) := by omega
                  simp only [Expr.liftLooseBVars, hge, hge2, ↓reduceIte]
              | fvar _ _ _ | sort _ | const _ _ | lit _ => rfl
              | app f a ihf iha => simp only [Expr.liftLooseBVars, ihf k, iha k]
              | lam t bo _ iht ihb | forallE t bo _ iht ihb =>
                simp only [Expr.liftLooseBVars, iht k]
                have hb := ihb (k + 1)
                rw [show k + 1 + hE.indD.ni = k + hE.indD.ni + 1 by omega] at hb
                rw [hb]
              | letE t v bo _ iht ihv ihb =>
                simp only [Expr.liftLooseBVars, iht k, ihv k]
                have hb := ihb (k + 1)
                rw [show k + 1 + hE.indD.ni = k + hE.indD.ni + 1 by omega] at hb
                rw [hb]
              | proj _ _ e ihe => simp only [Expr.liftLooseBVars, ihe k]
            simpa only [Nat.zero_add] using (hadd_step 0 (hE.ek.params[i]'h1)).symm

/-- Exact `ihDoms` list correspondence (for `ClassGen.minorTy`). -/
theorem ihDoms_spec {rm : List Nat} {norm : List KExpr} {fop : List Nat}
    {motiveBase nFields minorSaved : Nat} {elim : KLevel} :
    ∀ (k : Nat) (ri : List Nat) {ihList : List KExpr},
      ihDoms rm norm fop motiveBase nFields minorSaved elim k ri = some ihList →
      ihList.length = ri.length ∧
      ∀ (l fieldIdx : Nat), ri[l]? = some fieldIdx →
        ∃ dom, norm[fieldIdx]? = some dom ∧
          let memIdx := (rm[k + l]?).getD 0
          let tnp := (fop[memIdx]?).getD 0
          let depth := minorSaved + nFields + (k + l)
          let domL := dom.liftLooseBVars (nFields - fieldIdx + (k + l)) 0
          let fds := (peelAll domL).1
          let inner := (peelAll domL).2
          let innerDepth := depth + fds.length
          let withIdx := appSpine (.bvar (innerDepth - 1 - (motiveBase + memIdx)))
            ((Expr.getAppArgs inner).drop tnp)
          let fieldApp := appBVarsDown (.bvar (innerDepth - 1 - (minorSaved + fieldIdx))) fds.length
          ihList[l]? = some (wrapForalls (.app withIdx fieldApp) fds elim)
  | _, [], ihList, h => by
    simp only [ihDoms, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ _ hl => by simp at hl⟩
  | k, fieldIdx :: rest, ihList, h => by
    simp only [ihDoms] at h
    cases hd : norm[fieldIdx]? with
    | none => rw [hd] at h; cases h
    | some dom =>
      rw [hd] at h; dsimp only at h
      cases hrest : ihDoms rm norm fop motiveBase nFields minorSaved elim (k + 1) rest with
      | none => rw [hrest] at h; cases h
      | some irest =>
        rw [hrest] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨hlen, hspec⟩ := ihDoms_spec (k + 1) rest hrest
        refine ⟨by simp [hlen], fun l fidx hl => ?_⟩
        cases l with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
          exact ⟨dom, hd, by simp⟩
        | succ l' =>
          simp only [List.getElem?_cons_succ] at hl
          obtain ⟨dom', hd', hget'⟩ := hspec l' fidx hl
          exact ⟨dom', hd', by simpa [Nat.add_assoc, Nat.add_comm 1 l'] using hget'⟩

/-- Exact `ClassGen.minorTy` correspondence: at `d = nP + nMot + prev`, `g.minorTy c x d`
produces `mnty` whose `abstractRange 0 d 0` is literally `invPosOf lpsR m`. -/
theorem FlatClassGenAligned.minorTy_eq {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g) {c j prev : Nat}
    {cs : List (ClassCtor .anon)} {x : ClassCtor .anon}
    (hc : c < flat.length) (hcs : g.ctors[c]? = some cs) (hj : cs[j]? = some x) :
    let hE := hA.entry c hc
    ∀ {cty m : KExpr} {np : Nat},
      V.ctor hE.indD.blk hE.indD.idx j = some (cty, np) →
      minorAt V f flat fop (V.key (V.ctorAddr hE.indD.blk hE.indD.idx j)) cty np
        hE.ek.aux hE.ek.params hE.ek.levels nP flat.length prev nP c (elimLevel off) = some m →
      ∃ mnty, g.minorTy c x (nP + flat.length + prev) = some mnty ∧
        mnty.fvarsBelow (nP + flat.length + prev) ∧
        mnty.looseBVarsBounded 0 = true ∧
        mnty.abstractRange 0 (nP + flat.length + prev) 0 = invPosOf lpsR m := by
  intro hE cty m np hctor hmin
  have hcs_eq : cs = hE.cs := Option.some.inj (hcs.symm.trans hE.ctors_at); subst hcs_eq
  obtain ⟨cty', np', raw, after, pfDoms, ri, rm, pfRet, pfNorm, effNorm,
    hctor', hnp', hx_name, htarget, hcty_fv, hcty_lb, hpeel_raw, hpeel_m, hfc,
    hpfd_len, hxnF, hxkinds, hinst_tyD, heff_len, heffNorm_ok, htyN_eq, hpfNorm_ok⟩ := hE.ctor_aligned j x hj
  have hcp_eq : (cty, np) = (cty', np') := Option.some.inj (hctor.symm.trans hctor')
  injection hcp_eq with hcty_eq hnp_eq; rcases hcty_eq with rfl; rcases hnp_eq with rfl
  -- Match `minorAt` steps
  have hpeel_ctor : peelCtorParams V f nP 0 hE.ek.aux hE.ek.params np 0
      (exprInstLevels hE.ek.levels cty) = some after :=
    peelCtorParams_eq_peelMotiveParams (fun _ => rfl) np 0
      (fun ha => by rw [Nat.zero_add, hnp', (hE.aux_true_eq ha).1]) hpeel_m
  unfold minorAt at hmin
  dsimp only at hmin
  rw [hpeel_ctor] at hmin; dsimp only at hmin
  rw [hfc] at hmin; dsimp only at hmin
  set d := nP + flat.length + prev
  set below := flat.length + prev
  have hd_sub : d - nP = below := by omega
  cases hih : ihDoms rm (liftIndices pfNorm below) fop nP pfDoms.length d (elimLevel off) 0 ri with
  | none => rw [hih] at hmin; cases hmin
  | some ihList =>
    rw [hih] at hmin; simp only [Option.some.injEq] at hmin
    obtain ⟨hds_ok, hds_ab⟩ := hA.entry_ds_abstractRange hc
    obtain ⟨hpfd_peel, hpfr_peel, hnorm_len, hrm_len, _, hfm_spec, hri_bounds⟩ :=
      fieldsClassify_spec 0 hfc
    obtain ⟨hih_len, hih_spec⟩ := ihDoms_spec 0 ri hih
    -- Step 1: `x.tyD` fvarsBelow/looseBVarsBounded and `abstractRange 0 nP 0 = invPosOf lpsR after`
    have hfv_tc : (targetCtorAt hE.ci x.cv).fvarsBelow nP :=
      fvarsBelow_of_hasFvar_false _ (by rw [htarget, invPosOf_hasFvar]; exact hcty_fv)
    have hlb_tc : (targetCtorAt hE.ci x.cv).looseBVarsBounded 0 = true := by
      rw [htarget, invPosOf_looseBVarsBounded]; exact hcty_lb
    obtain ⟨htyD_fv, htyD_lift⟩ := instPisWith_abstractRange hE.ci.ds hfv_tc hds_ok hinst_tyD
    have htyD_lb : x.tyD.looseBVarsBounded 0 = true :=
      instPisWith_looseBVarsBounded hE.ci.ds hlb_tc (fun a ha => (hds_ok a ha).1) hinst_tyD
    have htyD_ab : x.tyD.abstractRange 0 nP 0 = invPosOf lpsR after := by
      have hp_lift := peelMotiveParams_eq_instPisAtLift nP hE.ek.aux hE.ek.params np 0
        (exprInstLevels hE.ek.levels cty)
      rw [hp_lift] at hpeel_m
      have hinv := invPosOf_instPisAtLift lpsR _ _ _ hpeel_m
      rw [hds_ab, htarget,
        abstractRange_of_hasFvar_false (by rw [invPosOf_hasFvar]; exact hcty_fv)] at htyD_lift
      have harg_eq : (List.map (fun i => invPosOf lpsR (substParamFor i nP hE.ek.aux hE.ek.params))
            (List.range hE.indD.np)) =
          (List.map (invPosOf lpsR) (List.map (fun i => substParamFor (0 + i) nP hE.ek.aux hE.ek.params)
            (List.range np))) := by
        rw [hnp', List.map_map]; apply List.map_congr_left; intro i _; simp
      rw [harg_eq, hinv] at htyD_lift
      exact Option.some.inj htyD_lift.symm
    have htyD_ab_d : x.tyD.abstractRange 0 d 0 = (invPosOf lpsR after).liftLooseBVars below 0 := by
      have h1 := abstractRange_liftLooseBVars (d := nP) (m := below) 0 x.tyD htyD_lb htyD_fv
      rw [show nP + below = d by omega, htyD_ab] at h1; exact h1
    -- Step 2: Open `x.nF` binders of `x.tyD` at `d`
    obtain ⟨bs_a, hstrip_a, hdoms_a⟩ := stripPis_eq_of_peelAll after
    rw [← hpfd_peel] at hstrip_a hdoms_a
    rw [← hpfr_peel] at hstrip_a
    have hstrip_a_inv : (invPosOf lpsR after).stripPis pfDoms.length =
        some (bs_a.map (fun p => (invPosOf lpsR p.1,
          { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw })),
          invPosOf lpsR pfRet) := by
      have hgo : ∀ (n : Nat) (e r : KExpr) (bs : List (KExpr × BinderMeta)),
          e.stripPis n = some (bs, r) →
          (invPosOf lpsR e).stripPis n =
            some (bs.map (fun p => (invPosOf lpsR p.1,
              { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw })),
              invPosOf lpsR r) := by
        intro n
        induction n with
        | zero =>
          intro e r bs hs
          simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs; rfl
        | succ n' ih =>
          intro e r bs hs
          cases e with
          | forallE dm bo bm =>
            simp only [Expr.stripPis, Option.map_eq_some_iff] at hs
            obtain ⟨⟨bs₁, r₁⟩, hs₁, hp⟩ := hs
            injection hp with hbs₁ hr₁; subst hbs₁ hr₁
            have hrec := ih bo r₁ bs₁ hs₁
            change ((invPosOf lpsR bo).stripPis n').map (fun p => ((invPosOf lpsR dm, _) :: p.1, p.2)) = _
            rw [hrec]; rfl
          | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _
          | proj _ _ _ => cases hs
      exact hgo pfDoms.length after pfRet bs_a hstrip_a
    have hstrip_d := stripPis_liftLooseBVars_idx below pfDoms.length 0 hstrip_a_inv
    rw [← htyD_ab_d] at hstrip_d
    have htyD_fv_d : x.tyD.fvarsBelow d := Expr.fvarsBelow_mono (by omega) htyD_fv
    obtain ⟨fvs, res, hopen_fvs⟩ := openPisAtFvars_of_abstractRange_stripPis pfDoms.length d htyD_fv_d htyD_lb hstrip_d
    obtain ⟨hfvs_len, hfvs_all, hres_fv, hres_lb, bs_op, hstrip_op, hdoms_op⟩ :=
      openPisAtFvars_abstractRange pfDoms.length d htyD_fv_d htyD_lb hopen_fvs
    rw [hstrip_d] at hstrip_op
    injection Option.some.inj hstrip_op with hbs_op_eq hres_ab
    -- Step 3: `targetPiDomsWith fvs x.tyN`
    have hafter_lb : after.looseBVarsBounded nP = true := by
      have := abstractRange_looseBVarsBounded (d := 0) (k := nP) 0 x.tyD htyD_lb
      rw [htyD_ab, invPosOf_looseBVarsBounded] at this; simpa using this
    have hpfRet_lb : pfRet.looseBVarsBounded (nP + pfDoms.length) = true := by
      have h1 := (peelAll_looseBVarsBounded nP after hafter_lb).2
      rwa [← hpfd_peel, ← hpfr_peel] at h1
    have hfvs_lb : ∀ v ∈ fvs, v.looseBVarsBounded 0 = true := by
      intro v hv
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
      have hi_lt : i < pfDoms.length := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
      obtain ⟨dom, hi', _, _⟩ := hfvs_all i hi_lt
      rw [Option.some.inj (hi.symm.trans hi')]; rfl
    have hws_eq : targetPiDomsWith fvs x.tyN =
        some ((effNorm.map (invPosOf lpsR)).zipIdx.map fun p => substBVars (g.params ++ fvs.take p.2) 0 p.1) := by
      rw [htyN_eq, hxnF]
      have hmap_norm : (effNorm.zipIdx.map fun p => substBVars g.params p.2 (invPosOf lpsR p.1)) =
          ((effNorm.map (invPosOf lpsR)).zipIdx.map fun p => substBVars g.params p.2 p.1) := by
        have hgo : ∀ (k : Nat) (l : List KExpr),
            (l.zipIdx k).map (fun p => substBVars g.params p.2 (invPosOf lpsR p.1)) =
            ((l.map (invPosOf lpsR)).zipIdx k).map (fun p => substBVars g.params p.2 p.1) := by
          intro k l
          induction l generalizing k with
          | nil => rfl
          | cons hd tl ih => simp only [List.zipIdx_cons, List.map_cons, ih (k + 1)]
        exact hgo 0 effNorm
      rw [hmap_norm, ← hnorm_len, ← heff_len]
      have hret_len : effNorm.length = (effNorm.map (invPosOf lpsR)).length := by simp
      rw [hret_len]
      exact targetPiDomsWith_wrapForalls_substBVars_aux (invPosOf lpsR pfRet) g.elim
        (effNorm.map (invPosOf lpsR)) fvs g.params
        (by simp [hfvs_len, hnorm_len, heff_len]) hA.params_lb hfvs_lb
        (fun i di hdi => by
          rw [List.getElem?_map] at hdi
          cases hed : effNorm[i]? with
          | none => rw [hed] at hdi; cases hdi
          | some ed =>
            rw [hed] at hdi; simp only [Option.map_some, Option.some.injEq] at hdi; subst hdi
            have hi_pf : i < pfNorm.length := by have := (List.getElem?_eq_some_iff.mp hed).1; omega
            rw [hA.g_params_len, invPosOf_looseBVarsBounded]
            exact (heffNorm_ok i (pfNorm[i]'hi_pf) ed (List.getElem?_eq_getElem hi_pf) hed).2.1)
        (by
          rw [hA.g_params_len, List.length_map, heff_len, hnorm_len, invPosOf_looseBVarsBounded]
          exact hpfRet_lb)
    set ws := (effNorm.map (invPosOf lpsR)).zipIdx.map fun p => substBVars (g.params ++ fvs.take p.2) 0 p.1
    -- Step 4: Match `recs` and `ihs`
    set recs := (List.range x.nF).filterMap fun i =>
      match x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none
    have hrecs_eq : recs =
        List.zipWith (fun i t => (i, t, (peelAll (pfNorm.getD i default)).1.length)) ri rm := by
      show ((List.range x.nF).filterMap fun i =>
        match x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none) = _
      rw [hxnF, ← hnorm_len, hxkinds, filterMap_range_kindsOfFields]
      simpa using hfm_spec
    have hrecs_len : recs.length = ri.length := by
      rw [hrecs_eq, List.length_zipWith, hrm_len, Nat.min_self]
    -- Per-IH computation for `l < ri.length`
    have hfvs_fvar_only : ∀ (i : Nat) (v : KExpr), fvs[i]? = some v → ∃ ty, v = .fvar (d + i) ty := by
      intro i v hv
      have hi_lt : i < pfDoms.length := by have := (List.getElem?_eq_some_iff.mp hv).1; omega
      obtain ⟨dom, hi', _, _⟩ := hfvs_all i hi_lt
      exact ⟨dom, Option.some.inj (hv.symm.trans hi')⟩
    have hih_each : ∀ l (hl : l < ri.length),
        ∃ ih_l ih_db,
          ihList[l]? = some ih_db ∧
          (do
            let (i, t, tele) := recs.getD l default
            let e := d + x.nF + l
            let (xs, idx) ← g.ihParts t tele (ws.getD i default) e
            pure (closeTelescope (xs.map g.binder) e
              (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g.bm)) =
            some (ih_l, g.bm) ∧
          ih_l.fvarsBelow (d + x.nF + l) ∧
          ih_l.looseBVarsBounded 0 = true ∧
          ih_l.abstractRange 0 (d + x.nF + l) 0 = invPosOf lpsR ih_db := by
      intro l hl
      have hl_rm : l < rm.length := by omega
      set fieldIdx := ri[l]'hl
      set memIdx := rm[l]'hl_rm
      have hfi_lt : fieldIdx < pfDoms.length := by
        have := (hri_bounds fieldIdx (List.getElem_mem hl)).2; omega
      have hfi_norm : fieldIdx < pfNorm.length := by omega
      set nd := pfNorm[fieldIdx]'hfi_norm
      have hnd_at : pfNorm[fieldIdx]? = some nd := List.getElem?_eq_getElem hfi_norm
      have ⟨hnd_fv, hnd_lb⟩ := hpfNorm_ok fieldIdx nd hnd_at
      have hrecs_l : recs.getD l default = (fieldIdx, memIdx, (peelAll nd).1.length) := by
        rw [hrecs_eq, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
          List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hl_rm]
        simp [List.getD_eq_getElem?_getD, Nat.sub_zero, hnd_at, fieldIdx, memIdx]
      have hmem_rec_info : memIdx < flat.length ∧ isRecField V flat fieldIdx nd = some memIdx := by
        have hmem_rec : (fieldIdx, memIdx, (peelAll nd).1.length) ∈ recs := by
          have hl_r : l < recs.length := by omega
          rw [← hrecs_l, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl_r]
          exact List.getElem_mem hl_r
        dsimp only [recs] at hmem_rec
        rw [hxnF, ← hnorm_len, hxkinds, filterMap_range_kindsOfFields] at hmem_rec
        obtain ⟨⟨nd', i'⟩, hmem_zi, hmatch⟩ := List.mem_filterMap.mp hmem_rec
        cases hir : isRecField V flat (0 + i') nd' with
        | none => rw [hir] at hmatch; cases hmatch
        | some t' =>
          rw [hir] at hmatch; simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
          obtain ⟨hi'_eq, rfl, _⟩ := hmatch
          simp only [Nat.zero_add] at hi'_eq hir
          subst hi'_eq
          have hnd'_eq : nd' = nd := by
            obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem_zi
            simp only [List.length_zipIdx] at hk
            simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget
            obtain ⟨rfl, rfl⟩ := hget
            exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hnd_at)
          subst hnd'_eq
          refine ⟨?_, hir⟩
          unfold isRecField at hir
          cases hfn : (peelAll nd).2.getAppFn with
          | const k_fn us_fn =>
            rw [hfn] at hir; dsimp only at hir
            cases ha_fn : V.addr k_fn with
            | none => rw [ha_fn] at hir; cases hir
            | some a_fn =>
              rw [ha_fn] at hir; dsimp only at hir
              exact (List.findIdx?_eq_some_iff_getElem.mp hir).1
          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
          | lit _ | proj _ _ _ => rw [hfn] at hir; cases hir
      have hmem_lt : memIdx < flat.length := hmem_rec_info.1
      have hEt := hA.entry memIdx hmem_lt
      have hfi_eff : fieldIdx < effNorm.length := by omega
      have hed_eq_nd : effNorm[fieldIdx]'hfi_eff = nd :=
        (heffNorm_ok fieldIdx nd (effNorm[fieldIdx]'hfi_eff) hnd_at (List.getElem?_eq_getElem hfi_eff)).2.2
          (by rw [hmem_rec_info.2]; rfl)
      have hws_i : ws.getD fieldIdx default =
          substBVars (g.params ++ fvs.take fieldIdx) 0 (invPosOf lpsR nd) := by
        have hfi_ws : fieldIdx < ws.length := by simp [ws, hfi_eff]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi_ws]
        simp [ws, hfi_eff, hed_eq_nd]
      -- Open `(peelAll nd).1.length` binders of `ws[fieldIdx]` at `e := d + x.nF + l`
      set e := d + x.nF + l
      have hvs_lb : ∀ v ∈ g.params ++ fvs.take fieldIdx, v.looseBVarsBounded 0 = true := fun v hv => by
        rcases List.mem_append.mp hv with h1 | h2
        · exact hA.params_lb v h1
        · exact hfvs_lb v (List.mem_of_mem_take h2)
      have hvs_len : (g.params ++ fvs.take fieldIdx).length = nP + fieldIdx := by
        simp [hA.g_params_len, hfvs_len, Nat.min_eq_left (Nat.le_of_lt hfi_lt)]
      have hinv_nd_lb : (invPosOf lpsR nd).looseBVarsBounded (g.params ++ fvs.take fieldIdx).length = true := by
        rw [hvs_len, invPosOf_looseBVarsBounded]; exact hnd_lb
      obtain ⟨xs, hop_xs, hxs_len, hxs_all⟩ :=
        openPisAtFvars_substBVars_peelAll (invPosOf lpsR nd) (g.params ++ fvs.take fieldIdx) e
          hvs_lb hinv_nd_lb
      have htele_eq : (peelAll (invPosOf lpsR nd)).1.length = (peelAll nd).1.length := by
        rw [(invPosOf_peelAll lpsR nd).1, List.length_map]
      rw [htele_eq] at hop_xs hxs_len
      have hct_nPc : (g.cls.getD memIdx default).nPc = (fop[memIdx]?).getD 0 := by
        rw [List.getD_eq_getElem?_getD, hEt.ci_at, hEt.fop_at]; exact hEt.nPc_eq
      set leaf := substBVars (g.params ++ fvs.take fieldIdx ++ xs) 0 (peelAll (invPosOf lpsR nd)).2
      have hihParts : g.ihParts memIdx (peelAll nd).1.length (ws.getD fieldIdx default) e =
          some (xs, leaf.getAppArgs.drop ((fop[memIdx]?).getD 0)) := by
        unfold ClassGen.ihParts
        rw [hws_i, hop_xs, hct_nPc]; rfl
      -- Grab `ihList[l]` from `hih_spec`
      obtain ⟨domL0, hnormL_at, hih_l_at⟩ := hih_spec l fieldIdx (List.getElem?_eq_getElem hl)
      have hdomL0_eq : domL0 = nd.liftLooseBVars below fieldIdx := by
        have hget : (liftIndices pfNorm below)[fieldIdx]? = some (nd.liftLooseBVars below fieldIdx) := by
          simp [liftIndices, hfi_norm, nd]
        exact Option.some.inj (hnormL_at.symm.trans hget)
      subst hdomL0_eq
      -- Set `ih_l` and compute its fvarsBelow / looseBVarsBounded / abstractRange
      set ih_body := Expr.mkAppN (g.motVar memIdx)
        (leaf.getAppArgs.drop ((fop[memIdx]?).getD 0) ++ [Expr.mkAppN (fvs.getD fieldIdx default) xs])
      set ih_l := closeTelescope (xs.map g.binder) e ih_body
      -- Fvar/lb facts for `xs` and `leaf`
      have hxs_fvar_only : ∀ (q : Nat) (v : KExpr), xs[q]? = some v → ∃ ty, v = .fvar (e + q) ty := by
        intro q v hv
        have hq : q < (peelAll (invPosOf lpsR nd)).1.length := by
          have := (List.getElem?_eq_some_iff.mp hv).1; omega
        have hq_eq := hxs_all q _ (List.getElem?_eq_getElem hq)
        exact ⟨_, Option.some.inj (hv.symm.trans hq_eq)⟩
      have hxs_fv_below : ∀ (q : Nat) (v : KExpr), xs[q]? = some v → v.fvarsBelow (e + xs.length) := by
        intro q v hv
        have hq : q < xs.length := (List.getElem?_eq_some_iff.mp hv).1
        obtain ⟨ty, rfl⟩ := hxs_fvar_only q v hv
        simp only [Expr.fvarsBelow]; omega
      have hxs_lb : ∀ v ∈ xs, v.looseBVarsBounded 0 = true := by
        intro v hv
        obtain ⟨q, hq⟩ := List.getElem?_of_mem hv
        obtain ⟨ty, rfl⟩ := hxs_fvar_only q v hq
        rfl
      have hfvs_take_fvar : ∀ (i : Nat) (v : KExpr), (fvs.take fieldIdx)[i]? = some v → ∃ ty, v = .fvar (d + i) ty := by
        intro i v hv
        have hi : i < fieldIdx := by
          have := (List.getElem?_eq_some_iff.mp hv).1; simp at this; omega
        rw [List.getElem?_take_of_lt hi] at hv
        exact hfvs_fvar_only i v hv
      have hxs_dom_ok : ∀ (q : Nat) (b : KExpr × BinderMeta), (xs.map g.binder)[q]? = some b →
          b.1.fvarsBelow (e + q) ∧ b.1.looseBVarsBounded 0 = true := by
        intro q b hb
        rw [List.getElem?_map] at hb
        cases hq : xs[q]? with
        | none => rw [hq] at hb; cases hb
        | some fv =>
          rw [hq] at hb; simp only [Option.map_some, Option.some.injEq] at hb; subst hb
          have hq_lt : q < (peelAll (invPosOf lpsR nd)).1.length := by
            have := (List.getElem?_eq_some_iff.mp hq).1; omega
          have hq_eq := hxs_all q _ (List.getElem?_eq_getElem hq_lt)
          have hfv_eq : fv = _ := Option.some.inj (hq.symm.trans hq_eq)
          rw [hfv_eq]; simp only [ClassGen.binder, Expr.fvarTypeD]
          have hdq_fv : ((peelAll (invPosOf lpsR nd)).1[q]'hq_lt).hasFvar = false :=
            (peelAll_hasFvar_false _ (by rw [invPosOf_hasFvar]; exact hnd_fv)).1 _ (List.getElem_mem hq_lt)
          have hdq_lb : ((peelAll (invPosOf lpsR nd)).1[q]'hq_lt).looseBVarsBounded (nP + fieldIdx + q) = true := by
            have h1 := (peelAll_looseBVarsBounded (nP + fieldIdx) (invPosOf lpsR nd)
              (by rw [invPosOf_looseBVarsBounded]; exact hnd_lb)).1 q _ (List.getElem?_eq_getElem hq_lt)
            exact h1
          have hlen_sub : (g.params ++ fvs.take fieldIdx ++ xs.take q).length = nP + fieldIdx + q := by
            have hq_xs : q ≤ xs.length := by omega
            rw [List.length_append, hvs_len, List.length_take, Nat.min_eq_left hq_xs]
          refine ⟨substBVars_fvarsBelow (fun v hv => ?_) 0 _ (fvarsBelow_of_hasFvar_false _ hdq_fv),
            substBVars_looseBVarsBounded (fun v hv => ?_) 0 _ (by rw [hlen_sub]; simpa using hdq_lb)⟩
          · rcases List.mem_append.mp hv with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact Expr.fvarsBelow_mono (by omega) (hA.params_fvarsBelow v h1)
              · obtain ⟨i', hi'⟩ := List.getElem?_of_mem h2
                have hi'_lt : i' < fieldIdx := by
                  have := (List.getElem?_eq_some_iff.mp hi').1; simp at this; omega
                obtain ⟨ty, rfl⟩ := hfvs_take_fvar i' v hi'
                simp only [Expr.fvarsBelow]; omega
            · obtain ⟨q', hq'⟩ := List.getElem?_of_mem h3
              have hq'_lt : q' < q := by
                have := (List.getElem?_eq_some_iff.mp hq').1; simp at this; omega
              rw [List.getElem?_take_of_lt hq'_lt] at hq'
              obtain ⟨ty, rfl⟩ := hxs_fvar_only q' v hq'
              simp only [Expr.fvarsBelow]; omega
          · rcases List.mem_append.mp hv with h12 | h3
            · exact hvs_lb v h12
            · exact hxs_lb v (List.mem_of_mem_take h3)
      have hleaf_fv : leaf.fvarsBelow (e + xs.length) := by
        apply substBVars_fvarsBelow _ 0 _
          (fvarsBelow_of_hasFvar_false _ (peelAll_hasFvar_false _ (by rw [invPosOf_hasFvar]; exact hnd_fv)).2)
        intro v hv
        rcases List.mem_append.mp hv with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact Expr.fvarsBelow_mono (by omega) (hA.params_fvarsBelow v h1)
          · obtain ⟨i', hi'⟩ := List.getElem?_of_mem h2
            have hi'_lt : i' < fieldIdx := by
              have := (List.getElem?_eq_some_iff.mp hi').1; simp at this; omega
            obtain ⟨ty, rfl⟩ := hfvs_take_fvar i' v hi'
            simp only [Expr.fvarsBelow]; omega
        · obtain ⟨q', hq'⟩ := List.getElem?_of_mem h3
          exact hxs_fv_below q' v hq'
      have hleaf_lb : leaf.looseBVarsBounded 0 = true := by
        have hlen_all : (g.params ++ fvs.take fieldIdx ++ xs).length = nP + fieldIdx + (peelAll (invPosOf lpsR nd)).1.length := by
          rw [List.length_append, hvs_len, hxs_len, htele_eq]
        exact substBVars_looseBVarsBounded (fun v hv => by
          rcases List.mem_append.mp hv with h12 | h3
          · exact hvs_lb v h12
          · exact hxs_lb v h3) 0 _ (by
          rw [hlen_all, Nat.zero_add]
          exact (peelAll_looseBVarsBounded (nP + fieldIdx) (invPosOf lpsR nd)
            (by rw [invPosOf_looseBVarsBounded]; exact hnd_lb)).2)
      have hgetAppArgs_fv : ∀ (t : KExpr) (n : Nat), t.fvarsBelow n → ∀ a ∈ t.getAppArgs, a.fvarsBelow n := by
        intro t n
        induction t with
        | app f0 a0 ihf _ =>
          intro ⟨hf, ha⟩ a hmem
          simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h1 | rfl
          · exact ihf hf a h1
          · exact ha
        | _ => intro _ _ h; simp [Expr.getAppArgs] at h
      have hgetAppArgs_lb : ∀ (t : KExpr), t.looseBVarsBounded 0 = true → ∀ a ∈ t.getAppArgs, a.looseBVarsBounded 0 = true := by
        intro t
        induction t with
        | app f0 a0 ihf _ =>
          intro h a hmem
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
          simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h1 | rfl
          · exact ihf h.1 a h1
          · exact h.2
        | _ => intro _ _ h; simp [Expr.getAppArgs] at h
      have hmkAppN_fv : ∀ (hd : KExpr) (args : List KExpr) (n : Nat),
          hd.fvarsBelow n → (∀ a ∈ args, a.fvarsBelow n) → (Expr.mkAppN hd args).fvarsBelow n := by
        intro hd args n
        induction args generalizing hd with
        | nil => intro h _; exact h
        | cons a rest ih =>
          intro hhd hargs
          exact ih (.app hd a) ⟨hhd, hargs a (List.mem_cons_self ..)⟩
            (fun y hy => hargs y (List.mem_cons_of_mem _ hy))
      have hmkAppN_lb : ∀ (hd : KExpr) (args : List KExpr),
          hd.looseBVarsBounded 0 = true → (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
          (Expr.mkAppN hd args).looseBVarsBounded 0 = true := by
        intro hd args
        induction args generalizing hd with
        | nil => intro h _; exact h
        | cons a rest ih =>
          intro hhd hargs
          exact ih (.app hd a) (by simp [Expr.looseBVarsBounded, hhd, hargs a (List.mem_cons_self ..)])
            (fun y hy => hargs y (List.mem_cons_of_mem _ hy))
      have hfvs_fi_eq : ∃ dom, fvs.getD fieldIdx default = .fvar (d + fieldIdx) dom := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : fieldIdx < fvs.length)]
        obtain ⟨dom, hq, _, _⟩ := hfvs_all fieldIdx hfi_lt
        have heq := Option.some.inj ((List.getElem?_eq_getElem (by omega : fieldIdx < fvs.length)).symm.trans hq)
        exact ⟨dom, by simp [heq]⟩
      have hbody_fv : ih_body.fvarsBelow (e + xs.length) := by
        refine hmkAppN_fv _ _ _ (by rw [hA.motVar_eq hmem_lt]; simp [Expr.fvarsBelow]; omega) fun a ha => ?_
        rcases List.mem_append.mp ha with h1 | h2
        · exact hgetAppArgs_fv leaf _ hleaf_fv a (List.mem_of_mem_drop h1)
        · rw [List.mem_singleton.mp h2]
          obtain ⟨dom, hdom⟩ := hfvs_fi_eq
          refine hmkAppN_fv _ _ _ (by rw [hdom]; simp [Expr.fvarsBelow]; omega) fun v hv => ?_
          obtain ⟨q', hq'⟩ := List.getElem?_of_mem hv
          exact hxs_fv_below q' v hq'
      have hbody_lb : ih_body.looseBVarsBounded 0 = true := by
        refine hmkAppN_lb _ _ (by rw [hA.motVar_eq hmem_lt]; rfl) fun a ha => ?_
        rcases List.mem_append.mp ha with h1 | h2
        · exact hgetAppArgs_lb leaf hleaf_lb a (List.mem_of_mem_drop h1)
        · rw [List.mem_singleton.mp h2]
          obtain ⟨dom, hdom⟩ := hfvs_fi_eq
          exact hmkAppN_lb _ _ (by rw [hdom]; rfl) hxs_lb
      -- Exact `abstractRange 0 e 0` of `ih_l`
      have hdomL_eq : (nd.liftLooseBVars below fieldIdx).liftLooseBVars (pfDoms.length - fieldIdx + l) 0 =
          (nd.liftLooseBVars (pfDoms.length - fieldIdx + l) 0).liftLooseBVars below (pfDoms.length + l) := by
        have hcomm := liftLooseBVars_comm_above below (pfDoms.length - fieldIdx + l) fieldIdx 0 nd
        simpa [Nat.zero_add, show fieldIdx + (pfDoms.length - fieldIdx + l) = pfDoms.length + l by omega] using hcomm
      refine ⟨ih_l, _, hih_l_at, ?_, ?_, ?_, ?_⟩
      · simp only [hrecs_l, Bind.bind, Option.bind, Pure.pure, show d + x.nF + l = e from rfl, hihParts, ih_l, ih_body]
      · exact closeTelescope_fvarsBelow e (xs.map g.binder) ih_body
          (fun q b hb => (hxs_dom_ok q b hb).1) (by simpa [List.length_map] using hbody_fv)
      · exact closeTelescope_looseBVarsBounded_at e (xs.map g.binder) ih_body
          (fun q b hb => (hxs_dom_ok q b hb).2) hbody_lb
      · -- Compute `ih_l.abstractRange 0 e 0` via `substBVars_abstractRange_two_gap`
        have hbm_eq : g.bm = bmeta (invPosLevel lpsR (elimLevel off)) := by
          rw [← hA.g_elim]; rfl
        have hct_ab := closeTelescope_uniform_abstractRange_bs e (invPosLevel lpsR (elimLevel off))
          (xs.map g.binder) ih_body
          (fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; exact hbm_eq)
        rw [hct_ab, List.length_map]
        rw [invPosOf_wrapForalls]
        -- Helper: double-lift equality for `substBVars_abstractRange_two_gap`
        have htwo_gap : ∀ (q : Nat) (term : KExpr),
            q ≤ xs.length → term.hasFvar = false →
            term.looseBVarsBounded (nP + fieldIdx + q) = true →
            (substBVars (g.params ++ fvs.take fieldIdx ++ xs.take q) 0 term).abstractRange 0 (e + q) 0 =
              (term.liftLooseBVars (pfDoms.length - fieldIdx + l) q).liftLooseBVars below (q + (pfDoms.length + l)) := by
          intro q term hq_le htfv htlb
          have htake_fvs_len : (fvs.take fieldIdx).length = fieldIdx := by
            simp [hfvs_len, Nat.min_eq_left (Nat.le_of_lt hfi_lt)]
          have htake_xs_len : (xs.take q).length = q := by simp [Nat.min_eq_left hq_le]
          have h2g := substBVars_abstractRange_two_gap (params := g.params)
            (fvs1 := fvs.take fieldIdx) (xs := xs.take q) (d1 := d) (d2 := e)
            (by rw [hA.g_params_len]; omega)
            (by rw [htake_fvs_len]; omega)
            hA.params_fvar_only hfvs_take_fvar
            (fun q' v hv => by
              have hq'_lt : q' < q := by have := (List.getElem?_eq_some_iff.mp hv).1; simp at this; omega
              rw [List.getElem?_take_of_lt hq'_lt] at hv
              exact hxs_fvar_only q' v hv)
            0 term htfv (by rw [hA.g_params_len, htake_fvs_len, htake_xs_len]; simpa using htlb)
          rw [htake_xs_len, htake_fvs_len, hA.g_params_len, Nat.zero_add] at h2g
          rwa [show e - (d + fieldIdx) = pfDoms.length - fieldIdx + l by omega,
            show d - nP = below by omega, show e - d = pfDoms.length + l by omega] at h2g
        -- Compare domains (`fds`) and body
        have hfds_eq : ((xs.map g.binder).zipIdx.map fun p => p.1.1.abstractRange 0 (e + p.2) 0) =
            ((peelAll ((nd.liftLooseBVars below fieldIdx).liftLooseBVars (pfDoms.length - fieldIdx + l) 0)).1).map (invPosOf lpsR) := by
          rw [hdomL_eq, (peelAll_liftLooseBVars below (pfDoms.length + l) _).1,
            (peelAll_liftLooseBVars (pfDoms.length - fieldIdx + l) 0 nd).1]
          apply List.ext_getElem
          · simp [hxs_len]
          · intro q h1 h2
            simp only [List.length_map, List.length_zipIdx] at h1
            have hq_nd : q < (peelAll nd).1.length := by omega
            have hq_inv : q < (peelAll (invPosOf lpsR nd)).1.length := by omega
            have hq_eq := hxs_all q _ (List.getElem?_eq_getElem hq_inv)
            have hx_q : xs[q]'h1 = .fvar (e + q)
                (substBVars (g.params ++ fvs.take fieldIdx ++ xs.take q) 0
                  ((peelAll (invPosOf lpsR nd)).1[q]'hq_inv)) :=
              Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hq_eq)
            have hdq_eq : (peelAll (invPosOf lpsR nd)).1[q]'hq_inv =
                invPosOf lpsR ((peelAll nd).1[q]'hq_nd) := by
              have := congrArg (fun l => l.getD q default) (invPosOf_peelAll lpsR nd).1
              simpa [List.getD_eq_getElem?_getD, hq_inv, hq_nd] using this
            simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hx_q, ClassGen.binder,
              Expr.fvarTypeD, hdq_eq]
            rw [htwo_gap q (invPosOf lpsR ((peelAll nd).1[q]'hq_nd)) (Nat.le_of_lt h1)
              (by rw [invPosOf_hasFvar]; exact (peelAll_hasFvar_false nd hnd_fv).1 _ (List.getElem_mem hq_nd))
              (by rw [invPosOf_looseBVarsBounded]; exact (peelAll_looseBVarsBounded (nP + fieldIdx) nd hnd_lb).1 q _ (List.getElem?_eq_getElem hq_nd))]
            simp only [invPosOf_liftLooseBVars, show q + (pfDoms.length + l) = pfDoms.length + l + q by omega]
        simp only [Nat.zero_add]
        rw [hfds_eq]
        congr 1
        -- Compare body (`ih_body.abstractRange 0 (e + xs.length) 0`)
        simp only [ih_body, Nat.zero_add, List.getElem?_eq_getElem hl_rm, Option.getD_some,
          appSpine_eq_mkAppN, appBVarsDown]
        rw [abstractRange_mkAppN, List.map_append, List.map_singleton, Ix.Kernel.mkAppN_append_eq]
        dsimp only [Expr.mkAppN]
        have hfds_len_eq : (peelAll ((nd.liftLooseBVars below fieldIdx).liftLooseBVars (pfDoms.length - fieldIdx + l) 0)).1.length = xs.length := by
          rw [hdomL_eq, (peelAll_liftLooseBVars below (pfDoms.length + l) _).1, (peelAll_liftLooseBVars _ 0 nd).1]
          simp [hxs_len]
        rw [hfds_len_eq]
        change Expr.app (Expr.mkAppN _ _) _ =
          Expr.app (invPosOf lpsR (Expr.mkAppN _ _)) (invPosOf lpsR (Expr.mkAppN _ _))
        rw [invPosOf_mkAppN, invPosOf_mkAppN]
        congr 1
        · -- `withIdx`: head `.bvar` + index args dropped by `tnp`
          congr 1
          · rw [hA.motVar_eq hmem_lt, Expr.abstractRange]
            have hin : 0 ≤ nP + memIdx ∧ nP + memIdx < 0 + (e + xs.length) := by omega
            simp only [hin, and_self, ↓reduceIte, invPosOf, Expr.instantiateLevelParams]
            exact congrArg Expr.bvar (by omega)
          · -- `leaf.getAppArgs.drop tnp` abstracted at `0 ..< e + xs.length`
            have hleaf_ab : leaf.abstractRange 0 (e + xs.length) 0 =
                invPosOf lpsR (peelAll ((nd.liftLooseBVars below fieldIdx).liftLooseBVars (pfDoms.length - fieldIdx + l) 0)).2 := by
              have htake_all : xs.take xs.length = xs := List.take_length
              have hleaf_eq : leaf = substBVars (g.params ++ fvs.take fieldIdx ++ xs.take xs.length) 0
                  (invPosOf lpsR (peelAll nd).2) := by
                dsimp only [leaf]
                rw [htake_all, (invPosOf_peelAll lpsR nd).2]
              rw [hleaf_eq, htwo_gap xs.length (invPosOf lpsR (peelAll nd).2) (Nat.le_refl _)
                (by rw [invPosOf_hasFvar]; exact (peelAll_hasFvar_false nd hnd_fv).2)
                (by rw [invPosOf_looseBVarsBounded, hxs_len]; exact (peelAll_looseBVarsBounded (nP + fieldIdx) nd hnd_lb).2)]
              rw [hdomL_eq, (peelAll_liftLooseBVars below (pfDoms.length + l) _).2,
                (peelAll_liftLooseBVars (pfDoms.length - fieldIdx + l) 0 nd).2]
              simp only [List.length_map, List.length_zipIdx, invPosOf_liftLooseBVars, hxs_len,
                (peelAll_liftLooseBVars (pfDoms.length - fieldIdx + l) 0 nd).1,
                Nat.zero_add, show (peelAll nd).1.length + (pfDoms.length + l) = pfDoms.length + l + (peelAll nd).1.length by omega]
            have hab_args : ∀ (t : KExpr) (m : Nat),
                (t.abstractRange 0 m 0).getAppArgs = t.getAppArgs.map (·.abstractRange 0 m 0) := by
              intro t m
              induction t with
              | app f0 a0 ihf _ =>
                simp only [Expr.abstractRange, Expr.getAppArgs, List.map_append, List.map_singleton, ihf]
              | fvar idx ty =>
                simp only [Expr.abstractRange]
                split <;> rfl
              | _ => rfl
            rw [List.map_drop, ← hab_args, hleaf_ab, invPosOf_getAppArgs, ← List.map_drop]
        · -- `fieldApp`: `(Expr.mkAppN fvs[fieldIdx] xs).abstractRange 0 (e + xs.length) 0`
          rw [abstractRange_mkAppN]
          congr 1
          · obtain ⟨dom, hdom⟩ := hfvs_fi_eq
            rw [hdom, Expr.abstractRange]
            have hin : 0 ≤ d + fieldIdx ∧ d + fieldIdx < 0 + (e + xs.length) := by omega
            simp only [hin, and_self, ↓reduceIte, invPosOf, Expr.instantiateLevelParams]
            exact congrArg Expr.bvar (by omega)
          · apply List.ext_getElem
            · simp
            · intro q h1 h2
              simp only [List.length_map] at h1
              obtain ⟨ty, hty⟩ := hxs_fvar_only q (xs[q]'h1) (List.getElem?_eq_getElem h1)
              simp only [List.getElem_map, List.getElem_range, hty, Expr.abstractRange, invPosOf,
                Expr.instantiateLevelParams]
              have hin : 0 ≤ e + q ∧ e + q < 0 + (e + xs.length) := by omega
              simp only [hin, and_self, ↓reduceIte]
              exact congrArg Expr.bvar (by omega)
    -- Collect `ihs` via `option_mapM_eq_some`
    have hih_choose : ∀ l < ri.length, ∃ ih_l,
        (do
          let (i, t, tele) := recs.getD l default
          let e := d + x.nF + l
          let (xs, idx) ← g.ihParts t tele (ws.getD i default) e
          pure (closeTelescope (xs.map g.binder) e
            (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g.bm)) =
          some (ih_l, g.bm) ∧
        ih_l.fvarsBelow (d + x.nF + l) ∧
        ih_l.looseBVarsBounded 0 = true ∧
        ∃ ih_db, ihList[l]? = some ih_db ∧ ih_l.abstractRange 0 (d + x.nF + l) 0 = invPosOf lpsR ih_db := by
      intro l hl
      obtain ⟨ih_l, ih_db, h1, h2, h3, h4, h5⟩ := hih_each l hl
      exact ⟨ih_l, h2, h3, h4, ih_db, h1, h5⟩
    have hih_mapM : ∃ ihs : List (KExpr × BinderMeta),
        ((List.range recs.length).mapM fun l => do
          let (i, t, tele) := recs.getD l default
          let e := d + x.nF + l
          let (xs, idx) ← g.ihParts t tele (ws.getD i default) e
          pure (closeTelescope (xs.map g.binder) e
            (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g.bm)) = some ihs ∧
        ihs.length = ri.length ∧
        (∀ bm ∈ ihs, bm.2 = g.bm) ∧
        (∀ (l : Nat) (b : KExpr × BinderMeta), ihs[l]? = some b → b.1.fvarsBelow (d + x.nF + l) ∧ b.1.looseBVarsBounded 0 = true) ∧
        ihs.zipIdx.map (fun p => p.1.1.abstractRange 0 (d + x.nF + p.2) 0) = ihList.map (invPosOf lpsR) := by
      -- Induct on prefix length `k ≤ ri.length`
      have hbuild : ∀ k (hk : k ≤ ri.length),
          ∃ ihs : List (KExpr × BinderMeta),
            ((List.range k).mapM fun l => do
              let (i, t, tele) := recs.getD l default
              let e := d + x.nF + l
              let (xs, idx) ← g.ihParts t tele (ws.getD i default) e
              pure (closeTelescope (xs.map g.binder) e
                (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g.bm)) = some ihs ∧
            ihs.length = k ∧
            (∀ bm ∈ ihs, bm.2 = g.bm) ∧
            (∀ (l : Nat) (b : KExpr × BinderMeta), ihs[l]? = some b → b.1.fvarsBelow (d + x.nF + l) ∧ b.1.looseBVarsBounded 0 = true) ∧
            ihs.zipIdx.map (fun p => p.1.1.abstractRange 0 (d + x.nF + p.2) 0) =
              (ihList.take k).map (invPosOf lpsR) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨[], rfl, rfl, by simp, by simp, rfl⟩
        | succ k' ihk =>
          intro hk
          obtain ⟨ihs', hmap', hlen', hbm', hok', hab'⟩ := ihk (by omega)
          obtain ⟨ih_l, heval, hfv_l, hlb_l, ih_db, hdb_at, hab_l⟩ := hih_choose k' (by omega)
          refine ⟨ihs' ++ [(ih_l, g.bm)], ?_, by simp [hlen'], ?_, ?_, ?_⟩
          · rw [List.range_succ, List.mapM_append, hmap', List.mapM_cons, heval]; rfl
          · intro bm hbm
            rcases List.mem_append.mp hbm with h1 | h2
            · exact hbm' bm h1
            · rw [List.mem_singleton.mp h2]
          · intro l b hl
            by_cases hlt : l < k'
            · rw [List.getElem?_append_left (by omega)] at hl; exact hok' l b hl
            · rw [List.getElem?_append_right (by omega)] at hl
              have hl_eq : l = k' := by
                have := (List.getElem?_eq_some_iff.mp hl).1; simp [hlen'] at this; omega
              subst hl_eq
              simp only [hlen', Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hl
              subst hl; exact ⟨hfv_l, hlb_l⟩
          · rw [List.zipIdx_append, List.map_append, hab', hlen', List.zipIdx_singleton,
              List.map_singleton, Nat.zero_add, hab_l]
            have hk'_ih : k' < ihList.length := by omega
            have hdb_eq : ihList[k']'hk'_ih = ih_db :=
              Option.some.inj ((List.getElem?_eq_getElem hk'_ih).symm.trans hdb_at)
            rw [List.take_succ_eq_append_getElem hk'_ih, List.map_append, List.map_singleton, hdb_eq]
      obtain ⟨ihs, hmap, hlen, hbm, hok, hab⟩ := hbuild ri.length (Nat.le_refl _)
      rw [← hrecs_len] at hmap
      rw [List.take_of_length_le (by omega)] at hab
      exact ⟨ihs, hmap, hlen, hbm, hok, hab⟩
    obtain ⟨ihs, hih_map, hihs_len, hihs_bm, hihs_ok, hihs_ab⟩ := hih_mapM
    -- Step 5: Assemble `g.minorTy c x d` and prove `abstractRange 0 d 0 = invPosOf lpsR m`
    set concl := Expr.mkAppN (g.motVar c)
      (res.getAppArgs.drop hE.ci.nPc ++ [Expr.mkAppN (.const x.cv.name hE.ci.lvls) (hE.ci.ds ++ fvs)])
    set mnty := closeTelescope (fvs.map g.binder ++ ihs) d concl
    have hmnty_eq : g.minorTy c x d = some mnty := by
      unfold ClassGen.minorTy
      have hci_d : g.cls.getD c default = hE.ci := by
        rw [List.getD_eq_getElem?_getD, hE.ci_at]; exact Option.getD_some
      rw [hci_d, hxnF, hopen_fvs]
      change (Option.bind (targetPiDomsWith fvs x.tyN) fun ws' => _) = some mnty
      rw [hws_eq]
      dsimp only [Option.bind]
      have hrec_eq : ∀ (r' : List (Nat × Nat × Nat)), r' = recs →
          (do
            let ihs' ← (List.range r'.length).mapM fun l => do
              let (i, t, tele) := r'.getD l default
              let e := d + pfDoms.length + l
              let (xs, idx) ← g.ihParts t tele (ws.getD i default) e
              pure (closeTelescope (xs.map g.binder) e
                (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g.bm)
            pure (closeTelescope (fvs.map g.binder ++ ihs') d concl)) = some mnty := by
        intro r' hr'; subst hr'
        have h' : ((List.range recs.length).mapM fun l => do
            let (i, t, tele) := recs.getD l default
            let e := d + pfDoms.length + l
            let (xs, idx) ← g.ihParts t tele (ws.getD i default) e
            pure (closeTelescope (xs.map g.binder) e
              (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g.bm)) = some ihs := by
          rw [← hxnF]; exact hih_map
        change Option.bind _ _ = some mnty
        rw [h']; rfl
      refine hrec_eq _ ?_
      dsimp only [recs]; rw [hxnF]; congr 1
    have hbind_ok : ∀ (k : Nat) (b : KExpr × BinderMeta), (fvs.map g.binder ++ ihs)[k]? = some b →
        b.1.fvarsBelow (d + k) ∧ b.1.looseBVarsBounded 0 = true := by
      intro k b hb
      by_cases hk : k < pfDoms.length
      · rw [List.getElem?_append_left (by simp [hfvs_len, hk]), List.getElem?_map] at hb
        cases hq : fvs[k]? with
        | none => rw [hq] at hb; cases hb
        | some fv =>
          rw [hq] at hb; simp only [Option.map_some, Option.some.injEq] at hb; subst hb
          obtain ⟨dom, hq', hfv', hlb'⟩ := hfvs_all k hk
          rw [Option.some.inj (hq.symm.trans hq')]; exact ⟨hfv', hlb'⟩
      · rw [List.getElem?_append_right (by simp [hfvs_len]; omega)] at hb
        simp only [List.length_map, hfvs_len] at hb
        have hok := hihs_ok (k - pfDoms.length) b hb
        rwa [show d + x.nF + (k - pfDoms.length) = d + k by omega] at hok
    have hgetAppArgs_fv' : ∀ (t : KExpr) (n : Nat), t.fvarsBelow n → ∀ a ∈ t.getAppArgs, a.fvarsBelow n := by
      intro t n
      induction t with
      | app f0 a0 ihf _ =>
        intro ⟨hf, ha⟩ a hmem
        simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | rfl
        · exact ihf hf a h1
        · exact ha
      | _ => intro _ _ h; simp [Expr.getAppArgs] at h
    have hgetAppArgs_lb' : ∀ (t : KExpr), t.looseBVarsBounded 0 = true → ∀ a ∈ t.getAppArgs, a.looseBVarsBounded 0 = true := by
      intro t
      induction t with
      | app f0 a0 ihf _ =>
        intro h a hmem
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
        simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | rfl
        · exact ihf h.1 a h1
        · exact h.2
      | _ => intro _ _ h; simp [Expr.getAppArgs] at h
    have hmkAppN_fv' : ∀ (hd : KExpr) (args : List KExpr) (n : Nat),
        hd.fvarsBelow n → (∀ a ∈ args, a.fvarsBelow n) → (Expr.mkAppN hd args).fvarsBelow n := by
      intro hd args n
      induction args generalizing hd with
      | nil => intro h _; exact h
      | cons a rest ih =>
        intro hhd hargs
        exact ih (.app hd a) ⟨hhd, hargs a (List.mem_cons_self ..)⟩
          (fun y hy => hargs y (List.mem_cons_of_mem _ hy))
    have hmkAppN_lb' : ∀ (hd : KExpr) (args : List KExpr),
        hd.looseBVarsBounded 0 = true → (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
        (Expr.mkAppN hd args).looseBVarsBounded 0 = true := by
      intro hd args
      induction args generalizing hd with
      | nil => intro h _; exact h
      | cons a rest ih =>
        intro hhd hargs
        exact ih (.app hd a) (by simp [Expr.looseBVarsBounded, hhd, hargs a (List.mem_cons_self ..)])
          (fun y hy => hargs y (List.mem_cons_of_mem _ hy))
    have hconcl_fv : concl.fvarsBelow (d + (fvs.map g.binder ++ ihs).length) := by
      simp only [List.length_append, List.length_map, hfvs_len, hihs_len]
      refine hmkAppN_fv' _ _ _ (by rw [hA.motVar_eq hc]; simp [Expr.fvarsBelow]; omega) fun a ha => ?_
      rcases List.mem_append.mp ha with h1 | h2
      · exact hgetAppArgs_fv' res _ (Expr.fvarsBelow_mono (by omega) hres_fv) a (List.mem_of_mem_drop h1)
      · rw [List.mem_singleton.mp h2]
        refine hmkAppN_fv' _ _ _ trivial fun u hu => ?_
        rcases List.mem_append.mp hu with u1 | u2
        · exact Expr.fvarsBelow_mono (by omega) (hds_ok u u1).2
        · obtain ⟨i', hi'⟩ := List.getElem?_of_mem u2
          have hi'_lt : i' < pfDoms.length := by have := (List.getElem?_eq_some_iff.mp hi').1; omega
          obtain ⟨ty, rfl⟩ := hfvs_fvar_only i' u hi'
          simp only [Expr.fvarsBelow]; omega
    have hconcl_lb : concl.looseBVarsBounded 0 = true := by
      refine hmkAppN_lb' _ _ (by rw [hA.motVar_eq hc]; rfl) fun a ha => ?_
      rcases List.mem_append.mp ha with h1 | h2
      · exact hgetAppArgs_lb' res hres_lb a (List.mem_of_mem_drop h1)
      · rw [List.mem_singleton.mp h2]
        refine hmkAppN_lb' _ _ rfl fun u hu => ?_
        rcases List.mem_append.mp hu with u1 | u2
        · exact (hds_ok u u1).1
        · exact hfvs_lb u u2
    refine ⟨mnty, hmnty_eq,
      closeTelescope_fvarsBelow d (fvs.map g.binder ++ ihs) concl (fun k b hb => (hbind_ok k b hb).1) hconcl_fv,
      closeTelescope_looseBVarsBounded_at d (fvs.map g.binder ++ ihs) concl (fun k b hb => (hbind_ok k b hb).2) hconcl_lb,
      ?_⟩
    -- Compute `mnty.abstractRange 0 d 0`
    have hbm_eq : g.bm = bmeta (invPosLevel lpsR (elimLevel off)) := by
      rw [← hA.g_elim]; rfl
    have hct_ab := closeTelescope_uniform_abstractRange_bs d (invPosLevel lpsR (elimLevel off))
      (fvs.map g.binder ++ ihs) concl
      (fun b hb => by
        rcases List.mem_append.mp hb with h1 | h2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; exact hbm_eq
        · exact (hihs_bm b h2).trans hbm_eq)
    rw [hct_ab, ← hmin, invPosOf_wrapForalls, invPosOf_wrapForalls, ← wrapForalls_append]
    congr 1
    · -- Conclusion `concl.abstractRange 0 (d + pfDoms.length + ri.length) 0`
      simp only [List.length_append, List.length_map, hfvs_len, hihs_len]
      rw [show d + (pfDoms.length + ri.length) = d + pfDoms.length + ri.length by omega]
      rw [abstractRange_mkAppN, List.map_append, List.map_singleton, Ix.Kernel.mkAppN_append_eq, Expr.mkAppN]
      simp only [appSpine_eq_mkAppN, fieldBVars, ctorAppParams, appBVarsDec, specParamsLifted]
      change Expr.app (Expr.mkAppN _ _) _ =
        Expr.app (invPosOf lpsR (Expr.mkAppN _ _)) (invPosOf lpsR (Expr.mkAppN _ _))
      rw [invPosOf_mkAppN, invPosOf_mkAppN]
      congr 1
      · congr 1
        · rw [hA.motVar_eq hc, Expr.abstractRange]
          have hin : 0 ≤ nP + c ∧ nP + c < 0 + (d + pfDoms.length + ri.length) := by omega
          simp only [hin, and_self, ↓reduceIte, invPosOf, Expr.instantiateLevelParams]
          exact congrArg Expr.bvar (by omega)
        · -- `res.getAppArgs.drop nPc` abstracted at `0 ..< d + pfDoms.length + ri.length`
          have hres_ab2 : res.abstractRange 0 (d + pfDoms.length + ri.length) 0 =
              (invPosOf lpsR (pfRet.liftLooseBVars below pfDoms.length)).liftLooseBVars ri.length 0 := by
            have h1 := abstractRange_liftLooseBVars (d := d + pfDoms.length) (m := ri.length) 0 res hres_lb hres_fv
            rw [← hres_ab, Nat.zero_add, ← invPosOf_liftLooseBVars] at h1
            exact h1
          have hab_args : ∀ (t : KExpr) (m : Nat),
              (t.abstractRange 0 m 0).getAppArgs = t.getAppArgs.map (·.abstractRange 0 m 0) := by
            intro t m
            induction t with
            | app f0 a0 ihf _ =>
              simp only [Expr.abstractRange, Expr.getAppArgs, List.map_append, List.map_singleton, ihf]
            | fvar idx ty => simp only [Expr.abstractRange]; split <;> rfl
            | _ => rfl
          rw [List.map_drop, ← hab_args, hres_ab2, hE.nPc_eq, ← hnp']
          have hgetAppArgs_lift : ∀ (t : KExpr) (s cut : Nat),
              (t.liftLooseBVars s cut).getAppArgs = t.getAppArgs.map (·.liftLooseBVars s cut) := by
            intro t s cut
            induction t with
            | app f0 a0 ihf _ =>
              simp only [Expr.liftLooseBVars, Expr.getAppArgs, List.map_append, List.map_singleton, ihf]
            | bvar i => simp only [Expr.liftLooseBVars]; split <;> rfl
            | _ => rfl
          rw [hgetAppArgs_lift, ← List.map_drop, invPosOf_getAppArgs, ← List.map_drop,
            List.map_map, List.map_map]
          apply List.map_congr_left
          intro a _; simp [invPosOf_liftLooseBVars]
      · -- `ctorApp`: `(Expr.mkAppN (.const x.cv.name ci.lvls) (ci.ds ++ fvs)).abstractRange 0 (d + pfDoms.length + ri.length) 0`
        rw [abstractRange_mkAppN, List.map_append, Ix.Kernel.mkAppN_append_eq]
        have hds_ab_now := hA.entry_ds_abstractRange_at hc (d := d + pfDoms.length + ri.length) (by omega)
        have hfvs_ab_now : fvs.map (·.abstractRange 0 (d + pfDoms.length + ri.length) 0) =
            (List.range pfDoms.length).map fun i => .bvar (pfDoms.length + ri.length - 1 - i) := by
          apply List.ext_getElem
          · simp [hfvs_len]
          · intro i h1 h2
            simp only [List.length_map, hfvs_len] at h1
            obtain ⟨ty, hty⟩ := hfvs_fvar_only i (fvs[i]'(by omega)) (List.getElem?_eq_getElem (by omega))
            simp only [List.getElem_map, List.getElem_range, hty, Expr.abstractRange]
            have hin : 0 ≤ d + i ∧ d + i < 0 + (d + pfDoms.length + ri.length) := by omega
            simp only [hin, and_self, ↓reduceIte]
            exact congrArg Expr.bvar (by omega)
        rw [hds_ab_now, hfvs_ab_now]
        cases haux : hE.ek.aux with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, invPosOf_mkAppN, Expr.abstractRange,
            hx_name, hE.lvls_eq]
          congr 1
          · congr 1
            apply List.ext_getElem <;> simp [invPosOf, Expr.instantiateLevelParams]
          · apply List.ext_getElem <;> simp [invPosOf, Expr.instantiateLevelParams]
        | true =>
          simp only [↓reduceIte, invPosOf_mkAppN, Expr.abstractRange, hx_name, hE.lvls_eq,
            show d + (pfDoms.length + ri.length) - nP = d + pfDoms.length + ri.length - nP by omega]
          congr 1
          apply List.ext_getElem <;> simp [invPosOf, Expr.instantiateLevelParams]
    · -- Binder domains: `fvs` domains ++ `ihs` domains = `liftIndices pfDoms below ++ ihList`
      rw [List.zipIdx_append, List.map_append, List.length_map, hfvs_len]
      congr 1
      · -- `fvs` domains = `(liftIndices pfDoms below).map (invPosOf lpsR)`
        have hfvs_doms : ((fvs.map g.binder).zipIdx.map fun p => p.1.1.abstractRange 0 (d + p.2) 0) =
            (fvs.zipIdx.map fun p => p.1.fvarTypeD.abstractRange 0 (d + p.2) 0) := by
          have hgo : ∀ (k : Nat) (l : List KExpr),
              ((l.map g.binder).zipIdx k).map (fun p => p.1.1.abstractRange 0 (d + p.2) 0) =
              (l.zipIdx k).map (fun p => p.1.fvarTypeD.abstractRange 0 (d + p.2) 0) := by
            intro k l
            induction l generalizing k with
            | nil => rfl
            | cons hd tl ih => simp only [List.map_cons, List.zipIdx_cons, ClassGen.binder, ih (k + 1)]
          exact hgo 0 fvs
        rw [hfvs_doms, ← hdoms_op, ← hbs_op_eq, invPosOf_liftIndices, liftIndices, ← hdoms_a]
        have hgo : ∀ (k : Nat) (l : List (KExpr × BinderMeta)),
            ((l.map (fun p => (invPosOf lpsR p.1,
              { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw }))).zipIdx k).map
              (fun p => p.1.1.liftLooseBVars below (0 + p.2)) =
            (((l.map Prod.fst).map (invPosOf lpsR)).zipIdx k).map
              (fun p => p.1.liftLooseBVars below p.2) := by
          intro k l
          induction l generalizing k with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.map_cons, List.zipIdx_cons]
            congr 1
            · rw [Nat.zero_add]
            · exact ih (k + 1)
        simpa [List.map_map, Function.comp_def] using hgo 0 bs_a
      · -- `ihs` domains = `ihList.map (invPosOf lpsR)`
        have hshift : (ihs.zipIdx (0 + pfDoms.length)).map (fun p => p.1.1.abstractRange 0 (d + p.2) 0) =
            (ihs.zipIdx 0).map (fun p => p.1.1.abstractRange 0 (d + x.nF + p.2) 0) := by
          have hgo : ∀ (k : Nat) (l : List (KExpr × BinderMeta)),
              (l.zipIdx (k + pfDoms.length)).map (fun p => p.1.1.abstractRange 0 (d + p.2) 0) =
              (l.zipIdx k).map (fun p => p.1.1.abstractRange 0 (d + x.nF + p.2) 0) := by
            intro k l
            induction l generalizing k with
            | nil => rfl
            | cons hd tl ih =>
              simp only [List.zipIdx_cons, List.map_cons]
              congr 1
              · rw [show d + (k + pfDoms.length) = d + x.nF + k by omega]
              · have hrec := ih (k + 1)
                rwa [show k + 1 + pfDoms.length = k + pfDoms.length + 1 by omega] at hrec
          simpa [Nat.zero_add] using hgo 0 ihs
        rw [hshift, hihs_ab]

/-- Exact `ClassGen.prefixBinders` correspondence: `g.prefixBinders` succeeds and yields `pre`
whose abstracted domains are literally `(paramDoms ++ motDoms ++ minDoms).map (invPosOf lpsR)`. -/
theorem FlatClassGenAligned.prefixBinders_eq {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g)
    {e0 : FlatEntry} {prim : IndData} {paramDoms motDoms minDoms : List KExpr} {rest0 : KExpr}
    (he0 : flat[0]? = some e0) (hprim : V.ind e0.addr = some (some prim))
    (hcolP : collectDoms V f nP (exprInstLevels ((List.range prim.nl).map fun i => Level.param (off + i)) prim.ty) =
      some (paramDoms, rest0))
    (hmot : allMotives V f (elimLevel off) nP flat 0 = some motDoms)
    (hmin : allMinors V f flat fop nP flat.length nP (elimLevel off) flat 0 0 = some minDoms) :
    ∃ pre, g.prefixBinders = some pre ∧
      pre.length = nP + flat.length + minDoms.length ∧
      (∀ bm ∈ pre, bm.2 = g.bm) ∧
      (∀ (p : Nat) (b : KExpr × BinderMeta), pre[p]? = some b →
        b.1.fvarsBelow p ∧ b.1.looseBVarsBounded 0 = true) ∧
      pre.zipIdx.map (fun p => p.1.1.abstractRange 0 p.2 0) =
        (paramDoms ++ motDoms ++ minDoms).map (invPosOf lpsR) := by
  obtain ⟨hpd_len, hpd_at⟩ := hA.prim_paramDoms e0 prim _ paramDoms rest0 he0 hprim rfl hcolP
  obtain ⟨hmot_len, hmot_spec⟩ := allMotives_spec flat 0 hmot
  have hct_ind : ∀ (i : Nat) (ei : FlatEntry) (cs : List (ClassCtor .anon)),
      flat[i]? = some ei → g.ctors[i]? = some cs →
      ∃ indD, V.ind ei.addr = some (some indD) ∧ indD.nctors = cs.length := by
    intro i ei cs hei hcs
    have hi : i < flat.length := (List.getElem?_eq_some_iff.mp hei).1
    have hE := hA.entry i hi
    have hei_eq : ei = hE.ek := Option.some.inj (hei.symm.trans hE.ek_at)
    have hcs_eq : cs = hE.cs := Option.some.inj (hcs.symm.trans hE.ctors_at)
    subst hei_eq hcs_eq
    exact ⟨hE.indD, hE.ind_at, hE.ctors_len.symm⟩
  obtain ⟨hmin_len, hmin_spec⟩ := allMinors_spec flat g.ctors 0 0 hA.g_ctors_len hct_ind hmin
  have hslots_len : g.slots.length = flat.length + minDoms.length := by
    rw [hA.g_slots_eq, buildFlatSlots_length, hA.g_cls_len, hmin_len]
  -- Evaluate each slot `s < g.slots.length`
  have hslot_each : ∀ s (hs : s < g.slots.length),
      ∃ dom dom_db,
        (motDoms ++ minDoms)[s]? = some dom_db ∧
        (let d := g.nP + s
         match g.slots.getD s default with
         | .motive _ =>
           let c := ((List.range s).filter fun s' =>
             match g.slots.getD s' default with | .motive _ => true | _ => false).length
           (g.motiveTy c d).map (·, g.bm)
         | .minor c C _ =>
           (g.ctors.getD c []).find? (·.cv.name == C) |>.bind fun x =>
             (g.minorTy c x d).map (·, g.bm)) = some (dom, g.bm) ∧
        dom.fvarsBelow (nP + s) ∧
        dom.looseBVarsBounded 0 = true ∧
        dom.abstractRange 0 (nP + s) 0 = invPosOf lpsR dom_db := by
    intro s hs
    by_cases hlt : s < flat.length
    · -- Motive slot `s`
      let hE := hA.entry s hlt
      have hsl_s : g.slots.getD s default = .motive ⟨hE.ci.ind, hE.ci.lvls, hE.ci.ds⟩ := by
        rw [List.getD_eq_getElem?_getD, hA.g_slots_eq, buildFlatSlots_getElem?_motive hE.ci_at]
        exact Option.getD_some
      have hcnt : ((List.range s).filter fun s' =>
          match g.slots.getD s' default with | .motive _ => true | _ => false).length = s := by
        have hfilt : (List.range s).filter (fun s' =>
            match g.slots.getD s' default with | .motive _ => true | _ => false) = List.range s := by
          apply List.filter_eq_self.mpr
          intro s' hs'
          have hs'_lt : s' < flat.length := Nat.lt_trans (List.mem_range.mp hs') hlt
          let hE' := hA.entry s' hs'_lt
          rw [List.getD_eq_getElem?_getD, hA.g_slots_eq, buildFlatSlots_getElem?_motive hE'.ci_at]
          rfl
        rw [hfilt, List.length_range]
      obtain ⟨indD', mt, hind', hmt', hmot_at⟩ := hmot_spec s hE.ek hE.ek_at
      have hind_eq : indD' = hE.indD :=
        Option.some.inj (Option.some.inj (hind'.symm.trans hE.ind_at))
      subst hind_eq
      obtain ⟨mty, hmty, hfv, hlb, hab⟩ := hA.motiveTy_eq hlt hmt'
      refine ⟨mty, mt.liftLooseBVars s 0, ?_, ?_, hfv, hlb, hab⟩
      · rw [List.getElem?_append_left (by omega)]
        simpa using hmot_at
      · rw [hA.g_nP, hsl_s]; dsimp only
        rw [hcnt, hmty]; rfl
    · -- Minor slot `s = flat.length + idx`
      have hs_ge : g.cls.length ≤ s := by rw [hA.g_cls_len]; omega
      have hs_lt_m : s - flat.length < (minorSlotsOf g.ctors).length := by
        rw [minorSlotsOf_length]; omega
      have hsl_at : (minorSlotsOf g.ctors)[s - flat.length]? =
          some ((minorSlotsOf g.ctors)[s - flat.length]'hs_lt_m) := List.getElem?_eq_getElem hs_lt_m
      obtain ⟨c, j, cs, x, hcs, hj, hidx, hmin_sl⟩ :=
        minorSlotsOf_getElem?_inv 0 g.ctors (s - flat.length) _ hsl_at
      simp only [Nat.zero_add] at hmin_sl
      have hc_lt : c < flat.length := by
        have := (List.getElem?_eq_some_iff.mp hcs).1; rw [hA.g_ctors_len] at this; exact this
      let hE := hA.entry c hc_lt
      have hcs_eq : cs = hE.cs := Option.some.inj (hcs.symm.trans hE.ctors_at); subst hcs_eq
      have hj_lt : j < hE.cs.length := (List.getElem?_eq_some_iff.mp hj).1
      have hsl_s : g.slots.getD s default = .minor c x.cv.name (ctorIhs x) := by
        rw [List.getD_eq_getElem?_getD, hA.g_slots_eq, buildFlatSlots,
          List.getElem?_append_right (by simp [motiveSlotsOf_length, hA.g_cls_len]; omega)]
        simp only [motiveSlotsOf_length, hA.g_cls_len, hsl_at, Option.getD_some, hmin_sl]
      have hfind_x : (g.ctors.getD c []).find? (·.cv.name == x.cv.name) = some x := by
        rw [List.getD_eq_getElem?_getD, hE.ctors_at]; simp only [Option.getD_some]
        cases hres : hE.cs.find? (·.cv.name == x.cv.name) with
        | none =>
          exfalso
          have hmem : x ∈ hE.cs := List.mem_of_getElem? hj
          have h := List.find?_eq_none.mp hres x hmem
          simp at h
        | some x' =>
          have hname_eq : x'.cv.name = x.cv.name :=
            beq_iff_eq.mp (List.find?_some (p := fun y : ClassCtor .anon => y.cv.name == x.cv.name) hres)
          obtain ⟨j', hj'⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some hres)
          have hj'_lt : j' < hE.cs.length := (List.getElem?_eq_some_iff.mp hj').1
          have hx_eq : hE.cs[j]'hj_lt = x := Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hj)
          have hx'_eq : hE.cs[j']'hj'_lt = x' := Option.some.inj ((List.getElem?_eq_getElem hj'_lt).symm.trans hj')
          have hjeq : j' = j := by
            have hget : (hE.cs.map (·.cv.name))[j']'(by simpa using hj'_lt) =
                (hE.cs.map (·.cv.name))[j]'(by simpa using hj_lt) := by
              simp only [List.getElem_map, hx_eq, hx'_eq]; exact hname_eq
            exact (List.Nodup.getElem_inj_iff hE.ctors_nodup).mp hget
          subst hjeq
          have : x' = x := hx'_eq.symm.trans hx_eq
          rw [this]
      obtain ⟨indD', cty, np, m, hind', hctor', hmin_at, hmd_at⟩ :=
        hmin_spec c j hE.ek hE.cs hE.ek_at hE.ctors_at hj_lt
      have hind_eq : indD' = hE.indD :=
        Option.some.inj (Option.some.inj (hind'.symm.trans hE.ind_at))
      subst hind_eq
      set prev := ((g.ctors.take c).map List.length).sum + j
      have hs_eq_prev : nP + s = nP + flat.length + prev := by omega
      obtain ⟨mnty, hmnty, hfv, hlb, hab⟩ := hA.minorTy_eq (prev := prev) hc_lt hE.ctors_at hj hctor'
        (by simpa [prev] using hmin_at)
      refine ⟨mnty, m, ?_, ?_, hs_eq_prev ▸ hfv, hlb, hs_eq_prev ▸ hab⟩
      · rw [List.getElem?_append_right (by omega), hmot_len, hidx]; exact hmd_at
      · rw [hA.g_nP, hsl_s]; dsimp only
        rw [hfind_x, Option.bind_some, hs_eq_prev, hmnty]; rfl
  -- Collect all `slotBs` via prefix induction
  have hbuild_slots : ∀ k (hk : k ≤ g.slots.length),
      ∃ slotBs : List (KExpr × BinderMeta),
        ((List.range k).mapM fun s => do
          let d := g.nP + s
          match g.slots.getD s default with
          | .motive _ =>
            let c := ((List.range s).filter fun s' =>
              match g.slots.getD s' default with | .motive _ => true | _ => false).length
            pure ((← g.motiveTy c d), g.bm)
          | .minor c C _ =>
            let x ← (g.ctors.getD c []).find? (·.cv.name == C)
            pure ((← g.minorTy c x d), g.bm)) = some slotBs ∧
        slotBs.length = k ∧
        (∀ bm ∈ slotBs, bm.2 = g.bm) ∧
        (∀ (s : Nat) (b : KExpr × BinderMeta), slotBs[s]? = some b →
          b.1.fvarsBelow (nP + s) ∧ b.1.looseBVarsBounded 0 = true) ∧
        slotBs.zipIdx.map (fun p => p.1.1.abstractRange 0 (nP + p.2) 0) =
          ((motDoms ++ minDoms).take k).map (invPosOf lpsR) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], rfl, rfl, by simp, by simp, rfl⟩
    | succ k' ihk =>
      intro hk
      obtain ⟨sbs', hmap', hlen', hbm', hok', hab'⟩ := ihk (by omega)
      obtain ⟨dom, dom_db, hdb_at, heval, hfv, hlb, hab⟩ := hslot_each k' (by omega)
      refine ⟨sbs' ++ [(dom, g.bm)], ?_, by simp [hlen'], ?_, ?_, ?_⟩
      · rw [List.range_succ, List.mapM_append, hmap', List.mapM_cons]
        have heval' : (do
          let d := g.nP + k'
          match g.slots.getD k' default with
          | .motive _ =>
            let c := ((List.range k').filter fun s' =>
              match g.slots.getD s' default with | .motive _ => true | _ => false).length
            pure ((← g.motiveTy c d), g.bm)
          | .minor c C _ =>
            let x ← (g.ctors.getD c []).find? (·.cv.name == C)
            pure ((← g.minorTy c x d), g.bm)) = some (dom, g.bm) := by
          cases hsl : g.slots.getD k' default with
          | motive _ =>
            rw [hsl] at heval; dsimp only at heval ⊢
            cases hm : g.motiveTy _ (g.nP + k') with
            | none => rw [hm] at heval; cases heval
            | some v =>
              rw [hm] at heval
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heval
              simp only [Bind.bind, Option.bind, Pure.pure, hm, heval.1]
          | minor c C _ =>
            rw [hsl] at heval; dsimp only at heval ⊢
            cases hf : (g.ctors.getD c []).find? (·.cv.name == C) with
            | none => rw [hf] at heval; cases heval
            | some x =>
              rw [hf, Option.bind_some] at heval
              cases hm : g.minorTy c x (g.nP + k') with
              | none => rw [hm] at heval; cases heval
              | some v =>
              rw [hm] at heval
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heval
              simp only [Bind.bind, Option.bind, Pure.pure, hm, heval.1]
        rw [heval']; rfl
      · intro bm hbm
        rcases List.mem_append.mp hbm with h1 | h2
        · exact hbm' bm h1
        · rw [List.mem_singleton.mp h2]
      · intro s b hs
        by_cases hlt : s < k'
        · rw [List.getElem?_append_left (by omega)] at hs; exact hok' s b hs
        · rw [List.getElem?_append_right (by omega)] at hs
          have hs_eq : s = k' := by
            have := (List.getElem?_eq_some_iff.mp hs).1; simp [hlen'] at this; omega
          subst hs_eq
          simp only [hlen', Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hs
          subst hs; exact ⟨hfv, hlb⟩
      · rw [List.zipIdx_append, List.map_append, hab', hlen', List.zipIdx_singleton,
          List.map_singleton, Nat.zero_add, hab]
        have hk'_mm : k' < (motDoms ++ minDoms).length := by simp [hmot_len]; omega
        have hdb_eq : (motDoms ++ minDoms)[k']'hk'_mm = dom_db :=
          Option.some.inj ((List.getElem?_eq_getElem hk'_mm).symm.trans hdb_at)
        rw [List.take_succ_eq_append_getElem hk'_mm, List.map_append, List.map_singleton, hdb_eq]
  obtain ⟨slotBs, hmap_slots, hsbs_len, hsbs_bm, hsbs_ok, hsbs_ab⟩ :=
    hbuild_slots g.slots.length (Nat.le_refl _)
  rw [List.take_of_length_le (by simp [hmot_len, hslots_len])] at hsbs_ab
  set pre := g.params.map g.binder ++ slotBs
  refine ⟨pre, ?_, by simp [pre, hA.g_params_len, hsbs_len, hslots_len, Nat.add_assoc], ?_, ?_, ?_⟩
  · unfold ClassGen.prefixBinders
    simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
    simp only [Bind.bind, Pure.pure] at hmap_slots
    refine ⟨slotBs, ?_, rfl⟩
    rw [← hmap_slots]
    have hmapM_congr : ∀ {α β : Type} (l : List α) (f₁ f₂ : α → Option β),
        (∀ a ∈ l, f₁ a = f₂ a) → l.mapM f₁ = l.mapM f₂ := by
      intro α β l f₁ f₂ h
      induction l with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.mapM_cons, h a (List.mem_cons_self ..),
          ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    apply hmapM_congr
    intro s hs
    have hs_lt : s < g.slots.length := List.mem_range.mp hs
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs_lt, Option.getD_some]
    cases g.slots[s]'hs_lt with
    | motive _ =>
      dsimp only
      have hfil_congr : ∀ (l : List Nat) (p₁ p₂ : Nat → Bool),
          (∀ a ∈ l, p₁ a = p₂ a) → l.filter p₁ = l.filter p₂ := by
        intro l p₁ p₂ h
        induction l with
        | nil => rfl
        | cons a rest ih =>
          simp only [List.filter_cons, h a (List.mem_cons_self ..),
            ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
      congr 1
      congr 1
      congr 1
      apply hfil_congr
      intro s' hs'
      have hs'_lt : s' < g.slots.length := Nat.lt_trans (List.mem_range.mp hs') hs_lt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs'_lt, Option.getD_some]
      cases g.slots[s']'hs'_lt <;> rfl
    | minor c C _ => rfl
  · intro bm hbm
    rcases List.mem_append.mp hbm with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
    · exact hsbs_bm bm h2
  · intro p b hp
    by_cases hlt : p < nP
    · rw [List.getElem?_append_left (by simp [hA.g_params_len, hlt]), List.getElem?_map] at hp
      obtain ⟨dom, hpar, hfv, hlb⟩ := hA.g_params_fvar p hlt
      rw [hpar] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
      exact ⟨hfv, hlb⟩
    · rw [List.getElem?_append_right (by simp [hA.g_params_len]; omega)] at hp
      simp only [List.length_map, hA.g_params_len] at hp
      have hok := hsbs_ok (p - nP) b hp
      rwa [show nP + (p - nP) = p by omega] at hok
  · rw [List.zipIdx_append, List.map_append, List.length_map, hA.g_params_len, List.append_assoc,
      List.map_append]
    congr 1
    · -- Parameter domains match `paramDoms.map (invPosOf lpsR)`
      apply List.ext_getElem
      · simp [hA.g_params_len, hpd_len]
      · intro p h1 h2
        simp only [List.length_map, List.length_zipIdx, hA.g_params_len] at h1
        obtain ⟨d, v, hd_at, hv_at, hv_ab⟩ := hpd_at p h1
        have hd_eq : paramDoms[p]'(by omega) = d :=
          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hd_at)
        have hv_eq : g.params[p]'(by rw [hA.g_params_len]; exact h1) = v :=
          Option.some.inj ((List.getElem?_eq_getElem (by rw [hA.g_params_len]; exact h1)).symm.trans hv_at)
        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hv_eq, hd_eq, ClassGen.binder]
        exact hv_ab
    · -- Slot domains match `(motDoms ++ minDoms).map (invPosOf lpsR)`
      have hshift : (slotBs.zipIdx (0 + nP)).map (fun p => p.1.1.abstractRange 0 p.2 0) =
          (slotBs.zipIdx 0).map (fun p => p.1.1.abstractRange 0 (nP + p.2) 0) := by
        have hgo : ∀ (k : Nat) (l : List (KExpr × BinderMeta)),
            (l.zipIdx (k + nP)).map (fun p => p.1.1.abstractRange 0 p.2 0) =
            (l.zipIdx k).map (fun p => p.1.1.abstractRange 0 (nP + p.2) 0) := by
          intro k l
          induction l generalizing k with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.zipIdx_cons, List.map_cons]
            congr 1
            · rw [show k + nP = nP + k by omega]
            · have hrec := ih (k + 1)
              rwa [show k + 1 + nP = k + nP + 1 by omega] at hrec
        simpa [Nat.zero_add] using hgo 0 slotBs
      rw [hshift, hsbs_ab]

/-- **Headline exact recursor-type correspondence**: when `g` is aligned to `flat` with
`g.prefixBinders = some g.pre`, `recTypeAt V f flat off nP k = some Rty` implies
`classGenRecTy g k = some (invPosOf lpsR Rty)` (literal syntactic equality `=`). -/
private theorem abstract1_fvarsBelow (d c : Nat) (e : Expr md)
    (hfv : e.fvarsBelow (d + 1)) : (e.abstract1 d c).fvarsBelow d := by
  induction e generalizing c with
  | bvar _ | sort _ | const _ _ | lit _ => trivial
  | fvar idx ty _ =>
    simp only [Expr.fvarsBelow] at hfv
    simp only [Expr.abstract1]
    by_cases heq : idx = d
    · simp [heq, Expr.fvarsBelow]
    · simp only [heq, ↓reduceIte, Expr.fvarsBelow]; omega
  | app f0 a0 ihf iha => exact ⟨ihf c hfv.1, iha c hfv.2⟩
  | lam t0 b0 _ iht ihb | forallE t0 b0 _ iht ihb => exact ⟨iht c hfv.1, ihb (c + 1) hfv.2⟩
  | letE t0 v0 b0 _ iht ihv ihb => exact ⟨iht c hfv.1, ihv c hfv.2.1, ihb (c + 1) hfv.2.2⟩
  | proj _ _ e0 ihe => exact ihe c hfv

private theorem closeLams_fvarsBelow_at :
    ∀ (d : Nat) (bs : List (Expr md × BinderMeta)) (body : Expr md),
      (∀ i (p : Expr md × BinderMeta), bs[i]? = some p → p.1.fvarsBelow (d + i)) →
      body.fvarsBelow (d + bs.length) →
      (closeLams bs d body).fvarsBelow d
  | d, [], body, _, hb => by simpa [closeLams] using hb
  | d, b :: rest, body, hbs, hb => by
    simp only [closeLams, Expr.fvarsBelow]
    refine ⟨by simpa using hbs 0 b rfl, ?_⟩
    have ih := closeLams_fvarsBelow_at (d + 1) rest body
      (fun i p hp => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hbs (i + 1) p hp)
      (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hb)
    exact abstract1_fvarsBelow d 0 _ ih

private theorem abstract1_looseBVarsBounded (d c : Nat) (e : Expr md)
    (hlb : e.looseBVarsBounded c = true) :
    (e.abstract1 d c).looseBVarsBounded (c + 1) = true := by
  induction e generalizing c with
  | bvar j =>
    simp only [Expr.abstract1, Expr.looseBVarsBounded, decide_eq_true_eq] at hlb ⊢; omega
  | fvar idx ty _ =>
    simp only [Expr.abstract1]
    by_cases heq : idx = d
    · simp [heq, Expr.looseBVarsBounded]
    · simp [heq, Expr.looseBVarsBounded]
  | sort _ | const _ _ | lit _ => rfl
  | app f0 a0 ihf iha =>
    simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true] at hlb ⊢
    exact ⟨ihf c hlb.1, iha c hlb.2⟩
  | lam t0 b0 _ iht ihb | forallE t0 b0 _ iht ihb =>
    simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true] at hlb ⊢
    exact ⟨iht c hlb.1, ihb (c + 1) hlb.2⟩
  | letE t0 v0 b0 _ iht ihv ihb =>
    simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true] at hlb ⊢
    exact ⟨⟨iht c hlb.1.1, ihv c hlb.1.2⟩, ihb (c + 1) hlb.2⟩
  | proj _ _ e0 ihe => exact ihe c hlb

private theorem closeLams_looseBVarsBounded_at :
    ∀ (d : Nat) (bs : List (Expr md × BinderMeta)) (body : Expr md),
      (∀ p ∈ bs, p.1.looseBVarsBounded 0 = true) →
      body.looseBVarsBounded 0 = true →
      (closeLams bs d body).looseBVarsBounded 0 = true
  | _, [], body, _, hb => hb
  | d, b :: rest, body, hbs, hb => by
    simp only [closeLams, Expr.looseBVarsBounded, Bool.and_eq_true]
    refine ⟨hbs b (List.mem_cons_self ..), ?_⟩
    have ih := closeLams_looseBVarsBounded_at (d + 1) rest body (fun p hp => hbs p (List.mem_cons_of_mem _ hp)) hb
    have h1 := abstract1_looseBVarsBounded d 0 (closeLams rest (d + 1) body) ih
    simpa using h1

private theorem fvarsBelow_mkAppN_mrs {d : Nat} {f : Expr md} {args : List (Expr md)}
    (hf : f.fvarsBelow d) (ha : ∀ a ∈ args, a.fvarsBelow d) :
    (Expr.mkAppN f args).fvarsBelow d := by
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    exact ih ⟨hf, ha a (List.mem_cons_self ..)⟩ (fun x hx => ha x (List.mem_cons_of_mem _ hx))

private theorem looseBVarsBounded_mkAppN_mrs {k : Nat} {f : Expr md} {args : List (Expr md)}
    (hf : f.looseBVarsBounded k = true) (ha : ∀ a ∈ args, a.looseBVarsBounded k = true) :
    (Expr.mkAppN f args).looseBVarsBounded k = true := by
  induction args generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    exact ih (by simp [Expr.looseBVarsBounded, hf, ha a (List.mem_cons_self ..)])
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))

private theorem fvarsBelow_getAppArgs_mrs {d : Nat} :
    ∀ {e : Expr md}, e.fvarsBelow d → ∀ a ∈ e.getAppArgs, a.fvarsBelow d
  | .app f a, h, x, hx => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact fvarsBelow_getAppArgs_mrs h.1 x hx
    · exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx | .letE _ _ _ _, _, _, hx
  | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

private theorem looseBVarsBounded_getAppArgs_mrs {k : Nat} :
    ∀ {e : Expr md}, e.looseBVarsBounded k = true → ∀ a ∈ e.getAppArgs, a.looseBVarsBounded k = true
  | .app f a, h, x, hx => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact looseBVarsBounded_getAppArgs_mrs h.1 x hx
    · exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx | .letE _ _ _ _, _, _, hx
  | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

theorem recTypeAt_eq_classGenRecTy {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g)
    (hg_pre : g.prefixBinders = some g.pre)
    {k : Nat} {Rty : KExpr} (hk : k < flat.length)
    (hRty : recTypeAt V f flat off nP k = some Rty) :
    classGenRecTy g k = some (invPosOf lpsR Rty) ∧
    (invPosOf lpsR Rty).hasFvar = false ∧
    (invPosOf lpsR Rty).looseBVarsBounded 0 = true := by
  unfold recTypeAt at hRty
  cases he0 : flat[0]? with
  | none => rw [he0] at hRty; cases hRty
  | some e0 =>
    let hE := hA.entry k hk
    rw [he0, hE.ek_at] at hRty; dsimp only at hRty
    cases hprim : V.ind e0.addr with
    | none => rw [hprim] at hRty; cases hRty
    | some opt0 =>
      cases opt0 with
      | none => rw [hprim] at hRty; cases hRty
      | some prim =>
        rw [hprim, hE.ind_at] at hRty; dsimp only at hRty
        cases hcolP : collectDoms V f nP
            (exprInstLevels ((List.range prim.nl).map fun i => Level.param (off + i)) prim.ty) with
        | none => rw [hcolP] at hRty; cases hRty
        | some pP =>
          rcases pP with ⟨paramDoms, rest0⟩
          rw [hcolP] at hRty; dsimp only at hRty
          cases hmot : allMotives V f (elimLevel off) nP flat 0 with
          | none => rw [hmot] at hRty; cases hRty
          | some motDoms =>
            rw [hmot, hA.fop_eq] at hRty; dsimp only at hRty
            cases hmin : allMinors V f flat fop nP flat.length nP (elimLevel off) flat 0 0 with
            | none => rw [hmin] at hRty; cases hRty
            | some minDoms =>
              rw [hmin] at hRty; dsimp only at hRty
              cases hpSelf : peelMotiveParams nP hE.ek.aux hE.ek.params hE.indD.np 0
                  (exprInstLevels hE.ek.levels hE.indD.ty) with
              | none => rw [hpSelf] at hRty; cases hRty
              | some selfAfter =>
                rw [hpSelf] at hRty; dsimp only at hRty
                cases hcolI : collectDoms V f hE.indD.ni selfAfter with
                | none => rw [hcolI] at hRty; cases hRty
                | some pI =>
                  rcases pI with ⟨idxRaw, restI⟩
                  rw [hcolI] at hRty; simp only [Option.some.injEq] at hRty
                  obtain ⟨pre, hpre_eq, hpre_len, hpre_bm, hpre_ok, hpre_ab⟩ :=
                    hA.prefixBinders_eq he0 hprim hcolP hmot hmin
                  have hpre_is : g.pre = pre := Option.some.inj (hg_pre.symm.trans hpre_eq)
                  set rP := pre.length
                  obtain ⟨ifs, maj, hmaj, hifs_len, hifs_all, hifs_doms, hmaj_fv, hmaj_lb, hmaj_ab⟩ :=
                    hA.major_eq hk (d := rP) (by omega) hpSelf hcolI
                  change ifs.length = hE.indD.ni at hifs_len
                  change ∀ q < hE.indD.ni, ∃ dom, ifs[q]? = some (.fvar (rP + q) dom) ∧
                    dom.fvarsBelow (rP + q) ∧ dom.looseBVarsBounded 0 = true at hifs_all
                  change maj.fvarsBelow (rP + hE.indD.ni) at hmaj_fv
                  change maj.looseBVarsBounded 0 = true at hmaj_lb
                  change maj.abstractRange 0 (rP + hE.indD.ni) 0 = _ at hmaj_ab
                  set t : KExpr := .fvar (rP + ifs.length) maj
                  set allBs := pre ++ ifs.map g.binder ++ [(maj, g.bm)]
                  have hall_len : allBs.length = rP + hE.indD.ni + 1 := by
                    simp [allBs, hifs_len, rP]; omega
                  have hct_eq : closeTelescope allBs 0 (Expr.mkAppN (g.motVar k) (ifs ++ [t])) =
                      invPosOf lpsR Rty := by
                    have hbm_eq : g.bm = bmeta (invPosLevel lpsR (elimLevel off)) := by
                      rw [← hA.g_elim]; rfl
                    have hall_bm : ∀ b ∈ allBs, b.2 = bmeta (invPosLevel lpsR (elimLevel off)) := by
                      intro b hb
                      rcases List.mem_append.mp hb with h12 | h3
                      · rcases List.mem_append.mp h12 with h1 | h2
                        · exact (hpre_bm b h1).trans hbm_eq
                        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; exact hbm_eq
                      · rw [List.mem_singleton.mp h3]; exact hbm_eq
                    have hct_ab := closeTelescope_uniform_abstractRange_bs 0 (invPosLevel lpsR (elimLevel off))
                      allBs (Expr.mkAppN (g.motVar k) (ifs ++ [t])) hall_bm
                    rw [abstractRange_zero] at hct_ab
                    rw [hct_ab, ← hRty]
                    simp only [invPosOf_wrapForalls, ← wrapForalls_append]
                    change wrapForalls _ _ _ =
                      wrapForalls (Expr.forallE (invPosOf lpsR (appBVarsDown _ hE.indD.ni))
                        (invPosOf lpsR (.app (conclIndices (.bvar _) hE.indD.ni) (.bvar 0)))
                        { pw := _ }) _ _
                    rw [invPosOf_bmeta]
                    have hwrap_snoc : ∀ (d0 bo0 : KExpr) (ds0 : List KExpr) (l0 : KLevel),
                        wrapForalls (.forallE d0 bo0 (bmeta l0)) ds0 l0 =
                          wrapForalls bo0 (ds0 ++ [d0]) l0 := by
                      intro d0 bo0 ds0 l0; rw [wrapForalls_append]; rfl
                    rw [hwrap_snoc]
                    congr 1
                    · rw [Nat.zero_add, hall_len, abstractRange_mkAppN, List.map_append,
                        List.map_singleton, Ix.Kernel.mkAppN_append_eq, Expr.mkAppN]
                      simp only [conclIndices, appSpine_eq_mkAppN]
                      change Expr.app (Expr.mkAppN _ _) _ =
                        Expr.app (invPosOf lpsR (Expr.mkAppN _ _)) (invPosOf lpsR (.bvar 0))
                      rw [invPosOf_mkAppN]
                      congr 1
                      · congr 1
                        · rw [hA.motVar_eq hk, Expr.abstractRange]
                          have hin : 0 ≤ nP + k ∧ nP + k < 0 + (rP + hE.indD.ni + 1) := by omega
                          simp only [hin, and_self, ↓reduceIte, invPosOf, Expr.instantiateLevelParams]
                          exact congrArg Expr.bvar (by omega)
                        · apply List.ext_getElem
                          · simp [hifs_len]
                          · intro q h1 h2
                            simp only [List.length_map, hifs_len] at h1
                            obtain ⟨dom, hq, _, _⟩ := hifs_all q h1
                            have hq_eq : ifs[q]'(by omega) = .fvar (rP + q) dom :=
                              Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hq)
                            simp only [List.getElem_map, List.getElem_range, hq_eq, Expr.abstractRange,
                              invPosOf, Expr.instantiateLevelParams]
                            have hin : 0 ≤ rP + q ∧ rP + q < 0 + (rP + hE.indD.ni + 1) := by omega
                            simp only [hin, and_self, ↓reduceIte]
                            exact congrArg Expr.bvar (by omega)
                      · simp only [t, hifs_len, Expr.abstractRange]
                        have hin : 0 ≤ rP + hE.indD.ni ∧ rP + hE.indD.ni < 0 + (rP + hE.indD.ni + 1) := by omega
                        simp only [hin, and_self, ↓reduceIte, invPosOf, Expr.instantiateLevelParams]
                        exact congrArg Expr.bvar (by omega)
                    · have hifs_shift : ((ifs.map g.binder).zipIdx rP).map (fun p => p.1.1.abstractRange 0 p.2 0) =
                          (ifs.zipIdx 0).map (fun p => p.1.fvarTypeD.abstractRange 0 (rP + p.2) 0) := by
                        have hgo : ∀ (m : Nat) (l : List KExpr),
                            ((l.map g.binder).zipIdx (rP + m)).map (fun p => p.1.1.abstractRange 0 p.2 0) =
                            (l.zipIdx m).map (fun p => p.1.fvarTypeD.abstractRange 0 (rP + p.2) 0) := by
                          intro m l
                          induction l generalizing m with
                          | nil => rfl
                          | cons hd tl ih =>
                            simp only [List.map_cons, List.zipIdx_cons, ClassGen.binder]
                            congr 1
                            have hrec := ih (m + 1)
                            rwa [show rP + (m + 1) = rP + m + 1 by omega] at hrec
                        simpa using hgo 0 ifs
                      simp only [allBs, List.zipIdx_append, List.map_append, List.zipIdx_singleton,
                        List.map_singleton, Nat.zero_add, List.length_append, List.length_map, hifs_len]
                      rw [List.map_append, List.map_append] at hpre_ab
                      rw [hpre_ab]
                      simp only [List.append_assoc]
                      congr 3
                      rw [hifs_shift, hifs_doms, show rP - nP = flat.length + minDoms.length by omega]
                      congr 1
                      simp only [List.cons.injEq, and_true]
                      rw [hmaj_ab, show rP - nP + hE.indD.ni = flat.length + minDoms.length + hE.indD.ni by omega,
                        show rP + hE.indD.ni - 1 = nP + flat.length + minDoms.length + hE.indD.ni - 1 by omega]
                  have hall_ok : ∀ i (p : KExpr × BinderMeta), allBs[i]? = some p → p.1.fvarsBelow i ∧ p.1.looseBVarsBounded 0 = true := by
                    intro i p hp
                    by_cases h1 : i < rP
                    · rw [List.getElem?_append_left (by simp [rP]; omega), List.getElem?_append_left h1] at hp
                      exact hpre_ok i p hp
                    · by_cases h2 : i < rP + hE.indD.ni
                      · rw [List.getElem?_append_left (by simp [rP, hifs_len]; omega),
                          List.getElem?_append_right (by omega), List.getElem?_map] at hp
                        obtain ⟨dom, hq, hfv, hlb⟩ := hifs_all (i - rP) (by omega)
                        rw [hq] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                        exact ⟨by simpa [ClassGen.binder, Expr.fvarTypeD, show rP + (i - rP) = i by omega] using hfv,
                          by simpa [ClassGen.binder, Expr.fvarTypeD] using hlb⟩
                      · have hi_eq : i = rP + hE.indD.ni := by
                          have := (List.getElem?_eq_some_iff.mp hp).1; omega
                        subst hi_eq
                        rw [List.getElem?_append_right (by simp [rP, hifs_len])] at hp
                        simp only [List.length_append, List.length_map, hifs_len, rP, Nat.sub_self,
                          List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
                        exact ⟨hmaj_fv, hmaj_lb⟩
                  have hbody_fv : (Expr.mkAppN (g.motVar k) (ifs ++ [t])).fvarsBelow allBs.length := by
                    refine fvarsBelow_mkAppN_mrs (by rw [hA.motVar_eq hk, hall_len]; show nP + k < rP + hE.indD.ni + 1; omega)
                      fun a ha => ?_
                    rcases List.mem_append.mp ha with h1 | h2
                    · obtain ⟨q, hq⟩ := List.getElem?_of_mem h1
                      have hq_lt : q < hE.indD.ni := hifs_len ▸ (List.getElem?_eq_some_iff.mp hq).1
                      obtain ⟨dom, hq', _, _⟩ := hifs_all q hq_lt
                      rw [Option.some.inj (hq.symm.trans hq'), hall_len]; show rP + q < rP + hE.indD.ni + 1; omega
                    · rw [List.mem_singleton.mp h2, hall_len]; simp only [t, hifs_len]; show rP + hE.indD.ni < rP + hE.indD.ni + 1; omega
                  have hbody_lb : (Expr.mkAppN (g.motVar k) (ifs ++ [t])).looseBVarsBounded 0 = true := by
                    refine looseBVarsBounded_mkAppN_mrs (by rw [hA.motVar_eq hk]; rfl) fun a ha => ?_
                    rcases List.mem_append.mp ha with h1 | h2
                    · obtain ⟨q, hq⟩ := List.getElem?_of_mem h1
                      have hq_lt : q < hE.indD.ni := hifs_len ▸ (List.getElem?_eq_some_iff.mp hq).1
                      obtain ⟨dom, hq', _, _⟩ := hifs_all q hq_lt
                      rw [Option.some.inj (hq.symm.trans hq')]; rfl
                    · rw [List.mem_singleton.mp h2]; rfl
                  refine ⟨?_, hct_eq ▸ closeTelescope_hasFvar_false (fun i p hp => (hall_ok i p hp).1) hbody_fv,
                    hct_eq ▸ closeTelescope_looseBVarsBounded (fun p hp => by obtain ⟨i, hi⟩ := List.getElem?_of_mem hp; exact (hall_ok i p hi).2) hbody_lb⟩
                  unfold classGenRecTy
                  rw [hpre_is]; dsimp only; rw [hmaj]
                  simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq]
                  exact hct_eq

/-- Exact `applyIhs` fold correspondence (for `classGenRule`). -/
theorem applyIhs_spec {V : ReconView} {rm : List Nat} {norm : List KExpr}
    {peers : List _root_.Address} {fop : List Nat}
    {nP nMot nMin nFields : Nat} {recLvls : List KLevel} {elim : KLevel} :
    ∀ (k : Nat) (ri : List Nat) (head res : KExpr),
      applyIhs V rm norm peers fop nP nMot nMin nFields recLvls elim head k ri = some res →
      ∃ ihTerms : List KExpr,
        res = Expr.mkAppN head ihTerms ∧
        ihTerms.length = ri.length ∧
        ∀ (l fieldIdx : Nat), ri[l]? = some fieldIdx →
          ∃ target dom,
            let memIdx := (rm[k + l]?).getD 0
            peers[memIdx]? = some target ∧
            norm[fieldIdx]? = some dom ∧
            let tnp := (fop[memIdx]?).getD 0
            let domL := (dom.liftLooseBVars (nFields - fieldIdx) 0).liftLooseBVars (nMot + nMin) nFields
            let fds := (peelAll domL).1
            let inner := (peelAll domL).2
            let innerDepth := nP + nMot + nMin + nFields + fds.length
            let withMin := appBVarsDec (appBVarsDec (appBVarsDec (.const (V.key target) recLvls) nP
              (innerDepth - 1)) nMot (innerDepth - 1 - nP)) nMin (innerDepth - 1 - nP - nMot)
            let withIdx := appSpine withMin ((Expr.getAppArgs inner).drop tnp)
            let fieldApp := appBVarsDown (.bvar (nFields - 1 - fieldIdx + fds.length)) fds.length
            ihTerms[l]? = some (wrapLams (.app withIdx fieldApp) fds elim)
  | _, [], head, res, h => by
    simp only [applyIhs, Option.some.injEq] at h; subst h
    exact ⟨[], rfl, rfl, fun _ _ hl => by simp at hl⟩
  | k, fieldIdx :: rest, head, res, h => by
    simp only [applyIhs] at h
    cases hp : peers[(rm[k]?).getD 0]? with
    | none => rw [hp] at h; cases h
    | some target =>
      cases hd : norm[fieldIdx]? with
      | none => rw [hp, hd] at h; cases h
      | some dom =>
        rw [hp, hd] at h; dsimp only at h
        obtain ⟨ihRest, hres, hlen, hspec⟩ := applyIhs_spec (k + 1) rest _ res h
        refine ⟨_ :: ihRest, hres, by simp [hlen], fun l fidx hl => ?_⟩
        cases l with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
          exact ⟨target, dom, hp, hd, rfl⟩
        | succ l' =>
          simp only [List.getElem?_cons_succ] at hl
          obtain ⟨t', d', hp', hd', hget'⟩ := hspec l' fidx hl
          exact ⟨t', d', by rwa [show k + (l' + 1) = k + 1 + l' by omega], hd',
            by simpa [Nat.add_assoc, Nat.add_comm 1 l'] using hget'⟩

/-- **Headline exact rule-RHS correspondence**: when `g` is aligned to `flat` with
`g.prefixBinders = some g.pre`, `recTypeAt V f flat off nP k = some Rty`,
`ruleBody ... = some cb_r`, and `ruleGenPos Rty ... cb_r = some gen_pos`,
`classGenRule g recOf (lpsR.map .param) k x = some (invPosOf lpsR gen_pos)` (literal `=`). -/
theorem ruleBody_eq_classGenRule {V f flat fop off nP lpsR g}
    (hA : FlatClassGenAligned V f flat fop off nP lpsR g)
    (hg_pre : g.prefixBinders = some g.pre)
    {k j nMin : Nat} {cs : List (ClassCtor .anon)} {x : ClassCtor .anon}
    {peers : List _root_.Address} {recOf : Nat → Option KKey}
    {Rty cty cb_r gen_pos : KExpr} {np : Nat}
    (hk : k < flat.length) (hcs : g.ctors[k]? = some cs) (hj : cs[j]? = some x)
    (hRty : recTypeAt V f flat off nP k = some Rty)
    (hMin_eq : nMin = (g.ctors.map List.length).sum)
    (hpeers : ∀ t < flat.length, ∃ p, peers[t]? = some p ∧ recOf t = some (V.key p))
    (hctor : V.ctor (hA.entry k hk).indD.blk (hA.entry k hk).indD.idx j = some (cty, np))
    (hbody : ruleBody V f flat fop peers cty (((g.ctors.take k).map List.length).sum + j)
      nP flat.length nMin np (hA.entry k hk).ek.levels ((List.range lpsR.length).map .param)
      (hA.entry k hk).ek.aux (hA.entry k hk).ek.params (elimLevel off) = some cb_r)
    (hgen : ruleGenPos Rty nP flat.length nMin (((g.ctors.take k).map List.length).sum + j)
      x.nF (elimLevel off) cb_r = some gen_pos) :
    classGenRule g recOf (lpsR.map .param) k x = some (invPosOf lpsR gen_pos) ∧
    (invPosOf lpsR gen_pos).hasFvar = false ∧
    (invPosOf lpsR gen_pos).looseBVarsBounded 0 = true := by
  set hE := hA.entry k hk
  have hcs_eq : cs = hE.cs := Option.some.inj (hcs.symm.trans hE.ctors_at); subst hcs_eq
  obtain ⟨cty', np', raw, after, pfDoms, ri, rm, pfRet, pfNorm, effNorm,
    hctor', hnp', hx_name, htarget, hcty_fv, hcty_lb, hpeel_raw, hpeel_m, hfc,
    hpfd_len, hxnF, hxkinds, hinst_tyD, heff_len, heffNorm_ok, htyN_eq, hpfNorm_ok⟩ := hE.ctor_aligned j x hj
  have hcp_eq : (cty, np) = (cty', np') := Option.some.inj (hctor.symm.trans hctor')
  injection hcp_eq with hcty_eq hnp_eq; rcases hcty_eq with rfl; rcases hnp_eq with rfl
  -- Unpack `recTypeAt` to get `paramDoms`, `motDoms`, `minDoms` and `pre`
  unfold recTypeAt at hRty
  cases he0 : flat[0]? with
  | none => rw [he0] at hRty; cases hRty
  | some e0 =>
    rw [he0, hE.ek_at] at hRty; dsimp only at hRty
    cases hprim : V.ind e0.addr with
    | none => rw [hprim] at hRty; cases hRty
    | some opt0 =>
      cases opt0 with
      | none => rw [hprim] at hRty; cases hRty
      | some prim =>
        rw [hprim, hE.ind_at] at hRty; dsimp only at hRty
        cases hcolP : collectDoms V f nP
            (exprInstLevels ((List.range prim.nl).map fun i => Level.param (off + i)) prim.ty) with
        | none => rw [hcolP] at hRty; cases hRty
        | some pP =>
          rcases pP with ⟨paramDoms, rest0⟩
          rw [hcolP] at hRty; dsimp only at hRty
          cases hmot : allMotives V f (elimLevel off) nP flat 0 with
          | none => rw [hmot] at hRty; cases hRty
          | some motDoms =>
            rw [hmot, hA.fop_eq] at hRty; dsimp only at hRty
            cases hmin : allMinors V f flat fop nP flat.length nP (elimLevel off) flat 0 0 with
            | none => rw [hmin] at hRty; cases hRty
            | some minDoms =>
              rw [hmin] at hRty; dsimp only at hRty
              cases hpSelf : peelMotiveParams nP hE.ek.aux hE.ek.params hE.indD.np 0
                  (exprInstLevels hE.ek.levels hE.indD.ty) with
              | none => rw [hpSelf] at hRty; cases hRty
              | some selfAfter =>
                rw [hpSelf] at hRty; dsimp only at hRty
                cases hcolI : collectDoms V f hE.indD.ni selfAfter with
                | none => rw [hcolI] at hRty; cases hRty
                | some pI =>
                  rcases pI with ⟨idxRaw, restI⟩
                  rw [hcolI] at hRty; simp only [Option.some.injEq] at hRty
                  obtain ⟨pre, hpre_eq, hpre_len, hpre_bm, hpre_ok, hpre_ab⟩ :=
                    hA.prefixBinders_eq he0 hprim hcolP hmot hmin
                  have hpre_is : g.pre = pre := Option.some.inj (hg_pre.symm.trans hpre_eq)
                  obtain ⟨hpd_len, _⟩ := hA.prim_paramDoms e0 prim _ paramDoms rest0 he0 hprim rfl hcolP
                  obtain ⟨hmot_len, _⟩ := allMotives_spec flat 0 hmot
                  have hct_ind : ∀ (i : Nat) (ei : FlatEntry) (cs' : List (ClassCtor .anon)),
                      flat[i]? = some ei → g.ctors[i]? = some cs' →
                      ∃ indD, V.ind ei.addr = some (some indD) ∧ indD.nctors = cs'.length := by
                    intro i ei cs' hei hcs'
                    have hi : i < flat.length := (List.getElem?_eq_some_iff.mp hei).1
                    have hEi := hA.entry i hi
                    have hei_eq : ei = hEi.ek := Option.some.inj (hei.symm.trans hEi.ek_at)
                    have hcs'_eq : cs' = hEi.cs := Option.some.inj (hcs'.symm.trans hEi.ctors_at)
                    subst hei_eq hcs'_eq
                    exact ⟨hEi.indD, hEi.ind_at, hEi.ctors_len.symm⟩
                  obtain ⟨hmin_len, hmin_spec⟩ := allMinors_spec flat g.ctors 0 0 hA.g_ctors_len hct_ind hmin
                  have hnMin_eq : nMin = minDoms.length := by omega
                  set rP := pre.length
                  have hrP_eq : rP = nP + flat.length + nMin := by omega
                  set minorIdx := ((g.ctors.take k).map List.length).sum + j
                  have hj_lt : j < hE.cs.length := (List.getElem?_eq_some_iff.mp hj).1
                  -- Step 1: Unpack `ruleGenPos` to get `gen_pos = wrapLams (wrapLams cb_r (liftIndices pfDoms (flat.length + nMin)) elim) (paramDoms ++ motDoms ++ minDoms) elim`
                  obtain ⟨indD', cty'', np'', mdom, hind', hctor'', hmin_at, hmd_at⟩ :=
                    hmin_spec k j hE.ek hE.cs hE.ek_at hE.ctors_at hj_lt
                  have hind_eq : indD' = hE.indD :=
                    Option.some.inj (Option.some.inj (hind'.symm.trans hE.ind_at))
                  subst hind_eq
                  have hcp'' : (cty, np) = (cty'', np'') := Option.some.inj (hctor.symm.trans hctor'')
                  injection hcp'' with hc'' hn''
                  rcases hc'' with rfl; rcases hn'' with rfl
                  have hminorIdx_lt : minorIdx < minDoms.length := (List.getElem?_eq_some_iff.mp hmd_at).1
                  have hRty_split : ∃ domM conclM, Rty = wrapForalls
                      (wrapForalls (.forallE domM conclM (bmeta (elimLevel off)))
                        (liftIndices idxRaw (flat.length + minDoms.length)) (elimLevel off))
                      (paramDoms ++ motDoms ++ minDoms) (elimLevel off) :=
                    ⟨_, _, by rw [← hRty, wrapForalls_append, wrapForalls_append]⟩
                  obtain ⟨domM, conclM, hRty_split⟩ := hRty_split
                  have hpeel_mdom : ∃ restM, peelForalls (nP + flat.length + minorIdx) Rty =
                      some (.forallE mdom restM (bmeta (elimLevel off))) := by
                    have hpm_len : (paramDoms ++ motDoms).length = nP + flat.length := by
                      simp [hpd_len, hmot_len]
                    have hmd_eq : minDoms[minorIdx]'hminorIdx_lt = mdom :=
                      Option.some.inj ((List.getElem?_eq_getElem hminorIdx_lt).symm.trans hmd_at)
                    have h1 : peelForalls (nP + flat.length + minorIdx) Rty =
                        some (.forallE (minDoms[minorIdx]'hminorIdx_lt)
                          (wrapForalls (wrapForalls (.forallE domM conclM (bmeta (elimLevel off)))
                            (liftIndices idxRaw (flat.length + minDoms.length)) (elimLevel off))
                            (minDoms.drop (minorIdx + 1)) (elimLevel off))
                          (bmeta (elimLevel off))) := by
                      rw [hRty_split, wrapForalls_append, peelForalls_append,
                        ← hpm_len, peelForalls_wrapForalls, Option.bind_some,
                        peelForalls_wrapForalls_lt _ _ minDoms minorIdx hminorIdx_lt]
                    rw [hmd_eq] at h1
                    exact ⟨_, h1⟩
                  obtain ⟨restM, hpeel_mdom⟩ := hpeel_mdom
                  -- Unpack `mdom` from `minorAt`
                  have hpeel_ctor_nP : peelCtorParams V f nP 0 hE.ek.aux hE.ek.params np 0
                      (exprInstLevels hE.ek.levels cty) = some after :=
                    peelCtorParams_eq_peelMotiveParams (fun _ => rfl) np 0
                      (fun ha => by rw [Nat.zero_add, hnp', (hE.aux_true_eq ha).1]) hpeel_m
                  unfold minorAt at hmin_at
                  dsimp only at hmin_at
                  rw [hpeel_ctor_nP] at hmin_at; dsimp only at hmin_at
                  rw [hfc] at hmin_at; dsimp only at hmin_at
                  simp only [Nat.zero_add] at hmin_at
                  cases hihM : ihDoms rm (liftIndices pfNorm (flat.length + minorIdx)) fop nP
                      pfDoms.length (nP + flat.length + minorIdx) (elimLevel off) 0 ri with
                  | none => rw [hihM] at hmin_at; cases hmin_at
                  | some ihM =>
                    rw [hihM] at hmin_at; simp only [Option.some.injEq] at hmin_at
                    -- Lift `mdom` by `nMin - minorIdx` at cutoff `0`
                    have hmdom_lift : ∃ bodyM, mdom.liftLooseBVars (nMin - minorIdx) 0 =
                        wrapForalls bodyM (liftIndices pfDoms (flat.length + nMin)) (elimLevel off) := by
                      have hlw : ∀ (m0 : Nat) (ds : List KExpr) (bo : KExpr) (l : KLevel),
                          (wrapForalls bo ds l).liftLooseBVars (nMin - minorIdx) m0 =
                            wrapForalls (bo.liftLooseBVars (nMin - minorIdx) (m0 + ds.length))
                              ((ds.zipIdx m0).map fun p => p.1.liftLooseBVars (nMin - minorIdx) p.2) l := by
                        intro m0 ds
                        induction ds generalizing m0 with
                        | nil => intro bo l; rfl
                        | cons d rest ih =>
                          intro bo l
                          change Expr.forallE (d.liftLooseBVars (nMin - minorIdx) m0)
                            ((wrapForalls bo rest l).liftLooseBVars (nMin - minorIdx) (m0 + 1)) (bmeta l) = _
                          rw [ih (m0 + 1) bo l]
                          simp only [List.zipIdx_cons, List.map_cons, List.length_cons,
                            show m0 + 1 + rest.length = m0 + (rest.length + 1) by omega]
                          rfl
                      rw [← hmin_at, hlw 0 _ _ (elimLevel off)]
                      refine ⟨_, congrArg (fun ds => wrapForalls _ ds (elimLevel off)) ?_⟩
                      apply List.ext_getElem
                      · simp [liftIndices]
                      · intro i h1 h2
                        simp only [List.length_map, List.length_zipIdx, liftIndices] at h1
                        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, liftIndices]
                        rw [liftLooseBVars_add]
                        congr 1; omega
                    obtain ⟨bodyM, hmdom_lift⟩ := hmdom_lift
                    -- Now evaluate `ruleGenPos`
                    have hgen_eq : gen_pos =
                        wrapLams (wrapLams cb_r (liftIndices pfDoms (flat.length + nMin)) (elimLevel off))
                          (paramDoms ++ motDoms ++ minDoms) (elimLevel off) := by
                      unfold ruleGenPos at hgen
                      rw [hpeel_mdom] at hgen
                      simp only [Bind.bind, Option.bind, Pure.pure] at hgen
                      rw [hmdom_lift, hxnF] at hgen
                      have hli_len : (liftIndices pfDoms (flat.length + nMin)).length = pfDoms.length := by
                        simp [liftIndices]
                      rw [← hli_len, wrapLamsAlong_wrapForalls] at hgen
                      dsimp only at hgen
                      have htot_len : (paramDoms ++ motDoms ++ minDoms).length = nP + flat.length + nMin := by
                        simp [hpd_len, hmot_len, hnMin_eq, Nat.add_assoc]
                      rw [hRty_split, ← htot_len, wrapLamsAlong_wrapForalls] at hgen
                      exact (Option.some.inj hgen).symm
                    -- Step 2: Unpack `ruleBody`
                    have hpeel_ctor_np : peelCtorParams V f np 0 hE.ek.aux hE.ek.params np 0
                        (exprInstLevels hE.ek.levels cty) = some after :=
                      peelCtorParams_eq_peelMotiveParams (fun ha => by rw [hnp', (hE.aux_false_eq ha).1]) np 0
                        (fun ha => by rw [Nat.zero_add, hnp', (hE.aux_true_eq ha).1]) hpeel_m
                    unfold ruleBody at hbody; dsimp only at hbody
                    rw [hpeel_raw] at hbody; dsimp only at hbody
                    rw [hpeel_ctor_np] at hbody; dsimp only at hbody
                    rw [hfc] at hbody; dsimp only at hbody
                    simp only [hpfd_len, ↓reduceIte] at hbody
                    rw [← hpfd_len] at hbody
                    obtain ⟨ihTerms_db, hcb_eq, hih_db_len, hih_db_spec⟩ := applyIhs_spec 0 ri _ cb_r hbody
                    -- Step 3: Evaluate `classGenRule`
                    obtain ⟨hds_ok, hds_ab⟩ := hA.entry_ds_abstractRange hk
                    obtain ⟨hpfd_peel, hpfr_peel, hnorm_len, hrm_len, _, hfm_spec, hri_bounds⟩ :=
                      fieldsClassify_spec 0 hfc
                    have hfv_tc : (targetCtorAt hE.ci x.cv).fvarsBelow nP :=
                      fvarsBelow_of_hasFvar_false _ (by rw [htarget, invPosOf_hasFvar]; exact hcty_fv)
                    have hlb_tc : (targetCtorAt hE.ci x.cv).looseBVarsBounded 0 = true := by
                      rw [htarget, invPosOf_looseBVarsBounded]; exact hcty_lb
                    obtain ⟨htyD_fv, htyD_lift⟩ := instPisWith_abstractRange hE.ci.ds hfv_tc hds_ok hinst_tyD
                    have htyD_lb : x.tyD.looseBVarsBounded 0 = true :=
                      instPisWith_looseBVarsBounded hE.ci.ds hlb_tc (fun a ha => (hds_ok a ha).1) hinst_tyD
                    have htyD_ab : x.tyD.abstractRange 0 nP 0 = invPosOf lpsR after := by
                      have hp_lift := peelMotiveParams_eq_instPisAtLift nP hE.ek.aux hE.ek.params np 0
                        (exprInstLevels hE.ek.levels cty)
                      rw [hp_lift] at hpeel_m
                      have hinv := invPosOf_instPisAtLift lpsR _ _ _ hpeel_m
                      rw [hds_ab, htarget,
                        abstractRange_of_hasFvar_false (by rw [invPosOf_hasFvar]; exact hcty_fv)] at htyD_lift
                      have harg_eq : (List.map (fun i => invPosOf lpsR (substParamFor i nP hE.ek.aux hE.ek.params))
                            (List.range hE.indD.np)) =
                          (List.map (invPosOf lpsR) (List.map (fun i => substParamFor (0 + i) nP hE.ek.aux hE.ek.params)
                            (List.range np))) := by
                        rw [hnp', List.map_map]; apply List.map_congr_left; intro i _; simp
                      rw [harg_eq, hinv] at htyD_lift
                      exact Option.some.inj htyD_lift.symm
                    have htyD_ab_rP : x.tyD.abstractRange 0 rP 0 = (invPosOf lpsR after).liftLooseBVars (flat.length + nMin) 0 := by
                      have h1 := abstractRange_liftLooseBVars (d := nP) (m := flat.length + nMin) 0 x.tyD htyD_lb htyD_fv
                      rw [show nP + (flat.length + nMin) = rP by omega, htyD_ab] at h1; exact h1
                    obtain ⟨bs_a, hstrip_a, hdoms_a⟩ := stripPis_eq_of_peelAll after
                    rw [← hpfd_peel] at hstrip_a hdoms_a
                    rw [← hpfr_peel] at hstrip_a
                    have hstrip_a_inv : (invPosOf lpsR after).stripPis pfDoms.length =
                        some (bs_a.map (fun p => (invPosOf lpsR p.1,
                          { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw })),
                          invPosOf lpsR pfRet) := by
                      have hgo : ∀ (n : Nat) (e r : KExpr) (bs : List (KExpr × BinderMeta)),
                          e.stripPis n = some (bs, r) →
                          (invPosOf lpsR e).stripPis n =
                            some (bs.map (fun p => (invPosOf lpsR p.1,
                              { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw })),
                              invPosOf lpsR r) := by
                        intro n
                        induction n with
                        | zero =>
                          intro e r bs hs
                          simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs; rfl
                        | succ n' ih =>
                          intro e r bs hs
                          cases e with
                          | forallE dm bo bm =>
                            simp only [Expr.stripPis, Option.map_eq_some_iff] at hs
                            obtain ⟨⟨bs₁, r₁⟩, hs₁, hp⟩ := hs
                            injection hp with hbs₁ hr₁; subst hbs₁ hr₁
                            have hrec := ih bo r₁ bs₁ hs₁
                            change ((invPosOf lpsR bo).stripPis n').map (fun p => ((invPosOf lpsR dm, _) :: p.1, p.2)) = _
                            rw [hrec]; rfl
                          | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _
                          | proj _ _ _ => cases hs
                      exact hgo pfDoms.length after pfRet bs_a hstrip_a
                    have hstrip_rP := stripPis_liftLooseBVars_idx (flat.length + nMin) pfDoms.length 0 hstrip_a_inv
                    rw [← htyD_ab_rP] at hstrip_rP
                    have htyD_fv_rP : x.tyD.fvarsBelow rP := Expr.fvarsBelow_mono (by omega) htyD_fv
                    obtain ⟨fvs, res, hopen_fvs⟩ := openPisAtFvars_of_abstractRange_stripPis pfDoms.length rP htyD_fv_rP htyD_lb hstrip_rP
                    obtain ⟨hfvs_len, hfvs_all, _, _, bs_op, hstrip_op, hdoms_op⟩ :=
                      openPisAtFvars_abstractRange pfDoms.length rP htyD_fv_rP htyD_lb hopen_fvs
                    rw [hstrip_rP] at hstrip_op
                    injection Option.some.inj hstrip_op with hbs_op_eq _
                    have hfvs_lb : ∀ v ∈ fvs, v.looseBVarsBounded 0 = true := by
                      intro v hv
                      obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
                      have hi_lt : i < pfDoms.length := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
                      obtain ⟨dom, hi', _, _⟩ := hfvs_all i hi_lt
                      rw [Option.some.inj (hi.symm.trans hi')]; rfl
                    have hfvs_fvar_only : ∀ (i : Nat) (v : KExpr), fvs[i]? = some v → ∃ ty, v = .fvar (rP + i) ty := by
                      intro i v hv
                      have hi_lt : i < pfDoms.length := by have := (List.getElem?_eq_some_iff.mp hv).1; omega
                      obtain ⟨dom, hi', _, _⟩ := hfvs_all i hi_lt
                      exact ⟨dom, Option.some.inj (hv.symm.trans hi')⟩
                    have hafter_lb : after.looseBVarsBounded nP = true := by
                      have := abstractRange_looseBVarsBounded (d := 0) (k := nP) 0 x.tyD htyD_lb
                      rw [htyD_ab, invPosOf_looseBVarsBounded] at this; simpa using this
                    have hpfRet_lb : pfRet.looseBVarsBounded (nP + pfDoms.length) = true := by
                      have h1 := (peelAll_looseBVarsBounded nP after hafter_lb).2
                      rwa [← hpfd_peel, ← hpfr_peel] at h1
                    have hws_eq : targetPiDomsWith fvs x.tyN =
                        some ((effNorm.map (invPosOf lpsR)).zipIdx.map fun p => substBVars (g.params ++ fvs.take p.2) 0 p.1) := by
                      rw [htyN_eq, hxnF]
                      have hmap_norm : (effNorm.zipIdx.map fun p => substBVars g.params p.2 (invPosOf lpsR p.1)) =
                          ((effNorm.map (invPosOf lpsR)).zipIdx.map fun p => substBVars g.params p.2 p.1) := by
                        have hgo : ∀ (m0 : Nat) (l : List KExpr),
                            (l.zipIdx m0).map (fun p => substBVars g.params p.2 (invPosOf lpsR p.1)) =
                            ((l.map (invPosOf lpsR)).zipIdx m0).map (fun p => substBVars g.params p.2 p.1) := by
                          intro m0 l
                          induction l generalizing m0 with
                          | nil => rfl
                          | cons hd tl ih => simp only [List.zipIdx_cons, List.map_cons, ih (m0 + 1)]
                        exact hgo 0 effNorm
                      rw [hmap_norm, ← hnorm_len, ← heff_len]
                      have hret_len : effNorm.length = (effNorm.map (invPosOf lpsR)).length := by simp
                      rw [hret_len]
                      exact targetPiDomsWith_wrapForalls_substBVars_aux (invPosOf lpsR pfRet) g.elim
                        (effNorm.map (invPosOf lpsR)) fvs g.params
                        (by simp [hfvs_len, hnorm_len, heff_len]) hA.params_lb hfvs_lb
                        (fun i di hdi => by
                          rw [List.getElem?_map] at hdi
                          cases hed : effNorm[i]? with
                          | none => rw [hed] at hdi; cases hdi
                          | some ed =>
                            rw [hed] at hdi; simp only [Option.map_some, Option.some.injEq] at hdi; subst hdi
                            have hi_pf : i < pfNorm.length := by have := (List.getElem?_eq_some_iff.mp hed).1; omega
                            rw [hA.g_params_len, invPosOf_looseBVarsBounded]
                            exact (heffNorm_ok i (pfNorm[i]'hi_pf) ed (List.getElem?_eq_getElem hi_pf) hed).2.1)
                        (by
                          rw [hA.g_params_len, List.length_map, heff_len, hnorm_len, invPosOf_looseBVarsBounded]
                          exact hpfRet_lb)
                    set ws := (effNorm.map (invPosOf lpsR)).zipIdx.map fun p => substBVars (g.params ++ fvs.take p.2) 0 p.1
                    -- Slot lookup in `classGenRule`
                    have hnd_all : ∀ c < g.cls.length, ((g.ctors.getD c []).map (·.cv.name)).Nodup := by
                      intro c hc'
                      have hEc := hA.entry c (by rw [← hA.g_cls_len]; exact hc')
                      rw [List.getD_eq_getElem?_getD, hEc.ctors_at]; exact hEc.ctors_nodup
                    have hfind_slot := buildFlatSlots_find_minor (cls := g.cls) (ctors := g.ctors)
                      (by rw [hA.g_ctors_len, hA.g_cls_len]) hnd_all hE.ctors_at hj
                    rw [← hA.g_slots_eq, hA.g_cls_len, Nat.add_assoc] at hfind_slot
                    -- Build `pvars` and `ihs` in `classGenRule`
                    set pvars := (List.range rP).map fun i =>
                      if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)
                    have hpvars_ab : ∀ (nD : Nat), rP ≤ nD →
                        pvars.map (·.abstractRange 0 nD 0) =
                          ((List.range nP).map fun i => .bvar (nD - 1 - i)) ++
                          ((List.range flat.length).map fun i => .bvar (nD - 1 - nP - i)) ++
                          ((List.range nMin).map fun i => .bvar (nD - 1 - nP - flat.length - i)) := by
                      intro nD hnD
                      apply List.ext_getElem
                      · simp [pvars]; omega
                      · intro i h1 h2
                        simp only [pvars, List.length_map, List.length_range] at h1
                        simp only [pvars, List.getElem_map, List.getElem_range, hA.g_nP]
                        by_cases hi1 : i < nP
                        · obtain ⟨ty, hty⟩ := hA.params_fvar_only i (g.params[i]'(by rw [hA.g_params_len]; exact hi1))
                            (List.getElem?_eq_getElem (by rw [hA.g_params_len]; exact hi1))
                          have hget : g.params.getD i default = .fvar i ty := by
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hA.g_params_len]; exact hi1), hty]
                            exact Option.getD_some
                          simp only [hi1, ↓reduceIte, hget, Expr.abstractRange]
                          have hin : 0 ≤ i ∧ i < 0 + nD := by omega
                          simp only [hin, and_self, ↓reduceIte]
                          rw [List.getElem_append_left (by simp; omega),
                            List.getElem_append_left (by simp [hi1])]
                          simp [hi1]
                        · simp only [hi1, ↓reduceIte]
                          simp only [ClassGen.slotVar, hA.g_nP, Expr.abstractRange]
                          have hin : 0 ≤ nP + (i - nP) ∧ nP + (i - nP) < 0 + nD := by omega
                          simp only [hin, and_self, ↓reduceIte]
                          by_cases hi2 : i < nP + flat.length
                          · rw [List.getElem_append_left (by simp; omega),
                              List.getElem_append_right (by simp; omega)]
                            simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
                            exact congrArg Expr.bvar (by omega)
                          · rw [List.getElem_append_right (by simp; omega)]
                            simp only [List.length_append, List.length_map, List.length_range,
                              List.getElem_map, List.getElem_range]
                            exact congrArg Expr.bvar (by omega)
                    -- Evaluate `filterMapM` for `ihs`
                    have hrecLvls_inv : ((List.range lpsR.length).map Level.param).map (invPosLevel lpsR) =
                        lpsR.map .param := by
                      apply List.ext_getElem
                      · simp
                      · intro i h1 h2
                        simp only [List.length_map, List.length_range] at h1
                        simp only [List.getElem_map, List.getElem_range, invPosLevel_param_lt h1]
                    -- Compute per-field `filterMapM` step
                    have hfm_step : ∀ i (hi : i < pfDoms.length),
                        ∃ opt : Option KExpr,
                          (match x.kinds.getD i .ordinary with
                           | .ordinary => some none
                           | .recursive t tele => do
                             let fv := fvs.getD i default
                             let (xs, idx) ← g.ihParts t tele (ws.getD i default) (rP + x.nF)
                             let r ← recOf t
                             pure (some (closeLams (xs.map g.binder) (rP + x.nF)
                               (Expr.mkAppN (.const r (lpsR.map .param)) (pvars ++ idx ++ [Expr.mkAppN fv xs]))))) = some opt ∧
                          (match isRecField V flat i (pfNorm[i]'(by omega)) with
                           | none => opt = none
                           | some t => ∃ ih_t, opt = some ih_t ∧
                             ih_t.fvarsBelow (rP + pfDoms.length) ∧
                             ih_t.looseBVarsBounded 0 = true ∧
                             ∃ target, peers[t]? = some target ∧
                               let dom := pfNorm[i]'(by omega)
                               let tnp := (fop[t]?).getD 0
                               let domL := (dom.liftLooseBVars (pfDoms.length - i) 0).liftLooseBVars (flat.length + nMin) pfDoms.length
                               let fds := (peelAll domL).1
                               let inner := (peelAll domL).2
                               let innerDepth := nP + flat.length + nMin + pfDoms.length + fds.length
                               let withMin := appBVarsDec (appBVarsDec (appBVarsDec
                                 (.const (V.key target) ((List.range lpsR.length).map .param))
                                 nP (innerDepth - 1)) flat.length (innerDepth - 1 - nP))
                                 nMin (innerDepth - 1 - nP - flat.length)
                               let withIdx := appSpine withMin ((Expr.getAppArgs inner).drop tnp)
                               let fieldApp := appBVarsDown (.bvar (pfDoms.length - 1 - i + fds.length)) fds.length
                               ih_t.abstractRange 0 (rP + pfDoms.length) 0 =
                                 invPosOf lpsR (wrapLams (.app withIdx fieldApp) fds (elimLevel off))) := by
                      intro i hi
                      have hi_norm : i < pfNorm.length := by omega
                      set nd := pfNorm[i]'hi_norm
                      have hnd_at : pfNorm[i]? = some nd := List.getElem?_eq_getElem hi_norm
                      have hkind_i : x.kinds.getD i .ordinary =
                          match isRecField V flat i nd with
                          | some t => .recursive t (peelAll nd).1.length
                          | none => .ordinary := by
                        rw [hxkinds, List.getD_eq_getElem?_getD,
                          kindsOfFields_getElem? V flat 0 pfNorm hnd_at]
                        simp
                      rw [hkind_i]
                      cases hir : isRecField V flat i nd with
                      | none => exact ⟨none, rfl, rfl⟩
                      | some t =>
                        have ht_lt : t < flat.length := by
                          unfold isRecField at hir
                          cases hfn : (peelAll nd).2.getAppFn with
                          | const k_fn us_fn =>
                            rw [hfn] at hir; dsimp only at hir
                            cases ha_fn : V.addr k_fn with
                            | none => rw [ha_fn] at hir; cases hir
                            | some a_fn =>
                              rw [ha_fn] at hir; dsimp only at hir
                              exact (List.findIdx?_eq_some_iff_getElem.mp hir).1
                          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
                          | letE _ _ _ _ | lit _ | proj _ _ _ => rw [hfn] at hir; cases hir
                        have hEt := hA.entry t ht_lt
                        obtain ⟨target, hpeer_t, hrec_t⟩ := hpeers t ht_lt
                        have ⟨hnd_fv, hnd_lb⟩ := hpfNorm_ok i nd hnd_at
                        have hi_eff : i < effNorm.length := by omega
                        have hed_eq_nd : effNorm[i]'hi_eff = nd :=
                          (heffNorm_ok i nd (effNorm[i]'hi_eff) hnd_at (List.getElem?_eq_getElem hi_eff)).2.2
                            (by rw [hir]; rfl)
                        have hws_i : ws.getD i default =
                            substBVars (g.params ++ fvs.take i) 0 (invPosOf lpsR nd) := by
                          have hi_ws : i < ws.length := by simp [ws, hi_eff]
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ws]
                          simp [ws, hi_eff, hed_eq_nd]
                        set e := rP + pfDoms.length
                        have hvs_lb : ∀ v ∈ g.params ++ fvs.take i, v.looseBVarsBounded 0 = true := fun v hv => by
                          rcases List.mem_append.mp hv with h1 | h2
                          · exact hA.params_lb v h1
                          · exact hfvs_lb v (List.mem_of_mem_take h2)
                        have hvs_len : (g.params ++ fvs.take i).length = nP + i := by
                          simp [hA.g_params_len, hfvs_len, Nat.min_eq_left (Nat.le_of_lt hi)]
                        obtain ⟨xs, hop_xs, hxs_len, hxs_all⟩ :=
                          openPisAtFvars_substBVars_peelAll (invPosOf lpsR nd) (g.params ++ fvs.take i) e
                            hvs_lb (by rw [hvs_len, invPosOf_looseBVarsBounded]; exact hnd_lb)
                        have htele_eq : (peelAll (invPosOf lpsR nd)).1.length = (peelAll nd).1.length := by
                          rw [(invPosOf_peelAll lpsR nd).1, List.length_map]
                        rw [htele_eq] at hop_xs hxs_len
                        have hct_nPc : (g.cls.getD t default).nPc = (fop[t]?).getD 0 := by
                          rw [List.getD_eq_getElem?_getD, hEt.ci_at, hEt.fop_at]; exact hEt.nPc_eq
                        set leaf := substBVars (g.params ++ fvs.take i ++ xs) 0 (peelAll (invPosOf lpsR nd)).2
                        have hihP : g.ihParts t (peelAll nd).1.length (ws.getD i default) (rP + x.nF) =
                            some (xs, leaf.getAppArgs.drop ((fop[t]?).getD 0)) := by
                          unfold ClassGen.ihParts
                          rw [hws_i, hxnF, hop_xs, hct_nPc]; rfl
                        set ih_body := Expr.mkAppN (.const (V.key target) (lpsR.map .param))
                          (pvars ++ leaf.getAppArgs.drop ((fop[t]?).getD 0) ++ [Expr.mkAppN (fvs.getD i default) xs])
                        set ih_t := closeLams (xs.map g.binder) e ih_body
                        have hxs_fvar_only : ∀ (q : Nat) (v : KExpr), xs[q]? = some v → ∃ ty, v = .fvar (e + q) ty := by
                          intro q v hv
                          have hq : q < (peelAll (invPosOf lpsR nd)).1.length := by
                            have := (List.getElem?_eq_some_iff.mp hv).1; omega
                          exact ⟨_, Option.some.inj (hv.symm.trans (hxs_all q _ (List.getElem?_eq_getElem hq)))⟩
                        have hfvs_take_fvar : ∀ (i' : Nat) (v : KExpr), (fvs.take i)[i']? = some v → ∃ ty, v = .fvar (rP + i') ty := by
                          intro i' v hv
                          have hi' : i' < i := by have := (List.getElem?_eq_some_iff.mp hv).1; simp at this; omega
                          rw [List.getElem?_take_of_lt hi'] at hv
                          exact hfvs_fvar_only i' v hv
                        have hih_t_closed : ih_t.fvarsBelow e ∧ ih_t.looseBVarsBounded 0 = true := by
                          have hxs_ok : ∀ q (p : KExpr × BinderMeta), (xs.map g.binder)[q]? = some p →
                              p.1.fvarsBelow (e + q) ∧ p.1.looseBVarsBounded 0 = true := by
                            intro q p hp
                            rw [List.getElem?_map] at hp
                            have hq_xs : q < xs.length := by
                              cases hx : xs[q]? with
                              | none => rw [hx] at hp; cases hp
                              | some _ => exact (List.getElem?_eq_some_iff.mp hx).1
                            have hq_peel : q < (peelAll (invPosOf lpsR nd)).1.length := by omega
                            have hq_nd : q < (peelAll nd).1.length := by omega
                            have hxq := hxs_all q _ (List.getElem?_eq_getElem hq_peel)
                            rw [hxq] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                            have hvs_fv : ∀ v ∈ g.params ++ fvs.take i ++ xs.take q, v.fvarsBelow (e + q) := by
                              intro v hv
                              rcases List.mem_append.mp hv with h12 | h3
                              · rcases List.mem_append.mp h12 with h1 | h2
                                · obtain ⟨p', hp'⟩ := List.getElem?_of_mem h1
                                  have hp'_lt : p' < nP := hA.g_params_len ▸ (List.getElem?_eq_some_iff.mp hp').1
                                  obtain ⟨_, rfl⟩ := hA.params_fvar_only p' v hp'; show p' < e + q; omega
                                · obtain ⟨i', hi'⟩ := List.getElem?_of_mem h2
                                  have hi'_lt : i' < i := by have := (List.getElem?_eq_some_iff.mp hi').1; simp at this; omega
                                  obtain ⟨_, rfl⟩ := hfvs_take_fvar i' v hi'; show rP + i' < e + q; omega
                              · obtain ⟨q', hq'⟩ := List.getElem?_of_mem h3
                                have hq'_lt : q' < q := by have := (List.getElem?_eq_some_iff.mp hq').1; simp at this; omega
                                rw [List.getElem?_take_of_lt hq'_lt] at hq'
                                obtain ⟨_, rfl⟩ := hxs_fvar_only q' v hq'; show e + q' < e + q; omega
                            have hvs_lb2 : ∀ v ∈ g.params ++ fvs.take i ++ xs.take q, v.looseBVarsBounded 0 = true := by
                              intro v hv
                              rcases List.mem_append.mp hv with h12 | h3
                              · exact hvs_lb v h12
                              · obtain ⟨q', hq'⟩ := List.getElem?_of_mem h3
                                have hq'_lt : q' < q := by have := (List.getElem?_eq_some_iff.mp hq').1; simp at this; omega
                                rw [List.getElem?_take_of_lt hq'_lt] at hq'
                                obtain ⟨_, rfl⟩ := hxs_fvar_only q' v hq'; rfl
                            have hdq_eq : (peelAll (invPosOf lpsR nd)).1[q]'hq_peel = invPosOf lpsR ((peelAll nd).1[q]'hq_nd) := by
                              have := congrArg (fun l => l.getD q default) (invPosOf_peelAll lpsR nd).1
                              simpa [List.getD_eq_getElem?_getD, hq_peel, hq_nd] using this
                            rw [ClassGen.binder, Expr.fvarTypeD, hdq_eq]
                            refine ⟨substBVars_fvarsBelow hvs_fv 0 _ (fvarsBelow_of_hasFvar_false _ (by
                                rw [invPosOf_hasFvar]; exact (peelAll_hasFvar_false nd hnd_fv).1 _ (List.getElem_mem hq_nd))),
                              substBVars_looseBVarsBounded hvs_lb2 0 _ (by
                                rw [Nat.zero_add, List.length_append, hvs_len, List.length_take,
                                  Nat.min_eq_left (Nat.le_of_lt hq_xs), invPosOf_looseBVarsBounded]
                                exact (peelAll_looseBVarsBounded (nP + i) nd hnd_lb).1 q _ (List.getElem?_eq_getElem hq_nd))⟩
                          have hvs_all_fv : ∀ v ∈ g.params ++ fvs.take i ++ xs, v.fvarsBelow (e + xs.length) := by
                            intro v hv
                            rcases List.mem_append.mp hv with h12 | h3
                            · rcases List.mem_append.mp h12 with h1 | h2
                              · obtain ⟨p', hp'⟩ := List.getElem?_of_mem h1
                                have hp'_lt : p' < nP := hA.g_params_len ▸ (List.getElem?_eq_some_iff.mp hp').1
                                obtain ⟨_, rfl⟩ := hA.params_fvar_only p' v hp'; show p' < e + xs.length; omega
                              · obtain ⟨i', hi'⟩ := List.getElem?_of_mem h2
                                have hi'_lt : i' < i := by have := (List.getElem?_eq_some_iff.mp hi').1; simp at this; omega
                                obtain ⟨_, rfl⟩ := hfvs_take_fvar i' v hi'; show rP + i' < e + xs.length; omega
                            · obtain ⟨q', hq'⟩ := List.getElem?_of_mem h3
                              have hq'_lt : q' < xs.length := (List.getElem?_eq_some_iff.mp hq').1
                              obtain ⟨_, rfl⟩ := hxs_fvar_only q' v hq'; show e + q' < e + xs.length; omega
                          have hvs_all_lb : ∀ v ∈ g.params ++ fvs.take i ++ xs, v.looseBVarsBounded 0 = true := by
                            intro v hv
                            rcases List.mem_append.mp hv with h12 | h3
                            · exact hvs_lb v h12
                            · obtain ⟨q', hq'⟩ := List.getElem?_of_mem h3
                              obtain ⟨_, rfl⟩ := hxs_fvar_only q' v hq'; rfl
                          have hleaf_fv : leaf.fvarsBelow (e + xs.length) :=
                            substBVars_fvarsBelow hvs_all_fv 0 _ (fvarsBelow_of_hasFvar_false _ (by
                              rw [(invPosOf_peelAll lpsR nd).2, invPosOf_hasFvar]; exact (peelAll_hasFvar_false nd hnd_fv).2))
                          have hleaf_lb : leaf.looseBVarsBounded 0 = true :=
                            substBVars_looseBVarsBounded hvs_all_lb 0 _ (by
                              rw [Nat.zero_add, List.length_append, hvs_len, hxs_len, (invPosOf_peelAll lpsR nd).2, invPosOf_looseBVarsBounded]
                              exact (peelAll_looseBVarsBounded (nP + i) nd hnd_lb).2)
                          have hfvi_fv : (fvs.getD i default).fvarsBelow (e + xs.length) := by
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < fvs.length)]
                            obtain ⟨_, hq⟩ := hfvs_fvar_only i _ (List.getElem?_eq_getElem (by omega : i < fvs.length))
                            simp only [hq, Option.getD_some]; show rP + i < e + xs.length; omega
                          have hfvi_lb : (fvs.getD i default).looseBVarsBounded 0 = true := by
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < fvs.length)]
                            obtain ⟨_, hq⟩ := hfvs_fvar_only i _ (List.getElem?_eq_getElem (by omega : i < fvs.length))
                            simp only [hq, Option.getD_some]; rfl
                          have hbody_fv : ih_body.fvarsBelow (e + (xs.map g.binder).length) := by
                            rw [List.length_map]
                            refine fvarsBelow_mkAppN_mrs trivial fun a ha => ?_
                            rcases List.mem_append.mp ha with h12 | h3
                            · rcases List.mem_append.mp h12 with h1 | h2
                              · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h1
                                have hp'_lt : p' < rP := List.mem_range.mp hp'
                                by_cases hlt : p' < g.nP
                                · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD,
                                    List.getElem?_eq_getElem (by rw [hA.g_params_len, ← hA.g_nP]; exact hlt), Option.getD_some]
                                  obtain ⟨_, hq⟩ := hA.params_fvar_only p' _ (List.getElem?_eq_getElem (by rw [hA.g_params_len, ← hA.g_nP]; exact hlt))
                                  rw [hq]; show p' < e + xs.length; omega
                                · simp only [hlt, ↓reduceIte, ClassGen.slotVar, Expr.fvarsBelow]
                                  have := hA.g_nP; omega
                              · exact fvarsBelow_getAppArgs_mrs hleaf_fv a (List.mem_of_mem_drop h2)
                            · rw [List.mem_singleton.mp h3]
                              exact fvarsBelow_mkAppN_mrs hfvi_fv fun x hx => hvs_all_fv x (List.mem_append_right _ hx)
                          have hbody_lb : ih_body.looseBVarsBounded 0 = true := by
                            refine looseBVarsBounded_mkAppN_mrs rfl fun a ha => ?_
                            rcases List.mem_append.mp ha with h12 | h3
                            · rcases List.mem_append.mp h12 with h1 | h2
                              · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h1
                                by_cases hlt : p' < g.nP
                                · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD,
                                    List.getElem?_eq_getElem (by rw [hA.g_params_len, ← hA.g_nP]; exact hlt), Option.getD_some]
                                  obtain ⟨_, hq⟩ := hA.params_fvar_only p' _ (List.getElem?_eq_getElem (by rw [hA.g_params_len, ← hA.g_nP]; exact hlt))
                                  rw [hq]; rfl
                                · simp only [hlt, ↓reduceIte, ClassGen.slotVar]; rfl
                              · exact looseBVarsBounded_getAppArgs_mrs hleaf_lb a (List.mem_of_mem_drop h2)
                            · rw [List.mem_singleton.mp h3]
                              exact looseBVarsBounded_mkAppN_mrs hfvi_lb fun x hx => hvs_all_lb x (List.mem_append_right _ hx)
                          exact ⟨closeLams_fvarsBelow_at e (xs.map g.binder) ih_body (fun q p hp => (hxs_ok q p hp).1) hbody_fv,
                            closeLams_looseBVarsBounded_at e (xs.map g.binder) ih_body
                              (fun p hp => by obtain ⟨q, hq⟩ := List.getElem?_of_mem hp; exact (hxs_ok q p hq).2) hbody_lb⟩
                        refine ⟨some ih_t, ?_, ih_t, rfl, hih_t_closed.1, hih_t_closed.2, target, hpeer_t, ?_⟩
                        · dsimp only
                          rw [hihP]
                          simp only [Bind.bind, Option.bind, Pure.pure, hrec_t, hxnF, ih_t, ih_body, e]
                        · -- Compute `ih_t.abstractRange 0 e 0` via `substBVars_abstractRange_two_gap`
                          dsimp only
                          have hbm_eq : g.bm = bmeta (invPosLevel lpsR (elimLevel off)) := by
                            rw [← hA.g_elim]; rfl
                          have hcl_ab := closeLams_uniform_abstractRange_bs e (invPosLevel lpsR (elimLevel off))
                            (xs.map g.binder) ih_body
                            (fun b hb => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; exact hbm_eq)
                          rw [hcl_ab, List.length_map]
                          rw [invPosOf_wrapLams]
                          have htwo_gap : ∀ (q : Nat) (term : KExpr),
                              q ≤ xs.length → term.hasFvar = false →
                              term.looseBVarsBounded (nP + i + q) = true →
                              (substBVars (g.params ++ fvs.take i ++ xs.take q) 0 term).abstractRange 0 (e + q) 0 =
                                (term.liftLooseBVars (pfDoms.length - i) q).liftLooseBVars (flat.length + nMin) (q + pfDoms.length) := by
                            intro q term hq_le htfv htlb
                            have htake_fvs_len : (fvs.take i).length = i := by
                              simp [hfvs_len, Nat.min_eq_left (Nat.le_of_lt hi)]
                            have htake_xs_len : (xs.take q).length = q := by simp [Nat.min_eq_left hq_le]
                            have h2g := substBVars_abstractRange_two_gap (params := g.params)
                              (fvs1 := fvs.take i) (xs := xs.take q) (d1 := rP) (d2 := e)
                              (by rw [hA.g_params_len]; omega)
                              (by rw [htake_fvs_len]; omega)
                              hA.params_fvar_only hfvs_take_fvar
                              (fun q' v hv => by
                                have hq'_lt : q' < q := by have := (List.getElem?_eq_some_iff.mp hv).1; simp at this; omega
                                rw [List.getElem?_take_of_lt hq'_lt] at hv
                                exact hxs_fvar_only q' v hv)
                              0 term htfv (by rw [hA.g_params_len, htake_fvs_len, htake_xs_len]; simpa using htlb)
                            rw [htake_xs_len, htake_fvs_len, hA.g_params_len, Nat.zero_add] at h2g
                            rwa [show e - (rP + i) = pfDoms.length - i by omega,
                              show rP - nP = flat.length + nMin by omega, show e - rP = pfDoms.length by omega] at h2g
                          have hfds_eq : ((xs.map g.binder).zipIdx.map fun p => p.1.1.abstractRange 0 (e + p.2) 0) =
                              ((peelAll ((nd.liftLooseBVars (pfDoms.length - i) 0).liftLooseBVars (flat.length + nMin) pfDoms.length)).1).map (invPosOf lpsR) := by
                            rw [(peelAll_liftLooseBVars (flat.length + nMin) pfDoms.length _).1,
                              (peelAll_liftLooseBVars (pfDoms.length - i) 0 nd).1]
                            apply List.ext_getElem
                            · simp [hxs_len]
                            · intro q h1 h2
                              simp only [List.length_map, List.length_zipIdx] at h1
                              have hq_nd : q < (peelAll nd).1.length := by omega
                              have hq_inv : q < (peelAll (invPosOf lpsR nd)).1.length := by omega
                              have hx_q : xs[q]'h1 = .fvar (e + q)
                                  (substBVars (g.params ++ fvs.take i ++ xs.take q) 0
                                    ((peelAll (invPosOf lpsR nd)).1[q]'hq_inv)) :=
                                Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans
                                  (hxs_all q _ (List.getElem?_eq_getElem hq_inv)))
                              have hdq_eq : (peelAll (invPosOf lpsR nd)).1[q]'hq_inv =
                                  invPosOf lpsR ((peelAll nd).1[q]'hq_nd) := by
                                have := congrArg (fun l => l.getD q default) (invPosOf_peelAll lpsR nd).1
                                simpa [List.getD_eq_getElem?_getD, hq_inv, hq_nd] using this
                              simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hx_q,
                                ClassGen.binder, Expr.fvarTypeD, hdq_eq]
                              rw [htwo_gap q (invPosOf lpsR ((peelAll nd).1[q]'hq_nd)) (Nat.le_of_lt h1)
                                (by rw [invPosOf_hasFvar]; exact (peelAll_hasFvar_false nd hnd_fv).1 _ (List.getElem_mem hq_nd))
                                (by rw [invPosOf_looseBVarsBounded]; exact (peelAll_looseBVarsBounded (nP + i) nd hnd_lb).1 q _ (List.getElem?_eq_getElem hq_nd))]
                              simp only [invPosOf_liftLooseBVars, show q + pfDoms.length = pfDoms.length + q by omega]
                          rw [hfds_eq]
                          congr 1
                          -- Body of `ih_t`
                          have hfds_len_eq : (peelAll ((nd.liftLooseBVars (pfDoms.length - i) 0).liftLooseBVars (flat.length + nMin) pfDoms.length)).1.length = xs.length := by
                            rw [(peelAll_liftLooseBVars _ _ _).1, (peelAll_liftLooseBVars _ _ nd).1]; simp [hxs_len]
                          rw [hfds_len_eq]
                          simp only [ih_body, appSpine_eq_mkAppN, appBVarsDec, appBVarsDown]
                          rw [abstractRange_mkAppN, List.map_append, List.map_append, List.map_singleton,
                            Ix.Kernel.mkAppN_append_eq, Ix.Kernel.mkAppN_append_eq, Expr.mkAppN]
                          change Expr.app (Expr.mkAppN (Expr.mkAppN _ _) _) _ =
                            Expr.app (invPosOf lpsR (Expr.mkAppN _ _)) (invPosOf lpsR (Expr.mkAppN _ _))
                          rw [invPosOf_mkAppN, invPosOf_mkAppN, invPosOf_mkAppN, invPosOf_mkAppN,
                            invPosOf_mkAppN]
                          congr 1
                          · congr 1
                            · -- `withMin`
                              rw [hpvars_ab (e + xs.length) (by omega), Ix.Kernel.mkAppN_append_eq, Ix.Kernel.mkAppN_append_eq]
                              simp only [Expr.abstractRange]
                              have hconst_eq : Expr.const (V.key target) (lpsR.map .param) =
                                  invPosOf lpsR (.const (V.key target) ((List.range lpsR.length).map .param)) := by
                                change Expr.const (V.key target) (lpsR.map .param) =
                                  Expr.const (V.key target) (((List.range lpsR.length).map .param).map (invPosLevel lpsR))
                                rw [hrecLvls_inv]
                              rw [hconst_eq]
                              have hD_eq : nP + flat.length + nMin + pfDoms.length + xs.length = e + xs.length := by omega
                              rw [hD_eq]
                              congr 1
                              · congr 1
                                · congr 1
                                  · apply List.ext_getElem <;> simp [invPosOf, Expr.instantiateLevelParams]
                                · apply List.ext_getElem <;> simp [invPosOf, Expr.instantiateLevelParams]
                              · apply List.ext_getElem <;> simp [invPosOf, Expr.instantiateLevelParams]
                            · -- `idx` args
                              have hleaf_ab : leaf.abstractRange 0 (e + xs.length) 0 =
                                  invPosOf lpsR (peelAll ((nd.liftLooseBVars (pfDoms.length - i) 0).liftLooseBVars (flat.length + nMin) pfDoms.length)).2 := by
                                have htake_all : xs.take xs.length = xs := List.take_length
                                have hleaf_eq : leaf = substBVars (g.params ++ fvs.take i ++ xs.take xs.length) 0
                                    (invPosOf lpsR (peelAll nd).2) := by
                                  dsimp only [leaf]
                                  rw [htake_all, (invPosOf_peelAll lpsR nd).2]
                                rw [hleaf_eq, htwo_gap xs.length (invPosOf lpsR (peelAll nd).2) (Nat.le_refl _)
                                  (by rw [invPosOf_hasFvar]; exact (peelAll_hasFvar_false nd hnd_fv).2)
                                  (by rw [invPosOf_looseBVarsBounded, hxs_len]; exact (peelAll_looseBVarsBounded (nP + i) nd hnd_lb).2)]
                                rw [(peelAll_liftLooseBVars (flat.length + nMin) pfDoms.length _).2,
                                  (peelAll_liftLooseBVars (pfDoms.length - i) 0 nd).2]
                                simp only [List.length_map, List.length_zipIdx, invPosOf_liftLooseBVars, hxs_len,
                                  (peelAll_liftLooseBVars (pfDoms.length - i) 0 nd).1,
                                  Nat.zero_add, show (peelAll nd).1.length + pfDoms.length = pfDoms.length + (peelAll nd).1.length by omega]
                              have hab_args : ∀ (t0 : KExpr) (m0 : Nat),
                                  (t0.abstractRange 0 m0 0).getAppArgs = t0.getAppArgs.map (·.abstractRange 0 m0 0) := by
                                intro t0 m0
                                induction t0 with
                                | app f0 a0 ihf _ =>
                                  simp only [Expr.abstractRange, Expr.getAppArgs, List.map_append, List.map_singleton, ihf]
                                | fvar idx ty => simp only [Expr.abstractRange]; split <;> rfl
                                | _ => rfl
                              rw [List.map_drop, ← hab_args, hleaf_ab, invPosOf_getAppArgs, ← List.map_drop]
                          · -- `fieldApp`
                            rw [abstractRange_mkAppN]
                            congr 1
                            · have hfvs_i : ∃ dom, fvs.getD i default = .fvar (rP + i) dom := by
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < fvs.length)]
                                obtain ⟨dom, hq, _, _⟩ := hfvs_all i hi
                                exact ⟨dom, by
                                  have heq := Option.some.inj ((List.getElem?_eq_getElem (by omega : i < fvs.length)).symm.trans hq)
                                  simp [heq]⟩
                              obtain ⟨dom, hdom⟩ := hfvs_i
                              rw [hdom, Expr.abstractRange]
                              have hin : 0 ≤ rP + i ∧ rP + i < 0 + (e + xs.length) := by omega
                              simp only [hin, and_self, ↓reduceIte, invPosOf, Expr.instantiateLevelParams]
                              exact congrArg Expr.bvar (by omega)
                            · apply List.ext_getElem
                              · simp
                              · intro q h1 h2
                                simp only [List.length_map] at h1
                                obtain ⟨ty, hty⟩ := hxs_fvar_only q (xs[q]'h1) (List.getElem?_eq_getElem h1)
                                simp only [List.getElem_map, List.getElem_range, hty, Expr.abstractRange,
                                  invPosOf, Expr.instantiateLevelParams]
                                have hin : 0 ≤ e + q ∧ e + q < 0 + (e + xs.length) := by omega
                                simp only [hin, and_self, ↓reduceIte]
                                exact congrArg Expr.bvar (by omega)
                    -- Assemble `filterMapM` result `ihs` and show `ihs.map (·.abstractRange 0 (rP + pfDoms.length) 0) = ihTerms_db.map (invPosOf lpsR)`
                    have hihs_build : ∃ ihs : List KExpr,
                        ((List.range x.nF).filterMapM fun i =>
                          match x.kinds.getD i .ordinary with
                          | .ordinary => some none
                          | .recursive t tele => do
                            let fv := fvs.getD i default
                            let (xs, idx) ← g.ihParts t tele (ws.getD i default) (rP + x.nF)
                            let r ← recOf t
                            pure (some (closeLams (xs.map g.binder) (rP + x.nF)
                              (Expr.mkAppN (.const r (lpsR.map .param)) (pvars ++ idx ++ [Expr.mkAppN fv xs]))))) = some ihs ∧
                        (∀ ih_t ∈ ihs, ih_t.fvarsBelow (rP + pfDoms.length) ∧ ih_t.looseBVarsBounded 0 = true) ∧
                        ihs.map (·.abstractRange 0 (rP + pfDoms.length) 0) = ihTerms_db.map (invPosOf lpsR) := by
                      -- Build by prefix induction on `k0 ≤ pfDoms.length` tracking `recs` prefix
                      set stepF : Nat → Option (Option KExpr) := fun i =>
                        match x.kinds.getD i .ordinary with
                        | .ordinary => some none
                        | .recursive t tele => do
                          let fv := fvs.getD i default
                          let (xs, idx) ← g.ihParts t tele (ws.getD i default) (rP + x.nF)
                          let r ← recOf t
                          pure (some (closeLams (xs.map g.binder) (rP + x.nF)
                            (Expr.mkAppN (.const r (lpsR.map .param)) (pvars ++ idx ++ [Expr.mkAppN fv xs]))))
                      -- Use `Classical.choose` to define deterministic `stepG : Nat → Option KExpr`
                      let stepG : Nat → Option KExpr := fun i =>
                        if h : i < pfDoms.length then (hfm_step i h).choose else none
                      have hstep_eq : ∀ i ∈ List.range pfDoms.length, stepF i = some (stepG i) := by
                        intro i hi
                        have hilt : i < pfDoms.length := List.mem_range.mp hi
                        simp only [stepG, hilt, ↓reduceDIte]
                        exact (hfm_step i hilt).choose_spec.1
                      have hfm_ok := option_filterMapM_eq_some stepF stepG (List.range pfDoms.length) hstep_eq
                      refine ⟨(List.range pfDoms.length).filterMap stepG, by rwa [hxnF], ?_, ?_⟩
                      · intro ih_t hmem
                        obtain ⟨m', hm'_r, hm'_eq⟩ := List.mem_filterMap.mp hmem
                        have hm'_lt : m' < pfDoms.length := List.mem_range.mp hm'_r
                        have hm'_n : m' < pfNorm.length := by omega
                        simp only [stepG, hm'_lt, ↓reduceDIte] at hm'_eq
                        have hspec_m := (hfm_step m' hm'_lt).choose_spec.2
                        rw [hm'_eq] at hspec_m
                        cases hrf : isRecField V flat m' (pfNorm[m']'hm'_n) with
                        | none => rw [hrf] at hspec_m; cases hspec_m
                        | some t =>
                          rw [hrf] at hspec_m
                          obtain ⟨ih', hopt', hfv', hlb', -⟩ := hspec_m
                          injection hopt' with hEq; subst hEq; exact ⟨hfv', hlb'⟩
                      -- Relate `(List.range pfDoms.length).filterMap stepG` to `recs = zipWith ... ri rm`
                      have hpair_eq : ((List.range pfDoms.length).filterMap stepG).map
                            (·.abstractRange 0 (rP + pfDoms.length) 0) =
                          ((pfNorm.zipIdx 0).filterMap fun p =>
                            match isRecField V flat (0 + p.2) p.1 with
                            | some t => some (p.2, t)
                            | none => none).map (fun p =>
                              let i := p.1; let t := p.2
                              let dom := pfNorm.getD i default
                              let target := peers.getD t default
                              let tnp := (fop[t]?).getD 0
                              let domL := (dom.liftLooseBVars (pfDoms.length - i) 0).liftLooseBVars (flat.length + nMin) pfDoms.length
                              let fds := (peelAll domL).1
                              let inner := (peelAll domL).2
                              let innerDepth := nP + flat.length + nMin + pfDoms.length + fds.length
                              let withMin := appBVarsDec (appBVarsDec (appBVarsDec
                                (.const (V.key target) ((List.range lpsR.length).map .param))
                                nP (innerDepth - 1)) flat.length (innerDepth - 1 - nP))
                                nMin (innerDepth - 1 - nP - flat.length)
                              let withIdx := appSpine withMin ((Expr.getAppArgs inner).drop tnp)
                              let fieldApp := appBVarsDown (.bvar (pfDoms.length - 1 - i + fds.length)) fds.length
                              invPosOf lpsR (wrapLams (.app withIdx fieldApp) fds (elimLevel off))) := by
                        -- Induct on prefix `m0 ≤ pfDoms.length`
                        have hgo : ∀ m0 (hm0 : m0 ≤ pfDoms.length),
                            ((List.range m0).filterMap stepG).map (·.abstractRange 0 (rP + pfDoms.length) 0) =
                            (((pfNorm.take m0).zipIdx 0).filterMap fun p =>
                              match isRecField V flat (0 + p.2) p.1 with
                              | some t => some (p.2, t)
                              | none => none).map (fun p =>
                                let i := p.1; let t := p.2
                                let dom := pfNorm.getD i default
                                let target := peers.getD t default
                                let tnp := (fop[t]?).getD 0
                                let domL := (dom.liftLooseBVars (pfDoms.length - i) 0).liftLooseBVars (flat.length + nMin) pfDoms.length
                                let fds := (peelAll domL).1
                                let inner := (peelAll domL).2
                                let innerDepth := nP + flat.length + nMin + pfDoms.length + fds.length
                                let withMin := appBVarsDec (appBVarsDec (appBVarsDec
                                  (.const (V.key target) ((List.range lpsR.length).map .param))
                                  nP (innerDepth - 1)) flat.length (innerDepth - 1 - nP))
                                  nMin (innerDepth - 1 - nP - flat.length)
                                let withIdx := appSpine withMin ((Expr.getAppArgs inner).drop tnp)
                                let fieldApp := appBVarsDown (.bvar (pfDoms.length - 1 - i + fds.length)) fds.length
                                invPosOf lpsR (wrapLams (.app withIdx fieldApp) fds (elimLevel off))) := by
                          intro m0
                          induction m0 with
                          | zero => intro _; rfl
                          | succ m' ihm =>
                            intro hm
                            have hm_lt : m' < pfDoms.length := by omega
                            have hm_norm : m' < pfNorm.length := by omega
                            rw [List.range_succ, List.filterMap_append, List.map_append, ihm (by omega),
                              List.take_succ_eq_append_getElem hm_norm, List.zipIdx_append,
                              List.filterMap_append, List.map_append]
                            congr 1
                            simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hm_norm),
                              List.zipIdx_singleton, Nat.zero_add, List.filterMap_cons,
                              List.filterMap_nil, stepG, hm_lt, ↓reduceDIte]
                            have hspec_m := (hfm_step m' hm_lt).choose_spec.2
                            generalize (hfm_step m' hm_lt).choose = opt_m at hspec_m ⊢
                            cases hrf : isRecField V flat m' (pfNorm[m']'hm_norm) with
                            | none =>
                              rw [hrf] at hspec_m
                              simp [hspec_m]
                            | some t =>
                              rw [hrf] at hspec_m
                              obtain ⟨ih_t, hopt_eq, _, _, target, hpeer_t, hab_t⟩ := hspec_m
                              have hnd_getD : pfNorm.getD m' default = pfNorm[m']'hm_norm := by
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_norm]
                                exact Option.getD_some
                              have hpeer_getD : peers.getD t default = target := by
                                rw [List.getD_eq_getElem?_getD, hpeer_t]; exact Option.getD_some
                              simp only [hopt_eq, List.map_singleton, hnd_getD, hpeer_getD]
                              exact congrArg List.singleton hab_t
                        simpa [List.take_of_length_le (by omega : pfNorm.length ≤ pfDoms.length)] using
                          hgo pfDoms.length (Nat.le_refl _)
                      rw [hpair_eq]
                      -- Relate `(pfNorm.zipIdx 0).filterMap ...` to `List.zip ri rm` via `hfm_spec`
                      have hzip_eq : ((pfNorm.zipIdx 0).filterMap fun p =>
                          match isRecField V flat (0 + p.2) p.1 with
                          | some t => some (p.2, t)
                          | none => none) = List.zip ri rm := by
                        have hmap1 : ∀ (l : List (KExpr × Nat)),
                            ((l.filterMap fun p =>
                              match isRecField V flat (0 + p.2) p.1 with
                              | some t => some (p.2, t, (peelAll p.1).1.length)
                              | none => none).map fun q => (q.1, q.2.1)) =
                            (l.filterMap fun p =>
                              match isRecField V flat (0 + p.2) p.1 with
                              | some t => some (p.2, t)
                              | none => none) := by
                          intro l
                          induction l with
                          | nil => rfl
                          | cons hd tl iht =>
                            simp only [List.filterMap_cons]
                            cases isRecField V flat (0 + hd.2) hd.1 with
                            | none => dsimp only; exact iht
                            | some t => dsimp only; simp only [List.map_cons, iht]
                        rw [← hmap1 (pfNorm.zipIdx 0), hfm_spec]
                        have hgo : ∀ (l1 l2 : List Nat),
                            (List.zipWith (fun i t => (i, t, (peelAll (pfNorm.getD (i - 0) default)).1.length)) l1 l2).map
                              (fun q => (q.1, q.2.1)) = List.zip l1 l2 := by
                          intro l1
                          induction l1 with
                          | nil => intro _; rfl
                          | cons a as iha =>
                            intro l2
                            cases l2 with
                            | nil => rfl
                            | cons b bs =>
                              simp only [List.zipWith_cons_cons, List.map_cons, List.zip_cons_cons, iha bs]
                        exact hgo ri rm
                      rw [hzip_eq]
                      apply List.ext_getElem
                      · simp [hih_db_len, hrm_len]
                      · intro l h1 h2
                        simp only [List.length_map, List.length_zip, hrm_len, Nat.min_self] at h1
                        have hl_ri : l < ri.length := by omega
                        have hl_rm : l < rm.length := by omega
                        obtain ⟨target, dom, hpeer_l, hdom_l, hdb_l⟩ :=
                          hih_db_spec l (ri[l]'hl_ri) (List.getElem?_eq_getElem hl_ri)
                        simp only [Nat.zero_add, List.getElem?_eq_getElem hl_rm, Option.getD_some] at hpeer_l hdb_l
                        have hdom_getD : pfNorm.getD (ri[l]'hl_ri) default = dom := by
                          rw [List.getD_eq_getElem?_getD, hdom_l]; exact Option.getD_some
                        have hpeer_getD : peers.getD (rm[l]'hl_rm) default = target := by
                          rw [List.getD_eq_getElem?_getD, hpeer_l]; exact Option.getD_some
                        have hdb_eq : ihTerms_db[l]'(by omega) = _ :=
                          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hdb_l)
                        simp only [List.getElem_map, List.getElem_zip, hdom_getD, hpeer_getD, hdb_eq]
                    obtain ⟨ihs, hihs_fm, hihs_closed, hihs_ab⟩ := hihs_build
                    -- Step 4: Final assembly of `classGenRule` = `some (invPosOf lpsR gen_pos)`
                    set allBs := pre ++ fvs.map g.binder
                    have hall_len : allBs.length = rP + pfDoms.length := by
                      simp [allBs, hfvs_len, rP]
                    have hcl_eq : closeLams allBs 0 (Expr.mkAppN (g.slotVar (flat.length + minorIdx)) (fvs ++ ihs)) =
                        invPosOf lpsR gen_pos := by
                      have hbm_eq : g.bm = bmeta (invPosLevel lpsR (elimLevel off)) := by
                        rw [← hA.g_elim]; rfl
                      have hall_bm : ∀ b ∈ allBs, b.2 = bmeta (invPosLevel lpsR (elimLevel off)) := by
                        intro b hb
                        rcases List.mem_append.mp hb with h1 | h2
                        · exact (hpre_bm b h1).trans hbm_eq
                        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; exact hbm_eq
                      have hcl_ab := closeLams_uniform_abstractRange_bs 0 (invPosLevel lpsR (elimLevel off))
                        allBs (Expr.mkAppN (g.slotVar (flat.length + minorIdx)) (fvs ++ ihs)) hall_bm
                      rw [abstractRange_zero] at hcl_ab
                      rw [hcl_ab, hgen_eq, invPosOf_wrapLams, invPosOf_wrapLams, ← wrapLams_append]
                      congr 1
                      · rw [Nat.zero_add, hall_len, abstractRange_mkAppN, List.map_append,
                          Ix.Kernel.mkAppN_append_eq, hcb_eq, invPosOf_mkAppN, hihs_ab]
                        congr 1
                        simp only [fieldBVars, appSpine_eq_mkAppN, invPosOf_mkAppN]
                        congr 1
                        · simp only [ClassGen.slotVar, hA.g_nP, Expr.abstractRange]
                          have hin : 0 ≤ nP + (flat.length + minorIdx) ∧
                              nP + (flat.length + minorIdx) < 0 + (rP + pfDoms.length) := by omega
                          simp only [hin, and_self, ↓reduceIte, invPosOf, Expr.instantiateLevelParams]
                          exact congrArg Expr.bvar (by omega)
                        · apply List.ext_getElem
                          · simp [hfvs_len]
                          · intro i h1 h2
                            simp only [List.length_map, hfvs_len] at h1
                            obtain ⟨ty, hty⟩ := hfvs_fvar_only i (fvs[i]'(by omega)) (List.getElem?_eq_getElem (by omega))
                            simp only [List.getElem_map, List.getElem_range, hty, Expr.abstractRange,
                              invPosOf, Expr.instantiateLevelParams]
                            have hin : 0 ≤ rP + i ∧ rP + i < 0 + (rP + pfDoms.length) := by omega
                            simp only [hin, and_self, ↓reduceIte]
                            exact congrArg Expr.bvar (by omega)
                      · simp only [allBs, List.zipIdx_append, List.map_append, Nat.zero_add]
                        rw [List.map_append, List.map_append] at hpre_ab
                        rw [hpre_ab]
                        congr 1
                        have hfvs_shift : ((fvs.map g.binder).zipIdx rP).map (fun p => p.1.1.abstractRange 0 p.2 0) =
                            (fvs.zipIdx 0).map (fun p => p.1.fvarTypeD.abstractRange 0 (rP + p.2) 0) := by
                          have hgo : ∀ (m0 : Nat) (l : List KExpr),
                              ((l.map g.binder).zipIdx (rP + m0)).map (fun p => p.1.1.abstractRange 0 p.2 0) =
                              (l.zipIdx m0).map (fun p => p.1.fvarTypeD.abstractRange 0 (rP + p.2) 0) := by
                            intro m0 l
                            induction l generalizing m0 with
                            | nil => rfl
                            | cons hd tl ih =>
                              simp only [List.map_cons, List.zipIdx_cons, ClassGen.binder]
                              congr 1
                              have hrec := ih (m0 + 1)
                              rwa [show rP + (m0 + 1) = rP + m0 + 1 by omega] at hrec
                          simpa using hgo 0 fvs
                        rw [hfvs_shift, ← hdoms_op, ← hbs_op_eq, invPosOf_liftIndices, liftIndices, ← hdoms_a]
                        have hgo : ∀ (m0 : Nat) (l : List (KExpr × BinderMeta)),
                            ((l.map (fun p => (invPosOf lpsR p.1,
                              { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw }))).zipIdx m0).map
                              (fun p => p.1.1.liftLooseBVars (flat.length + nMin) (0 + p.2)) =
                            (((l.map Prod.fst).map (invPosOf lpsR)).zipIdx m0).map
                              (fun p => p.1.liftLooseBVars (flat.length + nMin) p.2) := by
                          intro m0 l
                          induction l generalizing m0 with
                          | nil => rfl
                          | cons hd tl ih =>
                            simp only [List.map_cons, List.zipIdx_cons]
                            congr 1
                            · rw [Nat.zero_add]
                            · exact ih (m0 + 1)
                        simpa [List.map_map, Function.comp_def] using hgo 0 bs_a
                    have hall_ok : ∀ i (p : KExpr × BinderMeta), allBs[i]? = some p → p.1.fvarsBelow i ∧ p.1.looseBVarsBounded 0 = true := by
                      intro i p hp
                      by_cases h1 : i < rP
                      · rw [List.getElem?_append_left h1] at hp; exact hpre_ok i p hp
                      · rw [List.getElem?_append_right (by omega), List.getElem?_map] at hp
                        have hlt : i - rP < pfDoms.length := by
                          cases hq0 : fvs[i - rP]? with
                          | none => rw [hq0] at hp; cases hp
                          | some _ => exact hfvs_len ▸ (List.getElem?_eq_some_iff.mp hq0).1
                        obtain ⟨dom, hq, hfv, hlb⟩ := hfvs_all (i - rP) hlt
                        rw [hq] at hp; simp only [Option.map_some, Option.some.injEq] at hp; subst hp
                        exact ⟨by simpa [ClassGen.binder, Expr.fvarTypeD, show rP + (i - rP) = i by omega] using hfv,
                          by simpa [ClassGen.binder, Expr.fvarTypeD] using hlb⟩
                    have hbody_fv : (Expr.mkAppN (g.slotVar (flat.length + minorIdx)) (fvs ++ ihs)).fvarsBelow allBs.length := by
                      refine fvarsBelow_mkAppN_mrs (by simp only [ClassGen.slotVar, hA.g_nP, hall_len]; show nP + (flat.length + minorIdx) < rP + pfDoms.length; omega)
                        fun a ha => ?_
                      rcases List.mem_append.mp ha with h1 | h2
                      · obtain ⟨q, hq⟩ := List.getElem?_of_mem h1
                        have hq_lt : q < pfDoms.length := hfvs_len ▸ (List.getElem?_eq_some_iff.mp hq).1
                        obtain ⟨_, hq'⟩ := hfvs_fvar_only q a hq
                        rw [hq', hall_len]; show rP + q < rP + pfDoms.length; omega
                      · exact hall_len ▸ (hihs_closed a h2).1
                    have hbody_lb : (Expr.mkAppN (g.slotVar (flat.length + minorIdx)) (fvs ++ ihs)).looseBVarsBounded 0 = true := by
                      refine looseBVarsBounded_mkAppN_mrs (by simp only [ClassGen.slotVar]; rfl) fun a ha => ?_
                      rcases List.mem_append.mp ha with h1 | h2
                      · exact hfvs_lb a h1
                      · exact (hihs_closed a h2).2
                    refine ⟨?_, hcl_eq ▸ closeLams_hasFvar_false (fun i p hp => (hall_ok i p hp).1) hbody_fv,
                      hcl_eq ▸ closeLams_looseBVarsBounded (fun p hp => by obtain ⟨i, hi⟩ := List.getElem?_of_mem hp; exact (hall_ok i p hi).2) hbody_lb⟩
                    unfold classGenRule
                    rw [hpre_is]
                    simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
                    refine ⟨(flat.length + minorIdx, .minor k x.cv.name (ctorIhs x)), hfind_slot,
                      (fvs, res), hxnF ▸ hopen_fvs, ws, hws_eq, ihs, ?_, hcl_eq⟩
                    simp only [Bind.bind, Pure.pure] at hihs_fm
                    exact hihs_fm

/-- Syntactic binder-`PropWhen` alignment of `classGenRecTy`: all `g.pre.length + ci.nIdx` leading
`∀`-binders and the major-premise binder carry `g.bm.pw = Level.zeronessOf g.elim`. -/
theorem classGenRecTy_stripPis_pw {g : ClassGen .anon} {c : Nat} {rty : KExpr}
    (hpre_bm : ∀ bm ∈ g.pre, bm.2 = g.bm)
    (hgen : classGenRecTy g c = some rty) :
    ∃ bs maj concl,
      rty.stripPis (g.pre.length + (g.cls.getD c default).nIdx) = some (bs, .forallE maj concl g.bm) ∧
      ∀ bm ∈ bs, bm.2 = g.bm := by
  unfold classGenRecTy at hgen
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hgen
  obtain ⟨⟨ifs, maj⟩, hmaj, hrty_eq⟩ := hgen
  -- Recover `ifs.length = (g.cls.getD c default).nIdx`
  have hifs_len : ifs.length = (g.cls.getD c default).nIdx := by
    have hlen : ∀ (n d : Nat) (e r : KExpr) (fs : List KExpr),
        openPisAtFvars n e d = some (fs, r) → fs.length = n := by
      intro n
      induction n with
      | zero =>
        intro d e r fs h
        simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
      | succ n' ih =>
        intro d e r fs h
        cases e with
        | forallE dm bo _ =>
          simp only [openPisAtFvars] at h
          cases hop' : openPisAtFvars n' (bo.instantiate1 (.fvar d dm)) (d + 1) with
          | none => rw [hop'] at h; cases h
          | some q' =>
            rw [hop'] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1]; simp [ih _ _ _ _ hop']
        | _ => cases h
    unfold ClassGen.major at hmaj
    simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hmaj
    obtain ⟨ty, _, ⟨ifs', rest'⟩, hop, hifs_eq, _⟩ := hmaj
    rw [← hifs_eq]
    exact hlen _ _ _ _ _ hop
  rw [← hrty_eq, closeTelescope_append]
  set prefixBs := g.pre ++ ifs.map g.binder
  have hpref_len : prefixBs.length = g.pre.length + (g.cls.getD c default).nIdx := by
    simp [prefixBs, hifs_len]
  have hpref_bm : ∀ bm ∈ prefixBs, bm.2 = bmeta g.elim := by
    intro bm hbm
    rcases List.mem_append.mp hbm with h1 | h2
    · exact hpre_bm bm h1
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
  have hct := closeTelescope_uniform_abstractRange_bs 0 g.elim prefixBs
    (closeTelescope [(maj, g.bm)] (0 + prefixBs.length)
      (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (g.pre.length + ifs.length) maj])))
    hpref_bm
  rw [abstractRange_zero] at hct
  rw [hct, ← hpref_len]
  have hds_len : (prefixBs.zipIdx.map fun p => p.1.1.abstractRange 0 (0 + p.2) 0).length = prefixBs.length := by
    simp
  rw [← hds_len, stripPis_wrapForalls]
  refine ⟨(prefixBs.zipIdx.map fun p => p.1.1.abstractRange 0 (0 + p.2) 0).map (·, bmeta g.elim),
    maj.abstractRange 0 (0 + prefixBs.length) 0,
    (((g.motVar c).mkAppN (ifs ++ [.fvar (g.pre.length + ifs.length) maj])).abstract1
      (0 + prefixBs.length)).abstractRange 0 (0 + prefixBs.length) 1,
    ?_, fun bm hbm => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hbm; rfl⟩
  simp only [closeTelescope, Expr.abstractRange, hds_len]

/-- Syntactic binder-`PropWhen` alignment of `classGenRule`: all `g.pre.length + x.nF` leading
`λ`-binders carry `g.bm.pw = Level.zeronessOf g.elim`. -/
theorem classGenRule_stripLams_pw {g : ClassGen .anon} {recOf : Nat → Option KKey}
    {rlvls : List KLevel} {c : Nat} {x : ClassCtor .anon} {rhs : KExpr}
    (hpre_bm : ∀ bm ∈ g.pre, bm.2 = g.bm)
    (hgen : classGenRule g recOf rlvls c x = some rhs) :
    ∃ bs rbody,
      rhs.stripLams (g.pre.length + x.nF) = some (bs, rbody) ∧
      ∀ bm ∈ bs, bm.2 = g.bm := by
  unfold classGenRule at hgen
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hgen
  obtain ⟨⟨s, sl⟩, _, ⟨fvs, res⟩, hop, ws, _, ihs, _, hrhs_eq⟩ := hgen
  have hfvs_len : fvs.length = x.nF := by
    have hlen : ∀ (n d : Nat) (e r : KExpr) (fs : List KExpr),
        openPisAtFvars n e d = some (fs, r) → fs.length = n := by
      intro n
      induction n with
      | zero =>
        intro d e r fs h
        simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; rfl
      | succ n' ih =>
        intro d e r fs h
        cases e with
        | forallE dm bo _ =>
          simp only [openPisAtFvars] at h
          cases hop' : openPisAtFvars n' (bo.instantiate1 (.fvar d dm)) (d + 1) with
          | none => rw [hop'] at h; cases h
          | some q' =>
            rw [hop'] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1]; simp [ih _ _ _ _ hop']
        | _ => cases h
    exact hlen _ _ _ _ _ hop
  set allBs := g.pre ++ fvs.map g.binder
  have hall_len : allBs.length = g.pre.length + x.nF := by simp [allBs, hfvs_len]
  have hall_bm : ∀ bm ∈ allBs, bm.2 = g.bm := by
    intro bm hbm
    rcases List.mem_append.mp hbm with h1 | h2
    · exact hpre_bm bm h1
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
  rw [← hrhs_eq, ← hall_len, stripLams_closeLams_zero]
  refine ⟨_, _, rfl, fun bm hbm => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hbm
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  rw [List.getElem?_zipIdx] at hi
  cases hget : allBs[i]? with
  | none => rw [hget] at hi; cases hi
  | some b =>
    rw [hget] at hi; simp only [Option.map_some, Option.some.injEq] at hi
    rw [← hi]
    exact hall_bm b (List.mem_of_getElem? hget)

/-- `specPrefix` element extraction. -/
theorem specPrefix_getElem? :
    ∀ (sp args : List KExpr) (l p : Nat) (s : KExpr),
      specPrefix sp args l = true → sp[p]? = some s →
      args[p]? = some (s.liftLooseBVars l 0)
  | [], _, _, _, _, _, hp => by simp at hp
  | _ :: _, [], _, _, _, h, _ => by simp [specPrefix] at h
  | s0 :: sr, a0 :: ar, l, p, s, h, hp => by
    simp only [specPrefix, Bool.and_eq_true, beq_iff_eq] at h
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
      simp [h.1]
    | succ p' =>
      simp only [List.getElem?_cons_succ] at hp ⊢
      exact specPrefix_getElem? sr ar l p' s h.2 hp

/-- `FvarLeavesMatch` is preserved when appending more free variables to the telescope. -/
theorem fvarLeavesMatch_append_right {fvs more : List (Expr md)} {e : Expr md}
    (h : FvarLeavesMatch fvs e) : FvarLeavesMatch (fvs ++ more) e := by
  intro l hl
  obtain ⟨fv, hfv, hty⟩ := h l hl
  have hi : l.1 < fvs.length := (List.getElem?_eq_some_iff.mp hfv).1
  exact ⟨fv, by rw [List.getElem?_append_left hi]; exact hfv, hty⟩

/-- `FvarLeavesMatch` is preserved by `instantiate1`. -/
theorem fvarLeavesMatch_instantiate1 {fvs : List (Expr md)} {a : Expr md}
    (ha : FvarLeavesMatch fvs a) :
    ∀ (k : Nat) (e : Expr md), FvarLeavesMatch fvs e → FvarLeavesMatch fvs (e.instantiate1 a k) := by
  intro k e
  induction e generalizing k with
  | bvar i =>
    intro _ l hl
    simp only [Expr.instantiate1] at hl
    split at hl
    · exact ha l hl
    · split at hl <;> simp [Expr.fvarLeaves] at hl
  | fvar _ _ _ => intro he l hl; exact he l hl
  | sort _ | const _ _ | lit _ => intro _ l hl; simp [Expr.instantiate1, Expr.fvarLeaves] at hl
  | app f0 a0 ihf iha =>
    intro he l hl
    simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with h1 | h2
    · exact ihf k (fun x hx => he x (by simp [Expr.fvarLeaves, hx])) l h1
    · exact iha k (fun x hx => he x (by simp [Expr.fvarLeaves, hx])) l h2
  | lam t0 b0 _ iht ihb | forallE t0 b0 _ iht ihb =>
    intro he l hl
    simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with h1 | h2
    · exact iht k (fun x hx => he x (by simp [Expr.fvarLeaves, hx])) l h1
    · exact ihb (k + 1) (fun x hx => he x (by simp [Expr.fvarLeaves, hx])) l h2
  | letE t0 v0 b0 _ iht ihv ihb =>
    intro he l hl
    simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (h1 | h2) | h3
    · exact iht k (fun x hx => he x (by simp [Expr.fvarLeaves, hx])) l h1
    · exact ihv k (fun x hx => he x (by simp [Expr.fvarLeaves, hx])) l h2
    · exact ihb (k + 1) (fun x hx => he x (by simp [Expr.fvarLeaves, hx])) l h3
  | proj _ _ e0 ihe =>
    intro he l hl
    simp only [Expr.instantiate1, Expr.fvarLeaves] at hl
    exact ihe k (fun x hx => he x (by simp [Expr.fvarLeaves, hx])) l hl

/-- Opening `n` leading Π-binders from a closed expression produces a self-consistent fvar
telescope satisfying `FvarLeavesMatch`. -/
theorem openPisAtFvars_params_fvarLeavesMatch_aux :
    ∀ (n : Nat) (pref : List (Expr md)) (e : Expr md) (fvs : List (Expr md)) (rest : Expr md),
      (∀ v ∈ pref, FvarLeavesMatch pref v) →
      FvarLeavesMatch pref e →
      openPisAtFvars n e pref.length = some (fvs, rest) →
      (∀ v ∈ pref ++ fvs, FvarLeavesMatch (pref ++ fvs) v) ∧
        FvarLeavesMatch (pref ++ fvs) rest
  | 0, pref, e, fvs, rest, hpref, he, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    simpa using And.intro hpref he
  | n + 1, pref, e, fvs, rest, hpref, he, hop => by
    cases e with
    | forallE dm bo _ =>
      simp only [openPisAtFvars] at hop
      cases hop' : openPisAtFvars n (bo.instantiate1 (.fvar pref.length dm)) (pref.length + 1) with
      | none => rw [hop'] at hop; cases hop
      | some p =>
        rcases p with ⟨rest_fvs, rest'⟩
        rw [hop'] at hop; simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        have hdm : FvarLeavesMatch pref dm := fun x hx => he x (by simp [Expr.fvarLeaves, hx])
        have hbo : FvarLeavesMatch pref bo := fun x hx => he x (by simp [Expr.fvarLeaves, hx])
        set fv := Expr.fvar pref.length dm
        set pref' := pref ++ [fv]
        have hfv_flm : FvarLeavesMatch pref' fv := by
          intro l hl
          simp only [fv, Expr.fvarLeaves, List.mem_cons] at hl
          rcases hl with rfl | hl'
          · exact ⟨fv, by simp [pref'], rfl⟩
          · exact fvarLeavesMatch_append_right hdm l hl'
        have hpref' : ∀ v ∈ pref', FvarLeavesMatch pref' v := by
          intro v hv
          rcases List.mem_append.mp hv with h1 | h2
          · exact fvarLeavesMatch_append_right (hpref v h1)
          · rw [List.mem_singleton.mp h2]; exact hfv_flm
        have hbo' : FvarLeavesMatch pref' (bo.instantiate1 fv) :=
          fvarLeavesMatch_instantiate1 hfv_flm 0 bo (fvarLeavesMatch_append_right hbo)
        have hlen' : pref'.length = pref.length + 1 := by simp [pref']
        have hrec := openPisAtFvars_params_fvarLeavesMatch_aux n pref'
          (bo.instantiate1 fv) rest_fvs rest' hpref' hbo' (hlen' ▸ hop')
        simpa [pref', fv, List.append_assoc] using hrec
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _
    | proj _ _ _ => cases hop

/-- Opening `nP` binders from a closed type (`e.hasFvar = false`) at index `0` produces
`params` where every `p ∈ params` satisfies `FvarLeavesMatch params p`. -/
theorem openPisAtFvars_params_fvarLeavesMatch {nP : Nat} {e : Expr md} {params : List (Expr md)}
    {rest : Expr md} (hclosed : e.hasFvar = false)
    (hop : openPisAtFvars nP e 0 = some (params, rest)) :
    ∀ p ∈ params, FvarLeavesMatch params p :=
  (openPisAtFvars_params_fvarLeavesMatch_aux nP [] e params rest
    (fun _ h => nomatch h) (FvarLeavesMatch.of_hasFvar_false hclosed) hop).1

/-- **Headline K.53′ / `RecCtorFieldsCheckedJ` bridge** from `FlatClassGenAligned` and
`fieldsClassify`: proves every field of `RecCtorFieldsCheckedJ` (including `x.tyN.stripPis`
scoping and automatic `ExprEqPW.refl` parameter agreement from `specPrefix` on auxiliary classes
with `tele = 0` or closed parameters, and uniform parameters on root members). -/
theorem fieldsClassify_recCtorChecked {J : JudgementsW .anon} {env : Env .anon}
    {spec : UniformBlockSpec .anon} {V : ReconView} {f : Nat} {flat : List FlatEntry}
    {fop : List Nat} {off : Nat} {lpsR : List LevelParam} {g : ClassGen .anon}
    {memberSynTys : List KExpr} {link : List KExpr → List KExpr → Prop}
    {c j : Nat} {ci : TargetMajor .anon} {x : ClassCtor .anon}
    (hA : FlatClassGenAligned V f flat fop off spec.nP lpsR g)
    (hparams_flm : ∀ p ∈ g.params, FvarLeavesMatch g.params p)
    (hc : c < flat.length) (hci : g.cls[c]? = some ci) (hj : (hA.entry c hc).cs[j]? = some x)
    (haddr_key : ∀ k a, (env.find? k).isSome = true → V.addr k = some a → k = V.key a)
    -- Result head/indices and link predicate on opened constructor `(dfvs, dres, ws)`
    (hdres_ok : ∀ cty np after pfDoms ri rm pfRet pfNorm, ∀ effNorm : List KExpr,
      V.ctor (hA.entry c hc).indD.blk (hA.entry c hc).indD.idx j = some (cty, np) →
      peelMotiveParams spec.nP (hA.entry c hc).ek.aux (hA.entry c hc).ek.params np 0
        (exprInstLevels (hA.entry c hc).ek.levels cty) = some after →
      fieldsClassify V f flat 0 0 after = some (pfDoms, ri, rm, pfRet, pfNorm) →
      x.tyN = wrapForalls (substBVars g.params x.nF (invPosOf lpsR pfRet))
        (effNorm.zipIdx.map fun p => substBVars g.params p.2 (invPosOf lpsR p.1)) g.elim →
      (∃ us_r, pfRet.getAppFn = .const (V.key (hA.entry c hc).ek.addr) us_r) ∧
      pfRet.getAppArgs.length = ci.nPc + ci.nIdx ∧
      (∀ a ∈ pfRet.getAppArgs.drop ci.nPc, exprMemberFree spec.memberNames (invPosOf lpsR a) = true) ∧
      (c < spec.members.length → pfRet.getAppArgs.take spec.nP =
        (List.range spec.nP).map fun p => .bvar (spec.nP + pfDoms.length - 1 - p)) ∧
      (∀ i nd, pfNorm[i]? = some nd →
        match isRecField V flat i nd with
        | none => True
        | some t =>
          nd.constsResolve env = true ∧
          ∃ hlt : t < flat.length,
            let et := (hA.entry t hlt).ek
            let ct := (hA.entry t hlt).ci
            let leafR := (peelAll nd).2
            let tele := (peelAll nd).1.length
            (∀ d ∈ (peelAll nd).1, exprMemberFree spec.memberNames (invPosOf lpsR d) = true) ∧
            leafR.getAppArgs.length = ct.nPc + ct.nIdx ∧
            (∀ a ∈ leafR.getAppArgs.drop ct.nPc, exprMemberFree spec.memberNames (invPosOf lpsR a) = true) ∧
            (et.aux = false →
              (∀ k_fn us_fn, leafR.getAppFn = .const k_fn us_fn →
                us_fn.length = et.levels.length ∧
                ∀ φ : LevelParam → Nat,
                  (us_fn.map (invPosLevel lpsR)).map (Level.eval φ) = ct.lvls.map (Level.eval φ)) ∧
              leafR.getAppArgs.take ct.nPc =
                (List.range ct.nPc).map fun p => .bvar (spec.nP + i + tele - 1 - p)) ∧
            (et.aux = true → tele = 0 ∨ ∀ s ∈ et.params, s.looseBVarsBounded 0 = true)))
    (hlink : ∀ dfvs dres ws,
      openPisAtFvars x.nF x.tyD spec.nP = some (dfvs, dres) →
      targetPiDomsWith dfvs x.tyN = some ws →
      link dfvs ws) :
    RecCtorFieldsCheckedJ J env spec g memberSynTys link c ci x := by
  set hE := hA.entry c hc
  have hci_eq : ci = hE.ci := Option.some.inj (hci.symm.trans hE.ci_at); subst hci_eq
  obtain ⟨cty, np, raw, after, pfDoms, ri, rm, pfRet, pfNorm, effNorm,
    hctor, hnp, hx_name, htarget, hcty_fv, hcty_lb, hpeel_raw, hpeel_m, hfc,
    hpfd_len, hxnF, hxkinds, hinst_tyD, heff_len, heffNorm_ok, htyN_eq, hpfNorm_ok⟩ := hE.ctor_aligned j x hj
  obtain ⟨hpfd_peel, hpfr_peel, hnorm_len, hrm_len, _, _, _⟩ := fieldsClassify_spec 0 hfc
  obtain ⟨hds_ok, hds_ab⟩ := hA.entry_ds_abstractRange hc
  obtain ⟨hret_fn, hret_alen, hret_idxmf, hret_par, hfields_spec⟩ :=
    hdres_ok cty np after pfDoms ri rm pfRet pfNorm effNorm hctor hpeel_m hfc htyN_eq
  -- `x.tyD` fvarsBelow / looseBVarsBounded / abstractRange
  have hfv_tc : (targetCtorAt hE.ci x.cv).fvarsBelow spec.nP :=
    fvarsBelow_of_hasFvar_false _ (by rw [htarget, invPosOf_hasFvar]; exact hcty_fv)
  have hlb_tc : (targetCtorAt hE.ci x.cv).looseBVarsBounded 0 = true := by
    rw [htarget, invPosOf_looseBVarsBounded]; exact hcty_lb
  obtain ⟨htyD_fv, htyD_lift⟩ := instPisWith_abstractRange hE.ci.ds hfv_tc hds_ok hinst_tyD
  have htyD_lb : x.tyD.looseBVarsBounded 0 = true :=
    instPisWith_looseBVarsBounded hE.ci.ds hlb_tc (fun a ha => (hds_ok a ha).1) hinst_tyD
  have htyD_ab : x.tyD.abstractRange 0 spec.nP 0 = invPosOf lpsR after := by
    have hp_lift := peelMotiveParams_eq_instPisAtLift spec.nP hE.ek.aux hE.ek.params np 0
      (exprInstLevels hE.ek.levels cty)
    rw [hp_lift] at hpeel_m
    have hinv := invPosOf_instPisAtLift lpsR _ _ _ hpeel_m
    rw [hds_ab, htarget,
      abstractRange_of_hasFvar_false (by rw [invPosOf_hasFvar]; exact hcty_fv)] at htyD_lift
    have harg_eq : (List.map (fun i => invPosOf lpsR (substParamFor i spec.nP hE.ek.aux hE.ek.params))
          (List.range hE.indD.np)) =
        (List.map (invPosOf lpsR) (List.map (fun i => substParamFor (0 + i) spec.nP hE.ek.aux hE.ek.params)
          (List.range np))) := by
      rw [hnp, List.map_map]; apply List.map_congr_left; intro i _; simp
    rw [harg_eq, hinv] at htyD_lift
    exact Option.some.inj htyD_lift.symm
  have hafter_lb : after.looseBVarsBounded spec.nP = true := by
    have := abstractRange_looseBVarsBounded (d := 0) (k := spec.nP) 0 x.tyD htyD_lb
    rw [htyD_ab, invPosOf_looseBVarsBounded] at this; simpa using this
  have hafter_fv : after.hasFvar = false := by
    have := abstractRange_hasFvar_false (k := spec.nP) 0 x.tyD htyD_fv
    rw [htyD_ab, invPosOf_hasFvar] at this; exact this
  have hpfRet_lb : pfRet.looseBVarsBounded (spec.nP + pfDoms.length) = true := by
    have h1 := (peelAll_looseBVarsBounded spec.nP after hafter_lb).2
    rwa [← hpfd_peel, ← hpfr_peel] at h1
  have hpfRet_fv : pfRet.hasFvar = false := by
    have h1 := (peelAll_hasFvar_false after hafter_fv).2
    rwa [← hpfr_peel] at h1
  -- Open `x.nF` binders of `x.tyD` at `spec.nP`
  obtain ⟨bs_a, hstrip_a, hdoms_a⟩ := stripPis_eq_of_peelAll after
  rw [← hpfd_peel] at hstrip_a hdoms_a
  rw [← hpfr_peel] at hstrip_a
  have hstrip_a_inv : (invPosOf lpsR after).stripPis pfDoms.length =
      some (bs_a.map (fun p => (invPosOf lpsR p.1,
        { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw })),
        invPosOf lpsR pfRet) := by
    have hgo : ∀ (n : Nat) (e r : KExpr) (bs : List (KExpr × BinderMeta)),
        e.stripPis n = some (bs, r) →
        (invPosOf lpsR e).stripPis n =
          some (bs.map (fun p => (invPosOf lpsR p.1,
            { p.2 with pw := Level.substPW (List.range lpsR.length) (lpsR.map .param) p.2.pw })),
            invPosOf lpsR r) := by
      intro n
      induction n with
      | zero =>
        intro e r bs hs
        simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs; rfl
      | succ n' ih =>
        intro e r bs hs
        cases e with
        | forallE dm bo bm =>
          simp only [Expr.stripPis, Option.map_eq_some_iff] at hs
          obtain ⟨⟨bs₁, r₁⟩, hs₁, hp⟩ := hs
          injection hp with hbs₁ hr₁; subst hbs₁ hr₁
          have hrec := ih bo r₁ bs₁ hs₁
          change ((invPosOf lpsR bo).stripPis n').map (fun p => ((invPosOf lpsR dm, _) :: p.1, p.2)) = _
          rw [hrec]; rfl
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _
        | proj _ _ _ => cases hs
    exact hgo pfDoms.length after pfRet bs_a hstrip_a
  rw [← htyD_ab] at hstrip_a_inv
  obtain ⟨dfvs, dres, hopen⟩ := openPisAtFvars_of_abstractRange_stripPis pfDoms.length spec.nP htyD_fv htyD_lb hstrip_a_inv
  obtain ⟨hdfvs_len, hdfvs_all, hdres_fv, hdres_lb, bs_op, hstrip_op, _⟩ :=
    openPisAtFvars_abstractRange pfDoms.length spec.nP htyD_fv htyD_lb hopen
  rw [hstrip_a_inv] at hstrip_op
  injection Option.some.inj hstrip_op with _ hdres_ab
  have hdfvs_lb : ∀ v ∈ dfvs, v.looseBVarsBounded 0 = true := by
    intro v hv
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
    have hi_lt : i < pfDoms.length := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
    obtain ⟨dom, hi', _, _⟩ := hdfvs_all i hi_lt
    rw [Option.some.inj (hi.symm.trans hi')]; rfl
  have hdfvs_fvar_only : ∀ (i : Nat) (v : KExpr), dfvs[i]? = some v → ∃ ty, v = .fvar (spec.nP + i) ty := by
    intro i v hv
    have hi_lt : i < pfDoms.length := by have := (List.getElem?_eq_some_iff.mp hv).1; omega
    obtain ⟨dom, hi', _, _⟩ := hdfvs_all i hi_lt
    exact ⟨dom, Option.some.inj (hv.symm.trans hi')⟩
  -- `dres` exact `substBVars` recovery (via `dres.abstractRange 0 (spec.nP + pfDoms.length) 0 = invPosOf lpsR pfRet`)
  -- Actually we directly use `hdres_ab : dres.abstractRange 0 (spec.nP + pfDoms.length) 0 = invPosOf lpsR pfRet`!
  -- Wait: recover `dres = substBVars (g.params ++ dfvs) 0 (invPosOf lpsR pfRet)`? Not even needed for `getAppFn`/`getAppArgs`
  -- unless `fvar` type annotations could differ — wait: `dres.getAppFn` and `dres.getAppArgs.take spec.nP`!
  -- Wait: for `dres.getAppArgs.take spec.nP = g.params`, `dres` comes from `openPisAtFvars` on `x.tyD = instPisWith ci.ds ...`,
  -- which substituted `g.params` verbatim (including type annotations!).
  -- Let's prove `dres` equals `substBVars (g.params ++ dfvs) 0 (invPosOf lpsR pfRet)` OR relate via `openPisAtFvars_substBVars_peelAll`!
  -- WAIT: for `c < spec.members.length`, `x.tyD = substBVars g.params 0 (invPosOf lpsR after)`?
  -- Check: `instPisWith g.params (invPosOf lpsR ctyI) = some x.tyD`, and when `after = peelMotiveParams ... ctyI`,
  -- `x.tyD` has `.fvar p dom` with `g.params[p]` verbatim!
  -- Even simpler: by `openPisAtFvars_substBVars_peelAll` we ONLY get `substBVars (g.params ++ dfvs) 0 (invPosOf lpsR pfRet)`
  -- if `x.tyD = substBVars g.params 0 (invPosOf lpsR after)`!
  -- Let's prove `x.tyD = substBVars g.params 0 (invPosOf lpsR after)` when `hE.ek.aux = false` OR in general via
  -- `instPisWith_eq_substBVars`!
  have htyD_eq_subst : x.tyD = substBVars g.params 0 (invPosOf lpsR after) := by
    -- Both sides have `fvarsBelow spec.nP`, `looseBVarsBounded 0 = true`, AND same `abstractRange 0 spec.nP 0`,
    -- wait: could fvar type annotations differ? NO if `x.tyD` only has fvars from `ci.ds`, whose leaves match `g.params`!
    -- Actually, prove `substBVars_abstractRange_inv`: if `FvarLeavesMatch g.params e`, `e.fvarsBelow nP`, `e.looseBVarsBounded 0 = true`,
    -- then `substBVars g.params 0 (e.abstractRange 0 nP 0) = e`!!
    -- AND `x.tyD = instPisWith ci.ds (targetCtorAt ci x.cv)` has `FvarLeavesMatch g.params x.tyD` because
    -- `targetCtorAt ci x.cv` has `hasFvar = false` and every `d ∈ ci.ds` has `FvarLeavesMatch g.params d`!
    have hflm_ds : ∀ d ∈ hE.ci.ds, FvarLeavesMatch g.params d := by
      cases haux : hE.ek.aux with
      | false =>
        rw [(hE.aux_false_eq haux).2]
        exact hparams_flm
      | true =>
        rw [(hE.aux_true_eq haux).2.2]
        intro d hd
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hd
        exact substBVars_fvarLeavesMatch hparams_flm 0 _
          (FvarLeavesMatch.of_hasFvar_false (by rw [invPosOf_hasFvar]; exact ((hE.aux_true_eq haux).2.1 s hs).1))
    have hinst_flm : ∀ (args : List KExpr) (e res : KExpr),
        FvarLeavesMatch g.params e → (∀ a ∈ args, FvarLeavesMatch g.params a) →
        instPisWith args e = some res → FvarLeavesMatch g.params res := by
      intro args
      induction args with
      | nil => intro e res he _ h; simp only [instPisWith, Option.some.injEq] at h; exact h ▸ he
      | cons a rest ih =>
        intro e res he hargs h
        cases e with
        | forallE dm bo _ =>
          have hflm_bo : FvarLeavesMatch g.params bo := fun l hl =>
            he l (by simp [Expr.fvarLeaves, hl])
          have hflm_inst : ∀ (k : Nat) (t : KExpr), FvarLeavesMatch g.params t →
              FvarLeavesMatch g.params (t.instantiate1 a k) := by
            intro k t
            induction t generalizing k with
            | bvar i =>
              intro _ l hl
              simp only [Expr.instantiate1] at hl
              split at hl
              · exact hargs a (List.mem_cons_self ..) l hl
              · split at hl <;> simp [Expr.fvarLeaves] at hl
            | fvar idx ty _ => intro ht l hl; exact ht l hl
            | sort _ | const _ _ | lit _ => intro _ l hl; simp [Expr.instantiate1, Expr.fvarLeaves] at hl
            | app f0 a0 ihf iha =>
              intro ht l hl
              simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl
              rcases hl with h1 | h2
              · exact ihf k (fun x hx => ht x (by simp [Expr.fvarLeaves, hx])) l h1
              · exact iha k (fun x hx => ht x (by simp [Expr.fvarLeaves, hx])) l h2
            | lam t0 b0 _ iht ihb | forallE t0 b0 _ iht ihb =>
              intro ht l hl
              simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl
              rcases hl with h1 | h2
              · exact iht k (fun x hx => ht x (by simp [Expr.fvarLeaves, hx])) l h1
              · exact ihb (k + 1) (fun x hx => ht x (by simp [Expr.fvarLeaves, hx])) l h2
            | letE t0 v0 b0 _ iht ihv ihb =>
              intro ht l hl
              simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl
              rcases hl with (h1 | h2) | h3
              · exact iht k (fun x hx => ht x (by simp [Expr.fvarLeaves, hx])) l h1
              · exact ihv k (fun x hx => ht x (by simp [Expr.fvarLeaves, hx])) l h2
              · exact ihb (k + 1) (fun x hx => ht x (by simp [Expr.fvarLeaves, hx])) l h3
            | proj _ _ e0 ihe =>
              intro ht l hl
              simp only [Expr.instantiate1, Expr.fvarLeaves] at hl
              exact ihe k (fun x hx => ht x (by simp [Expr.fvarLeaves, hx])) l hl
          exact ih _ res (hflm_inst 0 bo hflm_bo)
            (fun y hy => hargs y (List.mem_cons_of_mem _ hy)) h
        | _ => cases h
    have htyD_flm : FvarLeavesMatch g.params x.tyD :=
      hinst_flm hE.ci.ds (targetCtorAt hE.ci x.cv) x.tyD
        (FvarLeavesMatch.of_hasFvar_false (by rw [htarget, invPosOf_hasFvar]; exact hcty_fv))
        hflm_ds hinst_tyD
    have hsubst_inv : ∀ (k : Nat) (e : KExpr), e.fvarsBelow spec.nP →
        e.looseBVarsBounded k = true → FvarLeavesMatch g.params e →
        substBVars g.params k (e.abstractRange 0 spec.nP k) = e := by
      intro k e
      induction e generalizing k with
      | bvar j =>
        intro _ hlb _
        simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
        simp only [Expr.abstractRange, substBVars]
        have h1 : ¬ (k ≤ j ∧ j < k + g.params.length) := by omega
        simp [h1]
      | fvar idx ty _ =>
        intro hfv _ hflm
        simp only [Expr.fvarsBelow] at hfv
        obtain ⟨fv, hfv_at, hty_eq⟩ := hflm (idx, ty) (by simp [Expr.fvarLeaves])
        obtain ⟨ty', hfv_is⟩ := hA.params_fvar_only idx fv hfv_at
        subst hfv_is
        simp only [Expr.fvarTypeD] at hty_eq
        subst hty_eq
        have hin : 0 ≤ idx ∧ idx < spec.nP := by omega
        simp only [Expr.abstractRange, Nat.zero_add, hin, and_self, ↓reduceIte, substBVars, hA.g_params_len]
        have hcond : k ≤ k + (spec.nP - 1 - idx) ∧ k + (spec.nP - 1 - idx) < k + spec.nP := by omega
        simp only [hcond, and_self, ↓reduceIte]
        have hidx : k + spec.nP - 1 - (k + (spec.nP - 1 - idx)) = idx := by omega
        rw [hidx, List.getD_eq_getElem?_getD, hfv_at]; exact Option.getD_some
      | sort _ | const _ _ | lit _ => intro _ _ _; rfl
      | app f0 a0 ihf iha =>
        intro ⟨hf, ha⟩ hlb hflm
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
        simp only [Expr.abstractRange, substBVars,
          ihf k hf hlb.1 (fun l hl => hflm l (by simp [Expr.fvarLeaves, hl])),
          iha k ha hlb.2 (fun l hl => hflm l (by simp [Expr.fvarLeaves, hl]))]
      | lam t0 b0 _ iht ihb | forallE t0 b0 _ iht ihb =>
        intro ⟨ht, hb⟩ hlb hflm
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
        simp only [Expr.abstractRange, substBVars,
          iht k ht hlb.1 (fun l hl => hflm l (by simp [Expr.fvarLeaves, hl])),
          ihb (k + 1) hb hlb.2 (fun l hl => hflm l (by simp [Expr.fvarLeaves, hl]))]
      | letE t0 v0 b0 _ iht ihv ihb =>
        intro ⟨ht, hv, hb⟩ hlb hflm
        simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
        simp only [Expr.abstractRange, substBVars,
          iht k ht hlb.1.1 (fun l hl => hflm l (by simp [Expr.fvarLeaves, hl])),
          ihv k hv hlb.1.2 (fun l hl => hflm l (by simp [Expr.fvarLeaves, hl])),
          ihb (k + 1) hb hlb.2 (fun l hl => hflm l (by simp [Expr.fvarLeaves, hl]))]
      | proj _ _ e0 ihe =>
        intro he hlb hflm
        simp only [Expr.abstractRange, substBVars]
        exact congrArg (Expr.proj _ _) (ihe k he hlb (fun l hl => hflm l (by simp [Expr.fvarLeaves, hl])))
    rw [← htyD_ab]
    exact (hsubst_inv 0 x.tyD htyD_fv htyD_lb htyD_flm).symm
  -- Now `openPisAtFvars_substBVars_peelAll` gives exact `dres = substBVars (g.params ++ dfvs) 0 (invPosOf lpsR pfRet)`!
  have hdres_eq_subst : dres = substBVars (g.params ++ dfvs) 0 (invPosOf lpsR pfRet) := by
    obtain ⟨dfvs', hop', _, _⟩ := openPisAtFvars_substBVars_peelAll (invPosOf lpsR after) g.params spec.nP
      hA.params_lb (by rw [hA.g_params_len, invPosOf_looseBVarsBounded]; exact hafter_lb)
    have hpeel_len : (peelAll (invPosOf lpsR after)).1.length = pfDoms.length := by
      rw [(invPosOf_peelAll lpsR after).1, List.length_map, ← hpfd_peel]
    rw [hpeel_len, ← htyD_eq_subst, hopen] at hop'
    injection Option.some.inj hop' with hdfvs_eq hdres_eq
    subst hdfvs_eq
    rw [hdres_eq, (invPosOf_peelAll lpsR after).2, ← hpfr_peel]
  -- `targetPiDomsWith dfvs x.tyN = some ws`
  have hws_eq : targetPiDomsWith dfvs x.tyN =
      some ((effNorm.map (invPosOf lpsR)).zipIdx.map fun p => substBVars (g.params ++ dfvs.take p.2) 0 p.1) := by
    rw [htyN_eq, hxnF]
    have hmap_norm : (effNorm.zipIdx.map fun p => substBVars g.params p.2 (invPosOf lpsR p.1)) =
        ((effNorm.map (invPosOf lpsR)).zipIdx.map fun p => substBVars g.params p.2 p.1) := by
      have hgo : ∀ (m0 : Nat) (l : List KExpr),
          (l.zipIdx m0).map (fun p => substBVars g.params p.2 (invPosOf lpsR p.1)) =
          ((l.map (invPosOf lpsR)).zipIdx m0).map (fun p => substBVars g.params p.2 p.1) := by
        intro m0 l
        induction l generalizing m0 with
        | nil => rfl
        | cons hd tl ih => simp only [List.zipIdx_cons, List.map_cons, ih (m0 + 1)]
      exact hgo 0 effNorm
    rw [hmap_norm, ← hnorm_len, ← heff_len]
    have hret_len : effNorm.length = (effNorm.map (invPosOf lpsR)).length := by simp
    rw [hret_len]
    exact targetPiDomsWith_wrapForalls_substBVars_aux (invPosOf lpsR pfRet) g.elim
      (effNorm.map (invPosOf lpsR)) dfvs g.params
      (by simp [hdfvs_len, hnorm_len, heff_len]) hA.params_lb hdfvs_lb
      (fun i di hdi => by
        rw [List.getElem?_map] at hdi
        cases hed : effNorm[i]? with
        | none => rw [hed] at hdi; cases hdi
        | some ed =>
          rw [hed] at hdi; simp only [Option.map_some, Option.some.injEq] at hdi; subst hdi
          have hi_pf : i < pfNorm.length := by have := (List.getElem?_eq_some_iff.mp hed).1; omega
          rw [hA.g_params_len, invPosOf_looseBVarsBounded]
          exact (heffNorm_ok i (pfNorm[i]'hi_pf) ed (List.getElem?_eq_getElem hi_pf) hed).2.1)
      (by
        rw [hA.g_params_len, List.length_map, heff_len, hnorm_len, invPosOf_looseBVarsBounded]
        exact hpfRet_lb)
  set ws := (effNorm.map (invPosOf lpsR)).zipIdx.map fun p => substBVars (g.params ++ dfvs.take p.2) 0 p.1
  have hpfRet_nb : ∀ a, (invPosOf lpsR pfRet).getAppFn ≠ .bvar a := by
    obtain ⟨us_r, hret_fn'⟩ := hret_fn
    rw [invPosOf_getAppFn, hret_fn']; intro _ h; cases h
  -- Assemble all conjuncts of `RecCtorFieldsCheckedJ`
  refine ⟨by rw [hxkinds, kindsOfFields_length, hnorm_len, hxnF], hinst_tyD, ?_,
    dfvs, dres, ws, hxnF ▸ hopen, hws_eq, by simp [ws, heff_len, hnorm_len, hxnF], ?_, ?_, ?_, ?_,
    hlink dfvs dres ws (hxnF ▸ hopen) hws_eq, ?_⟩
  · -- `x.tyN.stripPis x.nF` scoping
    rw [htyN_eq, hxnF]
    have hdoms_len : (effNorm.zipIdx.map fun p => substBVars g.params p.2 (invPosOf lpsR p.1)).length = pfDoms.length := by
      simp [heff_len, hnorm_len]
    refine ⟨_, _, hdoms_len ▸ stripPis_wrapForalls _ g.elim _, fun i t tl hki => ?_⟩
    have hi_lt : i < pfNorm.length := by
      have := (List.getElem?_eq_some_iff.mp hki).1; rw [hxkinds, kindsOfFields_length] at this; exact this
    have hi_eff : i < effNorm.length := by omega
    have ⟨hed_fv, hed_lb, _⟩ := heffNorm_ok i (pfNorm[i]'hi_lt) (effNorm[i]'hi_eff)
      (List.getElem?_eq_getElem hi_lt) (List.getElem?_eq_getElem hi_eff)
    have hget_bs : ((effNorm.zipIdx.map fun p => substBVars g.params p.2 (invPosOf lpsR p.1)).map (·, bmeta g.elim)).getD i default =
        (substBVars g.params i (invPosOf lpsR (effNorm[i]'hi_eff)), bmeta g.elim) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx]
      simp [hi_eff]
    rw [hget_bs]
    exact ⟨substBVars_fvarsBelow hA.params_fvarsBelow i _
        (fvarsBelow_of_hasFvar_false _ (by rw [invPosOf_hasFvar]; exact hed_fv)),
      substBVars_looseBVarsBounded hA.params_lb i _ (by
        rw [hA.g_params_len, invPosOf_looseBVarsBounded, Nat.add_comm]; exact hed_lb)⟩
  · -- `∃ us_r, dres.getAppFn = .const ci.ind us_r`
    obtain ⟨us_r, hret_fn'⟩ := hret_fn
    rw [hdres_eq_subst, substBVars_getAppFn _ _ _ hpfRet_nb, invPosOf_getAppFn, hret_fn']
    exact ⟨us_r.map (invPosLevel lpsR), by simp only [invPosOf, Expr.instantiateLevelParams, substBVars, hE.ind_key]; rfl⟩
  · -- `dres.getAppArgs.length = ci.nPc + ci.nIdx`
    rw [hdres_eq_subst, substBVars_getAppArgs _ _ _ hpfRet_nb, invPosOf_getAppArgs]
    simp [hret_alen]
  · -- `∀ a ∈ dres.getAppArgs.drop ci.nPc, exprMemberFree spec.memberNames a = true`
    intro a ha
    rw [hdres_eq_subst, substBVars_getAppArgs _ _ _ hpfRet_nb, invPosOf_getAppArgs, ← List.map_drop, ← List.map_drop] at ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
    exact substBVars_exprMemberFree (fun v hv => by
      rcases List.mem_append.mp hv with h1 | h2
      · obtain ⟨p, hp⟩ := List.getElem?_of_mem h1
        obtain ⟨ty, rfl⟩ := hA.params_fvar_only p v hp; rfl
      · obtain ⟨q, hq⟩ := List.getElem?_of_mem h2
        obtain ⟨ty, rfl⟩ := hdfvs_fvar_only q v hq; rfl) 0 _ (hret_idxmf u0 hu0)
  · -- `c < spec.members.length → dres.getAppArgs.take spec.nP = g.params`
    intro hc_mem
    rw [hdres_eq_subst, substBVars_getAppArgs _ _ _ hpfRet_nb, invPosOf_getAppArgs, ← List.map_take, ← List.map_take,
      hret_par hc_mem]
    apply List.ext_getElem
    · simp [hA.g_params_len]
    · intro p h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, invPosOf, Expr.instantiateLevelParams,
        substBVars, List.length_append, hA.g_params_len, hdfvs_len]
      have hcond : 0 ≤ spec.nP + pfDoms.length - 1 - p ∧ spec.nP + pfDoms.length - 1 - p < 0 + (spec.nP + pfDoms.length) := by omega
      simp only [hcond, ↓reduceIte]
      have hidx : 0 + (spec.nP + pfDoms.length) - 1 - (spec.nP + pfDoms.length - 1 - p) = p := by omega
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hA.g_params_len]; exact h1),
        List.getElem?_eq_getElem (by rw [hA.g_params_len]; exact h1)]
      rfl
  · -- Per-field classification and K.53′ parameter agreement
    intro i hi
    have hi_norm : i < pfNorm.length := by omega
    have hi_eff : i < effNorm.length := by omega
    set nd := pfNorm[i]'hi_norm
    set ed := effNorm[i]'hi_eff
    have hnd_at : pfNorm[i]? = some nd := List.getElem?_eq_getElem hi_norm
    have hed_at : effNorm[i]? = some ed := List.getElem?_eq_getElem hi_eff
    have ⟨hnd_fv, hnd_lb⟩ := hpfNorm_ok i nd hnd_at
    have hwi_eq : ws.getD i default = substBVars (g.params ++ dfvs.take i) 0 (invPosOf lpsR ed) := by
      have hi_ws : i < ws.length := by simp [ws, hi_eff]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ws]; simp [ws, hi_eff, ed]
    have hkind_i : x.kinds.getD i .ordinary =
        match isRecField V flat i nd with
        | some t => .recursive t (peelAll nd).1.length
        | none => .ordinary := by
      rw [hxkinds, List.getD_eq_getElem?_getD, kindsOfFields_getElem? V flat 0 pfNorm hnd_at]; simp
    have hfspec := hfields_spec i nd hnd_at
    dsimp only
    rw [hkind_i, hwi_eq]
    cases hir : isRecField V flat i nd with
    | none => exact trivial
    | some t =>
      rw [hir] at hfspec
      have hed_eq_nd : ed = nd := (heffNorm_ok i nd ed hnd_at hed_at).2.2 (by rw [hir]; rfl)
      rw [hed_eq_nd]
      obtain ⟨hnd_cr, ht_lt, htele_mf, hleaf_alen, hleaf_idxmf, hauxF_ok, hauxT_ok⟩ := hfspec
      set hEt := hA.entry t ht_lt
      have hct_eq : g.cls.getD t default = hEt.ci := by
        rw [List.getD_eq_getElem?_getD, hEt.ci_at]; exact Option.getD_some
      -- Unpack `isRecField V flat i nd = some t`
      unfold isRecField at hir
      cases hfn : (peelAll nd).2.getAppFn with
      | const k_fn us_fn =>
        rw [hfn] at hir; dsimp only at hir
        cases ha_fn : V.addr k_fn with
        | none => rw [ha_fn] at hir; cases hir
        | some a_fn =>
          rw [ha_fn] at hir; dsimp only at hir
          have hff := List.findIdx?_eq_some_iff_getElem.mp hir
          have het_eq : flat[t]'hff.1 = hEt.ek :=
            Option.some.inj ((List.getElem?_eq_getElem hff.1).symm.trans hEt.ek_at)
          have hmatch := hff.2.1
          rw [het_eq] at hmatch
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hmatch
          obtain ⟨haddr_eq, haux_match⟩ := hmatch
          have hk_fn_stored : (env.find? k_fn).isSome = true := by
            have hpeel_cr : ∀ {e : KExpr}, e.constsResolve env = true → (peelAll e).2.constsResolve env = true := by
              intro e
              induction e with
              | forallE _ b _ _ ihb =>
                intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact ihb h.2
              | _ => intro h; exact h
            have hfn_cr : ∀ {e : KExpr}, e.constsResolve env = true → e.getAppFn.constsResolve env = true := by
              intro e
              induction e with
              | app f _ ihf _ =>
                intro h; simp only [Expr.constsResolve, Bool.and_eq_true] at h; exact ihf h.1
              | _ => intro h; exact h
            have h := hfn_cr (hpeel_cr hnd_cr)
            rw [hfn] at h; simpa [Expr.constsResolve] using h
          have hk_fn_eq : k_fn = hEt.ci.ind := by
            rw [hEt.ind_key, haddr_eq]; exact haddr_key k_fn a_fn hk_fn_stored ha_fn
          -- Open `tele = (peelAll nd).1.length` binders of `w_i` at `spec.nP + i`
          have hvs_lb : ∀ v ∈ g.params ++ dfvs.take i, v.looseBVarsBounded 0 = true := fun v hv => by
            rcases List.mem_append.mp hv with h1 | h2
            · exact hA.params_lb v h1
            · exact hdfvs_lb v (List.mem_of_mem_take h2)
          have hvs_len : (g.params ++ dfvs.take i).length = spec.nP + i := by
            simp [hA.g_params_len, hdfvs_len, Nat.min_eq_left (Nat.le_of_lt (by omega : i < pfDoms.length))]
          obtain ⟨xs, hop_xs, hxs_len, hxs_all⟩ :=
            openPisAtFvars_substBVars_peelAll (invPosOf lpsR nd) (g.params ++ dfvs.take i) (spec.nP + i)
              hvs_lb (by rw [hvs_len, invPosOf_looseBVarsBounded]; exact hnd_lb)
          have htele_eq : (peelAll (invPosOf lpsR nd)).1.length = (peelAll nd).1.length := by
            rw [(invPosOf_peelAll lpsR nd).1, List.length_map]
          rw [htele_eq] at hop_xs hxs_len
          set leaf := substBVars (g.params ++ dfvs.take i ++ xs) 0 (peelAll (invPosOf lpsR nd)).2
          have hleaf_nb : ∀ a, (peelAll (invPosOf lpsR nd)).2.getAppFn ≠ .bvar a := by
            rw [(invPosOf_peelAll lpsR nd).2, invPosOf_getAppFn, hfn]; intro _ h; cases h
          have hxs_mf : ∀ v ∈ g.params ++ dfvs.take i ++ xs, exprMemberFree spec.memberNames v = true := by
            intro v hv
            rcases List.mem_append.mp hv with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · obtain ⟨p, hp⟩ := List.getElem?_of_mem h1
                obtain ⟨ty, rfl⟩ := hA.params_fvar_only p v hp; rfl
              · obtain ⟨q, hq⟩ := List.getElem?_of_mem (List.mem_of_mem_take h2)
                obtain ⟨ty, rfl⟩ := hdfvs_fvar_only q v hq; rfl
            · obtain ⟨q, hq⟩ := List.getElem?_of_mem h3
              have hq_lt : q < (peelAll (invPosOf lpsR nd)).1.length := by
                have := (List.getElem?_eq_some_iff.mp hq).1; omega
              rw [Option.some.inj (hq.symm.trans (hxs_all q _ (List.getElem?_eq_getElem hq_lt)))]; rfl
          refine ⟨by rw [hA.g_cls_len]; exact ht_lt, xs, leaf, k_fn, us_fn.map (invPosLevel lpsR),
            hop_xs, ?_, by rw [hct_eq]; exact hk_fn_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · -- `leaf.getAppFn = .const k_fn (us_fn.map (invPosLevel lpsR))`
            rw [substBVars_getAppFn _ _ _ hleaf_nb, (invPosOf_peelAll lpsR nd).2, invPosOf_getAppFn, hfn]
            rfl
          · -- `us'.length = ct.lvls.length`
            rw [hct_eq]
            cases haux_t : hEt.ek.aux with
            | false =>
              have h1 := (hauxF_ok haux_t).1 k_fn us_fn hfn
              rw [hEt.lvls_eq]; simp [h1.1]
            | true =>
              rw [haux_t] at haux_match
              rcases haux_match with hfalse | ⟨_, hus_eq⟩
              · cases hfalse
              · rw [hEt.lvls_eq, hus_eq]
          · -- `∀ φ, us'.map (Level.eval φ) = ct.lvls.map (Level.eval φ)`
            intro φ
            rw [hct_eq]
            cases haux_t : hEt.ek.aux with
            | false => exact (hauxF_ok haux_t).1 k_fn us_fn hfn |>.2 φ
            | true =>
              rw [haux_t] at haux_match
              rcases haux_match with hfalse | ⟨_, hus_eq⟩
              · cases hfalse
              · rw [hEt.lvls_eq, hus_eq]
          · -- `leaf.getAppArgs.length = ct.nPc + ct.nIdx`
            rw [hct_eq, substBVars_getAppArgs _ _ _ hleaf_nb, (invPosOf_peelAll lpsR nd).2, invPosOf_getAppArgs]
            simp [hleaf_alen]
          · -- `∀ xfv ∈ xs, exprMemberFree spec.memberNames xfv.fvarTypeD = true`
            intro xfv hxfv
            obtain ⟨q, hq⟩ := List.getElem?_of_mem hxfv
            have hq_lt : q < (peelAll nd).1.length := by have := (List.getElem?_eq_some_iff.mp hq).1; omega
            have hq_inv : q < (peelAll (invPosOf lpsR nd)).1.length := by omega
            rw [Option.some.inj (hq.symm.trans (hxs_all q _ (List.getElem?_eq_getElem hq_inv)))]
            simp only [Expr.fvarTypeD]
            have hdq_eq : (peelAll (invPosOf lpsR nd)).1[q]'hq_inv =
                invPosOf lpsR ((peelAll nd).1[q]'hq_lt) := by
              have := congrArg (fun l => l.getD q default) (invPosOf_peelAll lpsR nd).1
              simpa [List.getD_eq_getElem?_getD, hq_inv, hq_lt] using this
            rw [hdq_eq]
            exact substBVars_exprMemberFree (fun v hv => by
              rcases List.mem_append.mp hv with h12 | h3
              · exact hxs_mf v (List.mem_append_left _ h12)
              · exact hxs_mf v (List.mem_append_right _ (List.mem_of_mem_take h3)))
              0 _ (htele_mf _ (List.getElem_mem hq_lt))
          · -- `∀ a ∈ leaf.getAppArgs.drop ct.nPc, exprMemberFree spec.memberNames a = true`
            intro a ha
            rw [hct_eq, substBVars_getAppArgs _ _ _ hleaf_nb, (invPosOf_peelAll lpsR nd).2, invPosOf_getAppArgs,
              ← List.map_drop, ← List.map_drop] at ha
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
            obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
            exact substBVars_exprMemberFree hxs_mf 0 _ (hleaf_idxmf u0 hu0)
          · -- Parameter agreement (`ExprEqPW.refl`!)
            intro p hp
            rw [hct_eq] at hp ⊢
            cases haux_t : hEt.ek.aux with
            | false =>
              obtain ⟨hnp_t, hds_t⟩ := hEt.aux_false_eq haux_t
              have hp_nP : p < spec.nP := by rw [hEt.nPc_eq, hnp_t] at hp; exact hp
              have htake_p := (hauxF_ok haux_t).2
              have harg_p : (peelAll nd).2.getAppArgs[p]? = some (.bvar (spec.nP + i + (peelAll nd).1.length - 1 - p)) := by
                have h1 : ((peelAll nd).2.getAppArgs.take hEt.ci.nPc)[p]? =
                    some (.bvar (spec.nP + i + (peelAll nd).1.length - 1 - p)) := by
                  rw [htake_p, List.getElem?_map, List.getElem?_range hp]; rfl
                rwa [List.getElem?_take_of_lt hp] at h1
              refine ⟨g.params[p]'(by rw [hA.g_params_len]; exact hp_nP),
                g.params[p]'(by rw [hA.g_params_len]; exact hp_nP),
                by rw [hds_t, List.getElem?_eq_getElem (by rw [hA.g_params_len]; exact hp_nP)], ?_,
                Or.inl (ExprEqPW.refl _)⟩
              rw [substBVars_getAppArgs _ _ _ hleaf_nb, (invPosOf_peelAll lpsR nd).2, invPosOf_getAppArgs,
                List.getElem?_map, List.getElem?_map, harg_p]
              simp only [Option.map_some, invPosOf, Expr.instantiateLevelParams, substBVars,
                List.length_append, hA.g_params_len, hdfvs_len, List.length_take,
                Nat.min_eq_left (Nat.le_of_lt (by omega : i < pfDoms.length)), hxs_len]
              have hcond : 0 ≤ spec.nP + i + (peelAll nd).1.length - 1 - p ∧
                  spec.nP + i + (peelAll nd).1.length - 1 - p < 0 + (spec.nP + i + (peelAll nd).1.length) := by omega
              simp only [hcond, ↓reduceIte]
              have hidx : 0 + (spec.nP + i + (peelAll nd).1.length) - 1 -
                  (spec.nP + i + (peelAll nd).1.length - 1 - p) = p := by omega
              rw [hidx, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by simp [hA.g_params_len]; omega),
                List.getElem?_append_left (by rw [hA.g_params_len]; exact hp_nP),
                List.getElem?_eq_getElem (by rw [hA.g_params_len]; exact hp_nP)]
              rfl
            | true =>
              obtain ⟨hlen_t, hcl_t, hds_t⟩ := hEt.aux_true_eq haux_t
              rw [haux_t] at haux_match
              rcases haux_match with hfalse | ⟨hspec_pre, _⟩
              · cases hfalse
              · have hp_et : p < hEt.ek.params.length := by rw [hlen_t, ← hEt.nPc_eq]; exact hp
                set s := hEt.ek.params[p]'hp_et
                have hs_at : hEt.ek.params[p]? = some s := List.getElem?_eq_getElem hp_et
                have harg_p := specPrefix_getElem? hEt.ek.params (peelAll nd).2.getAppArgs i p s hspec_pre hs_at
                set d₁ := substBVars g.params 0 (invPosOf lpsR s)
                refine ⟨d₁, d₁, by rw [hds_t, List.getElem?_map, hs_at]; rfl, ?_, Or.inl (ExprEqPW.refl _)⟩
                rw [substBVars_getAppArgs _ _ _ hleaf_nb, (invPosOf_peelAll lpsR nd).2, invPosOf_getAppArgs,
                  List.getElem?_map, List.getElem?_map, harg_p]
                simp only [Option.map_some, invPosOf_liftLooseBVars]
                congr 1
                rcases hauxT_ok haux_t with htele0 | hclosed0
                · have hxs_nil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
                  rw [hxs_nil, List.append_nil]
                  have htake_len : (dfvs.take i).length = i := by
                    simp [hdfvs_len, Nat.min_eq_left (Nat.le_of_lt (by omega : i < pfDoms.length))]
                  have hdrop := substBVars_liftLooseBVars_drop (vs₁ := g.params) (vs₂ := dfvs.take i) 0
                    (invPosOf lpsR s) (by
                      rw [Nat.zero_add, hA.g_params_len, invPosOf_looseBVarsBounded]
                      exact (hcl_t s (List.getElem_mem hp_et)).2)
                  rwa [htake_len] at hdrop
                · have hs_lb0 : (invPosOf lpsR s).looseBVarsBounded 0 = true := by
                    rw [invPosOf_looseBVarsBounded]; exact hclosed0 s (List.getElem_mem hp_et)
                  rw [liftLooseBVars_of_looseBVarsBounded i 0 _ hs_lb0]
                  have hsub_id : ∀ (vs : List KExpr) (c0 : Nat) (e0 : KExpr),
                      e0.looseBVarsBounded c0 = true → substBVars vs c0 e0 = e0 := by
                    intro vs c0 e0
                    induction e0 generalizing c0 with
                    | bvar j =>
                      intro hlb0; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb0
                      have hng : ¬ (c0 ≤ j ∧ j < c0 + vs.length) := by omega
                      simp [substBVars, hng]
                    | fvar _ _ _ | sort _ | const _ _ | lit _ => intro _; rfl
                    | app f0 a0 ihf iha =>
                      intro hlb0; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb0
                      simp only [substBVars, ihf c0 hlb0.1, iha c0 hlb0.2]
                    | lam t0 b0 _ iht ihb | forallE t0 b0 _ iht ihb =>
                      intro hlb0; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb0
                      simp only [substBVars, iht c0 hlb0.1, ihb (c0 + 1) hlb0.2]
                    | letE t0 v0 b0 _ iht ihv ihb =>
                      intro hlb0; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb0
                      simp only [substBVars, iht c0 hlb0.1.1, ihv c0 hlb0.1.2, ihb (c0 + 1) hlb0.2]
                    | proj _ _ e0 ihe => intro hlb0; simp only [substBVars, ihe c0 hlb0]
                  dsimp only [d₁]
                  rw [hsub_id _ 0 _ hs_lb0, hsub_id _ 0 _ hs_lb0]
      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ => rw [hfn] at hir; cases hir

end ModeledClassGenBridge

/-! ## Section 4: Non-model Store, Companion, and Fold-Invariant Preservation for `consRecs` -/

section ModeledRecsPreservation

/-! ### 4.1 `consRecs` environment algebra -/

theorem consRecs_nil {md : Mode} (env : Env md) : consRecs ([] : List (UniformRecSpec md)) env = env := rfl

theorem consRecs_cons {md : Mode} (r : UniformRecSpec md) (rs : List (UniformRecSpec md))
    (env : Env md) :
    consRecs (r :: rs) env = consRecs rs ⟨UniformBlockSpec.recInfo r :: env.consts⟩ := rfl

theorem consRecs_append {md : Mode} (rs₁ rs₂ : List (UniformRecSpec md)) (env : Env md) :
    consRecs (rs₁ ++ rs₂) env = consRecs rs₂ (consRecs rs₁ env) := by
  simp only [consRecs, List.map_append, consInfos_append]

theorem consRecs_eq_append {md : Mode} (recs : List (UniformRecSpec md)) (env : Env md) :
    consRecs recs env = ⟨(recs.map UniformBlockSpec.recInfo).reverse ++ env.consts⟩ :=
  consInfos_eq_append env (recs.map UniformBlockSpec.recInfo)

/-- Extending `env` with fresh recursors that do not collide with any projection table key
is a kernel `EnvExt`. -/
theorem consRecs_envExt {md : Mode} (env : Env md) (recs : List (UniformRecSpec md))
    (hfr : ∀ r ∈ recs, env.find? r.cv.name = none)
    (hnt : ∀ r ∈ recs, ∀ {T : Key md} {cv : ConstantVal md} {caps : IndCaps md},
      env.find? T = some (.indInfo cv caps) → r.cv.name ≠ Ix.Kernel.projTableName T) :
    EnvExt env (consRecs recs env) :=
  consInfos_envExt env (recs.map UniformBlockSpec.recInfo)
    (fun c hc => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc; exact hfr r hr)
    (fun c hc => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc; exact hnt r hr)

/-- Lookup of any recursor in `consRecs recs env` when the recursor names are pairwise distinct. -/
theorem consRecs_find?_mem {md : Mode} (env : Env md) (recs : List (UniformRecSpec md))
    (hnd : (recs.map (·.cv.name)).Nodup) {r : UniformRecSpec md} (hr : r ∈ recs) :
    (consRecs recs env).find? r.cv.name = some (UniformBlockSpec.recInfo r) := by
  have hnd' : ((recs.map UniformBlockSpec.recInfo).map ConstantInfo.name).Nodup := by
    simpa [List.map_map, Function.comp_def, UniformBlockSpec.recInfo, ConstantInfo.name,
      ConstantInfo.toConstantVal] using hnd
  exact consInfos_find?_mem env (recs.map UniformBlockSpec.recInfo) hnd'
    (UniformBlockSpec.recInfo r) (List.mem_map_of_mem hr)

/-- A key absent from `env` and from `recs` remains absent in `consRecs recs env`. -/
theorem consRecs_find?_fresh {md : Mode} (env : Env md) (recs : List (UniformRecSpec md))
    {k : Key md} (hfr : env.find? k = none) (hne : ∀ r ∈ recs, r.cv.name ≠ k) :
    (consRecs recs env).find? k = none :=
  consInfos_find?_fresh env (recs.map UniformBlockSpec.recInfo) k hfr
    (fun c hc => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc; exact hne r hr)

/-- Case split on any lookup in `consRecs recs env`: either a newly installed recursor from `recs`,
or a pre-existing constant in `env` whose key is not shadowed by `recs`. -/
theorem consRecs_find?_split {md : Mode} (env : Env md) :
    ∀ (recs : List (UniformRecSpec md)) {k : Key md} {ci : ConstantInfo md},
      (consRecs recs env).find? k = some ci →
      (∃ r ∈ recs, ci = UniformBlockSpec.recInfo r ∧ r.cv.name = k) ∨
      (env.find? k = some ci ∧ ∀ r ∈ recs, r.cv.name ≠ k)
  | [], _, _, hf => Or.inr ⟨hf, fun _ h => nomatch h⟩
  | r₀ :: rs, k, ci, hf => by
    rw [consRecs_cons] at hf
    rcases consRecs_find?_split ⟨UniformBlockSpec.recInfo r₀ :: env.consts⟩ rs hf with
      ⟨r, hr, hci, hname⟩ | ⟨hfind₁, hne_rs⟩
    · exact Or.inl ⟨r, List.mem_cons_of_mem _ hr, hci, hname⟩
    · rw [Ix.Kernel.Env.find?_cons] at hfind₁
      split at hfind₁
      · next heq =>
        exact Or.inl ⟨r₀, List.mem_cons_self .., (Option.some.inj hfind₁).symm, heq⟩
      · next hne =>
        refine Or.inr ⟨hfind₁, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hrs
        · exact hne
        · exact hne_rs r hrs

/-- Any lookup in `consRecs recs env` that misses `env` is a recursor from `recs`. -/
theorem consRecs_find?_new {md : Mode} (env : Env md) (recs : List (UniformRecSpec md))
    {k : Key md} {ci : ConstantInfo md}
    (hf : (consRecs recs env).find? k = some ci) (hn : env.find? k = none) :
    ∃ r ∈ recs, ci = UniformBlockSpec.recInfo r ∧ r.cv.name = k := by
  rcases consRecs_find?_split env recs hf with h | ⟨ho, _⟩
  · exact h
  · rw [ho] at hn; cases hn

/-- Any lookup in `consRecs recs env` returning a non-recursor constant comes from `env`. -/
theorem consRecs_find?_nonRec {md : Mode} {env : Env md} {recs : List (UniformRecSpec md)}
    {k : Key md} {ci : ConstantInfo md}
    (hf : (consRecs recs env).find? k = some ci)
    (hnr : ∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) :
    env.find? k = some ci := by
  rcases consRecs_find?_split env recs hf with ⟨r, _, hci, _⟩ | ⟨ho, _⟩
  · exact absurd hci (hnr r.cv r.majorIdx r.numRecParams r.rules)
  · exact ho

/-- `NewSat` bridge for `consRecs`: every constant in `consRecs recs env` is either already in
`env` or satisfies any predicate holding of every `UniformBlockSpec.recInfo r` (`r ∈ recs`). -/
theorem consRecs_newSat {md : Mode} {Q : ConstantInfo md → Prop}
    (env : Env md) (recs : List (UniformRecSpec md))
    (hQ : ∀ r ∈ recs, Q (UniformBlockSpec.recInfo r)) :
    Ix.Kernel.Model.NewSat env (consRecs recs env) Q := by
  intro k ci hf
  rcases consRecs_find?_split env recs hf with ⟨r, hr, rfl, _⟩ | ⟨ho, _⟩
  · exact Or.inr (hQ r hr)
  · exact Or.inl ho

/-- `consRecs` installs no `.defnInfo`, hence no new `HasModel` companion. -/
theorem consRecs_noNewModel {md : Mode} {env : Env md} {recs : List (UniformRecSpec md)}
    {k : Key md} {cv : ConstantVal md} {v : Expr md} {hint : Ix.Kernel.ReducibilityHint}
    (hf : (consRecs recs env).find? (Ix.Kernel.auxKey k .model) = some (.defnInfo cv v hint)) :
    env.find? (Ix.Kernel.auxKey k .model) = some (.defnInfo cv v hint) :=
  consRecs_find?_nonRec hf (fun _ _ _ _ h => nomatch h)

/-! ### 4.2 `HashKeyed` and `AuxRootSynced` preservation -/

/-- **`HashKeyed` preservation across `consRecs`** via `Typing.HashKeyed.append`. -/
theorem hashKeyed_consRecs {t : Ix.Kernel.RoleTable} (htwf : t.wf = true)
    {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (h : Typing.HashKeyed t env)
    (hnew : ∀ r ∈ recs,
      (∃ x : _root_.Address, r.cv.name = Core.keyOf t x ∧ x.hash.size = 32) ∨
      ∀ y : _root_.Address, r.cv.name ≠ Core.keyOf t y) :
    Typing.HashKeyed t (consRecs recs env) := by
  rw [consRecs_eq_append]
  refine Typing.HashKeyed.append htwf h fun ci hci => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hci)
  exact hnew r hr

/-- **`AuxRootSynced` preservation across `consRecs`** via `AuxRootSynced.of_prepend`. -/
theorem auxRootSynced_consRecs {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (h : AuxRootSynced env)
    (hroots : ∀ r ∈ recs,
      isBaseKey r.cv.name = true ∨ (env.find? r.cv.name.base).isSome = true) :
    AuxRootSynced (consRecs recs env) := by
  rw [consRecs_eq_append]
  refine h.of_prepend fun ci hci => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hci)
  rcases hroots r hr with hbase | hold
  · change (Env.find? _ r.cv.name.base).isSome = true
    rw [base_of_isBaseKey hbase]
    exact env_find?_isSome_of_mem_prefix hci
  · exact env_find?_isSome_of_tail hold

/-! ### 4.4 Level clauses (`ThmLevels`, `StoreArR`, `StoreAr`) preservation -/

/-- **`ThmLevels` preservation across `consRecs`**: `consRecs` stores no `.thmInfo`. -/
theorem thmLevels_consRecs {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (h : Ix.Kernel.ThmLevels env) : Ix.Kernel.ThmLevels (consRecs recs env) := by
  intro n cv v hf
  exact h n cv v (consRecs_find?_nonRec hf (fun _ _ _ _ heq => nomatch heq))

/-- **`StoreArR` preservation across `consRecs`** via `Ix.Kernel.Model.StoreArR.step`. -/
theorem storeArR_consRecs {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (hext : EnvExt env (consRecs recs env))
    (h : StoreArR env)
    (hnew : ∀ r ∈ recs,
      ArRes (consRecs recs env) r.cv.type ∧
      ∀ rl ∈ r.rules,
        ArRes (consRecs recs env) rl.rhs ∧
        ∀ lvls pins, rl.fire = .nested lvls pins → ∀ p ∈ pins, ArRes (consRecs recs env) p) :
    StoreArR (consRecs recs env) := by
  refine StoreArR.step h (fun hf => hext.find hf) ?_ ?_
  · intro n ci hf hn
    obtain ⟨r, hr, rfl, _⟩ := consRecs_find?_new env recs hf hn
    obtain ⟨hty, hrls⟩ := hnew r hr
    refine
      { type := hty
        defn := fun _ _ _ heq => nomatch heq
        thm := fun _ _ heq => nomatch heq
        rhs := fun cv mI rP rules heq rl hrl => by
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj heq
          exact hrls rl hrl
        proj := fun _ heq => nomatch heq }
  · intro c hst hn _
    unfold Ix.Kernel.natOpStored at hst
    cases hfc : (consRecs recs env).find? c with
    | none => rw [hfc] at hst; simp at hst
    | some ci =>
      obtain ⟨r, _, rfl, _⟩ := consRecs_find?_new env recs hfc hn
      rw [hfc] at hst; simp [UniformBlockSpec.recInfo] at hst

/-- Combined level-clauses preservation (`ThmLevels ∧ StoreArR` and `ThmLevels ∧ StoreAr`)
across `consRecs`. -/
theorem lvClauses_consRecs {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (hext : EnvExt env (consRecs recs env))
    (hT : Ix.Kernel.ThmLevels env) (hA : StoreArR env)
    (hnew : ∀ r ∈ recs,
      ArRes (consRecs recs env) r.cv.type ∧
      ∀ rl ∈ r.rules,
        ArRes (consRecs recs env) rl.rhs ∧
        ∀ lvls pins, rl.fire = .nested lvls pins → ∀ p ∈ pins, ArRes (consRecs recs env) p) :
    Ix.Kernel.ThmLevels (consRecs recs env) ∧ StoreArR (consRecs recs env) ∧
      Ix.Kernel.StoreAr (consRecs recs env) :=
  let hA₂ := storeArR_consRecs hext hA hnew
  ⟨thmLevels_consRecs hT, hA₂, hA₂.toStoreAr⟩

/-! ### 4.5 `CoreCompanions`, `EtaStable`, and `ScopedLoadFacts` preservation -/

/-- **`CoreCompanions` preservation across `consRecs`**: by induction over `recs` via
`Typing.CoreCompanions.cons_rec`. Notice `hplain` and `hhead` need only be verified at the
pre-recursor environment `c.env`, since `consRecs` adds no constructors. -/
theorem coreCompanions_consRecs :
    ∀ (recs : List (UniformRecSpec .anon)) (c : Ctx),
      CoreCompanions c →
      (recs.map (·.cv.name)).Nodup →
      (∀ r ∈ recs, c.env.find? r.cv.name = none) →
      (∀ r ∈ recs, ∀ T : KKey, r.cv.name ≠ Ix.Kernel.projTableName T) →
      (∀ r ∈ recs, ∀ (p : _root_.Address) (us : List KLevel), r.rules ≠ [] →
        (Core.piDomAt r.majorIdx r.cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
        ∃ cm, Ix.Cert.recordAt c.E p = some cm) →
      (∀ r ∈ recs, (r.rules.map (·.ctor)).Nodup ∧
        ∀ (p : _root_.Address) (cm : Ixon.Constant) (ip : Ixon.InductiveProj) (us : List KLevel),
          (Core.piDomAt r.majorIdx r.cv.type).map (·.getAppFn) = some (.const (c.κ p) us) →
          Ix.Cert.recordAt c.E p = some cm → cm.info = .iPrj ip →
          ∀ j rl, r.rules[j]? = some rl → rl.ctor = c.κ (Core.cprjAddr ip.block ip.idx.toNat j)) →
      (∀ r ∈ recs, ∀ (rl : RecRule .anon) (cvj : ConstantVal .anon) (nP nF : Nat), rl ∈ r.rules →
        rl.fire = .plain → c.env.find? rl.ctor = some (.ctorInfo cvj nP nF) →
        ∃ D T, Core.piDomAt r.majorIdx r.cv.type = some D ∧
          D.getAppFn = .const T (cvj.levelParams.map .param) ∧
          D.getAppArgs.take nP = (List.range nP).map (fun i => .bvar (r.majorIdx - 1 - i)) ∧
          D.getAppArgs.drop nP = (List.range (r.majorIdx - r.numRecParams)).map
            fun i => .bvar (r.majorIdx - r.numRecParams - 1 - i)) →
      (∀ r ∈ recs, ∀ (rl : RecRule .anon) (cvj : ConstantVal .anon) (nP nF : Nat)
        (T : KKey) (us : List KLevel), rl ∈ r.rules →
        c.env.find? rl.ctor = some (.ctorInfo cvj nP nF) →
        (Core.piDomAt r.majorIdx r.cv.type).map (·.getAppFn) = some (.const T us) →
        ∃ tus, (Ix.Kernel.Expr.piResult cvj.type).getAppFn = .const T tus) →
      CoreCompanions ⟨c.E, consRecs recs c.env, c.t, c.lim⟩
  | [], _, hc, _, _, _, _, _, _, _ => hc
  | r₀ :: rs, c, hc, hnd, hfr, hnt, hmaj, hrules, hplain, hhead => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr₀ : c.env.find? r₀.cv.name = none := hfr r₀ (List.mem_cons_self ..)
    have hnt₀ : ∀ T : KKey, r₀.cv.name ≠ Ix.Kernel.projTableName T := hnt r₀ (List.mem_cons_self ..)
    have hctor_prev : ∀ {k : KKey} {cvj : ConstantVal .anon} {nP nF : Nat},
        (⟨UniformBlockSpec.recInfo r₀ :: c.env.consts⟩ : Env .anon).find? k =
          some (.ctorInfo cvj nP nF) → c.env.find? k = some (.ctorInfo cvj nP nF) := by
      intro k cvj nP nF hf
      rw [Ix.Kernel.Env.find?_cons] at hf
      split at hf
      · cases Option.some.inj hf
      · exact hf
    have hc₁ : CoreCompanions ⟨c.E, ⟨UniformBlockSpec.recInfo r₀ :: c.env.consts⟩, c.t, c.lim⟩ :=
      Typing.CoreCompanions.cons_rec hc hfr₀ hnt₀
        (hmaj r₀ (List.mem_cons_self ..))
        (hrules r₀ (List.mem_cons_self ..))
        (fun rl cvj nP nF hrl hfi hfC =>
          hplain r₀ (List.mem_cons_self ..) rl cvj nP nF hrl hfi (hctor_prev hfC))
        (fun rl cvj nP nF T us hrl hfC hdom =>
          hhead r₀ (List.mem_cons_self ..) rl cvj nP nF T us hrl (hctor_prev hfC) hdom)
    rw [consRecs_cons]
    refine coreCompanions_consRecs rs ⟨c.E, ⟨UniformBlockSpec.recInfo r₀ :: c.env.consts⟩, c.t, c.lim⟩
      hc₁ hnd.2 ?_ (fun r hr => hnt r (List.mem_cons_of_mem _ hr))
      (fun r hr => hmaj r (List.mem_cons_of_mem _ hr))
      (fun r hr => hrules r (List.mem_cons_of_mem _ hr))
      (fun r hr rl cvj nP nF hrl hfi hfC =>
        hplain r (List.mem_cons_of_mem _ hr) rl cvj nP nF hrl hfi (hctor_prev hfC))
      (fun r hr rl cvj nP nF T us hrl hfC hdom =>
        hhead r (List.mem_cons_of_mem _ hr) rl cvj nP nF T us hrl (hctor_prev hfC) hdom)
    intro r hr
    rw [Ix.Kernel.Env.find?_cons]
    have hne : r₀.cv.name ≠ r.cv.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hr)
    simp only [UniformBlockSpec.recInfo, ConstantInfo.name, ConstantInfo.toConstantVal, hne, ↓reduceIte]
    exact hfr r (List.mem_cons_of_mem _ hr)

/-- **`EtaStable` preservation across `consRecs`**: recursors are neither inductives nor
constructors, so `EtaStable.cons_value` preserves η-typing stability at every step. -/
theorem etaStable_consRecs :
    ∀ (recs : List (UniformRecSpec .anon)) (env : Env .anon),
      EtaStable env →
      (recs.map (·.cv.name)).Nodup →
      (∀ r ∈ recs, env.find? r.cv.name = none) →
      (∀ r ∈ recs, ∀ T : KKey, r.cv.name ≠ Ix.Kernel.projTableName T) →
      EtaStable (consRecs recs env)
  | [], _, heta, _, _, _ => heta
  | r₀ :: rs, env, heta, hnd, hfr, hnt => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have heta₁ : EtaStable ⟨UniformBlockSpec.recInfo r₀ :: env.consts⟩ :=
      heta.cons_value (hfr r₀ (List.mem_cons_self ..)) (hnt r₀ (List.mem_cons_self ..))
        (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
    rw [consRecs_cons]
    refine etaStable_consRecs rs ⟨UniformBlockSpec.recInfo r₀ :: env.consts⟩ heta₁ hnd.2 ?_
      (fun r hr => hnt r (List.mem_cons_of_mem _ hr))
    intro r hr
    rw [Ix.Kernel.Env.find?_cons]
    have hne : r₀.cv.name ≠ r.cv.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hr)
    simp only [UniformBlockSpec.recInfo, ConstantInfo.name, ConstantInfo.toConstantVal, hne, ↓reduceIte]
    exact hfr r (List.mem_cons_of_mem _ hr)

/-- **`ScopedLoadFacts` preservation across `consRecs`**: by induction over `recs` via
`storedLoads_cons_value`, threading `EtaStable` and per-recursor reload agreement. -/
theorem scopedLoadFacts_consRecs :
    ∀ (recs : List (UniformRecSpec .anon)) (c : Ctx),
      ScopedLoadFacts c.stored →
      EtaStable c.env →
      (recs.map (·.cv.name)).Nodup →
      (∀ r ∈ recs, c.env.find? r.cv.name = none) →
      (∀ r ∈ recs, ∀ T : KKey, r.cv.name ≠ Ix.Kernel.projTableName T) →
      (∀ r ∈ recs, ∃ a₀ : _root_.Address, r.cv.name = keyOf c.t a₀) →
      (∀ (r : UniformRecSpec .anon), r ∈ recs →
        ∀ (env' : Env .anon), EnvExt c.env env' → env'.find? r.cv.name = none →
        let c' : Ctx := ⟨c.E, env', c.t, c.lim⟩
        ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
          (a : Aiur.Library.Bytes.Address),
          ObsFn W "Ingress::get_ci" [addr] h ptr h' cs → Good c' cs →
          Aiur.Library.Bytes.RepAddressRef addrTy h a addr → keyOf c.t (ixAddr a) = r.cv.name →
          CIPtrRep (consCtx c' (UniformBlockSpec.recInfo r)).stored.κ h' ptr
            (UniformBlockSpec.recInfo r)) →
      ScopedLoadFacts (⟨c.E, consRecs recs c.env, c.t, c.lim⟩ : Ctx).stored
  | [], _, hlf, _, _, _, _, _, _ => hlf
  | r₀ :: rs, c, hlf, heta, hnd, hfr, hnt, haddr, hreload => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hfr₀ : c.env.find? r₀.cv.name = none := hfr r₀ (List.mem_cons_self ..)
    have hnt₀ : ∀ T : KKey, r₀.cv.name ≠ Ix.Kernel.projTableName T := hnt r₀ (List.mem_cons_self ..)
    obtain ⟨a₀, ha₀⟩ := haddr r₀ (List.mem_cons_self ..)
    let c₁ : Ctx := consCtx c (UniformBlockSpec.recInfo r₀)
    have hext₁ : EnvExt c.env c₁.env := consCtx_ext hfr₀ hnt₀
    have hlf₁ : ScopedLoadFacts c₁.stored :=
      storedLoads_cons_value hlf ha₀ hfr₀ hnt₀
        (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h) heta
        (hreload r₀ (List.mem_cons_self ..) c.env (EnvExt.refl c.env) hfr₀)
    have heta₁ : EtaStable c₁.env :=
      heta.cons_value hfr₀ hnt₀ (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
    rw [consRecs_cons]
    refine scopedLoadFacts_consRecs rs c₁ hlf₁ heta₁ hnd.2 ?_
      (fun r hr => hnt r (List.mem_cons_of_mem _ hr))
      (fun r hr => haddr r (List.mem_cons_of_mem _ hr))
      (fun r hr env' hext' hfr' => hreload r (List.mem_cons_of_mem _ hr) env' (hext₁.trans hext') hfr')
    intro r hr
    show (⟨UniformBlockSpec.recInfo r₀ :: c.env.consts⟩ : Env .anon).find? r.cv.name = none
    rw [Ix.Kernel.Env.find?_cons]
    have hne : r₀.cv.name ≠ r.cv.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hr)
    simp only [UniformBlockSpec.recInfo, ConstantInfo.name, ConstantInfo.toConstantVal, hne, ↓reduceIte]
    exact hfr r (List.mem_cons_of_mem _ hr)

/-! ### 4.6 Store and fold-store invariants (`StoreInv`, `RecK`, `RecShape`, `FoldStoreInv`) -/

/-- **`StoreInv` preservation across `env₂ = consRecs recs env`**, proved directly at `env₂` so
mutually recursive sibling recursors in `recs` may reference one another in their rule RHSs. -/
theorem storeInv_consRecs {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (hext : EnvExt env (consRecs recs env))
    (h : Ix.Kernel.Open.StoreInv env)
    (hwf_new : ∀ r ∈ recs, Ix.Kernel.ConstWF (consRecs recs env) (UniformBlockSpec.recInfo r))
    (hctors_new : ∀ r ∈ recs, ∀ rl ∈ r.rules,
      Ix.Kernel.RuleCtorOk env.find? r.cv r.majorIdx r.numRecParams rl ∧
      (rl.k = true → Ix.Kernel.recRuleKOf env.find? rl.ctor = true) ∧
      (rl.eta = true → Ix.Kernel.recRuleEtaOf env.find? r.cv.name rl.ctor = true)) :
    Ix.Kernel.Open.StoreInv (consRecs recs env) := by
  have hkeep : ∀ (m : KKey) (ci : ConstantInfo .anon),
      (∀ cv mI rP rules, ci ≠ .recInfo cv mI rP rules) →
      env.find? m = some ci → (consRecs recs env).find? m = some ci :=
    fun _ _ _ hf => hext.find hf
  have hisSome : ∀ n, (env.find? n).isSome = true →
      ((consRecs recs env).find? n).isSome = true := by
    intro n hn
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    rw [hext.find hci]; rfl
  refine ⟨?_, ?_, ?_⟩
  · -- `EnvWF (consRecs recs env)`
    intro c hc
    rw [consRecs_eq_append] at hc
    rcases List.mem_append.mp hc with hnew | hold
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hnew)
      exact hwf_new r hr
    · exact Ix.Kernel.Model.constWF_mono hisSome (h.wf c hold)
  · -- `RecCtorsStored (consRecs recs env)`
    intro n cv mI rP rules hf rl hrl
    rcases consRecs_find?_split env recs hf with ⟨r, hr, hci, hname⟩ | ⟨hold, _⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj hci
      obtain ⟨hco, hk, he⟩ := hctors_new r hr rl hrl
      exact ⟨hco.mono hkeep,
        fun hb => Ix.Kernel.recRuleKOf_mono hkeep (hk hb),
        fun hb => Ix.Kernel.recRuleEtaOf_mono hkeep (hname ▸ he hb)⟩
    · obtain ⟨hco, hk, he⟩ := h.rec_ctors n cv mI rP rules hold rl hrl
      exact ⟨hco.mono hkeep,
        fun hb => Ix.Kernel.recRuleKOf_mono hkeep (hk hb),
        fun hb => Ix.Kernel.recRuleEtaOf_mono hkeep (he hb)⟩
  · -- `ProjOkT (consRecs recs env)`
    intro n tbl hf i hi
    have hold : env.find? n = some (.projInfo tbl) :=
      consRecs_find?_nonRec hf (fun _ _ _ _ heq => nomatch heq)
    exact Ix.Kernel.TowerHead.mono hkeep (h.proj_ok n tbl hold i hi)

/-- **`RecK` preservation across `consRecs`** via `Ix.Kernel.Model.recK_step`. -/
theorem recK_consRecs {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (hext : EnvExt env (consRecs recs env))
    (hS : Ix.Kernel.Open.StoreInv env) (hK : Ix.Kernel.Model.RecK env)
    (hnew : ∀ r ∈ recs,
      (∀ rl ∈ r.rules, rl.k = Ix.Kernel.recRuleKOf (consRecs recs env).find? rl.ctor) ∧
      (¬ HasModel (consRecs recs env) r.cv.name →
        ∀ rl ∈ r.rules, rl.k = true → r.rules = [rl])) :
    Ix.Kernel.Model.RecK (consRecs recs env) := by
  refine Ix.Kernel.Model.recK_step hS hK (fun hf => hext.find hf) ?_
  intro n cv mI rP rules hf hn
  obtain ⟨r, hr, hci, hname⟩ := consRecs_find?_new env recs hf hn
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj hci
  rw [← hname]
  exact hnew r hr

/-- **`RecK` preservation when every rule in `recs` has `rl.k = false`** (matching
`ModeledRecEntryObs.k_false`): requires only `recRuleKOf env.find? rl.ctor = false` on each
stored rule constructor. -/
theorem recK_consRecs_k_false {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (hext : EnvExt env (consRecs recs env))
    (hS : Ix.Kernel.Open.StoreInv env) (hK : Ix.Kernel.Model.RecK env)
    (hnew : ∀ r ∈ recs, ∀ rl ∈ r.rules,
      rl.k = false ∧
      (∃ cvj a b, env.find? rl.ctor = some (.ctorInfo cvj a b)) ∧
      Ix.Kernel.recRuleKOf env.find? rl.ctor = false) :
    Ix.Kernel.Model.RecK (consRecs recs env) := by
  refine recK_consRecs hext hS hK fun r hr => ⟨fun rl hrl => ?_, fun _ rl hrl hkt => by
    rw [(hnew r hr rl hrl).1] at hkt; cases hkt⟩
  obtain ⟨hkf, ⟨cvj, a, b, hfc⟩, hkof⟩ := hnew r hr rl hrl
  have hkeep : Ix.Kernel.recRuleKOf env.find? rl.ctor =
      Ix.Kernel.recRuleKOf (consRecs recs env).find? rl.ctor :=
    Ix.Kernel.Model.recRuleKOf_ext (fun hf => hext.find hf) hfc fun T us _ => Or.inr fun x hf₂ hn => by
      obtain ⟨r', _, rfl, _⟩ := consRecs_find?_new env recs hf₂ hn
      exact fun _ _ h => nomatch h
  rw [hkf, ← hkeep, hkof]

/-- **`RecShape` preservation across `consRecs`** via `Ix.Kernel.Model.recShape_step`. -/
theorem recShape_consRecs {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (hext : EnvExt env (consRecs recs env))
    (hS : Ix.Kernel.Open.StoreInv env) (hSh : RecShape env)
    (hnew : ∀ r ∈ recs, RecAt (consRecs recs env) r.cv.name r.cv r.majorIdx r.numRecParams r.rules) :
    RecShape (consRecs recs env) := by
  refine Ix.Kernel.Model.recShape_step hS hSh (fun hf => hext.find hf) ?_
  intro n cv mI rP rules hf hn
  obtain ⟨r, hr, hci, hname⟩ := consRecs_find?_new env recs hf hn
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj hci
  rw [← hname]
  exact hnew r hr

/-- **`FoldStoreInv` preservation across `env₂ = consRecs recs env`**: bundles `storeInv_consRecs`,
`thmTyped_step_noThm`, `defnTyped_step_noBaseDefn`, `etaTowers_step_noEta`,
`strongEnvProps_step_noProj`, `recShape_consRecs`, and `etaShape_step_noEta` in one call. -/
theorem foldStoreInv_consRecs {env : Env .anon} {recs : List (UniformRecSpec .anon)}
    (hext : EnvExt env (consRecs recs env))
    (h : FoldStoreInv env)
    (hwf_new : ∀ r ∈ recs, Ix.Kernel.ConstWF (consRecs recs env) (UniformBlockSpec.recInfo r))
    (hctors_new : ∀ r ∈ recs, ∀ rl ∈ r.rules,
      Ix.Kernel.RuleCtorOk env.find? r.cv r.majorIdx r.numRecParams rl ∧
      (rl.k = true → Ix.Kernel.recRuleKOf env.find? rl.ctor = true) ∧
      (rl.eta = true → Ix.Kernel.recRuleEtaOf env.find? r.cv.name rl.ctor = true))
    (hshape_new : ∀ r ∈ recs,
      RecAt (consRecs recs env) r.cv.name r.cv r.majorIdx r.numRecParams r.rules) :
    FoldStoreInv (consRecs recs env) := by
  have heta := etaShape_step_noEta hext h.etaCtorStored h.etaShape
    (consRecs_newSat env recs fun _ _ _ _ heq => nomatch heq)
  exact
    { store := storeInv_consRecs hext h.store hwf_new hctors_new
      thmTyped := Ix.Kernel.Model.thmTyped_step_noThm hext h.thmTyped
        (consRecs_newSat env recs fun _ _ _ _ heq => nomatch heq)
      defnTyped := defnTyped_step_noBaseDefn hext h.defnTyped
        (consRecs_newSat env recs fun _ _ _ _ _ _ heq => nomatch heq)
      etaTowers := Ix.Kernel.Model.etaTowers_step_noEta hext h.etaTowers
        (consRecs_newSat env recs fun _ _ _ _ heq => nomatch heq)
      strongProps := strongEnvProps_step_noProj (fun hf => hext.find hf) h.strongProps
        (consRecs_newSat env recs fun _ _ _ heq => nomatch heq)
      recShape := recShape_consRecs hext h.store h.recShape hshape_new
      etaCtorStored := heta.1
      etaShape := heta.2 }

end ModeledRecsPreservation

end IxVM.Refinement.Decl
