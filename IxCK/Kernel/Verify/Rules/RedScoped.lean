module

public import IxCK.Kernel.Rules.Rel
public import IxCK.Kernel.Verify.Shift
public import IxCK.Kernel.Verify.InferLemmas
import IxCK.Kernel.Verify.InferLeaves
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.InstLevels
import IxCK.Kernel.Verify.StrLitExpr
import IxCK.Kernel.Verify.BridgeWfImp
import IxCK.Kernel.Verify.Inductives.RecCheckScope
import IxCK.Kernel.Verify.Rules.StoreClosed

public section

/-!
# Scoping through the rules

At a well-formed environment, a derivation keeps its subject's scoping:

* `Red.looseBVars`: a reduct of a term with no loose bound variable has none;
* `Red.wscoped`, `Infer.wscoped`: a reduct of a term well scoped at `d`, and an
  inferred type of such a term, are well scoped at `d`.

Every reduct is a subterm, a stored value instantiated at subterms, a closed term,
or (the rescues) a fabrication carrying its own scope guard. The one rule whose
reduct comes from elsewhere, `Red.eqProof`, reads it off the inferred type of its
well-scoped proof, so scoping of reducts and of inferred types is one mutual
induction.
-/

namespace Ix.Kernel.Rules

open Ix.Kernel Expr

private theorem wscoped_app {d : Nat} {f a : Expr md} :
    WScoped d (.app f a) ↔ WScoped d f ∧ WScoped d a := by
  simp [WScoped]

private theorem wscoped_proj {d : Nat} {sn : Key md} {i : Nat} {e : Expr md} :
    WScoped d (.proj sn i e) ↔ WScoped d e := by
  simp [WScoped]

private theorem wscoped_lam {d : Nat} {ty body : Expr md} {mb : BinderMeta} :
    WScoped d (.lam ty body mb) ↔ WScoped d ty ∧ WScoped d body := by
  simp [WScoped]

private theorem wscoped_forallE {d : Nat} {ty body : Expr md} {mb : BinderMeta} :
    WScoped d (.forallE ty body mb) ↔ WScoped d ty ∧ WScoped d body := by
  simp [WScoped]

private theorem wscoped_fvar {d i : Nat} {ty : Expr md} :
    WScoped d (.fvar i ty) ↔ i < d ∧ WScoped i ty := by
  simp [WScoped]

private theorem natOpResult_closed {c : Key md} {a b : Nat} {r : Expr md}
    (h : natOpResult c a b = some r) : r.hasFvar = false := by
  rcases natOpResult_shape h with ⟨n, rfl⟩ | ⟨bn, rfl⟩ <;> rfl

private theorem natAddLit_wscoped {d : Nat} {b : Expr md} (k : Nat) (hb : WScoped d b) :
    WScoped d (natAddLit b k) := by
  unfold natAddLit
  split
  · exact hb
  · simp [WScoped, hb]

private theorem natAddLit_looseBVars {b : Expr md} (k : Nat) (hb : b.looseBVarsBounded 0 = true) :
    (natAddLit b k).looseBVarsBounded 0 = true := by
  unfold natAddLit
  split
  · exact hb
  · simp [looseBVarsBounded, hb]

private theorem looseBVars_getD {l : List (Expr md)} {n : Nat} (hn : n < l.length)
    (hl : ∀ x ∈ l, x.looseBVarsBounded 0 = true) :
    (l.getD n (.bvar 0)).looseBVarsBounded 0 = true :=
  hl _ (getD_mem hn)

/-- **Reduction keeps the absence of loose bound variables**, at a well-formed
environment. -/
theorem Red.looseBVars {env : Env md} (henv : EnvWF env) :
    ∀ {d : Nat} {e w : Expr md}, Red env d e w →
      e.looseBVarsBounded 0 = true → w.looseBVarsBounded 0 = true
  | _, _, _, .refl, hb => hb
  | _, _, _, .trans h₁ h₂, hb => Red.looseBVars henv h₂ (Red.looseBVars henv h₁ hb)
  | _, _, _, .appFn h, hb => by
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨Red.looseBVars henv h hb.1, hb.2⟩
  | _, _, _, .projArg h, hb => by
    simp only [looseBVarsBounded] at hb ⊢
    exact Red.looseBVars henv h hb
  | _, _, _, .appArg h, hb => by
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨hb.1, Red.looseBVars henv h hb.2⟩
  | _, _, _, .betaGate _, hb => by
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    exact looseBVarsBounded_instantiate1_gen hb.2 hb.1.2
  | _, _, _, .beta _ _, hb => by
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    exact looseBVarsBounded_instantiate1_gen hb.2 hb.1.2
  | _, _, _, .delta h, hb => unfoldDefinition_looseBVars henv h hb
  | _, _, _, .deltaThm _ _ _ hvb _ _ _ _ _, _ => by
    rw [looseBVarsBounded_instantiateLevelParams]
    exact hvb
  | _, _, _, .eqProof _ _ _ _ _ _ _ _ hib _ _ _ _, _ => infer_full_bvarClosed hib
  | _, _, _, .defEqClosed _ _ _ _ hbb _ _ _ _ _ _ _ _ _, _ => hbb
  | _, _, _, .natLit _, _ => natLitToConstructor_looseBVars _
  | _, _, _, .natZeroLit _, _ => rfl
  | _, _, _, .strLit _, _ => strLitToConstructor_looseBVars _ 0
  | _, _, _, .strLitFold _, _ => rfl
  | _, _, _, .natSucc _ _ _, _ => rfl
  | _, _, _, .natPred _ _ _, _ => rfl
  | _, _, _, .natOp _ _ _ _ _ _ hr, _ => by
    rcases natOpResult_shape hr with ⟨n, rfl⟩ | ⟨bn, rfl⟩ <;> rfl
  | _, _, _, .natAddSucc (b := b) (k := k) _ _, hb => by
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb ⊢
    exact ⟨trivial, natAddLit_looseBVars k hb.1.2⟩
  | _, _, _, .natAddZero _ _ _ _, hb => by
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    exact hb.1.2
  | _, _, _, .proj _ _ hi hlen _ _ _ _, hb => by
    simp only [looseBVarsBounded] at hb
    exact looseBVars_getD (by omega) (looseBVarsBounded_getAppArgs hb)
  | _, _, _, .iota (rl := rl) _ hfc hlen _ hmaj _ _ hrule _ _ _ _ _ _ _ _, hb => by
    have hbmaj := Red.looseBVars henv hmaj
      (looseBVars_getD (by omega) (looseBVarsBounded_getAppArgs hb))
    refine looseBVarsBounded_mkAppN ?_ ?_
    · obtain ⟨-, -, -, -, -, hrules, -⟩ := henv _ (find?_mem hfc)
      obtain ⟨-, -, -, hrb, -⟩ := hrules _ _ _ _ rfl rl (List.mem_of_find?_eq_some hrule)
      rw [looseBVarsBounded_instantiateLevelParams]
      exact hrb
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact looseBVarsBounded_getAppArgs hb _ (List.mem_of_mem_take hx)
      · exact looseBVarsBounded_getAppArgs hbmaj _ (List.mem_of_mem_drop hx)
  | _, _, _, .rescueK _ _ _ _ _ _ _ _ _ _ _ _ hfb _ _ _ _ _, _ => hfb
  | _, _, _, .rescueEta _ _ _ _ _ _ _ _ _ _ _ _ _ hfb _ _ _ _, _ => hfb
  | _, _, _, .rescueAnd _ _ _ _ _ _ _ _ _ _ _ _ hfb _ _ _ _ _, _ => hfb

mutual

/-- **Reduction keeps scoping**, at a well-formed environment. -/
theorem Red.wscoped {env : Env md} (henv : EnvWF env) :
    ∀ {d : Nat} {e w : Expr md}, Red env d e w → WScoped d e → WScoped d w
  | _, _, _, .refl, hw => hw
  | _, _, _, .trans h₁ h₂, hw => Red.wscoped henv h₂ (Red.wscoped henv h₁ hw)
  | _, _, _, .appFn h, hw => by
    rw [wscoped_app] at hw ⊢
    exact ⟨Red.wscoped henv h hw.1, hw.2⟩
  | _, _, _, .projArg h, hw => by
    rw [wscoped_proj] at hw ⊢
    exact Red.wscoped henv h hw
  | _, _, _, .appArg h, hw => by
    rw [wscoped_app] at hw ⊢
    exact ⟨hw.1, Red.wscoped henv h hw.2⟩
  | _, _, _, .betaGate _, hw => by
    rw [wscoped_app, wscoped_lam] at hw
    exact WScoped.instantiate1_gen hw.2 0 hw.1.2
  | _, _, _, .beta _ _, hw => by
    rw [wscoped_app, wscoped_lam] at hw
    exact WScoped.instantiate1_gen hw.2 0 hw.1.2
  | _, _, _, .delta h, hw => unfoldDefinition_WScoped henv h hw
  | _, _, _, .deltaThm _ _ hv _ _ _ _ _ _, _ =>
    WScoped.of_not_hasFvar (by rw [hasFvar_instantiateLevelParams]; exact hv)
  | _, _, _, .eqProof _ _ hp hpw _ _ _ _ _ _ _ _ _, _ => by
    have h := Infer.wscoped henv hp (WScoped.of_wscopedB hpw)
    rw [wscoped_app] at h
    exact h.2
  | _, _, _, .defEqClosed _ _ _ hb _ _ _ _ _ _ _ _ _ _, _ => WScoped.of_not_hasFvar hb
  | _, _, _, .natLit _, _ => natLitToConstructor_WScoped _
  | _, _, _, .natZeroLit _, _ => by simp [WScoped]
  | _, _, _, .strLit _, _ => strLitToConstructor_WScoped _ _
  | _, _, _, .strLitFold _, _ => by simp [WScoped]
  | _, _, _, .natSucc _ _ _, _ => by simp [WScoped]
  | _, _, _, .natPred _ _ _, _ => by simp [WScoped]
  | _, _, _, .natOp _ _ _ _ _ _ hr, _ => WScoped.of_not_hasFvar (natOpResult_closed hr)
  | _, _, _, .natAddSucc (k := k) _ _, hw => by
    rw [wscoped_app, wscoped_app] at hw
    rw [wscoped_app]
    exact ⟨by simp [WScoped], natAddLit_wscoped k hw.1.2⟩
  | _, _, _, .natAddZero _ _ _ _, hw => by
    rw [wscoped_app, wscoped_app] at hw
    exact hw.1.2
  | _, _, _, .proj _ _ _ _ _ _ _ _, hw => by
    rw [wscoped_proj] at hw
    exact WScoped_getD' (fun x hx => Expr.WScoped.getAppArgs hw x hx) _
  | _, _, _, .iota (rl := rl) _ hfc hlen _ hmaj _ _ hrule _ _ _ _ _ _ _ _, hw => by
    have hargs : ∀ x ∈ _, WScoped _ x := fun x hx => Expr.WScoped.getAppArgs hw x hx
    have hmajw := Red.wscoped henv hmaj (hargs _ (getD_mem (by omega)))
    refine Expr.WScoped.mkAppN ?_ ?_
    · obtain ⟨-, -, -, -, -, hrules, -⟩ := henv _ (find?_mem hfc)
      obtain ⟨hrf, -, -, -, -⟩ := hrules _ _ _ _ rfl rl (List.mem_of_find?_eq_some hrule)
      exact WScoped.of_not_hasFvar (by rw [hasFvar_instantiateLevelParams]; exact hrf)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hargs _ (List.mem_of_mem_take hx)
      · exact Expr.WScoped.getAppArgs hmajw _ (List.mem_of_mem_drop hx)
  | _, _, _, .rescueK _ _ _ _ _ _ _ _ _ _ _ hfw _ _ _ _ _ _, _ => WScoped.of_wscopedB hfw
  | _, _, _, .rescueEta _ _ _ _ _ _ _ _ _ _ _ _ hfw _ _ _ _ _, _ => WScoped.of_wscopedB hfw
  | _, _, _, .rescueAnd _ _ _ _ _ _ _ _ _ _ _ hfw _ _ _ _ _ _, _ => WScoped.of_wscopedB hfw

/-- **Inference keeps scoping**: an inferred type of a term well scoped at `d` is
well scoped at `d`, at a well-formed environment. -/
theorem Infer.wscoped {env : Env md} (henv : EnvWF env) :
    ∀ {g : Grade} {d : Nat} {e t : Expr md}, Infer env g d e t → WScoped d e → WScoped d t
  | _, _, _, _, .sort, _ => by simp [WScoped]
  | _, _, _, _, .fvar _, hw => by
    rw [wscoped_fvar] at hw
    exact WScoped.mono (Nat.le_of_lt hw.1) hw.2
  | _, _, _, _, .const hf _ _, _ =>
    WScoped.of_not_hasFvar (by
      rw [hasFvar_instantiateLevelParams]; exact (StoreClosed.of_envWF henv).type hf)
  | _, _, _, _, .natLit _, _ => by simp [WScoped]
  | _, _, _, _, .strLit _, _ => by simp [WScoped]
  | _, _, _, _, .forallE _ _ _ _ _, _ => by simp [WScoped]
  | _, _, _, _, .lam _ _ hbt _ _ _ _, hw => by
    rw [wscoped_lam] at hw
    rw [wscoped_forallE]
    exact ⟨hw.1, WScoped.abstract1 0
      (Infer.wscoped henv hbt (WScoped.instantiate1 hw.1 0 hw.2))⟩
  | _, _, _, _, .lamPW _ _ hbt _ _, hw => by
    rw [wscoped_lam] at hw
    rw [wscoped_forallE]
    exact ⟨hw.1, WScoped.abstract1 0
      (Infer.wscoped henv hbt (WScoped.instantiate1 hw.1 0 hw.2))⟩
  | _, _, _, _, .app hf hr _ _, hw => by
    rw [wscoped_app] at hw
    have hpi := Red.wscoped henv hr (Infer.wscoped henv hf hw.1)
    rw [wscoped_forallE] at hpi
    exact WScoped.instantiate1_gen hw.2 0 hpi.2
  | _, _, _, _, .appSkip hf hr _, hw => by
    rw [wscoped_app] at hw
    have hpi := Red.wscoped henv hr (Infer.wscoped henv hf hw.1)
    rw [wscoped_forallE] at hpi
    exact WScoped.instantiate1_gen hw.2 0 hpi.2
  | _, _, _, _, .proj (us := us) hp hr _ hent hlen _ _, hw => by
    rw [wscoped_proj] at hw
    have hte := Red.wscoped henv hr (Infer.wscoped henv hp hw)
    exact projEntry_typeAt_WScoped henv hent us hlen
      (fun a ha => Expr.WScoped.getAppArgs hte a ha) hw

end

end Ix.Kernel.Rules
