import IxVM_A_Refinement.Ordinary.OrdinaryEndToEnd
import IxVM_A_Refinement.Ordinary.OrdinaryOpCertObs
import IxVM_A_Refinement.Decl.DeclWalkedConst
import IxVM_A_Refinement.Decl.UniformPrefixInv
import IxVM_A_Refinement.Claim.TopProj
import IxVM_A_Refinement.Claim.TopDefn
import IxVM_A_Refinement.Claim.RefSafety
import IxVM_A_Refinement.RoleVal.AxiomRecordLim
import IxVM_A_Refinement.RoleVal.GroupWalkLim
import IxVM_A_Refinement.Binding.TermCells
import IxVM_A_Refinement.Binding.SubstConstProj
import IxVM_A_Refinement.Binding.OpRefine
import IxVM_A_Refinement.Binding.RenderedArms
import IxVM_A_Refinement.Assembly.BareState
import IxVM_A_Refinement.Assembly.ProjSafe
import IxVM_A_Refinement.Assembly.NativeBlockReads
import IxVM_A_Refinement.Assembly.NativeBlockRegister
import IxVM_A_Refinement.StatementRel.ReadsMono

/-! # Plain-Kind and Role-Unit Discharges (`OrdinaryPlainRoles`)

Discharges the plain-unit and role-unit step obligations of
`IxVM_A.Ordinary.ordinary_circuitComposed_endToEnd` (`OrdinaryEndToEnd.lean`) over the
model-free uniform invariant `UniformEnvInv`, remaining 100% compatible with
`OrdinaryEndToEnd` (zero legacy `Decl.ModeledTele`, zero `FamilyGraph.ProducersCallTree`,
zero `StatementRel.Inhabit` / `OrdinaryBindingDischarge` symbol conflict):

1. **Pure kernel self-annotation and `IndRoutesJ → BlockRouteJ` value-step transfer**:
   proves `annot_self_of_annot`, `constantValRunJ_self_of_annot`,
   `valueFrontRunJ_self_of_annot`, `declDefnRunJ_self_of_annot`,
   `declThmRunJ_self_of_annot`, `declOpaqueRunJ_self_of_annot`,
   `declAxiomRunJ_self_of_annot`, `reads_value_refsIn_nonAux`, and
   `valueConst_declRunJ_to_blockRoute`.
2. **`ordinaryPlainKindSteps_typing`**: discharges `PlainKindSteps.{u} t envT E₀ Top fam twin`
   (for `hPlain` of `ordinary_circuitComposed_endToEnd`), wiring `valueConst_declRunJ_to_blockRoute`
   across standalone definitions, standalone theorems/opaques, and member-by-member definition
   blocks (`DeclsRunJ rulesJ (BlockRouteJ rulesJ)`). (See also
   `OrdinaryPlainTyping.ordinaryPlainKindSteps_typing_walked` for direct wiring of
   `Assembly.ValueUnitStep` / `Endpoint.WalkedKindSteps` without `OrdinaryBindingDischarge`.)
3. **`ordinaryPlainUnitStep_group`**: discharges the binding-group plain
   `UniformUnitStep.{u} t env₀ E₀ A c` obligation inside `OrdinaryGroupEndToEndObligations`
   via `OrdinaryTypingDischarge.uniformUnitStep_of_plainKinds`.
4. **`ordinaryOpRoleStep_of_bindingRun`**: discharges `OrdinaryOpRoleStep.{u}` in
   `OrdinaryGroupEndToEndObligations` from `OrdinaryBindingRun'` and an
   `OrdinaryOpValidationWitness`, via `declDefnRunJ_self_of_annot` +
   `reads_value_refsIn_nonAux` + `annotates_refsIn`.
5. **`ordinaryAxiomRoleStep_of_bindingRun`**: discharges `OrdinaryAxiomRoleStep.{u}` in
   `OrdinaryGroupEndToEndObligations` from `OrdinaryBindingRun'`, `ClosureFoldResult`,
   `GroupAddsAt`, and an `OrdinaryAxiomValidationWitness` (discharging the already-stored
   branch unconditionally from `ClosureFoldResult.prov` and `UniformEnvInv.clean.claimed`).
-/

universe u

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel ixAddr)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

/-! ## Section 1: Pure kernel self-annotation, `RefsIn NonAuxKey`, and value-step transfer -/

private theorem nonAux_keyOf_pr (t : RoleTable) (a : _root_.Address) :
    Decl.NonAuxKey (keyOf t a) := by
  unfold keyOf
  cases t.bound.find? (fun x => x.2 == a) <;> intro _ _ h <;> cases h

private theorem refsIn_liftLooseBVars_pr {K : Key .anon → Prop} (amt : Nat) :
    ∀ (e : Expr .anon) (cut : Nat), e.RefsIn K →
      (Expr.liftLooseBVars amt cut e).RefsIn K
  | .bvar _, cut, _ => by rw [Expr.liftLooseBVars]; split <;> trivial
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => trivial
  | .const _ _, _, hk => hk
  | .app f a, cut, ⟨hf, ha⟩ =>
    ⟨refsIn_liftLooseBVars_pr amt f cut hf, refsIn_liftLooseBVars_pr amt a cut ha⟩
  | .lam ty b _, cut, ⟨ht, hb⟩ =>
    ⟨refsIn_liftLooseBVars_pr amt ty cut ht, refsIn_liftLooseBVars_pr amt b (cut + 1) hb⟩
  | .forallE ty b _, cut, ⟨ht, hb⟩ =>
    ⟨refsIn_liftLooseBVars_pr amt ty cut ht, refsIn_liftLooseBVars_pr amt b (cut + 1) hb⟩
  | .letE ty v b _, cut, ⟨ht, hv, hb⟩ =>
    ⟨refsIn_liftLooseBVars_pr amt ty cut ht, refsIn_liftLooseBVars_pr amt v cut hv,
      refsIn_liftLooseBVars_pr amt b (cut + 1) hb⟩
  | .proj _ _ e, cut, he => refsIn_liftLooseBVars_pr amt e cut he

private theorem refsIn_instantiate1Lift_pr {K : Key .anon → Prop} {v : Expr .anon}
    (hv : v.RefsIn K) :
    ∀ (e : Expr .anon) (d : Nat), e.RefsIn K → (e.instantiate1Lift v d).RefsIn K
  | .bvar _, d, _ => by
    rw [Expr.instantiate1Lift]
    split
    · exact refsIn_liftLooseBVars_pr d v 0 hv
    · split <;> trivial
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => trivial
  | .const _ _, _, hk => hk
  | .app f a, d, ⟨hf, ha⟩ =>
    ⟨refsIn_instantiate1Lift_pr hv f d hf, refsIn_instantiate1Lift_pr hv a d ha⟩
  | .lam ty b _, d, ⟨ht, hb⟩ =>
    ⟨refsIn_instantiate1Lift_pr hv ty d ht, refsIn_instantiate1Lift_pr hv b (d + 1) hb⟩
  | .forallE ty b _, d, ⟨ht, hb⟩ =>
    ⟨refsIn_instantiate1Lift_pr hv ty d ht, refsIn_instantiate1Lift_pr hv b (d + 1) hb⟩
  | .letE ty val b _, d, ⟨ht, hval, hb⟩ =>
    ⟨refsIn_instantiate1Lift_pr hv ty d ht, refsIn_instantiate1Lift_pr hv val d hval,
      refsIn_instantiate1Lift_pr hv b (d + 1) hb⟩
  | .proj _ _ e, d, he => refsIn_instantiate1Lift_pr hv e d he

/-- `Annotates` preserves `RefsIn K`. -/
theorem annotates_refsIn {K : Key .anon → Prop} {e' e : Expr .anon}
    (h : Annotates e' e) : e.RefsIn K → e'.RefsIn K := by
  induction h with
  | bvar | fvar _ _ | sort | lit => intro _; trivial
  | const => exact id
  | app _ _ ihf iha => intro ⟨hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | lam _ _ iht ihb => intro ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | forallE _ _ iht ihb => intro ⟨ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | proj _ ihe => intro he; exact ihe he
  | letE _ ih => intro ⟨_, hv, hb⟩; exact ih (refsIn_instantiate1Lift_pr hv _ 0 hb)

private theorem letFree_abstract1_pr :
    ∀ (e : Expr .anon) (id depth : Nat), letFree e = true →
      letFree (e.abstract1 id depth) = true
  | .bvar _, _, _, _ => rfl
  | .fvar j ty, id, depth, h => by
    unfold Expr.abstract1
    split <;> simp [letFree]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, id, depth, h => by
    simp only [Expr.abstract1, letFree, Bool.and_eq_true] at h ⊢
    exact ⟨letFree_abstract1_pr f id depth h.1, letFree_abstract1_pr a id depth h.2⟩
  | .lam ty b _, id, depth, h => by
    simp only [Expr.abstract1, letFree, Bool.and_eq_true] at h ⊢
    exact ⟨letFree_abstract1_pr ty id depth h.1, letFree_abstract1_pr b id (depth + 1) h.2⟩
  | .forallE ty b _, id, depth, h => by
    simp only [Expr.abstract1, letFree, Bool.and_eq_true] at h ⊢
    exact ⟨letFree_abstract1_pr ty id depth h.1, letFree_abstract1_pr b id (depth + 1) h.2⟩
  | .letE _ _ _ _, _, _, h => nomatch h
  | .proj _ _ e, id, depth, h => by
    simp only [Expr.abstract1, letFree] at h ⊢
    exact letFree_abstract1_pr e id depth h

/-- Every output of `Rules.Annot` is `letFree`. -/
theorem annot_letFree {d : Nat} {e e' : Expr .anon} (h : Annot d e e') :
    letFree e' = true := by
  induction h with
  | bvar | fvar _ | sort | const | lit => rfl
  | app _ _ ihf iha => simp [letFree, ihf, iha]
  | forallE _ _ iht ihb => simp [letFree, iht, letFree_abstract1_pr _ _ _ ihb]
  | lam _ _ iht ihb => simp [letFree, iht, letFree_abstract1_pr _ _ _ ihb]
  | proj _ ihe => simpa [letFree] using ihe
  | letE _ ih => exact ih
  | letE' _ _ _ ihb => exact ihb

private theorem hasFvar_false_of_wscoped_zero_pr {e : Expr .anon} :
    Expr.WScoped 0 e → e.hasFvar = false := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar id _ => intro hw; simp only [Expr.WScoped] at hw; omega
  | app f a ihf iha =>
    intro hw; simp only [Expr.WScoped] at hw
    simp [Expr.hasFvar, ihf hw.1, iha hw.2]
  | lam ty b _ iht ihb =>
    intro hw; simp only [Expr.WScoped] at hw
    simp [Expr.hasFvar, iht hw.1, ihb hw.2]
  | forallE ty b _ iht ihb =>
    intro hw; simp only [Expr.WScoped] at hw
    simp [Expr.hasFvar, iht hw.1, ihb hw.2]
  | letE ty v b _ iht ihv ihb =>
    intro hw; simp only [Expr.WScoped] at hw
    simp [Expr.hasFvar, iht hw.1, ihv hw.2.1, ihb hw.2.2]
  | proj _ _ e ihe => intro hw; simp only [Expr.WScoped] at hw; exact ihe hw

private theorem wscoped_zero_of_hasFvar_false_pr {e : Expr .anon} :
    e.hasFvar = false → Expr.WScoped 0 e := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; simp [Expr.WScoped]
  | fvar _ _ => intro h; simp [Expr.hasFvar] at h
  | app f a ihf iha =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨ihf h.1, iha h.2⟩
  | lam ty b _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b _ iht ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.WScoped]
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj _ _ e ihe => intro h; simp only [Expr.WScoped]; exact ihe h

/-- `Annot 0 e e'` preserves `hasFvar = false`. -/
private theorem annot_hasFvar_false_pr {e e' : Expr .anon} (h : Annot 0 e e')
    (hfv : e.hasFvar = false) : e'.hasFvar = false :=
  hasFvar_false_of_wscoped_zero_pr (annot_wscoped h (wscoped_zero_of_hasFvar_false_pr hfv))

/-- Reflexivity of `Annotates` on any fvar-free, let-free expression. -/
theorem annotates_refl_of_letFree_hasFvar :
    ∀ {e : Expr .anon}, letFree e = true → e.hasFvar = false → Annotates e e
  | .bvar _, _, _ => .bvar
  | .fvar _ _, _, hfv => by simp [Expr.hasFvar] at hfv
  | .sort _, _, _ => .sort
  | .const _ _, _, _ => .const
  | .lit _, _, _ => .lit
  | .app f a, hl, hfv => by
    simp only [letFree, Bool.and_eq_true] at hl
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .app (annotates_refl_of_letFree_hasFvar hl.1 hfv.1)
      (annotates_refl_of_letFree_hasFvar hl.2 hfv.2)
  | .lam ty b _, hl, hfv => by
    simp only [letFree, Bool.and_eq_true] at hl
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .lam (annotates_refl_of_letFree_hasFvar hl.1 hfv.1)
      (annotates_refl_of_letFree_hasFvar hl.2 hfv.2)
  | .forallE ty b _, hl, hfv => by
    simp only [letFree, Bool.and_eq_true] at hl
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .forallE (annotates_refl_of_letFree_hasFvar hl.1 hfv.1)
      (annotates_refl_of_letFree_hasFvar hl.2 hfv.2)
  | .letE _ _ _ _, hl, _ => nomatch hl
  | .proj _ _ e, hl, hfv => .proj (annotates_refl_of_letFree_hasFvar hl hfv)

/-- Any closed, fvar-free output `e'` of `Annot 0 e e'` self-annotates (`Annot 0 e' e'`). -/
theorem annot_self_of_annot {e e' : Expr .anon} (h : Annot 0 e e')
    (hb : e.looseBVarsBounded 0 = true) (hfv : e.hasFvar = false) :
    Annot 0 e' e' := by
  have hb' : e'.looseBVarsBounded 0 = true := annot_bounded h hb
  have hfv' : e'.hasFvar = false := annot_hasFvar_false_pr h hfv
  have hl' : letFree e' = true := annot_letFree h
  exact Decl.annot_of_annotates (annotates_refl_of_letFree_hasFvar hl' hfv') hfv' hb' 0

/-- Re-declaring `ConstantValRunJ` at its already-annotated type `type'`. -/
theorem constantValRunJ_self_of_annot {env : Env .anon} {cv : ConstantVal .anon}
    {type' : Expr .anon} (h : ConstantValRunJ rulesJ env cv type') :
    ConstantValRunJ rulesJ env ⟨cv.name, cv.levelParams, type'⟩ type' := by
  obtain ⟨h1, h2, h3, h4, hb, hfv, hann, hdef, hres, hsort⟩ := h
  exact ⟨h1, h2, h3, h4, annot_bounded hann hb, annot_hasFvar_false_pr hann hfv,
    annot_self_of_annot hann hb hfv, hdef, hres, hsort⟩

/-- Re-declaring `ValueFrontRunJ` at its already-annotated type `type'` and value `value'`. -/
theorem valueFrontRunJ_self_of_annot {env : Env .anon} {cv : ConstantVal .anon}
    {value type' value' : Expr .anon}
    (h : ValueFrontRunJ rulesJ env cv value type' value') :
    ValueFrontRunJ rulesJ env ⟨cv.name, cv.levelParams, type'⟩ value' type' value' := by
  obtain ⟨hb, hfv, hann, hdef, hres, hinf⟩ := h
  exact ⟨annot_bounded hann hb, annot_hasFvar_false_pr hann hfv,
    annot_self_of_annot hann hb hfv, hdef, hres, hinf⟩

/-- Re-declaring `DeclDefnRunJ` at its already-annotated stored type and value. -/
theorem declDefnRunJ_self_of_annot {env : Env .anon} {cv : ConstantVal .anon}
    {val type' val' : Expr .anon} {hint : ReducibilityHint}
    (h : DeclDefnRunJ rulesJ env cv val hint
      ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ val' hint :: env.consts⟩) :
    DeclDefnRunJ rulesJ env ⟨cv.name, cv.levelParams, type'⟩ val' hint
      ⟨.defnInfo ⟨cv.name, cv.levelParams, type'⟩ val' hint :: env.consts⟩ := by
  obtain ⟨t1, v1, hcv, hvf, heq, hnat, hdm⟩ := h
  have hci : ConstantInfo.defnInfo ⟨cv.name, cv.levelParams, type'⟩ val' hint =
      ConstantInfo.defnInfo ⟨cv.name, cv.levelParams, t1⟩ v1 hint :=
    (List.cons.inj (Env.mk.inj heq)).1
  obtain ⟨hcvEq, rfl, _⟩ := ConstantInfo.defnInfo.inj hci
  obtain ⟨_, _, rfl⟩ := ConstantVal.mk.inj hcvEq
  exact ⟨type', val', constantValRunJ_self_of_annot hcv, valueFrontRunJ_self_of_annot hvf,
    rfl, hnat, hdm⟩

/-- Re-declaring `DeclThmRunJ` at its already-annotated stored type and value. -/
theorem declThmRunJ_self_of_annot {env : Env .anon} {cv : ConstantVal .anon}
    {val type' val' : Expr .anon}
    (h : DeclThmRunJ rulesJ env cv val
      ⟨.thmInfo ⟨cv.name, cv.levelParams, type'⟩ val' :: env.consts⟩) :
    DeclThmRunJ rulesJ env ⟨cv.name, cv.levelParams, type'⟩ val'
      ⟨.thmInfo ⟨cv.name, cv.levelParams, type'⟩ val' :: env.consts⟩ := by
  obtain ⟨t1, v1, hcv, hzero, hvf, heq⟩ := h
  have hci : ConstantInfo.thmInfo ⟨cv.name, cv.levelParams, type'⟩ val' =
      ConstantInfo.thmInfo ⟨cv.name, cv.levelParams, t1⟩ v1 :=
    (List.cons.inj (Env.mk.inj heq)).1
  obtain ⟨hcvEq, rfl⟩ := ConstantInfo.thmInfo.inj hci
  obtain ⟨_, _, rfl⟩ := ConstantVal.mk.inj hcvEq
  exact ⟨type', val', constantValRunJ_self_of_annot hcv, hzero, valueFrontRunJ_self_of_annot hvf,
    rfl⟩

/-- Re-declaring `DeclOpaqueRunJ` at its already-annotated stored type and value. -/
theorem declOpaqueRunJ_self_of_annot {env : Env .anon} {cv : ConstantVal .anon}
    {val type' : Expr .anon}
    (h : DeclOpaqueRunJ rulesJ env cv val
      ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts⟩) :
    ∃ val', DeclOpaqueRunJ rulesJ env ⟨cv.name, cv.levelParams, type'⟩ val'
      ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts⟩ := by
  obtain ⟨t1, v1, hcv, hvf, heq⟩ := h
  have hci : ConstantInfo.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ =
      ConstantInfo.axiomInfo ⟨cv.name, cv.levelParams, t1⟩ :=
    (List.cons.inj (Env.mk.inj heq)).1
  obtain ⟨_, _, rfl⟩ := ConstantVal.mk.inj (ConstantInfo.axiomInfo.inj hci)
  exact ⟨v1, type', v1, constantValRunJ_self_of_annot hcv, valueFrontRunJ_self_of_annot hvf, rfl⟩

/-- Re-declaring `DeclAxiomRunJ` at its already-annotated stored type. -/
theorem declAxiomRunJ_self_of_annot {env : Env .anon} {cv : ConstantVal .anon}
    {type' : Expr .anon}
    (h : DeclAxiomRunJ rulesJ env cv
      ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts⟩) :
    DeclAxiomRunJ rulesJ env ⟨cv.name, cv.levelParams, type'⟩
      ⟨.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ :: env.consts⟩ := by
  rcases h with ⟨_, heq⟩ | ⟨t1, hcv, hbr⟩
  · exfalso
    have hlen := congrArg (fun e : Env .anon => e.consts.length) heq
    simp at hlen
  · rcases hbr with ⟨hstd, heq⟩ | ⟨_, _, _, _, heq⟩
    · have hci : ConstantInfo.axiomInfo ⟨cv.name, cv.levelParams, type'⟩ =
          ConstantInfo.axiomInfo ⟨cv.name, cv.levelParams, t1⟩ :=
        (List.cons.inj (Env.mk.inj heq)).1
      obtain ⟨_, _, rfl⟩ := ConstantVal.mk.inj (ConstantInfo.axiomInfo.inj hci)
      exact Or.inr ⟨type', constantValRunJ_self_of_annot hcv, Or.inl ⟨hstd, rfl⟩⟩
    · exfalso
      have hlen := congrArg (fun e : Env .anon => e.consts.length) heq
      simp at hlen

/-- Value-constant predicate (`defnInfo`, `thmInfo`, or `axiomInfo`). -/
def IsValueConstInfo (ci : ConstantInfo .anon) : Prop :=
  (∃ cv v hn, ci = .defnInfo cv v hn) ∨ (∃ cv v, ci = .thmInfo cv v) ∨ (∃ cv, ci = .axiomInfo cv)

/-- Non-aux reference property for a value constant's type and (when present) value. -/
def ValueRefsNonAux (ci : ConstantInfo .anon) : Prop :=
  ci.toConstantVal.type.RefsIn Decl.NonAuxKey ∧
  match ci with
  | .defnInfo _ v _ => v.RefsIn Decl.NonAuxKey
  | .thmInfo _ v => v.RefsIn Decl.NonAuxKey
  | _ => True

private theorem memberReader_nonAux_solo_pr {t : RoleTable} {E : Ixon.Env} {a : _root_.Address}
    {c : Ixon.Constant} {e : Ixon.Expr} {v : Expr .anon}
    (h : (exprReader t (fun x => E.blobs.get? x) c id (soloSelf t a)).read e = .ok v) :
    v.RefsIn Decl.NonAuxKey :=
  Assembly.memberReader_read_refsIn_nonAux
    (cx := readCtx t (fun x => E.blobs.get? x))
    (fun ref k hk => Ix.Cert.ReaderUnits.bindingsOf_keyed _ t ref k hk)
    (fun i m k hs hr => by
      unfold soloSelf at hs
      split at hs
      · cases hs; cases hr; exact nonAux_keyOf_pr t a
      · cases hs) h

private theorem memberReader_nonAux_block_pr {t : RoleTable} {E : Ixon.Env} {B : _root_.Address}
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {e : Ixon.Expr} {v : Expr .anon}
    (h : (exprReader t (fun x => E.blobs.get? x) cb id (blockSelf t B ms)).read e = .ok v) :
    v.RefsIn Decl.NonAuxKey :=
  Assembly.memberReader_read_refsIn_nonAux
    (cx := readCtx t (fun x => E.blobs.get? x))
    (fun ref k hk => Ix.Cert.ReaderUnits.bindingsOf_keyed _ t ref k hk)
    (fun i m k hs hr => by
      unfold blockSelf at hs
      cases hget : ms[i]? with
      | none => rw [hget] at hs; cases hs
      | some m' =>
        rw [hget] at hs; cases hs; cases hr; exact nonAux_keyOf_pr t (memberAddr B i m')) h

private theorem memberReader_nonAux_none_pr {t : RoleTable} {E : Ixon.Env}
    {c : Ixon.Constant} {e : Ixon.Expr} {v : Expr .anon}
    (h : (exprReader t (fun x => E.blobs.get? x) c id (fun _ => none)).read e = .ok v) :
    v.RefsIn Decl.NonAuxKey :=
  Assembly.memberReader_read_refsIn_nonAux
    (cx := readCtx t (fun x => E.blobs.get? x))
    (fun ref k hk => Ix.Cert.ReaderUnits.bindingsOf_keyed _ t ref k hk)
    (fun _ _ _ hs _ => by cases hs) h

private theorem readsRecord_value_refsIn_nonAux_pr {t : RoleTable} {E : Ixon.Env} {a : _root_.Address}
    {c : Ixon.Constant} {ci₀ : ConstantInfo .anon} (hval : IsValueConstInfo ci₀)
    (info : Ixon.ConstantInfo)
    (h : ReadsRecord t (recordOf E) (fun x => E.blobs.get? x) a c ci₀ info) :
    ValueRefsNonAux ci₀ := by
  cases info with
  | defn d =>
    obtain ⟨_, ty, val, rty, rval, hsh⟩ := h
    have hty := memberReader_nonAux_solo_pr rty
    have hvalR := memberReader_nonAux_solo_pr rval
    cases hk : d.kind with
    | defn => rw [hk] at hsh; obtain ⟨_, rfl⟩ := hsh; exact ⟨hty, hvalR⟩
    | thm => rw [hk] at hsh; subst hsh; exact ⟨hty, hvalR⟩
    | opaq => rw [hk] at hsh; subst hsh; exact ⟨hty, trivial⟩
  | axio ax =>
    obtain ⟨_, _, ty, rty, rfl⟩ := h
    exact ⟨memberReader_nonAux_none_pr rty, trivial⟩
  | dPrj p =>
    obtain ⟨cb, ms, d, _, ty, val, rty, rval, hsh⟩ := h
    have hty := memberReader_nonAux_block_pr rty
    have hvalR := memberReader_nonAux_block_pr rval
    cases hk : d.kind with
    | defn => rw [hk] at hsh; obtain ⟨_, rfl⟩ := hsh; exact ⟨hty, hvalR⟩
    | thm => rw [hk] at hsh; subst hsh; exact ⟨hty, hvalR⟩
    | opaq => rw [hk] at hsh; subst hsh; exact ⟨hty, trivial⟩
  | quot q =>
    obtain ⟨_, _, _, hget⟩ := h
    cases hk : q.kind <;> rw [hk] at hget <;>
      simp only [BasisKind.declsA, quotSlot, QuotKind.slot, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq] at hget <;>
      subst hget <;>
      exact ⟨(Decl.exprNonAuxB_eq_true_iff _).mp (by decide), trivial⟩
  | recr rc =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
  | iPrj _ =>
    obtain ⟨_, _, _, _, _, _, rty, rfl⟩ := h
    rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
  | cPrj _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rty, rfl⟩ := h
    rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
  | rPrj _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
  | muts _ => exact False.elim h

/-- Every value constant read from `E` has `RefsIn Decl.NonAuxKey` for its type and value. -/
theorem reads_value_refsIn_nonAux {t : RoleTable} {E : Ixon.Env} {a : _root_.Address}
    {ci₀ : ConstantInfo .anon} (hval : IsValueConstInfo ci₀) (hr : Reads t E a ci₀) :
    ValueRefsNonAux ci₀ := by
  obtain ⟨c, _, h⟩ := hr
  exact readsRecord_value_refsIn_nonAux_pr hval c.info h

private theorem indMembersRunJ_noValue_pr {J : Judgements .anon} {bns : List (Key .anon)}
    {caps : IndCaps .anon} :
    ∀ {env₁ env₂ : Env .anon} {nonrecs : List (ConstantInfo .anon)},
      IndMembersRunJ J bns caps env₁ nonrecs env₂ →
      ∀ ci ∈ env₂.consts, ci ∈ env₁.consts ∨ ¬ IsValueConstInfo ci
  | env₁, env₂, [], h, ci, hci => by subst h; exact Or.inl hci
  | env₁, env₂, m :: rest, h, ci, hci => by
    cases m with
    | indInfo cv _ =>
      obtain ⟨cvA, _, hrest⟩ := h
      rcases indMembersRunJ_noValue_pr hrest ci hci with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h0
        · exact Or.inr (fun hv => by rcases hv with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he)
        · exact Or.inl h0
      · exact Or.inr h2
    | ctorInfo cv nP nF =>
      obtain ⟨cvA, _, hrest⟩ := h
      rcases indMembersRunJ_noValue_pr hrest ci hci with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h0
        · exact Or.inr (fun hv => by rcases hv with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he)
        · exact Or.inl h0
      · exact Or.inr h2
    | defnInfo _ _ _ | thmInfo _ _ | axiomInfo _ | recInfo _ _ _ _ | projInfo _ =>
      obtain ⟨_, _, hfalse⟩ := h; exact hfalse.elim

private theorem indRecsFoldRunJ_noValue_pr {J : Judgements .anon} {bns : List (Key .anon)}
    {envBase envSelf : Env .anon} :
    ∀ {acc out : Env .anon} {checked : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))},
      IndRecsFoldRunJ J bns envBase envSelf acc checked out →
      ∀ ci ∈ out.consts, ci ∈ acc.consts ∨ ¬ IsValueConstInfo ci
  | acc, out, [], h, ci, hci => by subst h; exact Or.inl hci
  | acc, out, c :: rest, h, ci, hci => by
    obtain ⟨rules', _, hrest⟩ := h
    rcases indRecsFoldRunJ_noValue_pr hrest ci hci with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h0
      · exact Or.inr (fun hv => by rcases hv with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he)
      · exact Or.inl h0
    · exact Or.inr h2

private theorem declIndRunJ_noValue_pr {J : Judgements .anon} {env env₂ : Env .anon}
    {blk : List (ConstantInfo .anon)} (h : DeclIndRunJ J env blk env₂) :
    ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ ¬ IsValueConstInfo ci := by
  obtain ⟨_, envM, hM, hR⟩ := h
  intro ci hci
  rcases hR with ⟨_, rfl⟩ | ⟨_, _, _, checked, _, hfold⟩
  · exact indMembersRunJ_noValue_pr hM ci hci
  · rcases indRecsFoldRunJ_noValue_pr hfold ci hci with h1 | h2
    · exact indMembersRunJ_noValue_pr hM ci h1
    · exact Or.inr h2

private theorem consSumCtors_noValue_pr {nP : Nat} :
    ∀ {cs : List (ConstantVal .anon × Nat)} {env : Env .anon} {ci : ConstantInfo .anon},
      ci ∈ (consSumCtors nP cs env).consts → ci ∈ env.consts ∨ ¬ IsValueConstInfo ci
  | [], _, _, h => Or.inl h
  | x :: rest, env, ci, h => by
    rcases consSumCtors_noValue_pr (cs := rest) h with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h0
      · exact Or.inr (fun hv => by rcases hv with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he)
      · exact Or.inl h0
    · exact Or.inr h2

private theorem checkNativeTable_noValue_pr {env env₂ : Env .anon} {p : NativeParts .anon}
    {ctorsA : List (ConstantVal .anon × Nat)} {sortss : List (List Level)}
    (h : checkNativeTable (m := CheckM .anon) p ctorsA sortss env = .ok env₂) :
    ∀ ci ∈ env₂.consts, ci ∈ env.consts ∨ ¬ IsValueConstInfo ci := by
  unfold checkNativeTable at h
  split at h
  · split at h
    · obtain ⟨_, _, _, _, _, rfl⟩ := checkStructProjTable_inv h
      intro ci hci
      rcases List.mem_cons.mp hci with rfl | h0
      · exact Or.inr (fun hv => by rcases hv with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he)
      · exact Or.inl h0
    · obtain rfl := Except.ok.inj h; exact fun _ h => Or.inl h
  · obtain rfl := Except.ok.inj h; exact fun _ h => Or.inl h

private theorem indRoutesJ_not_single_value_pr {env : Env .anon} {blk : List (ConstantInfo .anon)}
    {nP : Nat} {cn : ConstantInfo .anon}
    (hval : IsValueConstInfo cn) (hfresh : env.find? cn.name = none)
    (h : IndRoutesJ rulesJ env blk nP ⟨cn :: env.consts⟩) : False := by
  have hnotmem : cn ∉ env.consts := fun hm => by
    have hs : (env.find? cn.name).isSome = true := Decl.env_find?_isSome_of_mem hm
    rw [hfresh] at hs; cases hs
  rcases h with ⟨p₀, _, hnat⟩ | hind | ⟨p₀, _, hnorec⟩ | htwin
  · obtain ⟨_, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
      hInd, _, _, _, _, _, _, _, _, _, htbl, _⟩ := hnat
    obtain ⟨_, _, _, cvS, _, _, _, _, _, hEqEnv₁⟩ := hInd
    rcases checkNativeTable_noValue_pr htbl cn List.mem_cons_self with h1 | h2
    · rcases List.mem_cons.mp h1 with hrec | h1'
      · rw [hrec] at hval
        rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
      · rcases consSumCtors_noValue_pr h1' with h3 | h4
        · rw [hEqEnv₁] at h3
          rcases List.mem_cons.mp h3 with hind' | h0
          · rw [hind'] at hval
            rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
          · exact hnotmem h0
        · exact h4 hval
    · exact h2 hval
  · rcases declIndRunJ_noValue_pr hind cn List.mem_cons_self with h0 | hnv
    · exact hnotmem h0
    · exact hnv hval
  · obtain ⟨_, isRec, env₁, cvTa, p₁, p, ctorsA, sortss, kinds, tfvs, trest, isorts,
      hInd, _, _, _, _, _, _, _, htbl, _⟩ := hnorec
    obtain ⟨_, _, _, cvS, _, _, _, _, _, hEqEnv₁⟩ := hInd
    rcases checkNativeTable_noValue_pr htbl cn List.mem_cons_self with h1 | h2
    · rcases consSumCtors_noValue_pr h1 with h3 | h4
      · rw [hEqEnv₁] at h3
        rcases List.mem_cons.mp h3 with hind' | h0
        · rw [hind'] at hval
          rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he
        · exact hnotmem h0
      · exact h4 hval
    · exact h2 hval
  · obtain ⟨ws, _, hne, _, heq, _, _, _, _⟩ := htwin
    cases ws with
    | nil => exact hne rfl
    | cons w rest =>
      have hhd := (List.cons.inj (Env.mk.inj heq)).1
      rw [hhd] at hval
      rcases hval with ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> cases he

private theorem basisInstallRun_length_pr :
    ∀ {env env₂ : Env .anon} {ds : List (ConstantInfo .anon)},
      BasisInstallRun env ds env₂ → env₂.consts.length = ds.length + env.consts.length
  | env, env₂, [], h => by subst h; simp
  | env, env₂, ci :: rest, ⟨_, hrest⟩ => by
    have h := basisInstallRun_length_pr hrest
    simp only [List.length_cons] at h ⊢
    omega

private theorem basisKind_declsA_len_ne_one_pr (k : BasisKind) :
    (k.declsA (md := .anon)).length ≠ 1 := by
  cases k <;> decide

/-- Transfers any `DeclRunJ rulesJ (IndRoutesJ rulesJ env) env d₀ ⟨cn :: env.consts⟩` step
installing a fresh non-aux value constant `cn` (storing a reading `ci₀` of `A` in `E₀`) to a
`Decl.DeclNonAux` step over `BlockRouteJ rulesJ env`. -/
theorem valueConst_declRunJ_to_blockRoute {t : RoleTable} {E₀ : Ixon.Env} {env : Env .anon}
    {A : _root_.Address} {cn ci₀ : ConstantInfo .anon} {d₀ : Declaration .anon}
    (hname : cn.name = keyOf t A)
    (hfresh : env.find? (keyOf t A) = none)
    (hval : IsValueConstInfo cn)
    (hreads : Reads t E₀ A ci₀)
    (hsto : StoredAs cn ci₀)
    (hrun : DeclRunJ rulesJ (IndRoutesJ rulesJ env) env d₀ ⟨cn :: env.consts⟩) :
    ∃ decl : Declaration .anon,
      Decl.DeclNonAux decl ∧
      DeclRunJ rulesJ (BlockRouteJ rulesJ env) env decl ⟨cn :: env.consts⟩ := by
  have hfreshCn : env.find? cn.name = none := hname ▸ hfresh
  have hnonAuxName : Decl.NonAuxKey cn.name := hname ▸ nonAux_keyOf_pr t A
  cases d₀ with
  | defnDecl cv val hint =>
    obtain ⟨t1, v1, hcv, hvf, heq, hnat, hdm⟩ := hrun
    have hcnEq : cn = .defnInfo ⟨cv.name, cv.levelParams, t1⟩ v1 hint :=
      (List.cons.inj (Env.mk.inj heq)).1
    subst hcnEq
    have hrun' : DeclDefnRunJ rulesJ env ⟨cv.name, cv.levelParams, t1⟩ v1 hint
        ⟨.defnInfo ⟨cv.name, cv.levelParams, t1⟩ v1 hint :: env.consts⟩ :=
      ⟨t1, v1, constantValRunJ_self_of_annot hcv, valueFrontRunJ_self_of_annot hvf, rfl, hnat, hdm⟩
    cases ci₀ with
    | defnInfo cv₀ val₀ hint₀ =>
      obtain ⟨⟨_, _, hannT⟩, hannV, _⟩ := hsto
      obtain ⟨hrT, hrV⟩ := reads_value_refsIn_nonAux (Or.inl ⟨_, _, _, rfl⟩) hreads
      refine ⟨.defnDecl ⟨cv.name, cv.levelParams, t1⟩ v1 hint, ?_, hrun'⟩
      refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
      rw [List.mem_singleton.mp hci]
      exact ⟨hnonAuxName, annotates_refsIn hannT hrT, annotates_refsIn hannV hrV⟩
    | _ => exact hsto.2.elim
  | thmDecl cv val =>
    obtain ⟨t1, v1, hcv, hzero, hvf, heq⟩ := hrun
    have hcnEq : cn = .thmInfo ⟨cv.name, cv.levelParams, t1⟩ v1 :=
      (List.cons.inj (Env.mk.inj heq)).1
    subst hcnEq
    have hrun' : DeclThmRunJ rulesJ env ⟨cv.name, cv.levelParams, t1⟩ v1
        ⟨.thmInfo ⟨cv.name, cv.levelParams, t1⟩ v1 :: env.consts⟩ :=
      ⟨t1, v1, constantValRunJ_self_of_annot hcv, hzero, valueFrontRunJ_self_of_annot hvf, rfl⟩
    cases ci₀ with
    | thmInfo cv₀ val₀ =>
      obtain ⟨⟨_, _, hannT⟩, hannV⟩ := hsto
      obtain ⟨hrT, hrV⟩ := reads_value_refsIn_nonAux (Or.inr (Or.inl ⟨_, _, rfl⟩)) hreads
      refine ⟨.thmDecl ⟨cv.name, cv.levelParams, t1⟩ v1, ?_, hrun'⟩
      refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
      rw [List.mem_singleton.mp hci]
      exact ⟨hnonAuxName, annotates_refsIn hannT hrT, annotates_refsIn hannV hrV⟩
    | _ => exact hsto.2.elim
  | opaqueDecl cv val =>
    obtain ⟨t1, v1, hcv, hvf, heq⟩ := hrun
    have hcnEq : cn = .axiomInfo ⟨cv.name, cv.levelParams, t1⟩ :=
      (List.cons.inj (Env.mk.inj heq)).1
    subst hcnEq
    have hrun' : DeclOpaqueRunJ rulesJ env ⟨cv.name, cv.levelParams, t1⟩ v1
        ⟨.axiomInfo ⟨cv.name, cv.levelParams, t1⟩ :: env.consts⟩ :=
      ⟨t1, v1, constantValRunJ_self_of_annot hcv, valueFrontRunJ_self_of_annot hvf, rfl⟩
    cases ci₀ with
    | axiomInfo cv₀ =>
      obtain ⟨_, _, hannT⟩ := hsto.1
      obtain ⟨hrT, _⟩ := reads_value_refsIn_nonAux (Or.inr (Or.inr ⟨_, rfl⟩)) hreads
      refine ⟨.opaqueDecl ⟨cv.name, cv.levelParams, t1⟩ v1, ?_, hrun'⟩
      refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
      rw [List.mem_singleton.mp hci]
      exact ⟨hnonAuxName, annotates_refsIn hannT hrT, trivial⟩
    | _ => exact hsto.2.elim
  | axiomDecl cv =>
    rcases hrun with ⟨_, heq⟩ | ⟨t1, hcv, hbr⟩
    · exfalso
      have hlen := congrArg (fun e : Env .anon => e.consts.length) heq
      simp at hlen
    · rcases hbr with ⟨hstd, heq⟩ | ⟨_, _, _, _, heq⟩
      · have hcnEq : cn = .axiomInfo ⟨cv.name, cv.levelParams, t1⟩ :=
          (List.cons.inj (Env.mk.inj heq)).1
        subst hcnEq
        have hrun' : DeclAxiomRunJ rulesJ env ⟨cv.name, cv.levelParams, t1⟩
            ⟨.axiomInfo ⟨cv.name, cv.levelParams, t1⟩ :: env.consts⟩ :=
          Or.inr ⟨t1, constantValRunJ_self_of_annot hcv, Or.inl ⟨hstd, rfl⟩⟩
        cases ci₀ with
        | axiomInfo cv₀ =>
          obtain ⟨_, _, hannT⟩ := hsto.1
          obtain ⟨hrT, _⟩ := reads_value_refsIn_nonAux (Or.inr (Or.inr ⟨_, rfl⟩)) hreads
          refine ⟨.axiomDecl ⟨cv.name, cv.levelParams, t1⟩, ?_, hrun'⟩
          unfold Decl.DeclNonAux
          simp only [IxVM.Consistency.installs]
          split
          · simp
          · refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
            rw [List.mem_singleton.mp hci]
            exact ⟨hnonAuxName, annotates_refsIn hannT hrT, trivial⟩
        | _ => exact hsto.2.elim
      · exfalso
        have hlen := congrArg (fun e : Env .anon => e.consts.length) heq
        simp at hlen
  | basisDecl kind =>
    exfalso
    have hlen := basisInstallRun_length_pr hrun.2
    simp only [List.length_cons] at hlen
    exact basisKind_declsA_len_ne_one_pr kind (by omega)
  | quotDecl k _ =>
    exfalso
    cases k with
    | type =>
      have hlen := basisInstallRun_length_pr hrun.2
      simp only [List.length_cons] at hlen
      exact basisKind_declsA_len_ne_one_pr .quotK (by omega)
    | ctor | lift | ind | sound =>
      have hlen := congrArg (fun e : Env .anon => e.consts.length) hrun
      simp at hlen
  | indDecl blk nP =>
    exfalso
    simp only [DeclRunJ] at hrun
    cases hpin : basisPinHit blk with
    | some kind =>
      rw [hpin] at hrun
      have hlen := basisInstallRun_length_pr hrun.2
      simp only [List.length_cons] at hlen
      exact basisKind_declsA_len_ne_one_pr kind (by omega)
    | none =>
      rw [hpin] at hrun
      exact indRoutesJ_not_single_value_pr hval hfreshCn hrun

/-! ## Section 2: `ordinaryPlainKindSteps_typing` (`PlainKindSteps` for `OrdinaryEndToEnd`) -/

private theorem declsRunJ_snoc_pr {R : Env .anon → List (ConstantInfo .anon) → Nat → Env .anon → Prop}
    {env env₁ env₂ : Env .anon} {ds : List (Declaration .anon)} {d : Declaration .anon}
    (h1 : DeclsRunJ rulesJ R env ds env₁)
    (h2 : DeclRunJ rulesJ (R env₁) env₁ d env₂) :
    DeclsRunJ rulesJ R env (ds ++ [d]) env₂ := by
  induction h1 with
  | nil => exact .cons h2 .nil
  | cons hd _ ih => exact .cons hd (ih h2)

/-- Narrow plain-unit step bridge for `ordinaryPlainKindSteps_typing` (compatible with
`OrdinaryEndToEnd`): supplies `IndRoutesJ` single-declaration value installs (which
`valueConst_declRunJ_to_blockRoute` transfers to `Decl.DeclNonAux` steps over `BlockRouteJ`)
and residual hooks for the three non-value plain kinds. -/
structure OrdinaryPlainTypingBridge (t : RoleTable) (envT : Env .anon) (E₀ : Ixon.Env)
    (Top : _root_.Address → Prop) (fam twin : _root_.Address → Option _root_.Address) : Prop where
  standaloneValue : ∀ A c d, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .defn d → fam A = none → twin A = none →
    ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      env.find? (keyOf t A) = none →
      ∃ (cn ci₀ : ConstantInfo .anon) (d₀ : Declaration .anon),
        cn.name = keyOf t A ∧ Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧ IsValueConstInfo cn ∧
        DeclRunJ rulesJ (IndRoutesJ rulesJ env) env d₀ ⟨cn :: env.consts⟩
  defnBlockMember : ∀ A c ms, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .muts ms → (∀ (i : Nat) m, ms[i]? = some m → ∃ d, m = Ixon.MutConst.defn d) →
    fam A = none → twin A = none →
    ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      (∀ i j mi mj, ms[i]? = some mi → ms[j]? = some mj →
        keyOf t (memberAddr A i mi) = keyOf t (memberAddr A j mj) → i = j) ∧
      ∀ (acc : List (ConstantInfo .anon)) (k : Nat) (d : Ixon.Definition),
        ms[k]? = some (.defn d) →
        UniformEnvInv.{u} t ⟨acc ++ env.consts⟩ →
        (⟨acc ++ env.consts⟩ : Env .anon).find? (keyOf t (memberAddr A k (.defn d))) = none →
        ∃ (cn ci₀ : ConstantInfo .anon) (d₀ : Declaration .anon),
          cn.name = keyOf t (memberAddr A k (.defn d)) ∧
          Reads t E₀ (memberAddr A k (.defn d)) ci₀ ∧ StoredAs cn ci₀ ∧ IsValueConstInfo cn ∧
          DeclRunJ rulesJ (IndRoutesJ rulesJ ⟨acc ++ env.consts⟩) ⟨acc ++ env.consts⟩ d₀
            ⟨cn :: acc ++ env.consts⟩
  standaloneRecursor : ∀ A c rc, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .recr rc → fam A = none → twin A = none →
    ∀ (env : Env .anon) (Reg : NativeFam .anon → Prop),
      (∀ ci ∈ envT.consts, ci ∈ env.consts) →
      UniformEnvInvReg.{u} t Reg env →
      NativeCapsRegComplete env Reg →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      env.find? (keyOf t A) = none →
      ∃ (cn ci₀ : ConstantInfo .anon) (nfam : NativeFam .anon)
        (cvR : ConstantVal .anon) (mI rP : Nat) (rules : List (RecRule .anon)),
        cn.name = keyOf t A ∧ Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
        Reg nfam ∧
        ArRes env nfam.cvTa.type ∧
        nfam.cvS.levelParams = nfam.p.cvT.levelParams ∧
        Decl.NonAuxKey cvR.name ∧
        DeclNativeRecLateRunJ rulesJ env nfam cvR mI rP rules ⟨cn :: env.consts⟩
  nativeIndBlockTele : ∀ A c ind, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .muts #[.indc ind] → IsFormerTelescope t E₀ A c ind →
    fam A = none → twin A = none →
    ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (blk new : List (ConstantInfo .anon)) (nP nIdx : Nat) (p₀ : NativeParts .anon),
        nativePartsAt? nP nIdx blk = some p₀ ∧
        (∀ ci ∈ blk, Decl.NonAuxKey ci.name) ∧
        (new.map (·.name)).Nodup ∧
        (∀ ci ∈ new, env.find? ci.name = none) ∧
        DeclNativeBlockNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ ∧
        (∀ x, ConstAddrOf A c x →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s)
  nativeIndBlockAlias : ∀ A c ind, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .muts #[.indc ind] → ¬ IsFormerTelescope t E₀ A c ind →
    fam A = none → twin A = none →
    ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      ∃ (blk new : List (ConstantInfo .anon)) (nP nIdx : Nat) (p₀ : NativeParts .anon),
        nativePartsAt? nP nIdx blk = some p₀ ∧
        (∀ ci ∈ blk, Decl.NonAuxKey ci.name) ∧
        (new.map (·.name)).Nodup ∧
        (∀ ci ∈ new, env.find? ci.name = none) ∧
        (DeclNativeBlockNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ ∨
          (DeclNativeNoRecRunJ rulesJ env p₀ ⟨new ++ env.consts⟩ ∧
            ∀ cv caps, (⟨new ++ env.consts⟩ : Env .anon).find? p₀.cvT.name = some (.indInfo cv caps) →
              ¬ cv.HasInstSort)) ∧
        (∀ x, ConstAddrOf A c x →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
        (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s)
  otherBlock : ∀ A c ms, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
    c.info = .muts ms → ¬ (∀ (i : Nat) m, ms[i]? = some m → ∃ d, m = Ixon.MutConst.defn d) →
    (∀ ind : Ixon.Inductive, ms ≠ #[.indc ind]) → fam A = none → twin A = none →
    UniformUnitStep.{u} t envT E₀ A c

private theorem isModelAux_false_of_keyOf_pr {t : RoleTable} {a : _root_.Address}
    {ci : ConstantInfo .anon} (h : ci.name = keyOf t a) : isModelAux ci = false := by
  unfold isModelAux
  rw [h]
  unfold keyOf
  cases t.bound.find? (fun x => x.2 == a) <;> rfl

/-- **Discharges `PlainKindSteps.{u} t envT E₀ Top fam twin`** (for `hPlain` of
`OrdinaryEndToEnd.ordinary_circuitComposed_endToEnd`), transferring standalone value steps
and folding member-by-member definition-block steps through `valueConst_declRunJ_to_blockRoute`
and `uniformEnvInv_of_plainStep`. -/
theorem ordinaryPlainKindSteps_typing {t : RoleTable} {envT : Env .anon} {E₀ : Ixon.Env}
    {Top : _root_.Address → Prop} {fam twin : _root_.Address → Option _root_.Address}
    (hB : OrdinaryPlainTypingBridge.{u} t envT E₀ Top fam twin) :
    PlainKindSteps.{u} t envT E₀ Top fam twin := by
  have hvalStep : ∀ A c d, Top A → Unclaimed fam A → recordOf E₀ A = some c → InLogic c →
      c.info = .defn d → fam A = none → twin A = none →
      ∀ env : Env .anon,
        (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
        (∀ x, UsedRef E₀ A x →
          (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
        env.find? (keyOf t A) = none →
        ∃ (cn ci₀ : ConstantInfo .anon) (decl : Declaration .anon),
          cn.name = keyOf t A ∧ Reads t E₀ A ci₀ ∧ StoredAs cn ci₀ ∧
          Decl.DeclNonAux decl ∧
          DeclRunJ rulesJ (BlockRouteJ rulesJ env) env decl ⟨cn :: env.consts⟩ := by
    intro A c d hT hU hc hlog hinfo hfa htw env hext hinv hrefs hfreshA
    obtain ⟨cn, ci₀, d₀, hname, hreads, hsto, hval, hrun₀⟩ :=
      hB.standaloneValue A c d hT hU hc hlog hinfo hfa htw env hext hinv hrefs hfreshA
    obtain ⟨decl, hna, hrun⟩ :=
      valueConst_declRunJ_to_blockRoute hname hfreshA hval hreads hsto hrun₀
    exact ⟨cn, ci₀, decl, hname, hreads, hsto, hna, hrun⟩
  refine
    { standaloneDefinition := fun A c d hT hU hc hlog hinfo _ hfa htw =>
        hvalStep A c d hT hU hc hlog hinfo hfa htw
      standaloneTheoremOrOpaque := fun A c d hT hU hc hlog hinfo _ hfa htw =>
        hvalStep A c d hT hU hc hlog hinfo hfa htw
      standaloneRecursor := hB.standaloneRecursor
      definitionBlock := fun A c ms hT hU hc hlog hmuts hdefs hfa htw env hext hinv hrefs hfresh => by
        obtain ⟨hdistinct, hmemStep⟩ :=
          hB.defnBlockMember A c ms hT hU hc hlog hmuts hdefs hfa htw env hext hinv hrefs hfresh
        have hfreshM : ∀ i mi, ms[i]? = some mi → env.find? (keyOf t (memberAddr A i mi)) = none :=
          fun i mi h => hfresh _ (Or.inr ⟨ms, i, mi, hmuts, h, Or.inl rfl⟩)
        have hfold : ∀ m, m ≤ ms.size →
            ∃ (acc : List (ConstantInfo .anon)) (ds : List (Declaration .anon)),
              (acc.map (·.name)).Nodup ∧
              (∀ ci ∈ acc, env.find? ci.name = none) ∧
              UniformEnvInv.{u} t ⟨acc ++ env.consts⟩ ∧
              (∀ d ∈ ds, Decl.DeclNonAux d) ∧
              DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds ⟨acc ++ env.consts⟩ ∧
              (∀ i mi, i < m → ms[i]? = some mi →
                ∃ ci ∈ acc, ∃ ci₀, ci.name = keyOf t (memberAddr A i mi) ∧
                  Reads t E₀ (memberAddr A i mi) ci₀ ∧ StoredAs ci ci₀) ∧
              (∀ ci ∈ acc, ∃ i mi, i < m ∧ ms[i]? = some mi ∧ ci.name = keyOf t (memberAddr A i mi)) := by
          intro m
          induction m with
          | zero =>
            intro _
            exact ⟨[], [], List.nodup_nil, (fun _ h => nomatch h), hinv,
              (fun _ h => nomatch h), .nil,
              (fun _ _ hi _ => absurd hi (Nat.not_lt_zero _)), (fun _ h => nomatch h)⟩
          | succ m ih =>
            intro hm
            obtain ⟨acc, ds, hndAcc, hfrAcc, hinvAcc, hnaDs, hrunDs, hdoneAcc, hnamedAcc⟩ :=
              ih (by omega)
            have hlt : m < ms.size := by omega
            obtain ⟨mi, hmi⟩ : ∃ mi, ms[m]? = some mi := ⟨ms[m], Array.getElem?_eq_getElem hlt⟩
            obtain ⟨d, rfl⟩ := hdefs m mi hmi
            have hnotacc : ∀ ci ∈ acc, ci.name ≠ keyOf t (memberAddr A m (.defn d)) := by
              intro ci hci he
              obtain ⟨i, mj, hi, hmj, hn⟩ := hnamedAcc ci hci
              have hieq := hdistinct i m mj (.defn d) hmj hmi (hn.symm.trans he)
              omega
            have hfreshCur : (⟨acc ++ env.consts⟩ : Env .anon).find?
                (keyOf t (memberAddr A m (.defn d))) = none := by
              cases hf : (⟨acc ++ env.consts⟩ : Env .anon).find?
                  (keyOf t (memberAddr A m (.defn d))) with
              | none => rfl
              | some ci =>
                exfalso
                have hci := Env.find?_mem hf
                have hn := Env.find?_name hf
                rcases List.mem_append.mp hci with hca | hce
                · exact hnotacc ci hca hn
                · have hs : (env.find? (keyOf t (memberAddr A m (.defn d)))).isSome = true := by
                    rw [← hn]; exact Decl.env_find?_isSome_of_mem hce
                  rw [hfreshM m _ hmi] at hs; cases hs
            obtain ⟨cn, ci₀, d₀, hname, hreads, hsto, hval, hrun₀⟩ :=
              hmemStep acc m d hmi hinvAcc hfreshCur
            obtain ⟨decl, hnaDecl, hrunDecl⟩ :=
              valueConst_declRunJ_to_blockRoute hname hfreshCur hval hreads hsto hrun₀
            have hinvNext : UniformEnvInv.{u} t ⟨(cn :: acc) ++ env.consts⟩ :=
              uniformEnvInv_of_plainStep (new := [cn]) hinvAcc hnaDecl hrunDecl
                (List.nodup_singleton _)
                (fun ci hci => by rw [List.mem_singleton.mp hci, hname]; exact hfreshCur)
                (fun ci hci => by rw [List.mem_singleton.mp hci]; exact isModelAux_false_of_keyOf_pr hname)
            refine ⟨cn :: acc, ds ++ [decl], ?_, ?_, hinvNext, ?_, ?_, ?_, ?_⟩
            · rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmemn => ?_, hndAcc⟩
              obtain ⟨ci, hci, he⟩ := List.mem_map.mp hmemn
              exact hnotacc ci hci (he.trans hname)
            · intro ci hci
              rcases List.mem_cons.mp hci with rfl | hci'
              · rw [hname]; exact hfreshM m _ hmi
              · exact hfrAcc ci hci'
            · intro d' hd'
              rcases List.mem_append.mp hd' with h1 | h2
              · exact hnaDs d' h1
              · rw [List.mem_singleton.mp h2]; exact hnaDecl
            · exact declsRunJ_snoc_pr hrunDs hrunDecl
            · intro i mj hi hmj
              by_cases hi' : i < m
              · obtain ⟨ci, hci, ci₀', h1, h2, h3⟩ := hdoneAcc i mj hi' hmj
                exact ⟨ci, List.mem_cons_of_mem _ hci, ci₀', h1, h2, h3⟩
              · have hieq : i = m := by omega
                rw [hieq] at hmj
                rw [hmi] at hmj
                rw [hieq, ← Option.some.inj hmj]
                exact ⟨cn, List.mem_cons_self, ci₀, hname, hreads, hsto⟩
            · intro ci hci
              rcases List.mem_cons.mp hci with rfl | hci'
              · exact ⟨m, _, Nat.lt_succ_self m, hmi, hname⟩
              · obtain ⟨i, mj, hi, hmj, hn⟩ := hnamedAcc ci hci'
                exact ⟨i, mj, Nat.lt_succ_of_lt hi, hmj, hn⟩
        obtain ⟨acc, ds, hnd, hfr, _, hna, hrun, hdone, hnamed⟩ := hfold ms.size (Nat.le_refl _)
        exact ⟨acc, ds, hnd, hfr, hna, hrun,
          fun i m hm => hdone i m (Array.getElem?_eq_some_iff.mp hm).1 hm,
          fun ci hci => let ⟨i, m, _, hm, hn⟩ := hnamed ci hci; ⟨i, m, hm, hn⟩⟩
      nativeIndBlockTele := hB.nativeIndBlockTele
      nativeIndBlockAlias := hB.nativeIndBlockAlias
      otherBlock := hB.otherBlock }

/-! ## Section 3: `ordinaryPlainUnitStep_group` (plain `UniformUnitStep` for binding groups) -/

private theorem recordOf_of_groupStoreLe_pr {R₁ R₂ : Ixon.Env} (hle : GroupStoreLe R₁ R₂)
    {a : _root_.Address} {c : Ixon.Constant} (h : recordOf R₁ a = some c) :
    recordOf R₂ a = some c := by
  unfold recordOf at h ⊢
  cases hg : R₁.consts.get? a with
  | none => rw [hg] at h; cases h
  | some lc => rw [hg] at h; rw [hle.1 a lc hg]; exact h

/-- **Discharges the binding-group plain `UniformUnitStep.{u} t env₀ E₀ A c` obligation**
inside `OrdinaryGroupEndToEndObligations` (for `GroupNew (Rs g) R₁ A`, `Unclaimed fam A`,
`fam A = none`, `twin A = none`), via `ordinaryPlainKindSteps_typing` and
`OrdinaryTypingDischarge.uniformUnitStep_of_plainKinds`. -/
theorem ordinaryPlainUnitStep_group {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    {g : Nat} {fam twin : _root_.Address → Option _root_.Address} {env₀ : Env .anon}
    (hleE : GroupStoreLe (closureStoreOf t g (Rs g) (Rs (g + 1))) E₀)
    (hB : OrdinaryPlainTypingBridge.{u} t env₀ E₀
      (GroupNew (Rs g) (closureStoreOf t g (Rs g) (Rs (g + 1)))) fam twin)
    {A : _root_.Address} {c : Ixon.Constant}
    (hnew : GroupNew (Rs g) (closureStoreOf t g (Rs g) (Rs (g + 1))) A)
    (hU : Unclaimed fam A)
    (hc : recordOf (closureStoreOf t g (Rs g) (Rs (g + 1))) A = some c)
    (hlog : InLogic c) (hkind : UnitKind c) (hfa : fam A = none) (htw : twin A = none) :
    UniformUnitStep.{u} t env₀ E₀ A c :=
  uniformUnitStep_of_plainKinds (ordinaryPlainKindSteps_typing hB) hnew hU
    (recordOf_of_groupStoreLe_pr hleE hc) hlog hkind hfa htw

/-! ## Section 4: `ordinaryOpRoleStep_of_bindingRun` -/

/-- Validated operation-role witness over `OrdinaryBindingRun'` for a single operation role
`r ∈ ordinaryOpRoles` at group `g`. -/
def OrdinaryOpValidationWitness (t : RoleTable) (R' : Ixon.Env) (env₁ : Env .anon)
    (r : Role) (a : _root_.Address) : Prop :=
  ∃ (ty₀ val₀ ty val tyD valD : Expr .anon) (hint : ReducibilityHint),
    DeclDefnRunJ rulesJ env₁ ⟨.role r, [], ty₀⟩ val₀ hint
      ⟨(.defnInfo ⟨.role r, [], ty⟩ val hint) :: env₁.consts⟩ ∧
    Annotates ty tyD ∧
    Annotates val valD ∧
    Reads t R' a (.defnInfo ⟨.role r, [], tyD⟩ valD hint) ∧
    ∃ c d, recordOf R' a = some c ∧ c.info = .defn d

/-- **Discharges `OrdinaryOpRoleStep.{u}`** in `OrdinaryGroupEndToEndObligations` from
`OrdinaryBindingRun'` and an `OrdinaryOpValidationWitness`, re-declaring the operation at its
annotated stored terms via `declDefnRunJ_self_of_annot` and proving `Decl.DeclNonAux` from
`reads_value_refsIn_nonAux` + `annotates_refsIn`. -/
theorem ordinaryOpRoleStep_of_bindingRun {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {R₁ : Ixon.Env} {env₁ : Env .anon} {r : Role} {a : _root_.Address}
    (_hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (hw : OrdinaryOpValidationWitness t (Rs (g + 1)) env₁ r a) :
    OrdinaryOpRoleStep.{u} calls bAddr t E₀ g (Rs g) R₁ (Rs (g + 1)) env₁ r a := by
  intro _
  obtain ⟨ty₀, val₀, ty, val, tyD, valD, hint, hdefnRun, hannTy, hannVal, hreads, hrecDefn⟩ := hw
  have hrun' : DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
      (.defnDecl ⟨.role r, [], ty⟩ val hint)
      ⟨(.defnInfo ⟨.role r, [], ty⟩ val hint) :: env₁.consts⟩ :=
    declDefnRunJ_self_of_annot hdefnRun
  have hfresh : env₁.find? (.role r) = none := by
    obtain ⟨_, _, hcv, _, _, _, _⟩ := hdefnRun
    cases hf : env₁.find? (.role r) with
    | none => rfl
    | some ci =>
      have hnone := hcv.1
      rw [hf] at hnone
      cases hnone
  obtain ⟨hrT, hrV⟩ := reads_value_refsIn_nonAux (Or.inl ⟨_, _, _, rfl⟩) hreads
  have hna : Decl.DeclNonAux (.defnDecl ⟨.role r, [], ty⟩ val hint) := by
    refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
    rw [List.mem_singleton.mp hci]
    exact ⟨(fun _ _ he => nomatch he), annotates_refsIn hannTy hrT,
      annotates_refsIn hannVal hrV⟩
  exact ⟨ty, val, hint, hfresh, hna, hrun',
    ⟨_, hreads, ⟨⟨rfl, rfl, hannTy⟩, hannVal, rfl⟩⟩, hrecDefn⟩

/-! ## Section 5: `ordinaryAxiomRoleStep_of_bindingRun` -/

private theorem exprReader_mono_pr {t : RoleTable} {blob blob' : _root_.Address → Option ByteArray}
    (hb : ∀ x b, blob x = some b → blob' x = some b)
    {src : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    {e : Ixon.Expr} {v : Ix.Kernel.Reader.CExpr .anon}
    (h : (exprReader t blob src param self).read e = .ok v) :
    (exprReader t blob' src param self).read e = .ok v :=
  Ix.Cert.RecordTransfer.read_le
    (cx := readCtx t blob) (cx' := readCtx t blob')
    ⟨fun _ _ _ hk => hk, fun a _ b hbl => hb a b hbl⟩
    param self e h

private theorem readsIn_mono_pr {t : RoleTable} {store store' : Ix.Kernel.Reader.Store}
    {blob blob' : _root_.Address → Option ByteArray}
    (hs : ∀ x c, store x = some c → store' x = some c)
    (hb : ∀ x b, blob x = some b → blob' x = some b) {a : _root_.Address}
    {ci₀ : ConstantInfo .anon} (h : ReadsIn t store blob a ci₀) :
    ReadsIn t store' blob' a ci₀ := by
  have hmem : ∀ {a c B cb ms i m}, MemberAt store a c B cb ms i m →
      MemberAt store' a c B cb ms i m := fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨hs _ _ h1, h2, h3, h4, h5, h6⟩
  have hindK : ∀ {k B i ind}, IndKeyAt t store k B i ind → IndKeyAt t store' k B i ind :=
    fun ⟨a, c, p, cb, ms, h1, h2, h3, h4, h5, h6⟩ =>
      ⟨a, c, p, cb, ms, h1, hs _ _ h2, h3, h4, h5, hmem h6⟩
  have hrec : ∀ {src : Ixon.Constant}
      {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
      {name : Key .anon} {rc : Ixon.Recursor} {ci₀ : ConstantInfo .anon},
      RecReads t store blob src self name rc ci₀ →
      RecReads t store' blob' src self name rc ci₀ := by
    intro src self name rc ci₀ hrr
    obtain ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hrr
    refine ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules, exprReader_mono_pr hb h1, h2,
      hindK h3, h4, hindK h5, h6, exprReader_mono_pr hb h7, h8, ?_, h10⟩
    exact List.Forall₂.imp (fun _ _ ⟨rhs, r1, r2⟩ => ⟨rhs, exprReader_mono_pr hb r1, r2⟩) h9
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hs _ _ hc, ?_⟩
  generalize c.info = info at h ⊢
  cases info with
  | defn d =>
    obtain ⟨h1, ty, val, r1, r2, r3⟩ := h
    exact ⟨h1, ty, val, exprReader_mono_pr hb r1, exprReader_mono_pr hb r2, r3⟩
  | axio ax =>
    obtain ⟨h1, h0, ty, r1, r2⟩ := h
    exact ⟨h1, h0, ty, exprReader_mono_pr hb r1, r2⟩
  | quot q =>
    obtain ⟨ty, r1, r2, r3⟩ := h
    exact ⟨ty, exprReader_mono_pr hb r1, r2, r3⟩
  | recr rc =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, hrec h2⟩
  | dPrj p =>
    obtain ⟨cb, ms, d, hm, ty, val, r1, r2, r3⟩ := h
    exact ⟨cb, ms, d, hmem hm, ty, val, exprReader_mono_pr hb r1, exprReader_mono_pr hb r2, r3⟩
  | iPrj p =>
    obtain ⟨cb, ms, ind, hm, ty, caps, r1, r2⟩ := h
    exact ⟨cb, ms, ind, hmem hm, ty, caps, exprReader_mono_pr hb r1, r2⟩
  | cPrj p =>
    obtain ⟨cb, ms, ind, ct, h1, h2, h3, h4, h5, h6, h7, h8, ty, r1, r2⟩ := h
    exact ⟨cb, ms, ind, ct, hs _ _ h1, h2, h3, h4, h5, h6, h7, h8, ty,
      exprReader_mono_pr hb r1, r2⟩
  | rPrj p =>
    obtain ⟨cb, ms, rc, hm, hr⟩ := h
    exact ⟨cb, ms, rc, hmem hm, hrec hr⟩
  | muts ms => exact False.elim h

private theorem readsIn_name_pr {t : RoleTable} {store : Ix.Kernel.Reader.Store}
    {blob : _root_.Address → Option ByteArray} {a : _root_.Address} {ci₀ : ConstantInfo .anon}
    (h : ReadsIn t store blob a ci₀) : ci₀.name = keyOf t a := by
  have hdefn : ∀ {mr name d ci₀}, DefnReads mr name d ci₀ → ci₀.name = name := by
    intro mr name d ci₀ hdef
    obtain ⟨ty, val, -, -, hs⟩ := hdef
    generalize d.kind = kind at hs
    cases kind with
    | defn => obtain ⟨_, rfl⟩ := hs; rfl
    | thm => cases hs; rfl
    | opaq => cases hs; rfl
  have hrec : ∀ {src self name rc ci₀}, RecReads t store blob src self name rc ci₀ →
      ci₀.name = name := by
    intro src self name rc ci₀ hrr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ := hrr
    subst e; rfl
  have hquotPin : ∀ k : Ix.QuotKind,
      ((BasisKind.quotK.declsA : List (ConstantInfo .anon))[(quotSlot k).slot]?).map (·.name) =
      some ((BasisKind.quotK.decls (md := .anon)).getD (quotSlot k).slot
        (.axiomInfo default)).toConstantVal.name := by
    intro k; cases k <;> rfl
  obtain ⟨c, -, h⟩ := h
  generalize c.info = info at h
  cases info with
  | defn d => exact hdefn h.2
  | axio ax => obtain ⟨-, -, ty, -, e⟩ := h; subst e; rfl
  | quot q =>
    obtain ⟨ty, -, hpin, hget⟩ := h
    have hc := congrArg ConstantVal.name (of_decide_eq_true hpin)
    have hp := hquotPin q.kind
    rw [hget] at hp
    exact (Option.some.inj hp).trans hc.symm
  | recr rc => exact hrec h.2
  | dPrj p => obtain ⟨_, _, _, _, hr⟩ := h; exact hdefn hr
  | iPrj p => obtain ⟨_, _, _, _, _, _, -, e⟩ := h; subst e; rfl
  | cPrj p => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, e⟩ := h; subst e; rfl
  | rPrj p => obtain ⟨_, _, _, _, hr⟩ := h; exact hrec hr
  | muts ms => exact False.elim h

/-- Validated fresh-axiom witness over `OrdinaryBindingRun'` for a standard axiom role
`r ∈ standardAxioms` at group `g`. -/
structure OrdinaryAxiomValidationWitness (t : RoleTable) (R' : Ixon.Env) (env₁ : Env .anon)
    (r : Role) (a : _root_.Address) : Prop where
  recordAxio : ∃ c ax, recordOf R' a = some c ∧ c.info = .axio ax
  fresh : env₁.find? (.role r) = none →
    ∃ (lps : List LevelParam) (tyD ty : Expr .anon),
      ConstantValRunJ rulesJ env₁ ⟨.role r, lps, tyD⟩ ty ∧
      stdAxiomOk env₁ ⟨.role r, lps, ty⟩ = true ∧
      Annotates ty tyD ∧
      Reads t R' a (.axiomInfo ⟨.role r, lps, tyD⟩)

/-- **Discharges `OrdinaryAxiomRoleStep.{u}`** in `OrdinaryGroupEndToEndObligations` from
`OrdinaryBindingRun'`, `ClosureFoldResult`, `GroupAddsAt`, and an
`OrdinaryAxiomValidationWitness`:
- when `env₁.find? (.role r) = none`, installs the axiom via `constantValRunJ_self_of_annot` +
  `reads_value_refsIn_nonAux` + `annotates_refsIn`;
- when `env₁.find? (.role r) = some ci`, discharges the already-stored branch unconditionally
  from `ClosureFoldResult.prov`, `UniformEnvInv.clean.claimed`, and `Assembly.keyOf_injective`. -/
theorem ordinaryAxiomRoleStep_of_bindingRun {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {env₀ env₁ : Env .anon} {r : Role} {a : _root_.Address}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (ha : t.addressOf? r = some a)
    (hclos : ClosureFoldResult.{u} t (closureStoreOf t g (Rs g) (Rs (g + 1))) g env₀ env₁)
    (hadds : GroupAddsAt (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) a)
    (hw : OrdinaryAxiomValidationWitness t (Rs (g + 1)) env₁ r a) :
    OrdinaryAxiomRoleStep.{u} calls bAddr t E₀ g (Rs g)
      (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) env₁ r a := by
  intro hinv₁
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  refine ⟨hw.recordAxio, ?_, ?_⟩
  · intro hfNone
    obtain ⟨lps, tyD, ty, hcv, hstdok, hann, hreads⟩ := hw.fresh hfNone
    have hrun' : DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
        (.axiomDecl ⟨.role r, lps, ty⟩)
        ⟨(.axiomInfo ⟨.role r, lps, ty⟩) :: env₁.consts⟩ := by
      show DeclAxiomRunJ rulesJ env₁ ⟨.role r, lps, ty⟩
        ⟨(.axiomInfo ⟨.role r, lps, ty⟩) :: env₁.consts⟩
      exact Or.inr ⟨ty, constantValRunJ_self_of_annot hcv, Or.inl ⟨hstdok, rfl⟩⟩
    obtain ⟨hrT, _⟩ := reads_value_refsIn_nonAux (Or.inr (Or.inr ⟨_, rfl⟩)) hreads
    have hna : Decl.DeclNonAux (.axiomDecl ⟨.role r, lps, ty⟩) := by
      unfold Decl.DeclNonAux
      simp only [IxVM.Consistency.installs]
      split
      · simp
      · refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
        rw [List.mem_singleton.mp hci]
        exact ⟨(fun _ _ he => nomatch he), annotates_refsIn hann hrT, trivial⟩
    exact ⟨lps, ty, hna, hrun', ⟨_, hreads, ⟨⟨rfl, rfl, hann⟩, trivial⟩⟩⟩
  · intro ci hci
    have hmemC : ci ∈ (claimedEnv env₁).consts := by
      rw [hinv₁.clean.claimed]; exact Env.find?_mem hci
    have hname : ci.name = .role r := Env.find?_name hci
    have hkeya : keyOf t a = .role r := Core.keyOf_of_addressOf hinv₁.tableWf ha
    rcases hclos.prov ci hmemC with ⟨tbl, rfl⟩ | hpin | ⟨a', hk⟩
    · simp [ConstantInfo.name, ConstantInfo.toConstantVal, projTableName] at hname
    · exact Or.inl hpin
    · obtain ⟨_, ci₀, hr₁, hsto⟩ := hk
      have hreadsName : ci₀.name = keyOf t a' := readsIn_name_pr hr₁
      have hstoName : ci.name = ci₀.name := by
        cases ci <;> cases ci₀ <;> first | exact hsto.2.elim | exact hsto.1.1
      have haEq : a = a' :=
        Assembly.keyOf_injective ht (hkeya.trans (hname.symm.trans (hstoName.trans hreadsName)))
      subst haEq
      have hle : GroupStoreLe (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) :=
        ⟨hadds.1, fun x b hb => (hadds.2.2 x b).mpr hb⟩
      have hr' : Reads t (Rs (g + 1)) a ci₀ :=
        readsIn_mono_pr (fun _ _ => recordOf_of_groupStoreLe_pr hle) (fun _ _ => hle.2 _ _) hr₁
      exact Or.inr ⟨ci₀, hr', hsto⟩

/-! ## Section 6: Uniform-prefix discharge of `OrdinaryAxiomRoleStep` -/

private def stdAxiomPin_pr (r : Ix.Kernel.Role) : ConstantVal .anon :=
  if r = .propext then Ix.Kernel.propextA else Ix.Kernel.choiceA

/-- The roles named by a standard axiom's specified type (`Iff` and `Eq` for `propext`,
`Nonempty` for `choice`). -/
def stdAxiomNeeds (r : Ix.Kernel.Role) : List Ix.Kernel.Role :=
  if r = .propext then [.iff, .eq] else [.nonempty]

private def stdAxiomNamed_pr (r : Ix.Kernel.Role) (k : KKey) : Bool :=
  (stdAxiomNeeds r).any fun r' => decide (k = Ix.Kernel.Key.role r')

private def specLevels_pr (r : Ix.Kernel.Role) : Option Nat :=
  (IxVM.Refinement.Binding.specDecl r).map fun d => d.1.length

private def roleLevelsTable_pr : Bool :=
  Ix.Kernel.Role.all.all fun r =>
    match specLevels_pr r with
    | none => true
    | some n => decide (n < 8) &&
      Core.RolesAux.evalLitTable
        (Core.RolesAux.matchArms IxVM_A.KernelRoleSpec.role_levels.body)
        (Core.roleNum r) == some (n : F)

set_option maxRecDepth 1000000 in
private theorem roleLevelsTable_pr_true : roleLevelsTable_pr = true := by decide +kernel

private theorem role_levels_spec_pr {r : Ix.Kernel.Role} {n : Nat} (hn : specLevels_pr r = some n)
    {v : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelRoleSpec::role_levels" [.field (Core.roleNum r)] h v h' cs) :
    v = .field (n : F) ∧ h' = h ∧ n < 8 := by
  have hall : (match specLevels_pr r with
      | none => true
      | some n => decide (n < 8) &&
        Core.RolesAux.evalLitTable
          (Core.RolesAux.matchArms IxVM_A.KernelRoleSpec.role_levels.body)
          (Core.roleNum r) == some (n : F)) = true :=
    List.all_eq_true.mp roleLevelsTable_pr_true r (Ix.Kernel.Role.mem_all r)
  simp only [hn, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  obtain ⟨hlt, htab⟩ := hall
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelRoleSpec.role_levels.lookup
    (by simp [IxVM_A.KernelRoleSpec.role_levels, ControlLower.hasControl]) ev
  have hp : (IxVM_A.KernelRoleSpec.role_levels.params.map fun (n, t) =>
      (n, (t.subst []).toCore)).map Prod.fst = ["r"] := rfl
  have hb : IxVM_A.KernelRoleSpec.role_levels.body =
      .matchValue (.var "r")
        (Core.RolesAux.matchArms IxVM_A.KernelRoleSpec.role_levels.body) := rfl
  rw [hp, hb] at d0
  obtain ⟨v1, m2, bs3, body4, _, _, d7, sel8, d9, -⟩ := d0.matchValue_inv
  obtain ⟨l10, rfl, -⟩ := d7.var_inv
  simp at l10
  subst l10
  obtain ⟨rfl, rfl⟩ := Core.RolesAux.selectArm_litTable htab sel8
  obtain ⟨rfl, rfl, -⟩ := d9.literal_inv
  exact ⟨rfl, rfl, hlt⟩

private theorem const_num_lvls_fields_pr {tag : String} {nl ty : SourceValue F}
    {rest : List (SourceValue F)} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelInfer::const_num_lvls"
      [.construct Core.kciEnum tag (nl :: ty :: rest)] h r h' cs) :
    r = nl ∧ h' = h := by
  rcases Obs.«KernelInfer::const_num_lvls».obs ev with
    ⟨x_n, _, _, hv, he, hh, -⟩ |
    ⟨x_n, _, _, _, _, _, hv, he, hh, -⟩ |
    ⟨x_n, _, _, _, _, hv, he, hh, -⟩ |
    ⟨x_n, _, _, _, _, _, _, hv, he, hh, -⟩ |
    ⟨x_n, _, _, _, _, _, _, hv, he, hh, -⟩ |
    ⟨x_n, _, _, _, _, _, _, _, _, _, _, _, _, hv, he, hh, -⟩ |
    ⟨x_n, _, _, _, _, _, _, _, _, _, _, _, _, _, hv, he, hh, -⟩ |
    ⟨x_n, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv, he, hh, -⟩
  all_goals
    have hl := (Aiur.Value.construct.inj hv).2.2
    simp only [List.cons.injEq] at hl
    exact ⟨he.trans hl.1.symm, hh⟩

private theorem typePinned_erasePw_pr {t : RoleTable} (htwf : t.wf = true) {r : Ix.Kernel.Role}
    {T₀ : KExpr} (hT : IxVM.Refinement.Binding.specTypeRaw r = some T₀) {x_tbl typ spec u : SourceValue F}
    {h₀ h₁ h₂ : Heap F} {cs₁ cs₂ : List (Call F)} {E : KExpr}
    (htbl : Core.TableRep t h₀ x_tbl) (hE : Decl.TmCExact (Core.keyOf t) h₀ E typ)
    (evT : ObsFn W "KernelRoleSpec::role_type" [x_tbl, .field (Core.roleNum r)] h₀ spec h₁ cs₁)
    (evP : ObsFn W "KernelRoles::assert_type_pinned" [typ, spec] h₁ u h₂ cs₂) :
    E.erasePw = T₀.erasePw := by
  obtain ⟨ext, T, hTrep, hTe⟩ := IxVM.Refinement.Binding.roleTypeRenders t r T₀ hT htwf htbl evT
  obtain ⟨v12, m15, cs23, ev25, heq48, -, -, -⟩ := Obs.«KernelRoles::assert_type_pinned».obs evP
  subst heq48
  have e := Decl.kexpr_struct_eq_one ((hE.mono ext) 0 (fun _ => .sort .zero))
    (hTrep 0 (fun _ => .sort .zero)) ev25
  rw [e]
  exact hTe

set_option maxRecDepth 100000 in
private theorem std_misc_pr : ∀ r ∈ standardAxioms,
    Ix.Kernel.reservedBasisNames.contains (Ix.Kernel.Key.role r : KKey) = false ∧
      inertKey (Ix.Kernel.Key.role r) = false ∧
      (specLevels_pr r).isSome = true ∧ (IxVM.Refinement.Binding.specTypeRaw r).isSome = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem std_named_all_pr : standardAxioms.all (fun r =>
    (IxVM.Refinement.Binding.specTypeRaw r).all fun T₀ => T₀.constsResolveBy (stdAxiomNamed_pr r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stdAxiomPin_spec_pr :
    (IxVM.Refinement.Binding.specTypeRaw .propext).map Ix.Kernel.Expr.erasePw =
        some (stdAxiomPin_pr .propext).type.erasePw ∧
      specLevels_pr .propext = some (stdAxiomPin_pr .propext).levelParams.length ∧
      (stdAxiomPin_pr .propext).levelParams =
        List.range (stdAxiomPin_pr .propext).levelParams.length ∧
      (stdAxiomPin_pr .propext).name = .role .propext ∧
    (IxVM.Refinement.Binding.specTypeRaw .choice).map Ix.Kernel.Expr.erasePw =
        some (stdAxiomPin_pr .choice).type.erasePw ∧
      specLevels_pr .choice = some (stdAxiomPin_pr .choice).levelParams.length ∧
      (stdAxiomPin_pr .choice).levelParams =
        List.range (stdAxiomPin_pr .choice).levelParams.length ∧
      (stdAxiomPin_pr .choice).name = .role .choice := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem std_order_pr :
    Ix.SpecDigest.groupOf .iff < Ix.SpecDigest.groupOf .propext ∧
    Ix.SpecDigest.groupOf .nonempty < Ix.SpecDigest.groupOf .choice := by
  decide +kernel

private theorem matchesPin_of_fields_pr {cv pin : ConstantVal .anon}
    (h1 : cv.name = pin.name) (h2 : cv.levelParams = pin.levelParams)
    (h3 : cv.type.erasePw = pin.type.erasePw) :
    ConstantVal.matchesPin cv pin = true := by
  unfold ConstantVal.matchesPin
  simp [h1, h2, h3]

private theorem stdAxiom_matchesPin_pr {r : Ix.Kernel.Role} (hr : r ∈ standardAxioms)
    {T₀ ty : KExpr} {n : Nat}
    (hT : IxVM.Refinement.Binding.specTypeRaw r = some T₀) (hn : specLevels_pr r = some n)
    (he : ty.erasePw = T₀.erasePw) :
    ConstantVal.matchesPin ⟨.role r, List.range n, ty⟩ (stdAxiomPin_pr r) = true := by
  obtain ⟨p1, p2, p3, p4, c1, c2, c3, c4⟩ := stdAxiomPin_spec_pr
  have hcases : r = .propext ∨ r = .choice := by
    simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hr
    exact hr
  rcases hcases with rfl | rfl
  · have e1 : T₀.erasePw = (stdAxiomPin_pr .propext).type.erasePw := by simpa [hT] using p1
    have hn' : n = (stdAxiomPin_pr .propext).levelParams.length := by simpa [hn] using p2
    exact matchesPin_of_fields_pr p4.symm (by show List.range n = _; rw [p3, ← hn']) (he.trans e1)
  · have e1 : T₀.erasePw = (stdAxiomPin_pr .choice).type.erasePw := by simpa [hT] using c1
    have hn' : n = (stdAxiomPin_pr .choice).levelParams.length := by simpa [hn] using c2
    exact matchesPin_of_fields_pr c4.symm (by show List.range n = _; rw [c3, ← hn']) (he.trans e1)

private theorem get_ci_axio_canon_raw_pr {t : RoleTable} (ht : t.check = .ok ()) {E : Ixon.Env}
    {cs : List (Call F)} (hnc : ¬ View.HashedCollision { env := E } [] cs)
    {a : Aiur.Library.Bytes.Address} {addr ptr : SourceValue F} {h h' : Heap F}
    (ha : Aiur.Library.Bytes.RepAddressRef Core.addrTy h a addr)
    (ev : ObsFn W "Ingress::get_ci" [addr] h ptr h' cs) {c : Ixon.Constant} {ax : Ixon.Axiom}
    (hrec : recordOf E (ixAddr a) = some c) (hinfo : c.info = .axio ax)
    {ty₀ : Expr .anon}
    (hty : (exprReader t (fun x => E.blobs.get? x) c id (fun _ => none)).read ax.typ = .ok ty₀)
    (hty_lbb : ty₀.looseBVarsBounded 0 = true)
    (hty_def : ty₀.allLevelParamsDefined (List.range ax.lvls.toNat) = true) :
    ∃ (ty' : Expr .anon) (tyPtr : SourceValue F) (blobs : List (_root_.Address × ByteArray)),
      LoadedReads.canonAnn c (List.range ax.lvls.toNat) 0 ax.typ ty₀ = some ty' ∧
      Annotates ty' ty₀ ∧
      (∃ u, loadValue h' ptr =
        .ok (.construct Core.kciEnum "Axiom" [.field (ax.lvls.toNat : F), tyPtr, u])) ∧
      ax.lvls.toNat < 4294967296 ∧
      Ingress.RawConvExpr c.refs.toList [] c.univs.toList c.sharing.toList blobs h' 4294967295
        ax.typ tyPtr ∧
      Decl.TmCExact (Core.keyOf t) h' ty' tyPtr := by
  obtain ⟨rawBytes, c', hh, haddr, hex, hres⟩ := Ingress.get_ci_trace_spec ha ev
  obtain ⟨lc, hget, hdec⟩ := LoadedReads.recordOf_inv hrec
  have hb : rawBytes = lc.rawBytes := Core.load_escape hget hnc rawBytes hh haddr
  have hc : c = c' := by rw [hb, hdec] at hex; exact Except.ok.inj hex
  subst hc
  unfold Ingress.GetCITraceResult at hres
  rw [hinfo] at hres
  obtain ⟨blobs, tree, v, hhp, built, hld, htr⟩ := hres
  obtain ⟨hnlvls, tyPtr, plan, hv, rty, hp, hl⟩ := htr
  subst hv
  have hagree := LoadedReads.blobReadAgreement_of_noCollision hnc hhp t
  obtain ⟨ty', hcT, hannT, htmT⟩ :=
    LoadedReads.annotation_canon_exact (recurAddrs := []) ht hnlvls
      (fun _ _ _ _ hx => by simp at hx) hagree rty built hp hl hty hty_lbb hty_def
  rw [Decl.posOf_range] at htmT
  exact ⟨ty', tyPtr, blobs, hcT, hannT, ⟨_, hld⟩, hnlvls, rty, htmT⟩

private theorem ordinaryGroupStore'_succ_eq_pr {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat} {a : _root_.Address}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (h6 : 6 ≤ g) (hadd : OrdinaryWalkAdds t E₀ g a) :
    recordOf (Rs (g + 1)) a = recordOf E₀ a ∧ (Rs (g + 1)).blobs = E₀.blobs := by
  have hRs : Rs (g + 1) = ordinaryRecordsAt E₀ (OrdinaryStoredBelow calls bAddr t E₀ (g + 1)) := by
    rw [hrun.rsDef (g + 1)]
    unfold ordinaryGroupStore'
    rw [ite_eq_right (by omega)]
  have hbel : OrdinaryStoredBelow calls bAddr t E₀ (g + 1) a :=
    Or.inr ⟨g, h6, Nat.lt_succ_self g, Or.inl hadd⟩
  refine ⟨?_, by rw [hRs]; rfl⟩
  rw [hRs]
  unfold recordOf ordinaryRecordsAt
  dsimp only
  have hget : (E₀.consts.filter fun x _ =>
      @decide (OrdinaryStoredBelow calls bAddr t E₀ (g + 1) x)
        (Classical.propDecidable _)).get? a = E₀.consts.get? a := by
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_filter', Std.HashMap.get?_eq_getElem?]
    cases E₀.consts[a]? with
    | none => rfl
    | some v => simp [Option.filter, hbel]
  rw [hget]

/-- **Unconditional discharge of `OrdinaryAxiomRoleStep.{u}`** directly from
`OrdinaryBindingRun'` and `Decl.UniformPrefixInv.{u}` (zero `Decl.PrefixInv`, zero
`OrdinaryAxiomValidationWitness` premise): extracts the validated standard axiom from
`RoleVal.ValidateRoleIn.axiom_record`, checks its type against `hUp.scopedCoreFacts`, pins it
via `Binding.roleTypeRenders` + `Binding.roleType_cells`, discharges `stdAxiomOk` from
`Binding.Shapes (· < g) env₁`, and invokes `ordinaryAxiomRoleStep_of_bindingRun`. -/
theorem ordinaryAxiomRoleStep_of_uniformPrefix {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {env₀ env₁ : Env .anon} {r : Ix.Kernel.Role} {a : _root_.Address}
    {Ec : Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (h6 : 6 ≤ g) (hg80 : g < 80) (hgrp : roleGroup g = [r])
    (hstd : r ∈ standardAxioms) (ha : t.addressOf? r = some a)
    (hclos : ClosureFoldResult.{u} t (closureStoreOf t g (Rs g) (Rs (g + 1))) g env₀ env₁)
    (hadds : GroupAddsAt (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) a)
    (hEc : Typing.RecordsFor (Rs (g + 1)) Ec)
    (hst : Typing.StepStore calls t E₀ Ec)
    (hUp : Decl.UniformPrefixInv.{u} Ec t (some (RoleVal.groupValLimit g)) env₁)
    (hshapes : IxVM.Refinement.Binding.Shapes (· < g) env₁)
    (hneeds : ∀ r' ∈ stdAxiomNeeds r, (env₁.find? (.role r')).isSome = true) :
    OrdinaryAxiomRoleStep.{u} calls bAddr t E₀ g (Rs g)
      (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) env₁ r a := by
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  have hrg : r ∈ roleGroup g := by rw [hgrp]; exact List.mem_singleton.mpr rfl
  have hgr : Ix.SpecDigest.groupOf r = g := IxVM.Refinement.Binding.OpInstall.groupOf_of_mem_roleGroup hrg
  have hkeya : Core.keyOf t a = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf htwf ha
  have hval : RoleVal.ValidateRoleIn calls bAddr t g r := by
    have hmemG : r ∈ RoleVal.groupRoles g := by
      simpa [RoleVal.groupRoles, roleGroup] using hrg
    exact hrun.validated g hg80 r hmemG
  obtain ⟨hrecR', hblobsR'⟩ := ordinaryGroupStore'_succ_eq_pr hrun h6
    (Or.inr (Or.inr ⟨r, hrg, hstd, ha⟩))
  obtain ⟨hres, hinert, hnS, hTS⟩ := std_misc_pr r hstd
  obtain ⟨n₀, hn₀⟩ := Option.isSome_iff_exists.mp hnS
  obtain ⟨T₀, hT⟩ := Option.isSome_iff_exists.mp hTS
  obtain ⟨a', raw0, c, ax, had', hsz, hh, hblk, hde, hdeE, hinfo, hsafe⟩ :=
    RoleVal.ValidateRoleIn.axiom_record hval ((RoleVal.specKind_three_iff r).mpr hstd)
  have ea : a = a' := Option.some.inj (ha.symm.trans had')
  subst ea
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hcE : recordOf E₀ a = some c := by
    rw [← hblk]
    exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
  have hcR' : recordOf (Rs (g + 1)) a = some c := hrecR'.trans hcE
  have hw : OrdinaryAxiomValidationWitness t (Rs (g + 1)) env₁ r a := by
    refine ⟨⟨c, ax, hcR', hinfo⟩, fun hfresh => ?_⟩
    have hlogic : InLogic c := by unfold InLogic; rw [hinfo]; exact hsafe
    have hcEc : recordOf Ec a = some c :=
      (Typing.recordOf_eq_recordAt_of_decoded hEc.1 a).trans (hEc.2.1 a c hcR')
    obtain ⟨h, h', x_rc, x_tbl, res, cs, hrc, htbl, ev, hsubV⟩ := hval
    have htblR : Core.TableRep t h x_tbl := htbl.toTableRep
    cases Obs.«KernelRoles::validate_role».obs ev with
    | n3 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs288
        ev14 ev47 ld41 ev80 ev100 heq109 ev124 ev290 hc323 =>
      have hsub45 : ∀ cl ∈ cs45, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc323]; simp [hm])
      have hsub288 : ∀ cl ∈ cs288, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc323]; simp [hm])
      obtain ⟨ext_ba, a'', ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htblR ev14
      have ea'' : a = a'' := Option.some.inj (ha.symm.trans had)
      subst ea''
      obtain ⟨b, hbr, hba⟩ := ha_m2
      have hbound45 : Bounded cs45 := RomBound.bounded_mono hrun.bounded hsub45
      obtain ⟨-, bytes, E_ld, hhash, hblake, hloadedLd, hL1⟩ :=
        Ingress.get_ci_loadedRecords_spec hbound45 hbr ev47
      have hrecA : Ix.Cert.recordAt E₀ (ixAddr b) = some c := by
        rw [← hS.recordOf_eq_recordAt, hba]; exact hcE
      obtain ⟨-, -, v, hld, hraw⟩ :=
        LoadedReads.loadedRecords_record hS hsub45 hhash hblake hL1 hrecA
      have hvv31 : v = v31 := Except.ok.inj (hld.symm.trans ld41)
      unfold Ingress.RawCIRep at hraw
      rw [hinfo] at hraw
      obtain ⟨blobs, hbt, hrawV⟩ := hraw
      have hblobR : ∀ x bs, (x, bs) ∈ blobs → (Rs (g + 1)).blobs.get? x = some bs :=
        fun x bs hm => by
          rw [hblobsR']
          exact hS.blob_of_table hloadedLd hsub45 hbt x bs hm
      obtain ⟨ty₀, hty, hreads, -⟩ :=
        LoadedReads.axio_reading ht (store := recordOf (Rs (g + 1)))
          (blob := fun x => (Rs (g + 1)).blobs.get? x) hcR' hinfo hlogic
          (by have e : keyOf t a = .role r := hkeya; rw [e]; exact hinert)
          hblobR hrawV
      obtain ⟨hnl, tyPtr, hvV, rawT⟩ := hrawV
      match Obs.«KernelRoles::validate_standard_axiom».obs ev290 with
      | .run (m60 := b60) (m97 := b97) (cs107 := cs_es) (m128 := b128) (m164 := b164)
          (hv15 := hci) (ev72 := e72) (hm136 := hm) (ev109 := e109) (ev174 := e174)
          (ev153 := e153) (hc388 := hca) .. =>
        have hcia := (Aiur.Value.construct.inj (hvV.symm.trans (hvv31.trans hci))).2.2
        injection hcia with hnlE hcia2
        injection hcia2 with htyE hcia3
        subst hnlE
        rw [← htyE] at e72 e109 e153 hca
        have hsubW : (⟨"KernelCheck::validate_expr_well_scoped",
            [tyPtr, .field 0, .field (ax.lvls.toNat : F)], m111⟩ : Call F) ∈ calls :=
          hsub288 _ (by rw [hca]; simp)
        have hsubES : ∀ cl ∈ cs_es, cl ∈ calls := fun cl hm' =>
          hsub288 cl (by rw [hca]; simp [hm'])
        have ext32 : Heap.Extends m32 m111 :=
          ev80.heap_extends.trans (ev100.heap_extends.trans ev124.heap_extends)
        have ext60 : Heap.Extends m32 b60 := ext32.trans e72.heap_extends
        have ext128 : Heap.Extends m32 b128 := by
          rw [hm]; exact ext60.trans (Heap.Extends.snoc b60 _)
        have ext97 : Heap.Extends m32 b97 := ext128.trans e109.heap_extends
        have ext164 : Heap.Extends m32 b164 := ext97.trans e174.heap_extends
        have hhm32 : Heap.Extends h m32 := ext_ba.trans ev47.heap_extends
        obtain ⟨-, hlbb, hdef⟩ :=
          Assembly.validate_expr_well_scoped_spec hrun.bounded hnl rawT ext32 hty e72 hsubW
        have hgE : Core.Good ⟨Ec, env₁, t, none⟩ cs45 := (hst.good env₁ none).sub hsub45
        have htyEc : (exprReader t (fun x => Ec.blobs.get? x) c id
            (fun _ => none)).read ax.typ = .ok ty₀ :=
          ReaderReads.exprReader_mono (fun x b' h₁ => hEc.2.2.1 x b' h₁) hty
        obtain ⟨ty', tyPtrV, blobsV, hcanon, hann, ⟨uV, hldV⟩, -, rtyV, htm⟩ :=
          get_ci_axio_canon_raw_pr ht hgE.1 hbr ev47 (by rw [hba]; exact hcEc) hinfo htyEc
            hlbb hdef
        have hvvl := (Aiur.Value.construct.inj ((Except.ok.inj (hldV.symm.trans ld41)).trans
          (hvv31.symm.trans hvV))).2.2
        injection hvvl with hvh hvvl2
        injection hvvl2 with hptr hvt
        rw [hptr] at rtyV htm
        have htbl97 : Core.TableRep t b97 x_tbl := htblR.mono (hhm32.trans ext97)
        have hpinE : ty'.erasePw = T₀.erasePw :=
          typePinned_erasePw_pr htwf hT htbl97 (htm.mono ext97) e174 e153
        have ev80' := ev80
        rw [← hvv31, hvV] at ev80'
        obtain ⟨e67, -⟩ := const_num_lvls_fields_pr ev80'
        obtain ⟨e68, -, hlt8⟩ := role_levels_spec_pr hn₀ ev100
        have hnn : ax.lvls.toNat = n₀ := by
          have hf' : ((ax.lvls.toNat : Nat) : F) = ((n₀ : Nat) : F) :=
            Aiur.Value.field.inj (e67.symm.trans (heq109.trans e68))
          have hv' := congrArg ZMod.val hf'
          rw [Core.RolesAux.val_natCast (by omega),
            Core.RolesAux.val_natCast (by omega)] at hv'
          exact hv'
        have hpin : ConstantVal.matchesPin
            ⟨.role r, List.range ax.lvls.toNat, ty'⟩ (stdAxiomPin_pr r) = true := by
          rw [hnn]
          exact stdAxiom_matchesPin_pr hstd hT hn₀ hpinE
        obtain ⟨v12, m15, cs23, ev25, heq48, -, -, -⟩ :=
          Obs.«KernelRoles::assert_type_pinned».obs e153
        subst heq48
        obtain ⟨-, T, hTrep, -⟩ := IxVM.Refinement.Binding.roleTypeRenders t r T₀ hT htwf htbl97 e174
        have hcells : ∀ x, Core.AddrIn m32 tyPtr x →
            ∃ ci, env₁.find? (Core.keyOf t (ixAddr x)) = some ci := by
          intro x hin
          have h2 := IxVM.Refinement.Binding.kexpr_struct_eq_cells ((htm.mono ext164) 0 (fun _ => .sort .zero))
            (hTrep 0 (fun _ => .sort .zero)) ev25 x (IxVM.Refinement.Binding.AddrIn.mono' ext164 hin)
          obtain ⟨r', hr', hP⟩ := IxVM.Refinement.Binding.roleType_cells hT htwf htbl97 e174 x h2
          have hstdNamed : T₀.constsResolveBy (stdAxiomNamed_pr r) = true := by
            have h1 := List.all_eq_true.mp std_named_all_pr r hstd
            rw [hT] at h1; exact h1
          have hn := hP (stdAxiomNamed_pr r) hstdNamed
          unfold stdAxiomNamed_pr at hn
          obtain ⟨r'', hr'', he⟩ := List.any_eq_true.mp hn
          have he' : r' = r'' := Ix.Kernel.Key.role.inj (of_decide_eq_true he)
          subst he'
          obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hneeds r' hr'')
          rw [Core.keyOf_of_addressOf htwf hr']
          exact ⟨ci, hci⟩
        let cx : Core.ScopedCtx := Core.Ctx.stored ⟨Ec, env₁, t, some (RoleVal.groupValLimit g)⟩
        obtain ⟨hef, hlf⟩ := hUp.scopedCoreFacts
        have htmC : Core.TmC cx.κ b128 ty' tyPtr :=
          (Typing.TmCExact.rekey (htm.mono ext128)
            (fun x hin => by
              obtain ⟨ci, hci⟩ := hcells x
                (IxVM.Refinement.Binding.TmExact.addrIn_back (htm 0 (fun _ => .sort .zero)) ext128 x hin)
              exact Core.Ctx.stored_key_of_find
                (c := ⟨Ec, env₁, t, some (RoleVal.groupValLimit g)⟩) hci)
            (fun x hp _ => by
              obtain ⟨ci, hci⟩ := hcells x
                (IxVM.Refinement.Binding.TmExact.addrIn_back (htm 0 (fun _ => .sort .zero)) ext128 x hp.addrIn)
              exact Core.Ctx.stagedOver_projPermitted_of_find
                (c := ⟨Ec, env₁, t, some (RoleVal.groupValLimit g)⟩) (pre := env₁) hci)).toTmC
        have hrc128 : Core.RCRep t (some (RoleVal.groupValLimit g)) b128 x_rc :=
          Claim.RCFullRep.toRCRep (hrc.mono (hhm32.trans ext128))
        have htys : Core.TypesRep cx.κ (fun _ => .sort .zero) b128 0
            (.ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») b60.length) := by
          rw [hm]; exact Decl.typesRep_alloc_nil cx.κ (fun _ => .sort .zero) b60
        have hgood_c : Core.Good cx.toCtx calls := hst.good env₁ (some (RoleVal.groupValLimit g))
        obtain ⟨stype, uu, -, hinf, hred, -, -⟩ :=
          Decl.scoped_core_ensure_sort (c := cx) hrc128 htys (Decl.ghostScoped_zero _) hef hlf
            (Core.CoreGood.ofRaw (hgood_c.sub hsubES) (fun _ _ => trivial)) e109
            (htmC 0 (fun _ => .sort .zero))
        have hnfv₀ : ty₀.hasFvar = false := Assembly.memberReader_read_noFvar hty
        have hnfv' : ty'.hasFvar = false := Decl.annotates_hasFvar_false hann hnfv₀
        have hdef' : ty'.allLevelParamsDefined (List.range ax.lvls.toNat) = true :=
          Decl.validate_expr_well_scoped_spec hnl ((htm.mono ext32) 0 (fun _ => .sort .zero)) e72
        have hnoprj : (Ix.Kernel.Key.role r : KKey).isProjFnShape = false := by
          rw [← hkeya]
          exact Decl.isProjFnShape_of_isBaseKey (Decl.isBaseKey_keyOf t a)
        have hcv : ConstantValRunJ rulesJ env₁
            ⟨.role r, List.range ax.lvls.toNat, ty₀⟩ ty' :=
          ⟨by show (env₁.find? (Ix.Kernel.Key.role r)).isNone = true; rw [hfresh]; rfl, hres,
            hnoprj, Decl.levelParam_nodup_of_nodup List.nodup_range, hlbb, hnfv₀,
            Decl.annot_of_annotates hann hnfv₀ hlbb 0, hdef',
            Decl.infer_constsResolve hinf hef.store hnfv', stype, uu, hinf, hred⟩
        have hstdok : stdAxiomOk env₁ ⟨.role r, List.range ax.lvls.toNat, ty'⟩ = true := by
          obtain ⟨hio, hno⟩ := std_order_pr
          have hcases : r = .propext ∨ r = .choice := by
            simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hstd
            exact hstd
          rcases hcases with rfl | rfl
          · have hp : ConstantVal.matchesPin ⟨.role .propext, List.range ax.lvls.toNat, ty'⟩
                Ix.Kernel.propextA = true := by simpa [stdAxiomPin_pr] using hpin
            exact hshapes.iff (show Ix.SpecDigest.groupOf .iff < g by rw [← hgr]; exact hio)
              _ rfl hp
          · have hp : ConstantVal.matchesPin ⟨.role .choice, List.range ax.lvls.toNat, ty'⟩
                Ix.Kernel.choiceA = true := by simpa [stdAxiomPin_pr] using hpin
            exact hshapes.nonempty
              (show Ix.SpecDigest.groupOf .nonempty < g by rw [← hgr]; exact hno) _ rfl hp
        have hreads' : Reads t (Rs (g + 1)) a
            (.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty₀⟩) := by
          have hkeya' : keyOf t a = Ix.Kernel.Key.role r := hkeya
          rw [hkeya'] at hreads
          exact hreads
        exact ⟨List.range ax.lvls.toNat, ty₀, ty', hcv, hstdok, hann, hreads'⟩
    | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
      obtain ⟨hsk_f, -⟩ := RoleVal.role_spec_kind_spec ev124
      rw [(RoleVal.specKind_three_iff r).mpr hstd] at hsk_f
      exact absurd (Aiur.Value.field.inj hsk_f) (by decide)
  exact ordinaryAxiomRoleStep_of_bindingRun hrun ha hclos hadds hw

/-- **Unconditional discharge of `OrdinaryAxiomRoleStep.{u}` from `OrdinaryBnd` +
`ClosureFoldResult` + `Decl.UniformPrefixInv.{u}`**: discharges `stdAxiomNeeds` automatically
from `hb.shape.kept` and `hclos.ext`. -/
theorem ordinaryAxiomRoleStep_of_bnd {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {env₀ env₁ : Env .anon} {r : Ix.Kernel.Role} {a : _root_.Address}
    {Ec : Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (h6 : 6 ≤ g) (hg80 : g < 80) (hgrp : roleGroup g = [r])
    (hstd : r ∈ standardAxioms) (ha : t.addressOf? r = some a)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env₀)
    (hclos : ClosureFoldResult.{u} t (closureStoreOf t g (Rs g) (Rs (g + 1))) g env₀ env₁)
    (hadds : GroupAddsAt (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) a)
    (hEc : Typing.RecordsFor (Rs (g + 1)) Ec)
    (hst : Typing.StepStore calls t E₀ Ec)
    (hUp : Decl.UniformPrefixInv.{u} Ec t (some (RoleVal.groupValLimit g)) env₁)
    (hshapes : IxVM.Refinement.Binding.Shapes (· < g) env₁) :
    OrdinaryAxiomRoleStep.{u} calls bAddr t E₀ g (Rs g)
      (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) env₁ r a := by
  have hrg : r ∈ roleGroup g := by rw [hgrp]; exact List.mem_singleton.mpr rfl
  have hgr : Ix.SpecDigest.groupOf r = g := IxVM.Refinement.Binding.OpInstall.groupOf_of_mem_roleGroup hrg
  have hneeds : ∀ r' ∈ stdAxiomNeeds r, (env₁.find? (.role r')).isSome = true := by
    intro r' hr'
    have hlt_kept : Ix.SpecDigest.groupOf r' < g ∧ keptRole r' := by
      have hcases : r = .propext ∨ r = .choice := by
        simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hstd
        exact hstd
      rcases hcases with rfl | rfl
      · simp only [stdAxiomNeeds, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact ⟨by rw [← hgr]; decide, Or.inl (Or.inl (by decide))⟩
        · exact ⟨by rw [← hgr]; decide, Or.inl (Or.inl (by decide))⟩
      · simp only [stdAxiomNeeds, reduceCtorEq, ↓reduceIte, List.mem_singleton] at hr'
        subst hr'
        exact ⟨by rw [← hgr]; decide, Or.inl (Or.inl (by decide))⟩
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp (hrun.allBound r')
    have hmem_rg : r' ∈ roleGroup (Ix.SpecDigest.groupOf r') := by
      simpa [RoleVal.groupRoles, roleGroup] using RoleVal.mem_groupRoles_groupOf r'
    obtain ⟨ci, hci, -⟩ := hb.shape.kept (Ix.SpecDigest.groupOf r') r' a' hlt_kept.1 hmem_rg
      hlt_kept.2 ha'
    have hmem1 := hclos.ext ci (Env.find?_mem hci)
    have hnm1 := Env.find?_name hci
    unfold Env.find?
    exact List.find?_isSome.mpr ⟨ci, hmem1, beq_iff_eq.mpr hnm1⟩
  exact ordinaryAxiomRoleStep_of_uniformPrefix hrun h6 hg80 hgrp hstd ha hclos hadds hEc hst hUp
    hshapes hneeds

/-! ## Section 7: Uniform-prefix discharge of `OrdinaryOpRoleStep` -/

private theorem ordinaryOpRoles_eq_opRoles : ordinaryOpRoles = RoleOps.opRoles := rfl

set_option maxRecDepth 100000 in
private theorem specKind_two_iff_pr (ro : Ix.Kernel.Role) :
    RoleVal.roleSpecKindNat ro = 2 ↔ ro ∈ RoleOps.opRoles := by
  cases ro <;> decide

set_option maxRecDepth 100000 in
private theorem op_facts_all_pr : ∀ r ∈ RoleOps.opRoles,
    walkedRole r = true ∧ specLevels_pr r = some 0 ∧
      (IxVM.Refinement.Binding.specTypeRaw r).isSome = true := by
  decide +kernel

private def opShapeE_pr (c : KKey) : KExpr :=
  if c = Ix.Kernel.natPredName then
    .forallE (.const Ix.Kernel.natName []) (.const Ix.Kernel.natName []) default
  else
    .forallE (.const Ix.Kernel.natName [])
      (.forallE (.const Ix.Kernel.natName []) (.const (RoleOps.opCod c) []) default) default

set_option maxRecDepth 100000 in
private theorem opShape_spec_pr : ∀ r ∈ RoleOps.opRoles,
    (IxVM.Refinement.Binding.specTypeRaw r).map Ix.Kernel.Expr.erasePw =
      some (opShapeE_pr (.role r)).erasePw := by
  decide +kernel

private theorem erasePw_const_inv_pr {e : KExpr} {n : KKey} {us : List KLevel}
    (h : e.erasePw = .const n us) : e = .const n us := by
  cases e <;> simp [Ix.Kernel.Expr.erasePw] at h
  exact congrArg₂ Ix.Kernel.Expr.const h.1 h.2

private theorem erasePw_forallE_inv_pr {e d₀ b₀ : KExpr} {m₀ : Ix.Kernel.BinderMeta}
    (h : e.erasePw = .forallE d₀ b₀ m₀) :
    ∃ d b mb, e = .forallE d b mb ∧ d.erasePw = d₀ ∧ b.erasePw = b₀ := by
  cases e <;> simp [Ix.Kernel.Expr.erasePw] at h
  exact ⟨_, _, _, rfl, h.1, h.2.1⟩

private theorem bm_never_eq_pr (m₁ m₂ : Ix.Kernel.BinderMeta) :
    ({ m₁ with pw := .never } : Ix.Kernel.BinderMeta) = { m₂ with pw := .never } := by
  show Ix.Kernel.BinderMeta.mk .never m₁.display = Ix.Kernel.BinderMeta.mk .never m₂.display
  rw [Subsingleton.elim m₁.display m₂.display]

private theorem annotates_erasePw_eq_pr {e₁ e₀ : KExpr} (h₁ : Annotates e₁ e₀) :
    ∀ {e₂ : KExpr}, Annotates e₂ e₀ → e₁.erasePw = e₂.erasePw := by
  induction h₁ with
  | bvar => intro e₂ h₂; cases h₂; rfl
  | fvar _ ih => intro e₂ h₂; cases h₂ with | fvar h => simp only [Ix.Kernel.Expr.erasePw, ih h]
  | sort => intro e₂ h₂; cases h₂; rfl
  | const => intro e₂ h₂; cases h₂; rfl
  | lit => intro e₂ h₂; cases h₂; rfl
  | app _ _ ihf iha =>
    intro e₂ h₂; cases h₂ with | app hf ha => simp only [Ix.Kernel.Expr.erasePw, ihf hf, iha ha]
  | lam _ _ iht ihb =>
    intro e₂ h₂
    cases h₂ with
    | lam ht hb =>
      simp only [Ix.Kernel.Expr.erasePw]
      rw [iht ht, ihb hb]
      exact congrArg (Ix.Kernel.Expr.lam _ _) (bm_never_eq_pr _ _)
  | forallE _ _ iht ihb =>
    intro e₂ h₂
    cases h₂ with
    | forallE ht hb =>
      simp only [Ix.Kernel.Expr.erasePw]
      rw [iht ht, ihb hb]
      exact congrArg (Ix.Kernel.Expr.forallE _ _) (bm_never_eq_pr _ _)
  | proj _ ih => intro e₂ h₂; cases h₂ with | proj h => simp only [Ix.Kernel.Expr.erasePw, ih h]
  | letE _ ih => intro e₂ h₂; cases h₂ with | letE h => exact ih h

private theorem opTyShape_of_pinned_pr {r : Ix.Kernel.Role} (hr : r ∈ RoleOps.opRoles)
    {T₀ ty : KExpr} (hT : IxVM.Refinement.Binding.specTypeRaw r = some T₀) (he : ty.erasePw = T₀.erasePw) :
    RoleOps.OpTyShape (.role r) ty := by
  have hs := opShape_spec_pr r hr
  have e1 : T₀.erasePw = (opShapeE_pr (.role r)).erasePw := by
    rw [hT, Option.map_some] at hs
    exact Option.some.inj hs
  have hEq : ty.erasePw = (opShapeE_pr (.role r)).erasePw := he.trans e1
  unfold RoleOps.OpTyShape
  unfold opShapeE_pr at hEq
  by_cases hc : (Ix.Kernel.Key.role r : KKey) = Ix.Kernel.natPredName
  · simp only [hc, ↓reduceIte] at hEq ⊢
    simp only [Ix.Kernel.Expr.erasePw] at hEq
    obtain ⟨d, b, mb, rfl, hd, hb⟩ := erasePw_forallE_inv_pr hEq
    rw [erasePw_const_inv_pr hd, erasePw_const_inv_pr hb]
    exact ⟨mb, rfl⟩
  · simp only [hc, ↓reduceIte] at hEq ⊢
    simp only [Ix.Kernel.Expr.erasePw] at hEq
    obtain ⟨d₁, b₁, mb₁, rfl, hd₁, hb₁⟩ := erasePw_forallE_inv_pr hEq
    obtain ⟨d₂, b₂, mb₂, rfl, hd₂, hb₂⟩ := erasePw_forallE_inv_pr hb₁
    rw [erasePw_const_inv_pr hd₁, erasePw_const_inv_pr hd₂, erasePw_const_inv_pr hb₂]
    exact ⟨mb₁, mb₂, rfl⟩

private theorem claimInfo_defn_pr {h : Heap F} {info : Ixon.ConstantInfo} {dv : SourceValue F}
    (hinfo : Claim.RepConstantInfo h info (.construct "Ixon::ConstantInfo" "Defn" [dv])) :
    ∃ d : Ixon.Definition, info = .defn d := by
  cases info with
  | defn d => exact ⟨d, rfl⟩
  | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ | muts _ =>
    obtain ⟨_, hmk, _⟩ := hinfo
    simp at hmk

private theorem get_ci_defn_canon_exact_pr {t : RoleTable} (ht : t.check = .ok ()) {E : Ixon.Env}
    {cs : List (Call F)} (hnc : ¬ View.HashedCollision { env := E } [] cs)
    {a : Aiur.Library.Bytes.Address} {addr ptr : SourceValue F} {h h' : Heap F}
    (ha : Aiur.Library.Bytes.RepAddressRef Core.addrTy h a addr)
    (ev : ObsFn W "Ingress::get_ci" [addr] h ptr h' cs) {c : Ixon.Constant}
    {d : Ixon.Definition} (hrec : recordOf E (ixAddr a) = some c)
    (hinfo : c.info = .defn d) (hlogic : InLogic c) {ty₀ val₀ : Expr .anon}
    (hty : (exprReader t (fun x => E.blobs.get? x) c id (soloSelf t (ixAddr a))).read d.typ =
      .ok ty₀)
    (hval : (exprReader t (fun x => E.blobs.get? x) c id (soloSelf t (ixAddr a))).read d.value =
      .ok val₀)
    (hty_lbb : ty₀.looseBVarsBounded 0 = true)
    (hty_def : ty₀.allLevelParamsDefined (List.range d.lvls.toNat) = true)
    (hval_lbb : val₀.looseBVarsBounded 0 = true)
    (hval_def : val₀.allLevelParamsDefined (List.range d.lvls.toNat) = true) :
    ∃ (ty' val' : Expr .anon) (tyPtr valPtr hint : SourceValue F),
      LoadedReads.canonAnn c (List.range d.lvls.toNat) 0 d.typ ty₀ = some ty' ∧
      LoadedReads.canonAnn c (List.range d.lvls.toNat) (0 + 1) d.value val₀ = some val' ∧
      Annotates ty' ty₀ ∧ Annotates val' val₀ ∧
      loadValue h' ptr = .ok (Ingress.defnValShape d tyPtr valPtr hint) ∧
      Decl.TmCExact (Core.keyOf t) h' ty' tyPtr := by
  obtain ⟨rawBytes, c', hh, haddr, hex, hres⟩ := Ingress.get_ci_trace_spec ha ev
  obtain ⟨lc, hget, hdec⟩ := LoadedReads.recordOf_inv hrec
  have hb : rawBytes = lc.rawBytes := Core.load_escape hget hnc rawBytes hh haddr
  have hc : c = c' := by rw [hb, hdec] at hex; exact Except.ok.inj hex
  subst hc
  unfold Ingress.GetCITraceResult at hres
  rw [hinfo] at hres
  obtain ⟨blobs, tree, v, hhp, built, hld, htr⟩ := hres
  have hsafe : Ix.Kernel.Reader.safetyDecline d = none := by
    have hl := hlogic; unfold InLogic at hl; rw [hinfo] at hl; exact hl
  have hrecur : Ingress.defnRecurAddrs d (ixAddr a) = [] := by
    have hf := (Ingress.defnIsUnsafeCI_eq_false_iff d).mpr hsafe
    simp [Ingress.defnRecurAddrs, hf]
  rw [hrecur] at htr
  obtain ⟨hnlvls, tyPtr, valPtr, hint, planT, planV, hv, rty, rval, hpT, hpV, hlT, hlV⟩ := htr
  subst hv
  have hagree := LoadedReads.blobReadAgreement_of_noCollision hnc hhp t
  obtain ⟨ty', hcT, hannT, htmT⟩ :=
    LoadedReads.annotation_canon_exact (recurAddrs := []) ht hnlvls
      (fun _ _ _ _ hx => by simp at hx) hagree rty built hpT hlT hty hty_lbb hty_def
  obtain ⟨val', hcV, hannV, htmV⟩ :=
    LoadedReads.annotation_canon_exact (recurAddrs := []) ht hnlvls
      (fun _ _ _ _ hx => by simp at hx) hagree rval built hpV hlV hval hval_lbb hval_def
  rw [Decl.posOf_range] at htmT
  exact ⟨ty', val', tyPtr, valPtr, hint, hcT, hcV, hannT, hannV, hld, htmT⟩

private theorem checkedLimAt_defn_canon_pr {t : RoleTable} {calls : List (Call F)} {E₀ : Ixon.Env}
    (ht : t.check = .ok ()) (hbound : Bounded calls) (hS : LoadedReads.RunStore calls E₀)
    {bAddr a : _root_.Address} {c : Ixon.Constant} {d : Ixon.Definition}
    (hrec : Ix.Cert.recordAt E₀ a = some c) (hinfo : c.info = .defn d) (hlogic : InLogic c)
    (hkind : d.kind = .defn) {lim : Option Nat} (hchk : Claim.CheckedLimAt calls bAddr t a lim)
    (Ecore : Ixon.Env) {env : Env .anon} (hstored : Decl.UsedRefsStored t env c) :
    ∃ (ty₀ val₀ ty' val' : Expr .anon),
      (exprReader t (fun x => E₀.blobs.get? x) c id (soloSelf t a)).read d.typ = .ok ty₀ ∧
      (exprReader t (fun x => E₀.blobs.get? x) c id (soloSelf t a)).read d.value = .ok val₀ ∧
      ty₀.looseBVarsBounded 0 = true ∧
      ty₀.allLevelParamsDefined (List.range d.lvls.toNat) = true ∧
      val₀.looseBVarsBounded 0 = true ∧
      val₀.allLevelParamsDefined (List.range d.lvls.toNat) = true ∧
      LoadedReads.canonAnn c (List.range d.lvls.toNat) 0 d.typ ty₀ = some ty' ∧
      LoadedReads.canonAnn c (List.range d.lvls.toNat) (0 + 1) d.value val₀ = some val' ∧
      Annotates ty' ty₀ ∧ Annotates val' val₀ ∧
      ∀ hn : ReducibilityHint,
        Decl.CheckedDefnAtLim (Core.Ctx.stored ⟨Ecore, env, t, lim⟩).κ lim calls t
          bAddr Ecore []
          (LoadedReads.defnDecl d.kind ⟨Core.keyOf t a, List.range d.lvls.toNat, ty₀⟩ val₀ hn)
          (LoadedReads.defnDecl d.kind ⟨Core.keyOf t a, List.range d.lvls.toNat, ty'⟩ val'
            hn) := by
  have hsafe : Ix.Kernel.Reader.safetyDecline d = none := by
    have hl := hlogic; unfold InLogic at hl; rw [hinfo] at hl; exact hl
  obtain ⟨h_pre, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk,
    hrc_pre, hrc_m, ha_pre, ha_m, ev_ld, hcl_ld, hsub_ld, hld, ev_chk, hcl_chk, hsub_chk⟩ := hchk
  obtain ⟨a', ha'_ref, rfl⟩ := ha_pre
  obtain ⟨rawBytes, c', hh, hba, hex, hres⟩ := Ingress.get_ci_trace_spec ha'_ref ev_ld
  have hc : c = c' := (hS.record_eq hrec (Core.hashed_mono hsub_ld hh) hba hex).symm
  subst hc
  unfold Ingress.GetCITraceResult at hres
  rw [hinfo] at hres
  obtain ⟨blobs, tree, v', hhp, built, hld', htr⟩ := hres
  rw [hld] at hld'; injection hld' with hvv; subst hvv
  have hblob : ∀ x bs, (x, bs) ∈ blobs → E₀.blobs.get? x = some bs := by
    intro x bs hm
    obtain ⟨hhx, hxa⟩ := hhp (x, bs) hm
    have hrun := hS.blobs bs (Core.hashed_mono hsub_ld hhx)
    rw [hxa] at hrun; exact hrun
  obtain ⟨raw', ty₀, val₀, hty, hval, -, -⟩ :=
    LoadedReads.defn_reading (store := recordOf E₀) (blob := fun x => E₀.blobs.get? x) ht
      (hS.recordOf_of_recordAt hrec) hinfo hlogic hblob htr.toRaw
  obtain ⟨h1, h2, h3, h4⟩ :=
    LoadedReads.checkedDefn_scope_lim ht hbound hkind hsafe hblob raw' hty hval ev_chk hsub_chk
  have hrecur : Ingress.defnRecurAddrs d (ixAddr a') = [] := by
    have hf := (Ingress.defnIsUnsafeCI_eq_false_iff d).mpr hsafe
    simp [Ingress.defnRecurAddrs, hf]
  rw [hrecur] at htr
  obtain ⟨hnlvls, tyPtr, valPtr, hint, planT, planV, hv, rty, rval, hpT, hpV, hlT, hlV⟩ := htr
  subst hv
  have hagree : Ingress.BlobReadAgreement (readCtx t (fun x => E₀.blobs.get? x)).blob blobs :=
    Ingress.BlobReadAgreement.of_mem hblob
  obtain ⟨ty', hcT, hannT, htmT⟩ :=
    LoadedReads.annotation_canon ht hnlvls hagree rty built hpT hlT hty h1 h2
  obtain ⟨val', hcV, hannV, htmV⟩ :=
    LoadedReads.annotation_canon ht hnlvls hagree rval built hpV hlV hval h3 h4
  have heT : ∀ i, i ∈ exprRefIdxs d.typ → i ∈ usedRefIdxs c := by
    intro i hi; unfold usedRefIdxs; rw [hinfo]; exact List.mem_append_right _ (List.mem_append_left _ hi)
  have heV : ∀ i, i ∈ exprRefIdxs d.value → i ∈ usedRefIdxs c := by
    intro i hi; unfold usedRefIdxs; rw [hinfo]; exact List.mem_append_right _ (List.mem_append_right _ hi)
  have htmT' := Decl.tmC_stored_of_usedRefs (E₀ := Ecore) (lim := lim) rty heT hstored htmT
  have htmV' := Decl.tmC_stored_of_usedRefs (E₀ := Ecore) (lim := lim) rval heV hstored htmV
  refine ⟨ty₀, val₀, ty', val', hty, hval, h1, h2, h3, h4, hcT, hcV, hannT, hannV, fun hn => ?_⟩
  exact LoadedReads.checkedDefn_at_lim (E := Ecore) (order_role := [])
    (decl_addr := ixAddr a') (by simp) hkind hsafe hrc_m.toRCRep hnlvls h1 h2 h3 h4 hannT
    hannV htmT' htmV' ev_chk hsub_chk hn

/-- **Discharges `OrdinaryOpRoleStep.{u}`** directly from `OrdinaryBindingRun'` and
`Decl.UniformPrefixInv.{u}` (zero `Decl.PrefixInv`, zero `EqObs`/`CertObs`/`CertProjFree`
external hypotheses, zero `Decl.ModeledTele`, zero `Binding.RunPredicate`): proves `EqObs` via
`OrdinaryOpCertObs.eqObs_of_validateRole` and `CertObs` via
`OrdinaryOpCertObs.certObs_of_validateRole`, extracts `OpFront` and `DeclDefnRunJ` via
`OpRefine.opFront_of_checkedLim_core` and `OpRefine.opChecked_declDefnRunJ_of_obs_core`,
and invokes `ordinaryOpRoleStep_of_bindingRun`. -/
theorem ordinaryOpRoleStep_of_uniformPrefix {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {R₁ Ec : Ixon.Env} {env₁ : Env .anon} {r : Ix.Kernel.Role} {a : _root_.Address}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (h6 : 6 ≤ g) (hg80 : g < 80) (hgrp : roleGroup g = [r])
    (hop : r ∈ ordinaryOpRoles) (ha : t.addressOf? r = some a)
    (hEc : Typing.RecordsFor (Rs (g + 1)) Ec)
    (hst : Typing.StepStore calls t E₀ Ec)
    (hUp : Decl.UniformPrefixInv.{u} Ec t (some (RoleVal.groupValLimit g)) env₁)
    (hpre : RoleOps.WfPrefix env₁ (.role r))
    (hstored : ∀ c, recordOf E₀ a = some c → Decl.UsedRefsStored t env₁ c)
    (hcertRef : ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm x : _root_.Address),
      (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
      Typing.UsedRef E₀ thm x → x ≠ a →
      (Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x ∨
        ∃ (cx : Ixon.Constant) (r' : Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
          recordOf E₀ x = some cx ∧ (∀ ms, cx.info ≠ .muts ms) ∧ InLogic cx ∧
          (∀ cb, recordOf E₀ (Ix.Cert.ownerOf x cx) = some cb → InLogic cb) ∧
          r'.addr = x ∧ r'.c = cx) →
      ∃ ci, env₁.find? (Core.keyOf t x) = some ci) :
    OrdinaryOpRoleStep.{u} calls bAddr t E₀ g (Rs g) R₁ (Rs (g + 1)) env₁ r a := by
  have hopR : r ∈ RoleOps.opRoles := hop
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  have hrg : r ∈ roleGroup g := by rw [hgrp]; exact List.mem_singleton.mpr rfl
  have hkeya : Core.keyOf t a = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf htwf ha
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hval : RoleVal.ValidateRoleIn calls bAddr t g r := by
    have hmemG : r ∈ RoleVal.groupRoles g := by
      simpa [RoleVal.groupRoles, roleGroup] using hrg
    exact hrun.validated g hg80 r hmemG
  obtain ⟨hwrR, hn₀, hTS⟩ := op_facts_all_pr r hopR
  have hwr0 : RoleVal.roleWalksBound r = true := by
    rw [← Claim.walkedRole_eq_roleWalksBound]; exact hwrR
  obtain ⟨hrecR', hblobsR'⟩ := ordinaryGroupStore'_succ_eq_pr hrun h6
    (Or.inl (OrdinaryGroupReach.root hrg (Or.inl hwr0) ha))
  obtain ⟨T₀, hT⟩ := Option.isSome_iff_exists.mp hTS
  have hk2 : RoleVal.roleSpecKindNat r = 2 := (specKind_two_iff_pr r).mpr hopR
  -- Extract the record, its safety, level count = 0, and OpTyShape pin from `validate_role`.
  obtain ⟨c, d, hcE, hinfo, hkind, hsafety, hlv0, hpin⟩ :
      ∃ (c : Ixon.Constant) (d : Ixon.Definition),
        recordOf E₀ a = some c ∧ c.info = .defn d ∧ d.kind = .defn ∧ d.safety = .safe ∧
        d.lvls.toNat = 0 ∧
        ∀ (ty₀ val₀ : KExpr),
          (exprReader t (fun x => Ec.blobs.get? x) c id (soloSelf t a)).read d.typ = .ok ty₀ →
          (exprReader t (fun x => Ec.blobs.get? x) c id (soloSelf t a)).read d.value = .ok val₀ →
          ty₀.looseBVarsBounded 0 = true → ty₀.allLevelParamsDefined [] = true →
          val₀.looseBVarsBounded 0 = true → val₀.allLevelParamsDefined [] = true →
          ∀ ty, Annotates ty ty₀ → RoleOps.OpTyShape (.role r) ty := by
    obtain ⟨h, h', x_rc, x_tbl, res, cs, hrc, htbl, ev, hsubV⟩ := hval
    have htblR : Core.TableRep t h x_tbl := htbl.toTableRep
    cases Obs.«KernelRoles::validate_role».obs ev with
    | n2 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs236
        ev14 ev47 ld41 ev80 ev100 heq109 ev124 ev238 hc279 =>
      have hsub45 : ∀ cl ∈ cs45, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc279]; simp [hm])
      have hsub236 : ∀ cl ∈ cs236, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc279]; simp [hm])
      obtain ⟨ext_ba, a', ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htblR ev14
      have ea : a' = a := Option.some.inj (had.symm.trans ha)
      subst ea
      have ext_m111 : Heap.Extends m2 m111 :=
        ev47.heap_extends.trans (ev80.heap_extends.trans
          (ev100.heap_extends.trans ev124.heap_extends))
      match Obs.«KernelRoles::validate_op».obs ev238 with
      | .other (heq575 := hbad) .. => exact (zero_ne_one (Aiur.Value.field.inj hbad)).elim
      | .Defn (m2 := rawHeap) (m200 := m200) (cs12 := csLd) (x_ty := x_ty)
          (x_safety := x_safety) (ev14 := rawLoad) (hv114 := hci) (sg207 := sg)
          (ev242 := evT) (ev221 := evP) (hc544 := hca) .. =>
        have hsubLd : ∀ cl ∈ csLd, cl ∈ calls := fun cl hm =>
          hsub236 cl (by rw [hca]; simp [hm])
        obtain ⟨-, rawBytes, c, hsz, hh, hblk, hde, hdeE, hrep, -⟩ :=
          Claim.load_verified_constant_de (Core.BaseSeams.addr_mono ext_m111 ha_m2) rawLoad
        obtain ⟨iv, _, _, _, _, hmk, hiv, -⟩ := hrep
        have hargs := (Aiur.Value.construct.inj hmk).2.2
        injection hargs with hiv_eq
        rw [← hiv_eq] at hiv
        obtain ⟨d, hinfo⟩ := claimInfo_defn_pr hiv
        have hcE : recordOf E₀ a' = some c := by
          rw [← hblk]
          exact Claim.recordOf_hashed hS hH (Claim.hashed_mono hsubLd hh) hsz hde hdeE
        obtain ⟨b, hbr, hba⟩ := ha_m2
        subst hba
        have hrecA : Ix.Cert.recordAt E₀ (ixAddr b) = some c := by
          rw [← hS.recordOf_eq_recordAt]; exact hcE
        obtain ⟨raw', c', hh', ha', hex', hres⟩ := Ingress.get_ci_trace_spec hbr ev47
        have hcc : c' = c := hS.record_eq hrecA (Core.hashed_mono hsub45 hh') ha' hex'
        rw [hcc] at hres
        unfold Ingress.GetCITraceResult at hres
        rw [hinfo] at hres
        obtain ⟨blobs, tree, v, hhp, built, hld, htr⟩ := hres
        have hv31 : v = v31 := Except.ok.inj (hld.symm.trans ld41)
        obtain ⟨hnlvls, tyPtr, valPtr, hintV, hvsh, -, -⟩ := htr.toRaw
        have hci' := hci
        rw [← hv31, hvsh] at hci'
        have hkind : d.kind = .defn := by
          cases hk : d.kind with
          | defn => rfl
          | opaq => simp [Ingress.defnValShape, hk, Core.kciEnum] at hci'
          | thm => simp [Ingress.defnValShape, hk, Core.kciEnum] at hci'
        have hsh : Ingress.defnValShape d tyPtr valPtr hintV = .construct Core.kciEnum "Defn"
            [.field (d.lvls.toNat : F), tyPtr, valPtr, Ingress.repDefSafetyVal d.safety, hintV] := by
          simp [Ingress.defnValShape, hkind]
        rw [hsh] at hci'
        have hfl := (Aiur.Value.construct.inj hci').2.2
        simp only [List.cons.injEq] at hfl
        obtain ⟨-, hxty, -, hxsafe, -⟩ := hfl
        have ext_sg : Heap.Extends rawHeap m200 := by
          cases sg with
          | Safe _ _ he _ => rw [he]
          | other _ hbad _ _ _ => exact absurd (Aiur.Value.field.inj hbad) zero_ne_one
        have hsafety : d.safety = .safe := by
          cases sg with
          | Safe hs _ _ _ =>
            rw [← hxsafe] at hs
            cases hds : d.safety with
            | safe => rfl
            | unsaf => rw [hds] at hs; simp [Ingress.repDefSafetyVal] at hs
            | part => rw [hds] at hs; simp [Ingress.repDefSafetyVal] at hs
          | other _ hbad _ _ _ => exact absurd (Aiur.Value.field.inj hbad) zero_ne_one
        have ev80' := ev80
        rw [← hv31, hvsh, hsh] at ev80'
        obtain ⟨e67, -⟩ := const_num_lvls_fields_pr ev80'
        obtain ⟨e68, -, hlt8⟩ := role_levels_spec_pr hn₀ ev100
        have hlv0 : d.lvls.toNat = 0 := by
          have hf' : ((d.lvls.toNat : Nat) : F) = ((0 : Nat) : F) :=
            Aiur.Value.field.inj (e67.symm.trans (heq109.trans e68))
          have hv' := congrArg ZMod.val hf'
          rw [Core.RolesAux.val_natCast (by omega),
            Core.RolesAux.val_natCast (by omega)] at hv'
          exact hv'
        have hlogic : InLogic c := by
          unfold InLogic; rw [hinfo]; show Ix.Kernel.Reader.safetyDecline d = none
          unfold Ix.Kernel.Reader.safetyDecline; rw [hkind, hsafety]; rfl
        have hcR' : recordOf (Rs (g + 1)) (ixAddr b) = some c := hrecR'.trans hcE
        have hcEc : recordOf Ec (ixAddr b) = some c :=
          (Typing.recordOf_eq_recordAt_of_decoded hEc.1 _).trans (hEc.2.1 _ c hcR')
        refine ⟨c, d, hcE, hinfo, hkind, hsafety, hlv0, ?_⟩
        intro ty₀ val₀ hty hvalR hlbbT hdefT hlbbV hdefV ty hann
        have hgE : Core.Good ⟨Ec, env₁, t, none⟩ cs45 := (hst.good env₁ none).sub hsub45
        have hdefT' : ty₀.allLevelParamsDefined (List.range d.lvls.toNat) = true := by
          rw [hlv0]; exact hdefT
        have hdefV' : val₀.allLevelParamsDefined (List.range d.lvls.toNat) = true := by
          rw [hlv0]; exact hdefV
        obtain ⟨tyP, valP, tyPtrP, valPtrP, hintP, -, -, hannP, -, hldP, htmP⟩ :=
          get_ci_defn_canon_exact_pr ht hgE.1 hbr ev47 hcEc hinfo hlogic hty hvalR hlbbT
            hdefT' hlbbV hdefV'
        have hvv : Ingress.defnValShape d tyPtrP valPtrP hintP = v :=
          Except.ok.inj (hldP.symm.trans hld)
        have hshP : Ingress.defnValShape d tyPtrP valPtrP hintP = .construct Core.kciEnum "Defn"
            [.field (d.lvls.toNat : F), tyPtrP, valPtrP, Ingress.repDefSafetyVal d.safety, hintP] := by
          simp [Ingress.defnValShape, hkind]
        have htyF : tyPtrP = x_ty := by
          have e := hshP.symm.trans (hvv.trans (hvsh.trans hsh))
          have e2 := (Aiur.Value.construct.inj e).2.2
          simp only [List.cons.injEq] at e2
          exact e2.2.1.trans hxty
        rw [htyF] at htmP
        have ext32_200 : Heap.Extends m32 m200 :=
          (ev80.heap_extends.trans (ev100.heap_extends.trans ev124.heap_extends)).trans
            (rawLoad.heap_extends.trans ext_sg)
        have htbl200 : Core.TableRep t m200 x_tbl :=
          htblR.mono (ext_ba.trans (ev47.heap_extends.trans ext32_200))
        have hpinE : tyP.erasePw = T₀.erasePw :=
          typePinned_erasePw_pr htwf hT htbl200 (htmP.mono ext32_200) evT evP
        exact opTyShape_of_pinned_pr hopR hT ((annotates_erasePw_eq_pr hann hannP).trans hpinE)
    | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
      obtain ⟨hsk_f, -⟩ := RoleVal.role_spec_kind_spec ev124
      rw [hk2] at hsk_f
      exact absurd (Aiur.Value.field.inj hsk_f) (by decide)
  have hlogic : InLogic c := by
    unfold InLogic; rw [hinfo]; show Ix.Kernel.Reader.safetyDecline d = none
    unfold Ix.Kernel.Reader.safetyDecline; rw [hkind, hsafety]; rfl
  have hcR' : recordOf (Rs (g + 1)) a = some c := hrecR'.trans hcE
  have hwr : RoleVal.roleWalksBound r = true := by
    rw [← Claim.walkedRole_eq_roleWalksBound]; exact hwrR
  obtain ⟨a₂, recs, ha₂, hcl, hmem⟩ := RoleVal.ValidateRoleIn.lim_walks hval (Or.inl hwr)
  have e₂ : a₂ = a := Option.some.inj (ha₂.symm.trans ha)
  rw [e₂] at hmem
  obtain ⟨ra, hra, hraA⟩ := List.mem_map.mp hmem
  have hraE : recordOf E₀ a = some ra.c := by
    have h1 := Claim.recordOf_hashed hS hH ra.hhashed ra.hsz ra.hde ra.hdeExact
    rw [ra.hblake, hraA] at h1
    exact h1
  have hrac : ra.c = c := Option.some.inj (hraE.symm.trans hcE)
  have hchk : Claim.CheckedLimAt calls bAddr t a (some (RoleVal.groupValLimit g)) := by
    rcases ra.hchecked with ⟨ms, hms, -⟩ | hc
    · rw [hrac, hinfo] at hms; cases hms
    · rw [← hraA]; exact hc
  have hrecA : Ix.Cert.recordAt E₀ a = some c := by
    rw [← hS.recordOf_eq_recordAt]; exact hcE
  have hstC : Decl.UsedRefsStored t env₁ c := hstored c hcE
  obtain ⟨ty₀, val₀, ty, val, hty, hvl, h1, h2, h3, h4, hcT, hcV, hannT, hannV, hcheck⟩ :=
    checkedLimAt_defn_canon_pr ht hrun.bounded hS hrecA hinfo hlogic hkind hchk Ec hstC
  have hrange : List.range d.lvls.toNat = [] := by rw [hlv0]; rfl
  have hgood : Core.Good ⟨Ec, env₁, t, none⟩ calls := hst.good env₁ none
  have hfront : RoleOps.OpFront env₁ ty val ty val :=
    IxVM.Refinement.Binding.OpRefine.opFront_of_checkedLim_core (k := Ix.Kernel.Key.role r) (ty₀ := ty₀)
      (val₀ := val₀) (ty := ty) (val := val) (hn := .opaque) hUp.scopedCoreFacts
      (hcheck .opaque) hgood
      (by simp only [LoadedReads.defnDecl, hkind, hrange, hkeya])
      (by simp only [LoadedReads.defnDecl, hkind, hrange, hkeya])
  have hblobEc : ∀ x b, E₀.blobs.get? x = some b → Ec.blobs.get? x = some b :=
    fun x b hx => hEc.2.2.1 x b (by rw [hblobsR']; exact hx)
  have h2' : ty₀.allLevelParamsDefined [] = true := by rw [hrange] at h2; exact h2
  have h4' : val₀.allLevelParamsDefined [] = true := by rw [hrange] at h4; exact h4
  have hsh : RoleOps.OpTyShape (.role r) ty :=
    hpin ty₀ val₀ (ReaderReads.exprReader_mono hblobEc hty)
      (ReaderReads.exprReader_mono hblobEc hvl) h1 h2' h3 h4' ty hannT
  have hcV' : LoadedReads.canonAnn c [] (0 + 1) d.value val₀ = some val := by
    rw [hrange] at hcV; exact hcV
  have hcEc : recordOf Ec a = some c :=
    (Typing.recordOf_eq_recordAt_of_decoded hEc.1 a).trans (hEc.2.1 a c hcR')
  have hstruct : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames →
      ∀ eq ∈ Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey),
        IxVM.Refinement.Binding.OpRefine.EqObs Ec t (RoleVal.groupValLimit g) env₁ (.role r) val eq :=
    fun hmem eq heq =>
      eqObs_of_validateRole ht hval hopR ha hcEc hblobEc hgood hinfo hlv0 hlogic hvl h3 h4'
        hcV' hstC hpre hmem eq heq
  have hwf : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames →
      ∃ proofs : List KExpr, List.Forall₂ (fun st P =>
        P.looseBVarsBounded 0 = true ∧ P.hasFvar = false ∧ Decl.noLetExpr P = true ∧
          P.allLevelParamsDefined [] = true ∧
          IxVM.Refinement.Binding.OpRefine.CertObs Ec t (RoleVal.groupValLimit g) env₁ (.role r) val st P)
        (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)) proofs :=
    fun hmem =>
      certObs_of_validateRole ht hS hH hval hopR ha hcEc hblobEc hgood hUp.envInv.storeInv.store
        hinfo hlv0 hlogic hvl h3 h4' hcV' hstC hpre hcertRef hmem
  have hdefnRun : DeclDefnRunJ rulesJ env₁ ⟨.role r, [], ty⟩ val .opaque
      ⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩ :=
    IxVM.Refinement.Binding.OpRefine.opChecked_declDefnRunJ_of_obs_core hopR hpre hUp.scopedCoreFacts
      hfront hsh hstruct hwf .opaque
  have hreads : Reads t (Rs (g + 1)) a (.defnInfo ⟨.role r, [], ty₀⟩ val₀ .opaque) := by
    refine ⟨c, hcR', ?_⟩
    rw [hinfo]
    show InLogic c ∧ ∃ ty value,
      (exprReader t (fun x => (Rs (g + 1)).blobs.get? x) c id (soloSelf t a)).read d.typ = .ok ty ∧
      (exprReader t (fun x => (Rs (g + 1)).blobs.get? x) c id (soloSelf t a)).read d.value =
        .ok value ∧
      DefnShape d.kind ⟨keyOf t a, List.range d.lvls.toNat, ty⟩ value
        (.defnInfo ⟨.role r, [], ty₀⟩ val₀ .opaque)
    refine ⟨hlogic, ty₀, val₀, by rw [hblobsR']; exact hty, by rw [hblobsR']; exact hvl, ?_⟩
    have hkeya' : keyOf t a = Ix.Kernel.Key.role r := hkeya
    rw [hkind, hrange, hkeya']
    exact ⟨.opaque, rfl⟩
  exact ordinaryOpRoleStep_of_bindingRun hrun
    ⟨ty, val, ty, val, ty₀, val₀, .opaque, hdefnRun, hannT, hannV, hreads, ⟨c, d, hcR', hinfo⟩⟩

/-! ## Section 8: `Decl.UniformPrefixInv` preservation for op and axiom role steps -/

/-- Preserves `Decl.UniformPrefixInv.{u}` across an operation role-unit step (`r ∈ ordinaryOpRoles`),
combining `Decl.UniformPrefixInv.cons_value` with `LoadedReads.reloadsAs_defn_cons`. -/
theorem uniformPrefixInv_of_opRoleStep {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {Ec : Ixon.Env} {env₁ : Env .anon} {r : Ix.Kernel.Role} {a : _root_.Address}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (h6 : 6 ≤ g) (hg80 : g < 80) (hgrp : roleGroup g = [r])
    (hop : r ∈ ordinaryOpRoles) (ha : t.addressOf? r = some a)
    (hEc : Typing.RecordsFor (Rs (g + 1)) Ec)
    (hst : Typing.StepStore calls t E₀ Ec)
    (hUp : Decl.UniformPrefixInv.{u} Ec t (some (RoleVal.groupValLimit g)) env₁)
    (hpre : RoleOps.WfPrefix env₁ (.role r))
    (hstored : ∀ c, recordOf E₀ a = some c → Decl.UsedRefsStored t env₁ c)
    (hcertRef : ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm x : _root_.Address),
      (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
      Typing.UsedRef E₀ thm x → x ≠ a →
      (Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x ∨
        ∃ (cx : Ixon.Constant) (r' : Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
          recordOf E₀ x = some cx ∧ (∀ ms, cx.info ≠ .muts ms) ∧ InLogic cx ∧
          (∀ cb, recordOf E₀ (Ix.Cert.ownerOf x cx) = some cb → InLogic cb) ∧
          r'.addr = x ∧ r'.c = cx) →
      ∃ ci, env₁.find? (Core.keyOf t x) = some ci) :
    ∃ (ty val : Expr .anon),
      env₁.find? (.role r) = none ∧
      Decl.DeclNonAux (.defnDecl ⟨.role r, [], ty⟩ val .opaque) ∧
      DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
        (.defnDecl ⟨.role r, [], ty⟩ val .opaque)
        ⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩ ∧
      Decl.UniformPrefixInv.{u} Ec t (some (RoleVal.groupValLimit g))
        ⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩ := by
  have hopR : r ∈ RoleOps.opRoles := hop
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  have hrg : r ∈ roleGroup g := by rw [hgrp]; exact List.mem_singleton.mpr rfl
  have hkeya : Core.keyOf t a = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf htwf ha
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hval : RoleVal.ValidateRoleIn calls bAddr t g r := by
    have hmemG : r ∈ RoleVal.groupRoles g := by
      simpa [RoleVal.groupRoles, roleGroup] using hrg
    exact hrun.validated g hg80 r hmemG
  obtain ⟨hwrR, hn₀, hTS⟩ := op_facts_all_pr r hopR
  have hwr0 : RoleVal.roleWalksBound r = true := by
    rw [← Claim.walkedRole_eq_roleWalksBound]; exact hwrR
  obtain ⟨hrecR', hblobsR'⟩ := ordinaryGroupStore'_succ_eq_pr hrun h6
    (Or.inl (OrdinaryGroupReach.root hrg (Or.inl hwr0) ha))
  obtain ⟨T₀, hT⟩ := Option.isSome_iff_exists.mp hTS
  have hk2 : RoleVal.roleSpecKindNat r = 2 := (specKind_two_iff_pr r).mpr hopR
  -- Extract record, safety, level count, and OpTyShape via validate_role
  obtain ⟨c, d, hcE, hinfo, hkind, hsafety, hlv0, hpin⟩ :
      ∃ (c : Ixon.Constant) (d : Ixon.Definition),
        recordOf E₀ a = some c ∧ c.info = .defn d ∧ d.kind = .defn ∧ d.safety = .safe ∧
        d.lvls.toNat = 0 ∧
        ∀ (ty₀ val₀ : KExpr),
          (exprReader t (fun x => Ec.blobs.get? x) c id (soloSelf t a)).read d.typ = .ok ty₀ →
          (exprReader t (fun x => Ec.blobs.get? x) c id (soloSelf t a)).read d.value = .ok val₀ →
          ty₀.looseBVarsBounded 0 = true → ty₀.allLevelParamsDefined [] = true →
          val₀.looseBVarsBounded 0 = true → val₀.allLevelParamsDefined [] = true →
          ∀ ty, Annotates ty ty₀ → RoleOps.OpTyShape (.role r) ty := by
    obtain ⟨h, h', x_rc, x_tbl, res, cs, hrc, htbl, ev, hsubV⟩ := hval
    have htblR : Core.TableRep t h x_tbl := htbl.toTableRep
    cases Obs.«KernelRoles::validate_role».obs ev with
    | n2 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs236
        ev14 ev47 ld41 ev80 ev100 heq109 ev124 ev238 hc279 =>
      have hsub45 : ∀ cl ∈ cs45, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc279]; simp [hm])
      have hsub236 : ∀ cl ∈ cs236, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc279]; simp [hm])
      obtain ⟨ext_ba, a', ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htblR ev14
      have ea : a' = a := Option.some.inj (had.symm.trans ha)
      subst ea
      have ext_m111 : Heap.Extends m2 m111 :=
        ev47.heap_extends.trans (ev80.heap_extends.trans
          (ev100.heap_extends.trans ev124.heap_extends))
      match Obs.«KernelRoles::validate_op».obs ev238 with
      | .other (heq575 := hbad) .. => exact (zero_ne_one (Aiur.Value.field.inj hbad)).elim
      | .Defn (m2 := rawHeap) (m200 := m200) (cs12 := csLd) (x_ty := x_ty)
          (x_safety := x_safety) (ev14 := rawLoad) (hv114 := hci) (sg207 := sg)
          (ev242 := evT) (ev221 := evP) (hc544 := hca) .. =>
        have hsubLd : ∀ cl ∈ csLd, cl ∈ calls := fun cl hm => hsub236 cl (by rw [hca]; simp [hm])
        obtain ⟨-, rawBytes, c, hsz, hh, hblk, hde, hdeE, hrep, -⟩ :=
          Claim.load_verified_constant_de (Core.BaseSeams.addr_mono ext_m111 ha_m2) rawLoad
        obtain ⟨iv, _, _, _, _, hmk, hiv, -⟩ := hrep
        have hargs := (Aiur.Value.construct.inj hmk).2.2
        injection hargs with hiv_eq
        rw [← hiv_eq] at hiv
        obtain ⟨d, hinfo⟩ := claimInfo_defn_pr hiv
        have hcE : recordOf E₀ a' = some c := by
          rw [← hblk]
          exact Claim.recordOf_hashed hS hH (Claim.hashed_mono hsubLd hh) hsz hde hdeE
        obtain ⟨b, hbr, hba⟩ := ha_m2
        subst hba
        have hrecA : Ix.Cert.recordAt E₀ (ixAddr b) = some c := by
          rw [← hS.recordOf_eq_recordAt]; exact hcE
        obtain ⟨raw', c', hh', ha', hex', hres⟩ := Ingress.get_ci_trace_spec hbr ev47
        have hcc : c' = c := hS.record_eq hrecA (Core.hashed_mono hsub45 hh') ha' hex'
        rw [hcc] at hres
        unfold Ingress.GetCITraceResult at hres
        rw [hinfo] at hres
        obtain ⟨blobs, tree, v, hhp, built, hld, htr⟩ := hres
        have hv31 : v = v31 := Except.ok.inj (hld.symm.trans ld41)
        obtain ⟨hnlvls, tyPtr, valPtr, hintV, hvsh, -, -⟩ := htr.toRaw
        have hci' := hci
        rw [← hv31, hvsh] at hci'
        have hkind : d.kind = .defn := by
          cases hk : d.kind with
          | defn => rfl
          | opaq => simp [Ingress.defnValShape, hk, Core.kciEnum] at hci'
          | thm => simp [Ingress.defnValShape, hk, Core.kciEnum] at hci'
        have hsh : Ingress.defnValShape d tyPtr valPtr hintV = .construct Core.kciEnum "Defn"
            [.field (d.lvls.toNat : F), tyPtr, valPtr, Ingress.repDefSafetyVal d.safety, hintV] := by
          simp [Ingress.defnValShape, hkind]
        rw [hsh] at hci'
        have hfl := (Aiur.Value.construct.inj hci').2.2
        simp only [List.cons.injEq] at hfl
        obtain ⟨-, hxty, -, hxsafe, -⟩ := hfl
        have ext_sg : Heap.Extends rawHeap m200 := by
          cases sg with
          | Safe _ _ he _ => rw [he]
          | other _ hbad _ _ _ => exact absurd (Aiur.Value.field.inj hbad) zero_ne_one
        have hsafety : d.safety = .safe := by
          cases sg with
          | Safe hs _ _ _ =>
            rw [← hxsafe] at hs
            cases hds : d.safety with
            | safe => rfl
            | unsaf => rw [hds] at hs; simp [Ingress.repDefSafetyVal] at hs
            | part => rw [hds] at hs; simp [Ingress.repDefSafetyVal] at hs
          | other _ hbad _ _ _ => exact absurd (Aiur.Value.field.inj hbad) zero_ne_one
        have ev80' := ev80
        rw [← hv31, hvsh, hsh] at ev80'
        obtain ⟨e67, -⟩ := const_num_lvls_fields_pr ev80'
        obtain ⟨e68, -, hlt8⟩ := role_levels_spec_pr hn₀ ev100
        have hlv0 : d.lvls.toNat = 0 := by
          have hf' : ((d.lvls.toNat : Nat) : F) = ((0 : Nat) : F) :=
            Aiur.Value.field.inj (e67.symm.trans (heq109.trans e68))
          have hv' := congrArg ZMod.val hf'
          rw [Core.RolesAux.val_natCast (by omega),
            Core.RolesAux.val_natCast (by omega)] at hv'
          exact hv'
        have hlogic : InLogic c := by
          unfold InLogic; rw [hinfo]; show Ix.Kernel.Reader.safetyDecline d = none
          unfold Ix.Kernel.Reader.safetyDecline; rw [hkind, hsafety]; rfl
        have hcR' : recordOf (Rs (g + 1)) (ixAddr b) = some c := hrecR'.trans hcE
        have hcEc : recordOf Ec (ixAddr b) = some c :=
          (Typing.recordOf_eq_recordAt_of_decoded hEc.1 _).trans (hEc.2.1 _ c hcR')
        refine ⟨c, d, hcE, hinfo, hkind, hsafety, hlv0, ?_⟩
        intro ty₀ val₀ hty hvalR hlbbT hdefT hlbbV hdefV ty hann
        have hgE : Core.Good ⟨Ec, env₁, t, none⟩ cs45 := (hst.good env₁ none).sub hsub45
        have hdefT' : ty₀.allLevelParamsDefined (List.range d.lvls.toNat) = true := by
          rw [hlv0]; exact hdefT
        have hdefV' : val₀.allLevelParamsDefined (List.range d.lvls.toNat) = true := by
          rw [hlv0]; exact hdefV
        obtain ⟨tyP, valP, tyPtrP, valPtrP, hintP, -, -, hannP, -, hldP, htmP⟩ :=
          get_ci_defn_canon_exact_pr ht hgE.1 hbr ev47 hcEc hinfo hlogic hty hvalR hlbbT
            hdefT' hlbbV hdefV'
        have hvv : Ingress.defnValShape d tyPtrP valPtrP hintP = v :=
          Except.ok.inj (hldP.symm.trans hld)
        have hshP : Ingress.defnValShape d tyPtrP valPtrP hintP = .construct Core.kciEnum "Defn"
            [.field (d.lvls.toNat : F), tyPtrP, valPtrP, Ingress.repDefSafetyVal d.safety, hintP] := by
          simp [Ingress.defnValShape, hkind]
        have htyF : tyPtrP = x_ty := by
          have e := hshP.symm.trans (hvv.trans (hvsh.trans hsh))
          have e2 := (Aiur.Value.construct.inj e).2.2
          simp only [List.cons.injEq] at e2
          exact e2.2.1.trans hxty
        rw [htyF] at htmP
        have ext32_200 : Heap.Extends m32 m200 :=
          (ev80.heap_extends.trans (ev100.heap_extends.trans ev124.heap_extends)).trans
            (rawLoad.heap_extends.trans ext_sg)
        have htbl200 : Core.TableRep t m200 x_tbl :=
          htblR.mono (ext_ba.trans (ev47.heap_extends.trans ext32_200))
        have hpinE : tyP.erasePw = T₀.erasePw :=
          typePinned_erasePw_pr htwf hT htbl200 (htmP.mono ext32_200) evT evP
        exact opTyShape_of_pinned_pr hopR hT ((annotates_erasePw_eq_pr hann hannP).trans hpinE)
    | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
    | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
      obtain ⟨hsk_f, -⟩ := RoleVal.role_spec_kind_spec ev124
      rw [hk2] at hsk_f
      exact absurd (Aiur.Value.field.inj hsk_f) (by decide)
  have hlogic : InLogic c := by
    unfold InLogic; rw [hinfo]; show Ix.Kernel.Reader.safetyDecline d = none
    unfold Ix.Kernel.Reader.safetyDecline; rw [hkind, hsafety]; rfl
  have hcR' : recordOf (Rs (g + 1)) a = some c := hrecR'.trans hcE
  have hcEc : recordOf Ec a = some c :=
    (Typing.recordOf_eq_recordAt_of_decoded hEc.1 a).trans (hEc.2.1 a c hcR')
  have hwr : RoleVal.roleWalksBound r = true := by
    rw [← Claim.walkedRole_eq_roleWalksBound]; exact hwrR
  obtain ⟨a₂, recs, ha₂, hcl, hmem⟩ := RoleVal.ValidateRoleIn.lim_walks hval (Or.inl hwr)
  have e₂ : a₂ = a := Option.some.inj (ha₂.symm.trans ha)
  rw [e₂] at hmem
  obtain ⟨ra, hra, hraA⟩ := List.mem_map.mp hmem
  have hraE : recordOf E₀ a = some ra.c := by
    have h1 := Claim.recordOf_hashed hS hH ra.hhashed ra.hsz ra.hde ra.hdeExact
    rw [ra.hblake, hraA] at h1
    exact h1
  have hrac : ra.c = c := Option.some.inj (hraE.symm.trans hcE)
  have hchk : Claim.CheckedLimAt calls bAddr t a (some (RoleVal.groupValLimit g)) := by
    rcases ra.hchecked with ⟨ms, hms, -⟩ | hc
    · rw [hrac, hinfo] at hms; cases hms
    · rw [← hraA]; exact hc
  have hrecA : Ix.Cert.recordAt E₀ a = some c := by
    rw [← hS.recordOf_eq_recordAt]; exact hcE
  have hstC : Decl.UsedRefsStored t env₁ c := hstored c hcE
  obtain ⟨ty₀, val₀, ty, val, hty, hvl, h1, h2, h3, h4, hcT, hcV, hannT, hannV, hcheck⟩ :=
    checkedLimAt_defn_canon_pr ht hrun.bounded hS hrecA hinfo hlogic hkind hchk Ec hstC
  have hrange : List.range d.lvls.toNat = [] := by rw [hlv0]; rfl
  have hgood : Core.Good ⟨Ec, env₁, t, none⟩ calls := hst.good env₁ none
  have hfront : RoleOps.OpFront env₁ ty val ty val :=
    IxVM.Refinement.Binding.OpRefine.opFront_of_checkedLim_core (k := Ix.Kernel.Key.role r)
      (ty₀ := ty₀) (val₀ := val₀) (ty := ty) (val := val) (hn := .opaque) hUp.scopedCoreFacts
      (hcheck .opaque) hgood
      (by simp only [LoadedReads.defnDecl, hkind, hrange, hkeya])
      (by simp only [LoadedReads.defnDecl, hkind, hrange, hkeya])
  have hblobEc : ∀ x b, E₀.blobs.get? x = some b → Ec.blobs.get? x = some b :=
    fun x b hx => hEc.2.2.1 x b (by rw [hblobsR']; exact hx)
  have h2' : ty₀.allLevelParamsDefined [] = true := by rw [hrange] at h2; exact h2
  have h4' : val₀.allLevelParamsDefined [] = true := by rw [hrange] at h4; exact h4
  have hsh : RoleOps.OpTyShape (.role r) ty :=
    hpin ty₀ val₀ (ReaderReads.exprReader_mono hblobEc hty)
      (ReaderReads.exprReader_mono hblobEc hvl) h1 h2' h3 h4' ty hannT
  have hcV' : LoadedReads.canonAnn c [] (0 + 1) d.value val₀ = some val := by
    rw [hrange] at hcV; exact hcV
  have hstruct : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames →
      ∀ eq ∈ Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey),
        IxVM.Refinement.Binding.OpRefine.EqObs Ec t (RoleVal.groupValLimit g) env₁ (.role r) val eq :=
    fun hmem eq heq =>
      eqObs_of_validateRole ht hval hopR ha hcEc hblobEc hgood hinfo hlv0 hlogic hvl h3 h4'
        hcV' hstC hpre hmem eq heq
  have hwf : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames →
      ∃ proofs : List KExpr, List.Forall₂ (fun st P =>
        P.looseBVarsBounded 0 = true ∧ P.hasFvar = false ∧ Decl.noLetExpr P = true ∧
          P.allLevelParamsDefined [] = true ∧
          IxVM.Refinement.Binding.OpRefine.CertObs Ec t (RoleVal.groupValLimit g) env₁ (.role r) val st P)
        (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)) proofs :=
    fun hmem =>
      certObs_of_validateRole ht hS hH hval hopR ha hcEc hblobEc hgood hUp.envInv.storeInv.store
        hinfo hlv0 hlogic hvl h3 h4' hcV' hstC hpre hcertRef hmem
  have hdefnRun : DeclDefnRunJ rulesJ env₁ ⟨.role r, [], ty⟩ val .opaque
      ⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩ :=
    IxVM.Refinement.Binding.OpRefine.opChecked_declDefnRunJ_of_obs_core hopR hpre hUp.scopedCoreFacts
      hfront hsh hstruct hwf .opaque
  have hrun' : DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
      (.defnDecl ⟨.role r, [], ty⟩ val .opaque)
      ⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩ :=
    declDefnRunJ_self_of_annot hdefnRun
  have hfresh : env₁.find? (.role r) = none := by
    obtain ⟨_, _, hcv, _, _, _, _⟩ := hdefnRun
    cases hf : env₁.find? (.role r) with
    | none => rfl
    | some ci =>
      have hnone := hcv.1
      rw [hf] at hnone; cases hnone
  have hreads : Reads t (Rs (g + 1)) a (.defnInfo ⟨.role r, [], ty₀⟩ val₀ .opaque) := by
    refine ⟨c, hcR', ?_⟩
    rw [hinfo]
    show InLogic c ∧ ∃ ty value,
      (exprReader t (fun x => (Rs (g + 1)).blobs.get? x) c id (soloSelf t a)).read d.typ = .ok ty ∧
      (exprReader t (fun x => (Rs (g + 1)).blobs.get? x) c id (soloSelf t a)).read d.value =
        .ok value ∧
      DefnShape d.kind ⟨keyOf t a, List.range d.lvls.toNat, ty⟩ value
        (.defnInfo ⟨.role r, [], ty₀⟩ val₀ .opaque)
    refine ⟨hlogic, ty₀, val₀, by rw [hblobsR']; exact hty, by rw [hblobsR']; exact hvl, ?_⟩
    have hkeya' : keyOf t a = Ix.Kernel.Key.role r := hkeya
    rw [hkind, hrange, hkeya']
    exact ⟨.opaque, rfl⟩
  obtain ⟨hrT, hrV⟩ := reads_value_refsIn_nonAux (Or.inl ⟨_, _, _, rfl⟩) hreads
  have hna : Decl.DeclNonAux (.defnDecl ⟨.role r, [], ty⟩ val .opaque) := by
    refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
    rw [List.mem_singleton.mp hci]
    exact ⟨(fun _ _ he => nomatch he), annotates_refsIn hannT hrT, annotates_refsIn hannV hrV⟩
  have hrl := LoadedReads.reloadsAs_defn_cons (E := E₀) (E' := Ec) (env := env₁) ht hcEc hinfo
    hlogic hblobEc hty hvl h1 h2 h3 h4 hstC
    (LoadedReads.canonDefn_eq (key := keyOf t a) (hn := .opaque) hcT hcV)
  have hkeya' : keyOf t a = Ix.Kernel.Key.role r := hkeya
  rw [hkind, hrange, hkeya'] at hrl
  have hnt : ∀ T : KKey, (Ix.Kernel.Key.role r : KKey) ≠ Ix.Kernel.projTableName T := fun T => by
    rw [← hkeya]; exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t a)
  have hUp' : Decl.UniformPrefixInv.{u} Ec t (some (RoleVal.groupValLimit g))
      ⟨(.defnInfo ⟨.role r, [], ty⟩ val .opaque) :: env₁.consts⟩ :=
    hUp.cons_value (a₀ := a) hkeya.symm hfresh hnt
      (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
      (fun _ h => nomatch h) hna hrun' hrl
  exact ⟨ty, val, hfresh, hna, hrun', hUp'⟩

/-- Preserves `Decl.UniformPrefixInv.{u}` across a fresh standard-axiom role-unit step
(`r ∈ standardAxioms`, `env₁.find? (.role r) = none`), combining
`Decl.UniformPrefixInv.cons_value` with `Ingress.RawConvExpr.cells_of_twin`. -/
theorem uniformPrefixInv_of_axiomRoleStep {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {env₁ : Env .anon} {r : Ix.Kernel.Role} {a : _root_.Address}
    {Ec : Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (h6 : 6 ≤ g) (hg80 : g < 80) (hgrp : roleGroup g = [r])
    (hstd : r ∈ standardAxioms) (ha : t.addressOf? r = some a)
    (hEc : Typing.RecordsFor (Rs (g + 1)) Ec)
    (hst : Typing.StepStore calls t E₀ Ec)
    (hUp : Decl.UniformPrefixInv.{u} Ec t (some (RoleVal.groupValLimit g)) env₁)
    (hshapes : IxVM.Refinement.Binding.Shapes (· < g) env₁)
    (hneeds : ∀ r' ∈ stdAxiomNeeds r, (env₁.find? (.role r')).isSome = true)
    (hfresh : env₁.find? (.role r) = none) :
    ∃ (lps : List LevelParam) (ty : Expr .anon),
      Decl.DeclNonAux (.axiomDecl ⟨.role r, lps, ty⟩) ∧
      DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
        (.axiomDecl ⟨.role r, lps, ty⟩)
        ⟨(.axiomInfo ⟨.role r, lps, ty⟩) :: env₁.consts⟩ ∧
      Decl.UniformPrefixInv.{u} Ec t (some (RoleVal.groupValLimit g))
        ⟨(.axiomInfo ⟨.role r, lps, ty⟩) :: env₁.consts⟩ := by
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have htwf : t.wf = true := by unfold RoleTable.wf; rw [ht]; rfl
  have hrg : r ∈ roleGroup g := by rw [hgrp]; exact List.mem_singleton.mpr rfl
  have hgr : Ix.SpecDigest.groupOf r = g := IxVM.Refinement.Binding.OpInstall.groupOf_of_mem_roleGroup hrg
  have hkeya : Core.keyOf t a = Ix.Kernel.Key.role r := Core.keyOf_of_addressOf htwf ha
  have hval : RoleVal.ValidateRoleIn calls bAddr t g r := by
    have hmemG : r ∈ RoleVal.groupRoles g := by
      simpa [RoleVal.groupRoles, roleGroup] using hrg
    exact hrun.validated g hg80 r hmemG
  obtain ⟨hrecR', hblobsR'⟩ := ordinaryGroupStore'_succ_eq_pr hrun h6
    (Or.inr (Or.inr ⟨r, hrg, hstd, ha⟩))
  obtain ⟨hres, hinert, hnS, hTS⟩ := std_misc_pr r hstd
  obtain ⟨n₀, hn₀⟩ := Option.isSome_iff_exists.mp hnS
  obtain ⟨T₀, hT⟩ := Option.isSome_iff_exists.mp hTS
  obtain ⟨a', raw0, c, ax, had', hsz, hh, hblk, hde, hdeE, hinfo, hsafe⟩ :=
    RoleVal.ValidateRoleIn.axiom_record hval ((RoleVal.specKind_three_iff r).mpr hstd)
  have ea : a = a' := Option.some.inj (ha.symm.trans had')
  subst ea
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hcE : recordOf E₀ a = some c := by
    rw [← hblk]
    exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
  have hcR' : recordOf (Rs (g + 1)) a = some c := hrecR'.trans hcE
  have hlogic : InLogic c := by unfold InLogic; rw [hinfo]; exact hsafe
  have hcEc : recordOf Ec a = some c :=
    (Typing.recordOf_eq_recordAt_of_decoded hEc.1 a).trans (hEc.2.1 a c hcR')
  obtain ⟨h, h', x_rc, x_tbl, res, cs, hrc, htbl, ev, hsubV⟩ := hval
  have htblR : Core.TableRep t h x_tbl := htbl.toTableRep
  cases Obs.«KernelRoles::validate_role».obs ev with
  | n3 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs288
      ev14 ev47 ld41 ev80 ev100 heq109 ev124 ev290 hc323 =>
    have hsub45 : ∀ cl ∈ cs45, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc323]; simp [hm])
    have hsub288 : ∀ cl ∈ cs288, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc323]; simp [hm])
    obtain ⟨ext_ba, a'', ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htblR ev14
    have ea'' : a = a'' := Option.some.inj (ha.symm.trans had)
    subst ea''
    obtain ⟨b, hbr, hba⟩ := ha_m2
    have hbound45 : Bounded cs45 := RomBound.bounded_mono hrun.bounded hsub45
    obtain ⟨-, bytes, E_ld, hhash, hblake, hloadedLd, hL1⟩ :=
      Ingress.get_ci_loadedRecords_spec hbound45 hbr ev47
    have hrecA : Ix.Cert.recordAt E₀ (ixAddr b) = some c := by
      rw [← hS.recordOf_eq_recordAt, hba]; exact hcE
    obtain ⟨-, -, v, hld, hraw⟩ :=
      LoadedReads.loadedRecords_record hS hsub45 hhash hblake hL1 hrecA
    have hvv31 : v = v31 := Except.ok.inj (hld.symm.trans ld41)
    unfold Ingress.RawCIRep at hraw
    rw [hinfo] at hraw
    obtain ⟨blobs, hbt, hrawV⟩ := hraw
    have hblobR : ∀ x bs, (x, bs) ∈ blobs → (Rs (g + 1)).blobs.get? x = some bs :=
      fun x bs hm => by
        rw [hblobsR']
        exact hS.blob_of_table hloadedLd hsub45 hbt x bs hm
    obtain ⟨ty₀, hty, hreads, -⟩ :=
      LoadedReads.axio_reading ht (store := recordOf (Rs (g + 1)))
        (blob := fun x => (Rs (g + 1)).blobs.get? x) hcR' hinfo hlogic
        (by have e : keyOf t a = .role r := hkeya; rw [e]; exact hinert)
        hblobR hrawV
    obtain ⟨hnl, tyPtr, hvV, rawT⟩ := hrawV
    match Obs.«KernelRoles::validate_standard_axiom».obs ev290 with
    | .run (m60 := b60) (m97 := b97) (cs107 := cs_es) (m128 := b128) (m164 := b164)
        (hv15 := hci) (ev72 := e72) (hm136 := hm) (ev109 := e109) (ev174 := e174)
        (ev153 := e153) (hc388 := hca) .. =>
      have hcia := (Aiur.Value.construct.inj (hvV.symm.trans (hvv31.trans hci))).2.2
      injection hcia with hnlE hcia2
      injection hcia2 with htyE hcia3
      subst hnlE
      rw [← htyE] at e72 e109 e153 hca
      have hsubW : (⟨"KernelCheck::validate_expr_well_scoped",
          [tyPtr, .field 0, .field (ax.lvls.toNat : F)], m111⟩ : Call F) ∈ calls :=
        hsub288 _ (by rw [hca]; simp)
      have hsubES : ∀ cl ∈ cs_es, cl ∈ calls := fun cl hm' =>
        hsub288 cl (by rw [hca]; simp [hm'])
      have ext32 : Heap.Extends m32 m111 :=
        ev80.heap_extends.trans (ev100.heap_extends.trans ev124.heap_extends)
      have ext60 : Heap.Extends m32 b60 := ext32.trans e72.heap_extends
      have ext128 : Heap.Extends m32 b128 := by
        rw [hm]; exact ext60.trans (Heap.Extends.snoc b60 _)
      have ext97 : Heap.Extends m32 b97 := ext128.trans e109.heap_extends
      have ext164 : Heap.Extends m32 b164 := ext97.trans e174.heap_extends
      have hhm32 : Heap.Extends h m32 := ext_ba.trans ev47.heap_extends
      obtain ⟨-, hlbb, hdef⟩ :=
        Assembly.validate_expr_well_scoped_spec hrun.bounded hnl rawT ext32 hty e72 hsubW
      have hgE : Core.Good ⟨Ec, env₁, t, none⟩ cs45 := (hst.good env₁ none).sub hsub45
      have htyEc : (exprReader t (fun x => Ec.blobs.get? x) c id
          (fun _ => none)).read ax.typ = .ok ty₀ :=
        ReaderReads.exprReader_mono (fun x b' h₁ => hEc.2.2.1 x b' h₁) hty
      obtain ⟨ty', tyPtrV, blobsV, hcanon, hann, ⟨uV, hldV⟩, -, rtyV, htm⟩ :=
        get_ci_axio_canon_raw_pr ht hgE.1 hbr ev47 (by rw [hba]; exact hcEc) hinfo htyEc
          hlbb hdef
      have hvvl := (Aiur.Value.construct.inj ((Except.ok.inj (hldV.symm.trans ld41)).trans
        (hvv31.symm.trans hvV))).2.2
      injection hvvl with hvh hvvl2
      injection hvvl2 with hptr hvt
      rw [hptr] at rtyV htm
      have htbl97 : Core.TableRep t b97 x_tbl := htblR.mono (hhm32.trans ext97)
      have hpinE : ty'.erasePw = T₀.erasePw :=
        typePinned_erasePw_pr htwf hT htbl97 (htm.mono ext97) e174 e153
      have ev80' := ev80
      rw [← hvv31, hvV] at ev80'
      obtain ⟨e67, -⟩ := const_num_lvls_fields_pr ev80'
      obtain ⟨e68, -, hlt8⟩ := role_levels_spec_pr hn₀ ev100
      have hnn : ax.lvls.toNat = n₀ := by
        have hf' : ((ax.lvls.toNat : Nat) : F) = ((n₀ : Nat) : F) :=
          Aiur.Value.field.inj (e67.symm.trans (heq109.trans e68))
        have hv' := congrArg ZMod.val hf'
        rw [Core.RolesAux.val_natCast (by omega),
          Core.RolesAux.val_natCast (by omega)] at hv'
        exact hv'
      have hpin : ConstantVal.matchesPin
          ⟨.role r, List.range ax.lvls.toNat, ty'⟩ (stdAxiomPin_pr r) = true := by
        rw [hnn]
        exact stdAxiom_matchesPin_pr hstd hT hn₀ hpinE
      obtain ⟨v12, m15, cs23, ev25, heq48, -, -, -⟩ :=
        Obs.«KernelRoles::assert_type_pinned».obs e153
      subst heq48
      obtain ⟨-, T, hTrep, -⟩ := IxVM.Refinement.Binding.roleTypeRenders t r T₀ hT htwf htbl97 e174
      have hcells : ∀ x, Core.AddrIn m32 tyPtr x →
          ∃ ci, env₁.find? (Core.keyOf t (ixAddr x)) = some ci := by
        intro x hin
        have h2 := IxVM.Refinement.Binding.kexpr_struct_eq_cells ((htm.mono ext164) 0 (fun _ => .sort .zero))
          (hTrep 0 (fun _ => .sort .zero)) ev25 x (IxVM.Refinement.Binding.AddrIn.mono' ext164 hin)
        obtain ⟨r', hr', hP⟩ := IxVM.Refinement.Binding.roleType_cells hT htwf htbl97 e174 x h2
        have hstdNamed : T₀.constsResolveBy (stdAxiomNamed_pr r) = true := by
          have h1 := List.all_eq_true.mp std_named_all_pr r hstd
          rw [hT] at h1; exact h1
        have hn := hP (stdAxiomNamed_pr r) hstdNamed
        unfold stdAxiomNamed_pr at hn
        obtain ⟨r'', hr'', he⟩ := List.any_eq_true.mp hn
        have he' : r' = r'' := Ix.Kernel.Key.role.inj (of_decide_eq_true he)
        subst he'
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hneeds r' hr'')
        rw [Core.keyOf_of_addressOf htwf hr']
        exact ⟨ci, hci⟩
      let cx : Core.ScopedCtx := Core.Ctx.stored ⟨Ec, env₁, t, some (RoleVal.groupValLimit g)⟩
      obtain ⟨hef, hlf⟩ := hUp.scopedCoreFacts
      have htmC : Core.TmC cx.κ b128 ty' tyPtr :=
        (Typing.TmCExact.rekey (htm.mono ext128)
          (fun x hin => by
            obtain ⟨ci, hci⟩ := hcells x
              (IxVM.Refinement.Binding.TmExact.addrIn_back (htm 0 (fun _ => .sort .zero)) ext128 x hin)
            exact Core.Ctx.stored_key_of_find
              (c := ⟨Ec, env₁, t, some (RoleVal.groupValLimit g)⟩) hci)
          (fun x hp _ => by
            obtain ⟨ci, hci⟩ := hcells x
              (IxVM.Refinement.Binding.TmExact.addrIn_back (htm 0 (fun _ => .sort .zero)) ext128 x hp.addrIn)
            exact Core.Ctx.stagedOver_projPermitted_of_find
              (c := ⟨Ec, env₁, t, some (RoleVal.groupValLimit g)⟩) (pre := env₁) hci)).toTmC
      have hrc128 : Core.RCRep t (some (RoleVal.groupValLimit g)) b128 x_rc :=
        Claim.RCFullRep.toRCRep (hrc.mono (hhm32.trans ext128))
      have htys : Core.TypesRep cx.κ (fun _ => .sort .zero) b128 0
          (.ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») b60.length) := by
        rw [hm]; exact Decl.typesRep_alloc_nil cx.κ (fun _ => .sort .zero) b60
      have hgood_c : Core.Good cx.toCtx calls := hst.good env₁ (some (RoleVal.groupValLimit g))
      obtain ⟨stype, uu, -, hinf, hred, -, -⟩ :=
        Decl.scoped_core_ensure_sort (c := cx) hrc128 htys (Decl.ghostScoped_zero _) hef hlf
          (Core.CoreGood.ofRaw (hgood_c.sub hsubES) (fun _ _ => trivial)) e109
          (htmC 0 (fun _ => .sort .zero))
      have hnfv₀ : ty₀.hasFvar = false := Assembly.memberReader_read_noFvar hty
      have hnfv' : ty'.hasFvar = false := Decl.annotates_hasFvar_false hann hnfv₀
      have hdef' : ty'.allLevelParamsDefined (List.range ax.lvls.toNat) = true :=
        Decl.validate_expr_well_scoped_spec hnl ((htm.mono ext32) 0 (fun _ => .sort .zero)) e72
      have hnoprj : (Ix.Kernel.Key.role r : KKey).isProjFnShape = false := by
        rw [← hkeya]
        exact Decl.isProjFnShape_of_isBaseKey (Decl.isBaseKey_keyOf t a)
      have hcv : ConstantValRunJ rulesJ env₁ ⟨.role r, List.range ax.lvls.toNat, ty₀⟩ ty' :=
        ⟨by show (env₁.find? (Ix.Kernel.Key.role r)).isNone = true; rw [hfresh]; rfl, hres,
          hnoprj, Decl.levelParam_nodup_of_nodup List.nodup_range, hlbb, hnfv₀,
          Decl.annot_of_annotates hann hnfv₀ hlbb 0, hdef',
          Decl.infer_constsResolve hinf hef.store hnfv', stype, uu, hinf, hred⟩
      have hstdok : stdAxiomOk env₁ ⟨.role r, List.range ax.lvls.toNat, ty'⟩ = true := by
        obtain ⟨hio, hno⟩ := std_order_pr
        have hcases : r = .propext ∨ r = .choice := by
          simp only [standardAxioms, List.mem_cons, List.not_mem_nil, or_false] at hstd
          exact hstd
        rcases hcases with rfl | rfl
        · have hp : ConstantVal.matchesPin ⟨.role .propext, List.range ax.lvls.toNat, ty'⟩
              Ix.Kernel.propextA = true := by simpa [stdAxiomPin_pr] using hpin
          exact hshapes.iff (show Ix.SpecDigest.groupOf .iff < g by rw [← hgr]; exact hio)
            _ rfl hp
        · have hp : ConstantVal.matchesPin ⟨.role .choice, List.range ax.lvls.toNat, ty'⟩
              Ix.Kernel.choiceA = true := by simpa [stdAxiomPin_pr] using hpin
          exact hshapes.nonempty
            (show Ix.SpecDigest.groupOf .nonempty < g by rw [← hgr]; exact hno) _ rfl hp
      have hrun' : DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
          (.axiomDecl ⟨.role r, List.range ax.lvls.toNat, ty'⟩)
          ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩ :=
        Or.inr ⟨ty', constantValRunJ_self_of_annot hcv, Or.inl ⟨hstdok, rfl⟩⟩
      have hreads' : Reads t (Rs (g + 1)) a (.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty₀⟩) := by
        have hkeya' : keyOf t a = Ix.Kernel.Key.role r := hkeya
        rw [hkeya'] at hreads; exact hreads
      obtain ⟨hrT, _⟩ := reads_value_refsIn_nonAux (Or.inr (Or.inr ⟨_, rfl⟩)) hreads'
      have hna : Decl.DeclNonAux (.axiomDecl ⟨.role r, List.range ax.lvls.toNat, ty'⟩) := by
        unfold Decl.DeclNonAux
        simp only [IxVM.Consistency.installs]
        split
        · simp
        · refine ⟨fun ci hci => ?_, List.nodup_singleton _⟩
          rw [List.mem_singleton.mp hci]
          exact ⟨(fun _ _ he => nomatch he), annotates_refsIn hann hrT, trivial⟩
      have hnt : ∀ T : KKey, (Ix.Kernel.Key.role r : KKey) ≠ Ix.Kernel.projTableName T := fun T => by
        rw [← hkeya]; exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t a)
      have hext : Ix.Kernel.EnvExt env₁
          ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩ :=
        Ix.Kernel.EnvExt.cons hfresh (fun _ => hnt _)
      have hreload : Decl.ReloadsAs Ec t
          ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩
          (.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) := by
        intro addr ptr h₁ h₁' cs₁ a₁ ev₁ hgood₁ ha₁ hkey₁
        have hk : keyOf t (ixAddr a₁) = keyOf t a := hkey₁.trans hkeya.symm
        have hka : ixAddr a₁ = a := Assembly.keyOf_injective ht hk
        have hrecE : recordOf Ec (ixAddr a₁) = some c := by rw [hka]; exact hcEc
        obtain ⟨ty'', tyPtr'', blobs'', hcanon'', -, ⟨u'', hld''⟩, hnl'', rty'', htm''⟩ :=
          get_ci_axio_canon_raw_pr ht hgood₁.1 ha₁ ev₁ hrecE hinfo htyEc hlbb hdef
        have ety : ty'' = ty' := Option.some.inj (hcanon''.symm.trans hcanon)
        rw [ety] at htm''
        have hvr : Decl.ValRepExact (Core.keyOf t) h₁' (.field (ax.lvls.toNat : F)) tyPtr''
            (⟨.role r, List.range ax.lvls.toNat, ty'⟩ : ConstantVal .anon) := by
          have hlen : ax.lvls.toNat = (List.range ax.lvls.toNat).length := by simp
          exact ⟨congrArg (fun m : Nat => Aiur.Value.field (m : F)) hlen, by simpa using hnl'',
            by simp, by rw [Decl.posOf_range]; exact htm''⟩
        refine ⟨_, hld'', .axio (Core.ValRep.rekey hvr.toValRep (fun x hin => ?_) (fun x hp _ => ?_))⟩
        · obtain ⟨y, hy, hxy⟩ := IxVM.Refinement.Binding.RawConvExpr.cells_of_twin rty'' rtyV x hin
          obtain ⟨ci, hci⟩ := hcells y hy
          rw [hxy] at hci
          exact Core.Ctx.stored_key_of_find
            (c := ⟨Ec, ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩, t, none⟩)
            (hext.find hci)
        · obtain ⟨y, hy, hxy⟩ := IxVM.Refinement.Binding.RawConvExpr.cells_of_twin rty'' rtyV x hp.addrIn
          obtain ⟨ci, hci⟩ := hcells y hy
          rw [hxy] at hci
          exact Core.Ctx.stagedOver_projPermitted_of_find
            (c := ⟨Ec, ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩, t, none⟩)
            (pre := ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩)
            (hext.find hci)
      have hUp' : Decl.UniformPrefixInv.{u} Ec t (some (RoleVal.groupValLimit g))
          ⟨(.axiomInfo ⟨.role r, List.range ax.lvls.toNat, ty'⟩) :: env₁.consts⟩ :=
        hUp.cons_value (a₀ := a) hkeya.symm hfresh hnt
          (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
          (fun _ h => nomatch h) hna hrun' hreload
      exact ⟨List.range ax.lvls.toNat, ty', hna, hrun', hUp'⟩
  | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
    obtain ⟨hsk_f, -⟩ := RoleVal.role_spec_kind_spec ev124
    rw [(RoleVal.specKind_three_iff r).mpr hstd] at hsk_f
    exact absurd (Aiur.Value.field.inj hsk_f) (by decide)

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.annot_self_of_annot [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.valueConst_declRunJ_to_blockRoute [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryPlainKindSteps_typing [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryPlainUnitStep_group [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryOpRoleStep_of_bindingRun [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryAxiomRoleStep_of_bindingRun [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryAxiomRoleStep_of_uniformPrefix [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryAxiomRoleStep_of_bnd [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryOpRoleStep_of_uniformPrefix [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformPrefixInv_of_opRoleStep [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformPrefixInv_of_axiomRoleStep [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
