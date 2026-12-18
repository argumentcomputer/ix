import IxVM_A_Refinement.Decl.Common

/-!
# Base keys, `AuxRootSynced`, `DeclInvM`, and `NoNewProjForOld`

Pure key-hygiene and root-synchronization facts for the declaration fold:
* `isBaseKey`: whether a key is underived (`.id` or `.role`) rather than `.aux`;
* `AuxRootSynced env`: every stored key in `env` has its root `k.base` stored in `env`;
* `DeclInvM V env`: pairs `DeclInv V env` with `AuxRootSynced env`;
* `NoNewProjForOld env₁ env₂`, `envExt_cons_fresh`, `envExt_shared_prefix`: preservation of
  existing projection-table lookups across fresh and prefix-shared extensions.
-/

namespace IxVM.Refinement.Decl

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Refinement.Core
open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel (Env Key ConstantInfo EnvExt Derived auxKey Declaration BasisKind)

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

universe u

/-- Whether a key is an underived (`.id` or `.role`) key rather than `.aux`. -/
def isBaseKey : KKey → Bool
  | .aux _ _ => false
  | _ => true

theorem isBaseKey_keyOf (t : Ix.Kernel.RoleTable) (a : _root_.Address) :
    isBaseKey (keyOf t a) = true := by
  unfold keyOf
  cases t.bound.find? (·.2 == a) with
  | none => rfl
  | some p => cases p; rfl

theorem base_of_isBaseKey {k : KKey} (h : isBaseKey k = true) : k.base = k := by
  cases k with
  | id _ => rfl
  | role _ => rfl
  | aux _ _ => exact nomatch h

theorem isModelSuffix_of_isBaseKey {k : KKey} (h : isBaseKey k = true) :
    k.isModelSuffix = false := by
  cases k with
  | id _ => rfl
  | role _ => rfl
  | aux _ _ => exact nomatch h

theorem isProjFnShape_of_isBaseKey {k : KKey} (h : isBaseKey k = true) :
    k.isProjFnShape = false := by
  cases k with
  | id _ => rfl
  | role _ => rfl
  | aux _ _ => exact nomatch h

theorem ne_projTableName_of_isBaseKey {k T : KKey} (h : isBaseKey k = true) :
    k ≠ Ix.Kernel.projTableName T := by
  intro heq
  rw [heq] at h
  exact nomatch h

theorem ne_projTableName_auxKey_model (k T : KKey) :
    auxKey k .model ≠ Ix.Kernel.projTableName T :=
  Ix.Kernel.auxKey_ne_auxKey nofun

theorem ne_projTableName_auxKey_iota (k T : KKey) (j : Nat) :
    auxKey k (.iota j) ≠ Ix.Kernel.projTableName T :=
  Ix.Kernel.auxKey_ne_auxKey nofun

/-- Every stored key in `env` has its root `k.base` stored in `env`. -/
def AuxRootSynced (env : Env .anon) : Prop :=
  ∀ k : KKey, (env.find? k).isSome = true → (env.find? k.base).isSome = true

theorem AuxRootSynced.empty : AuxRootSynced Env.empty := by
  intro k hk
  simp [Env.find?, Env.empty] at hk

theorem AuxRootSynced.fresh_of_base_none {env : Env .anon} (h : AuxRootSynced env)
    {k : KKey} (hbase : env.find? k.base = none) :
    env.find? k = none := by
  cases hfk : env.find? k with
  | none => rfl
  | some ci =>
    have hs : (env.find? k.base).isSome = true := h k (by rw [hfk]; rfl)
    rw [hbase] at hs
    exact nomatch hs

theorem AuxRootSynced.fresh_auxKey {env : Env .anon} (h : AuxRootSynced env)
    {k : KKey} (hk : isBaseKey k = true) (hf : env.find? k = none) (d : Derived) :
    env.find? (auxKey k d) = none :=
  h.fresh_of_base_none (by show env.find? k.base = none; rw [base_of_isBaseKey hk]; exact hf)

theorem AuxRootSynced.fresh_auxKey2 {env : Env .anon} (h : AuxRootSynced env)
    {k : KKey} (hk : isBaseKey k = true) (hf : env.find? k = none) (d₁ d₂ : Derived) :
    env.find? (auxKey (auxKey k d₁) d₂) = none :=
  h.fresh_of_base_none (by show env.find? k.base = none; rw [base_of_isBaseKey hk]; exact hf)

theorem AuxRootSynced.fresh_projTable {env : Env .anon} (h : AuxRootSynced env)
    {T : KKey} (hT : isBaseKey T = true) (hf : env.find? T = none) :
    env.find? (Ix.Kernel.projTableName T) = none :=
  h.fresh_auxKey hT hf .projTable

theorem env_find?_isSome_of_mem {consts : List (ConstantInfo .anon)} {ci : ConstantInfo .anon}
    (hmem : ci ∈ consts) :
    (Env.find? ⟨consts⟩ ci.name).isSome = true := by
  cases hf : Env.find? ⟨consts⟩ ci.name with
  | some _ => rfl
  | none =>
    have hnone := List.find?_eq_none.mp hf ci hmem
    simp at hnone

theorem env_find?_isSome_of_mem_prefix {new tail : List (ConstantInfo .anon)}
    {ci : ConstantInfo .anon} (hmem : ci ∈ new) :
    (Env.find? ⟨new ++ tail⟩ ci.name).isSome = true :=
  env_find?_isSome_of_mem (List.mem_append_left tail hmem)

theorem env_find?_isSome_of_tail {new tail : List (ConstantInfo .anon)} {k : KKey}
    (h : (Env.find? ⟨tail⟩ k).isSome = true) :
    (Env.find? ⟨new ++ tail⟩ k).isSome = true := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h
  rw [← Ix.Kernel.Semantics.Env.find?_name hci]
  exact env_find?_isSome_of_mem (List.mem_append_right new (Ix.Kernel.Semantics.Env.find?_mem hci))

theorem AuxRootSynced.of_prepend {env : Env .anon} (h : AuxRootSynced env)
    {new : List (ConstantInfo .anon)}
    (hroots : ∀ ci ∈ new, (Env.find? ⟨new ++ env.consts⟩ ci.name.base).isSome = true) :
    AuxRootSynced ⟨new ++ env.consts⟩ := by
  intro k hk
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hk
  have hname : ci.name = k := Ix.Kernel.Semantics.Env.find?_name hci
  have hmem : ci ∈ new ++ env.consts := Ix.Kernel.Semantics.Env.find?_mem hci
  rcases List.mem_append.mp hmem with hnew | hold
  · rw [← hname]
    exact hroots ci hnew
  · have hk_old : (env.find? k).isSome = true := by
      rw [← hname]
      exact env_find?_isSome_of_mem hold
    exact env_find?_isSome_of_tail (h k hk_old)

theorem AuxRootSynced.cons_of_root_stored {env : Env .anon} (h : AuxRootSynced env)
    {c₀ : ConstantInfo .anon}
    (hroot : c₀.name.base = c₀.name ∨ (env.find? c₀.name.base).isSome = true) :
    AuxRootSynced ⟨c₀ :: env.consts⟩ := by
  refine h.of_prepend (new := [c₀]) ?_
  intro ci hci
  rw [List.mem_singleton.mp hci]
  rcases hroot with heq | hold
  · rw [heq]
    exact env_find?_isSome_of_mem_prefix (new := [c₀]) List.mem_cons_self
  · exact env_find?_isSome_of_tail (new := [c₀]) hold

/-- Extended declaration-fold invariant pairing `DeclInv` with `AuxRootSynced`. -/
structure DeclInvM (V : Type u) [Ix.Kernel.SetTheory V] (env : Env .anon) : Prop where
  inv : DeclInv V env
  auxSynced : AuxRootSynced env

theorem DeclInvM.empty (V : Type u) [Ix.Kernel.SetTheory V] :
    DeclInvM V Env.empty :=
  ⟨DeclInv.empty V, AuxRootSynced.empty⟩

theorem DeclInvM.toEnvModelOk {V : Type u} [Ix.Kernel.SetTheory V] {env : Env .anon}
    (h : DeclInvM V env) : EnvModelOk V .verified env :=
  h.inv.toEnvModelOk

/-- No projection table was added for any key already stored in `env₁`. -/
def NoNewProjForOld (env₁ env₂ : Env .anon) : Prop :=
  ∀ T : KKey, (env₁.find? T).isSome = true →
    env₂.find? (Ix.Kernel.projTableName T) = env₁.find? (Ix.Kernel.projTableName T)

theorem NoNewProjForOld.refl (env : Env .anon) : NoNewProjForOld env env :=
  fun _ _ => rfl

theorem NoNewProjForOld.trans {e₁ e₂ e₃ : Env .anon}
    (h₁₂ : NoNewProjForOld e₁ e₂) (h₂₃ : NoNewProjForOld e₂ e₃)
    (hfind : ∀ k, (e₁.find? k).isSome = true → (e₂.find? k).isSome = true) :
    NoNewProjForOld e₁ e₃ :=
  fun T hT => (h₂₃ T (hfind T hT)).trans (h₁₂ T hT)

theorem NoNewProjForOld.findProj?_eq {env₁ env₂ : Env .anon}
    (h : NoNewProjForOld env₁ env₂) {T : KKey} (hT : (env₁.find? T).isSome = true) (i : Nat) :
    env₂.findProj? T i = env₁.findProj? T i := by
  unfold Env.findProj?
  rw [h T hT]

theorem find?_prepend_nonProjTable {new tail : List (ConstantInfo .anon)}
    (hnpt : ∀ ci ∈ new, ∀ T, ci.name ≠ Ix.Kernel.projTableName T) (T : KKey) :
    Env.find? ⟨new ++ tail⟩ (Ix.Kernel.projTableName T) =
      Env.find? ⟨tail⟩ (Ix.Kernel.projTableName T) := by
  induction new with
  | nil => rfl
  | cons c rest ih =>
    change (⟨c :: (rest ++ tail)⟩ : Env .anon).find? (Ix.Kernel.projTableName T) = _
    rw [EnvExt.find?_cons_ne (hnpt c List.mem_cons_self T)]
    exact ih (fun ci hci => hnpt ci (List.mem_cons_of_mem c hci))

theorem NoNewProjForOld.prepend_nonProjTable {env : Env .anon} {new : List (ConstantInfo .anon)}
    (hnpt : ∀ ci ∈ new, ∀ T, ci.name ≠ Ix.Kernel.projTableName T) :
    NoNewProjForOld env ⟨new ++ env.consts⟩ :=
  fun T _ => find?_prepend_nonProjTable hnpt T

theorem envExt_cons_fresh {env : Env .anon} {c₀ : ConstantInfo .anon}
    (hfresh : env.find? c₀.name = none)
    (hnpt : ∀ T, c₀.name ≠ Ix.Kernel.projTableName T) :
    EnvExt env ⟨c₀ :: env.consts⟩ where
  find hf := Env.find?_cons_of_fresh hfresh hf
  tables {T _ _} _ := EnvExt.find?_cons_ne (hnpt T)

theorem envExt_shared_prefix {ms : List (ConstantInfo .anon)} {env₁ env₂ : Env .anon}
    (hext : EnvExt env₁ env₂)
    (hnpt : ∀ ci ∈ ms, ∀ T, ci.name ≠ Ix.Kernel.projTableName T)
    (hms_pt : ∀ ci ∈ ms,
      env₁.find? (Ix.Kernel.projTableName ci.name) = none ∧
      env₂.find? (Ix.Kernel.projTableName ci.name) = none) :
    EnvExt ⟨ms ++ env₁.consts⟩ ⟨ms ++ env₂.consts⟩ where
  find {k c} hf := by
    unfold Env.find? at hf ⊢
    rw [List.find?_append] at hf ⊢
    cases hm : ms.find? (fun x : ConstantInfo .anon => x.name == k) with
    | some cm =>
      rw [hm] at hf
      exact hf
    | none =>
      rw [hm] at hf
      exact hext.find hf
  tables {T cv caps} hf := by
    rw [find?_prepend_nonProjTable hnpt T, find?_prepend_nonProjTable hnpt T]
    unfold Env.find? at hf
    rw [List.find?_append] at hf
    cases hm : ms.find? (fun x : ConstantInfo .anon => x.name == T) with
    | some cm =>
      have hmem : cm ∈ ms := List.mem_of_find?_eq_some hm
      have hbeq : (cm.name == T) = true :=
        List.find?_some (p := fun x : ConstantInfo .anon => x.name == T) hm
      have hname : cm.name = T := eq_of_beq hbeq
      rw [← hname]
      obtain ⟨h1, h2⟩ := hms_pt cm hmem
      rw [h1, h2]
    | none =>
      rw [hm] at hf
      exact hext.tables hf

/-! ## Callee specs and clean install steps -/

/-- Callee specifications at an unrestricted context. -/
def CalleesSpec : Prop :=
  ∀ (c : Ctx), CoreFacts c →
    ∀ (f : Specs.Callees.Fn) (args : List (SourceValue F))
      (h : Heap F) (r : SourceValue F) (h' : Heap F) (calls : List (Call F)),
      ObsFn W f.name args h r h' calls → f.spec (ScopedCtx.unrestricted c) args h r h' calls

/-- Callee specifications at an actual selected-call context. -/
def ScopedCalleesSpec : Prop :=
  ∀ (c : ScopedCtx), ScopedCoreFacts c →
    ∀ (f : Specs.Callees.Fn) (args : List (SourceValue F))
      (h : Heap F) (r : SourceValue F) (h' : Heap F) (calls : List (Call F)),
      ObsFn W f.name args h r h' calls → f.spec c args h r h' calls

/-- `InstallStep` paired with `AuxRootSynced` preservation, `NoNewProjForOld`, and `isSome`
monotonicity. -/
structure CleanInstallStep (env : Env .anon) (d : Declaration .anon) (env₂ : Env .anon) : Prop where
  step : IxVM.Consistency.InstallStep env d env₂
  auxSynced : AuxRootSynced env → AuxRootSynced env₂
  noNewProj : NoNewProjForOld env env₂
  monoSome : ∀ k : KKey, (env.find? k).isSome = true → (env₂.find? k).isSome = true

theorem CleanInstallStep.empty {env : Env .anon} {d : Declaration .anon}
    (hempty : IxVM.Consistency.installs d = []) :
    CleanInstallStep env d env where
  step := installStep_empty hempty
  auxSynced h := h
  noNewProj := NoNewProjForOld.refl env
  monoSome _ hk := hk

theorem CleanInstallStep.of_baseList {env : Env .anon} {d : Declaration .anon}
    {new : List (ConstantInfo .anon)}
    (hstep : IxVM.Consistency.InstallStep env d ⟨new ++ env.consts⟩)
    (hbase : ∀ ci ∈ new, isBaseKey ci.name = true) :
    CleanInstallStep env d ⟨new ++ env.consts⟩ where
  step := hstep
  auxSynced h := h.of_prepend fun ci hci => by
    rw [base_of_isBaseKey (hbase ci hci)]
    exact env_find?_isSome_of_mem_prefix hci
  noNewProj := NoNewProjForOld.prepend_nonProjTable fun ci hci T =>
    ne_projTableName_of_isBaseKey (hbase ci hci)
  monoSome _ hk := env_find?_isSome_of_tail hk

theorem CleanInstallStep.single {env : Env .anon} {d : Declaration .anon}
    {ci ci₀ : ConstantInfo .anon}
    (hinst : IxVM.Consistency.installs d = [ci₀])
    (hstored : IxVM.Consistency.StoredAs ci ci₀)
    (hfresh : env.find? ci.name = none)
    (hbase : isBaseKey ci₀.name = true) :
    CleanInstallStep env d ⟨ci :: env.consts⟩ :=
  CleanInstallStep.of_baseList (new := [ci])
    (installStep_single hinst hstored hfresh)
    (fun c hc => by
      rw [List.mem_singleton.mp hc, hstored.name_eq]
      exact hbase)

theorem basis_declsA_isBaseKey (kind : BasisKind) :
    (kind.declsA (md := .anon)).all (fun ci => isBaseKey ci.name) = true := by
  cases kind <;> decide

/-! ## `noLetExpr` -/

/-- Whether an expression contains no syntactic `.letE` node. -/
def noLetExpr : KExpr → Bool
  | .bvar _ | .sort _ | .const _ _ | .lit _ => true
  | .fvar _ ty => noLetExpr ty
  | .app f a => noLetExpr f && noLetExpr a
  | .lam ty b _ | .forallE ty b _ => noLetExpr ty && noLetExpr b
  | .letE _ _ _ _ => false
  | .proj _ _ e => noLetExpr e

theorem noLetExpr_liftLooseBVars (n : Nat) :
    ∀ (e : KExpr) (c : Nat), noLetExpr (e.liftLooseBVars n c) = noLetExpr e
  | .bvar i, c => by simp only [Ix.Kernel.Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp only [Ix.Kernel.Expr.liftLooseBVars, noLetExpr,
      noLetExpr_liftLooseBVars n f c, noLetExpr_liftLooseBVars n a c]
  | .lam ty b _, c | .forallE ty b _, c => by
    simp only [Ix.Kernel.Expr.liftLooseBVars, noLetExpr,
      noLetExpr_liftLooseBVars n ty c, noLetExpr_liftLooseBVars n b (c + 1)]
  | .letE _ _ _ _, _ => rfl
  | .proj _ _ e, c => noLetExpr_liftLooseBVars n e c

theorem noLetExpr_instShift {v : KExpr} (hv : noLetExpr v = true)
    (k : Nat) {b : KExpr} (hb : noLetExpr b = true) :
    noLetExpr (instShift v k b) = true := by
  induction b generalizing k with
  | bvar _ =>
    simp only [instShift, Ix.Kernel.Expr.instantiate1Lift]
    split
    · rw [noLetExpr_liftLooseBVars]; exact hv
    · split <;> rfl
  | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ => exact hb
  | app _ _ ihf iha =>
    simp only [noLetExpr, Bool.and_eq_true] at hb
    simp only [instShift, Ix.Kernel.Expr.instantiate1Lift, noLetExpr, Bool.and_eq_true]
    exact ⟨ihf k hb.1, iha k hb.2⟩
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    simp only [noLetExpr, Bool.and_eq_true] at hb
    simp only [instShift, Ix.Kernel.Expr.instantiate1Lift, noLetExpr, Bool.and_eq_true]
    exact ⟨iht k hb.1, ihb (k + 1) hb.2⟩
  | letE _ _ _ _ => exact nomatch hb
  | proj _ _ _ ihe => exact ihe k hb

theorem noLetExpr_instantiateLevelParams (ks : List Ix.Kernel.LevelParam) (us : List KLevel) :
    ∀ e : KExpr, noLetExpr (e.instantiateLevelParams ks us) = noLetExpr e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ ty => noLetExpr_instantiateLevelParams ks us ty
  | .app f a => by
    simp only [Ix.Kernel.Expr.instantiateLevelParams, noLetExpr,
      noLetExpr_instantiateLevelParams ks us f, noLetExpr_instantiateLevelParams ks us a]
  | .lam ty b _ | .forallE ty b _ => by
    simp only [Ix.Kernel.Expr.instantiateLevelParams, noLetExpr,
      noLetExpr_instantiateLevelParams ks us ty, noLetExpr_instantiateLevelParams ks us b]
  | .letE _ _ _ _ => rfl
  | .proj _ _ e => noLetExpr_instantiateLevelParams ks us e

theorem TmExact.noLet {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {E : KExpr} {p : SourceValue F}
    (hΓ : ∀ j, j < d → noLetExpr (Γ j) = true)
    (rep : TmExact κ d Γ h k E p) :
    noLetExpr E = true := by
  induction rep with
  | bvarLocal => rfl
  | @bvarFree k₀ _ i _ _ hk hd =>
    exact hΓ (fvIdx d k₀ (ZMod.val i)) (by unfold fvIdx; omega)
  | sort | const | litNat | litStr => rfl
  | app _ _ _ ihf iha => simp only [noLetExpr, ihf, iha]; rfl
  | lam _ _ _ _ iht ihb => simp only [noLetExpr, iht, ihb]; rfl
  | forallE _ _ _ _ iht ihb => simp only [noLetExpr, iht, ihb]; rfl
  | letE _ _ _ _ _ ihv ihb => exact noLetExpr_instShift ihv 0 ihb
  | proj _ _ _ ihe => exact ihe

theorem TmCExact.noLet {κ : _root_.Address → KKey} {h : Heap F} {E : KExpr} {p : SourceValue F}
    (rep : TmCExact κ h E p) : noLetExpr E = true :=
  (rep 0 (fun _ => .sort .zero)).noLet (fun _ hlt => absurd hlt (Nat.not_lt_zero _))

theorem annotates_refl_of_noLetExpr {e : KExpr} (h : noLetExpr e = true) :
    IxVM.Consistency.Annotates e e := by
  induction e with
  | bvar _ => exact .bvar
  | sort _ => exact .sort
  | const _ _ => exact .const
  | lit _ => exact .lit
  | fvar _ _ ih => exact .fvar (ih h)
  | app _ _ ihf iha =>
    simp only [noLetExpr, Bool.and_eq_true] at h
    exact .app (ihf h.1) (iha h.2)
  | lam _ _ _ iht ihb =>
    simp only [noLetExpr, Bool.and_eq_true] at h
    exact .lam (iht h.1) (ihb h.2)
  | forallE _ _ _ iht ihb =>
    simp only [noLetExpr, Bool.and_eq_true] at h
    exact .forallE (iht h.1) (ihb h.2)
  | letE _ _ _ _ => exact nomatch h
  | proj _ _ _ ihe => exact .proj (ihe h)

theorem annot_refl_of_noLetExpr {e : KExpr} (hnl : noLetExpr e = true)
    (hf : e.hasFvar = false) (hb : e.looseBVarsBounded 0 = true) (d : Nat) :
    Ix.Kernel.Rules.Annot d e e :=
  annot_of_annotates (annotates_refl_of_noLetExpr hnl) hf hb d

end IxVM.Refinement.Decl
