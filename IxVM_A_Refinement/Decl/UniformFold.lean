import IxCK.Kernel.Verify.Inductives.CheckDeclInv
import IxCK.Kernel.Model.Inductives.OpsRules
import IxCK.Kernel.Verify.Cached.StoredSound
import IxCK.Kernel.Model.StoreRecShapeU
import IxCK.Kernel.Model.FoldUJ
import IxCK.Kernel.Model.Inductives.NativeFam
import IxCK.Kernel.Semantics.Inductives.DeclBlockJRoute
import IxCK.Kernel.Verify.Inductives.BlockFastRulesJRun
import IxCK.Kernel.Verify.Cached.SilentRef
import IxCK.Kernel.Verify.BlockFast
import IxCK.Kernel.Verify.InductivesFast
import IxVM_A_Refinement.Decl.DeclsGlue
import IxCK.Kernel.Audit.Axioms

/-! # The uniform installer's model and store obligations

The model covers all installed inductives, including those that occur in
constructor parameter instantiations of later blocks. The only entries the
installer can add outside the declared names are projection tables.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace IxVM.Refinement.Decl.Uniform

open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics
open IxVM.Consistency (isModelAux claimedEnv)

universe u

variable {V : Type u} [SetTheory V] {env next : Env .anon}
  {block : List (ConstantInfo .anon)} {nP : Nat}

def Clean (env : Env .anon) : Prop :=
  ∀ ci ∈ env.consts, isModelAux ci = false

theorem Clean.claimed (h : Clean env) : claimedEnv env = env := by
  unfold claimedEnv
  rw [List.filter_eq_self.mpr (fun ci hci => by simp [h ci hci])]

theorem Clean.noModel (h : Clean env) (k : Key .anon) : ¬ HasModel env k := by
  rintro ⟨cv, v, hint, lookup⟩
  have keep := h _ (Semantics.Env.find?_mem lookup)
  unfold isModelAux at keep
  rw [Semantics.Env.find?_name lookup] at keep
  cases keep

theorem Clean.strong (h : Clean env) (tables : TableBodies env) : StrongEnvProps env := by
  refine ⟨tables, fun n tbl hf => .inl ?_⟩
  obtain ⟨cv, hc, -⟩ := tables n tbl hf
  have keep := h _ (Semantics.Env.find?_mem hc)
  unfold isModelAux at keep
  rw [Semantics.Env.find?_name hc] at keep
  intro b s eq
  rw [eq] at keep
  cases keep

private theorem clean_of_name {ci : ConstantInfo .anon} (hn : NonAuxKey ci.name) :
    isModelAux ci = false := by
  unfold isModelAux
  cases eq : ci.name with
  | aux base slot => exact absurd eq (hn base slot)
  | _ => rfl

private theorem tables_clean {q : BlockShape .anon} :
    ∀ {l : List (MemberShape .anon × List (ConstantVal .anon × Nat) × List (List Level) × Level)}
      {X X₂ : Env .anon}, checkBlockTables (m := CheckM .anon) q l X = .ok X₂ → Clean X → Clean X₂
  | [], X, X₂, h, hX => by
    simp only [checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ hX
  | (ms, ctorsA, sortss, s) :: rest, X, X₂, h, hX => by
    unfold checkBlockTables at h
    obtain ⟨X', hX', h⟩ := exceptBind_ok h
    apply tables_clean h
    split at hX'
    · split at hX'
      · obtain ⟨bodies, -, -, -, -, rfl⟩ := checkStructProjTable_inv hX'
        intro ci hc
        rcases List.mem_cons.mp hc with rfl | old
        · exact IxVM.Consistency.isModelAux_projInfo _
        · exact hX ci old
      · obtain rfl := Except.ok.inj hX'
        exact hX
    · obtain rfl := Except.ok.inj hX'
      exact hX

theorem Clean.install (h : Clean env) (names : ∀ ci ∈ block, NonAuxKey ci.name)
    (step : BlockRouteJ rulesJ env block nP next) : Clean next := by
  obtain ⟨p₀, parts, -, -, ops, -, -, -, -, -, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms,
    kinds, nfs, pos, st, isorts, out, out', hInd, hp, hCtors, -, -, -, -, -, -, -, hSt, -, hTbl, -⟩ := step
  obtain ⟨rfl, ⟨s, ss, eq⟩, formerNames, -⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨ctorNames, -⟩ := blockCtorsRunJ_freshAt hCtors
  obtain ⟨AI, hAI, hAIm⟩ := consBlockInds_added p₁ isRec cvTas 0
  obtain ⟨AC, hAC, hACm⟩ := consBlockCtors_added p.nP ctorsAs
  obtain ⟨AR, hAR, hARm⟩ := consBlockRecsT_added
    (consBlockCtors p.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)).find?
    (·.constsResolve (consBlockCtors p.nP ctorsAs (consBlockInds p₁ isRec cvTas 0 env)))
    p.toBlockShape 0 out'
  apply tables_clean hTbl
  rw [hAR, hAC, hAI]
  intro ci hc
  rcases List.mem_append.mp hc with hr | hc
  · obtain ⟨o, ho, _, _, _, rfl⟩ := hARm ci hr
    obtain ⟨decl, mem, same⟩ := storedRecsRun_name_mem hSt o ho
    exact clean_of_name (show NonAuxKey o.1.name from same ▸ names decl mem)
  rcases List.mem_append.mp hc with hc' | hc
  · obtain ⟨cs, hcs, x, hx, rfl⟩ := hACm ci hc'
    have row := List.mem_map_of_mem (f := fun cs => cs.map (fun c => (c.1.name, c.2))) hcs
    rw [ctorNames] at row
    obtain ⟨mc, hmc, hrow⟩ := List.mem_map.mp row
    have item := List.mem_map_of_mem (f := fun c => (c.1.name, c.2)) hx
    rw [← hrow] at item
    obtain ⟨ctor, mem, he⟩ := List.mem_map.mp item
    have member := (List.of_mem_zip hmc).1
    rw [hp, eq] at member
    obtain ⟨decl, hdecl, same⟩ := blockParts?_ctor_mem parts mc.1 member ctor mem
    have key : decl.name = x.1.name := same.trans (congrArg Prod.fst he)
    exact clean_of_name (show NonAuxKey x.1.name from key ▸ names decl hdecl)
  rcases List.mem_append.mp hc with hi | old
  · obtain ⟨cv, hcv, _, rfl⟩ := hAIm ci hi
    have former := List.mem_map_of_mem (f := fun c => c.name) hcv
    rw [formerNames] at former
    obtain ⟨ms, hm, same⟩ := List.mem_map.mp former
    obtain ⟨caps, mem⟩ := blockParts?_member_mem parts ms hm
    have key : NonAuxKey ms.cvT.name := names _ mem
    exact clean_of_name (show NonAuxKey cv.name from same ▸ key)
  exact h ci old

/-- Model-free store invariants maintained alongside `EnvModelUT`: does not mention any
set-theoretic universe `V` or `[SetTheory V]`. -/
structure UniformStoreInv (env : Env .anon) : Prop where
  store : Ix.Kernel.Open.StoreInv env
  thmTyped : ThmTyped env
  recK : RecKU env
  kCap : KCapCtors env
  etaTowers : EtaTowers env
  tables : TableBodies env
  recShape : RecShape env
  clean : Clean env

theorem UniformStoreInv.empty : UniformStoreInv Env.empty :=
  ⟨.empty, .empty, .empty, .empty, .empty, .empty, .empty, fun _ h => nomatch h⟩

/-- Registry-carrying uniform model invariant: strengthens `EnvModelUT` by carrying a
registry `Reg` of `NativeFam` summaries whose semantic data (`NativeFamOk`) is maintained
at the same model `mp` alongside `ThmValOk`, `LfpCover mp []`, and `EtaFamiliesClosed`. -/
def EnvModelUTReg (V : Type u) [SetTheory V] (env : Env .anon)
    (Reg : NativeFam .anon → Prop) : Prop :=
  (∃ mp : EnvModelM V .verified env, ThmValOk mp ∧ LfpCover mp [] ∧
    ∀ f, Reg f → NativeFamOk mp f) ∧ EtaFamiliesClosed env

theorem EnvModelUTReg.empty : EnvModelUTReg V Env.empty (fun _ => False) :=
  ⟨⟨EnvModelM.empty V .verified, ThmValOk.empty _, lfpCover_empty, fun _ h => h.elim⟩,
    EtaFamiliesClosed.empty⟩

theorem EnvModelUTReg.toUT {Reg : NativeFam .anon → Prop} (h : EnvModelUTReg V env Reg) :
    EnvModelUT V .verified env :=
  let ⟨⟨mp, hT, hcov, _⟩, hE⟩ := h
  ⟨⟨mp, hT, hcov⟩, hE⟩

theorem EnvModelUTReg.ofUT_empty (h : EnvModelUT V .verified env) :
    EnvModelUTReg V env (fun _ => False) :=
  let ⟨⟨mp, hT, hcov⟩, hE⟩ := h
  ⟨⟨mp, hT, hcov, fun _ hf => hf.elim⟩, hE⟩

theorem EnvModelUTReg.mono {Reg Reg' : NativeFam .anon → Prop} (h : EnvModelUTReg V env Reg)
    (hsub : ∀ f, Reg' f → Reg f) : EnvModelUTReg V env Reg' :=
  let ⟨⟨mp, hT, hcov, hR⟩, hE⟩ := h
  ⟨⟨mp, hT, hcov, fun f hf => hR f (hsub f hf)⟩, hE⟩

/-- Per-declaration step over `rulesJ` (`BlockRouteJ rulesJ`) preserves `EnvModelUTReg`
with the same registry `Reg` via `ModelExt`. -/
theorem declStep_preservesUJ_reg {Reg : NativeFam .anon → Prop} {env env₂ : Env .anon}
    {d : Declaration .anon} (h : EnvModelUTReg V env Reg)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) :
    EnvModelUTReg V env₂ Reg := by
  obtain ⟨⟨mp, hT, hcov, hReg⟩, hE⟩ := h
  refine ⟨?_, declEtaStepRunJ (fun h' => blockRouteJ_etaClosed hE h') hE hrun⟩
  have hJ : JudgeSound rulesJ mp.base2 := judgeSound_rulesJ_of mp
  have hbits : AxiomBitsJ rulesJ env := axiomBits_rulesJ env
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨mp₂, hext, hc⟩ := harvestDefnJC mp hJ hrun
    exact ⟨mp₂, hT.of_ext hext, hc hcov, fun f hf => (hReg f hf).ext hext⟩
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, hvfr, rfl⟩ := hrun
    have hfresh := Option.isNone_iff_eq_none.mp hcv.1
    obtain ⟨A, mp₂, hac, hA⟩ := harvestThmJ mp hJ hcv hvfr
    obtain ⟨mp₃, hac₃, hc⟩ := coverA_cons (ex := []) (ex' := []) hfresh (fun _ h => h)
      (by intro _ _ h; exact nomatch h) ⟨mp₂, hac⟩
    have hext : ModelExt mp mp₃ := .step
      (c₀ := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ (rulesJ.thmValue value value')) (A := A)
      .refl hfresh (fun _ _ _ => ConsCrossAt.ofNtc (fun _ h => nomatch h))
      (by
        intro cv₂ v₂ heq
        injection heq with _ hv
        subst hv
        rw [rulesJ_thmValue]
        exact ⟨hvfr.2.2.2.2.1, hA⟩)
      hac₃
    exact ⟨mp₃, hT.of_ext hext, hc hcov, fun f hf => (hReg f hf).ext hext⟩
  | opaqueDecl cv value =>
    obtain ⟨mp₂, hext, hc⟩ := harvestOpaqueJC mp hJ hrun
    exact ⟨mp₂, hT.of_ext hext, hc hcov, fun f hf => (hReg f hf).ext hext⟩
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | hR
    · exact ⟨mp, hT, hcov, hReg⟩
    obtain ⟨type', hcv, hbranch⟩ := hR
    rcases hbranch with ⟨hok, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · obtain ⟨mp₂, hext, hc⟩ := axiomStdJC mp hJ hbits hcv hok
      exact ⟨mp₂, hT.of_ext hext, hc hcov, fun f hf => (hReg f hf).ext hext⟩
    · exact ⟨mp, hT, hcov, hReg⟩
  | basisDecl kind =>
    obtain ⟨mp₂, hext, hc⟩ := basisStepCover mp hrun
    exact ⟨mp₂, hT.of_ext hext, hc hcov, fun f hf => (hReg f hf).ext hext⟩
  | quotDecl k cv =>
    cases k
    case type =>
      obtain ⟨mp₂, hext, hc⟩ := basisStepCover mp hrun
      exact ⟨mp₂, hT.of_ext hext, hc hcov, fun f hf => (hReg f hf).ext hext⟩
    all_goals
      obtain rfl : env₂ = env := hrun
      exact ⟨mp, hT, hcov, hReg⟩
  | indDecl blk nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · obtain ⟨mp₂, hext, hc⟩ := basisStepCover mp hrun
      exact ⟨mp₂, hT.of_ext hext, hc hcov, fun f hf => (hReg f hf).ext hext⟩
    · obtain ⟨p₀, hp, hb⟩ := hrun
      obtain ⟨mp₂, hc, hext, -⟩ := blockStepJ_rules mp hE hp hb hcov
      exact ⟨mp₂, hT.of_ext (hext hT), hc, fun f hf => (hReg f hf).ext (hext hT)⟩

/-- Direct `BlockRouteJ rulesJ` preservation of `EnvModelUTReg` with the same registry `Reg`. -/
theorem blockRouteJ_preserves_envModelUTReg {Reg : NativeFam .anon → Prop}
    {env env₂ : Env .anon} {block : List (ConstantInfo .anon)} {nP : Nat}
    (h : EnvModelUTReg V env Reg) (step : BlockRouteJ rulesJ env block nP env₂) :
    EnvModelUTReg V env₂ Reg := by
  obtain ⟨⟨mp, hT, hcov, hReg⟩, hE⟩ := h
  obtain ⟨p₀, hp, hb⟩ := step
  obtain ⟨mp₂, hc, hext, hE₂⟩ := blockStepJ_rules mp hE hp hb hcov
  exact ⟨⟨mp₂, hT.of_ext (hext hT), hc, fun f hf => (hReg f hf).ext (hext hT)⟩, hE₂⟩

/-- Multi-declaration fold over `rulesJ` (`BlockRouteJ rulesJ`) preserves `EnvModelUTReg`. -/
theorem foldRulesU_reg {Reg : NativeFam .anon → Prop} {env env' : Env .anon}
    {ds : List (Declaration .anon)}
    (run : DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds env')
    (h : EnvModelUTReg V env Reg) : EnvModelUTReg V env' Reg := by
  induction run with
  | nil => exact h
  | cons hd _ ih => exact ih (declStep_preservesUJ_reg h hd)

/-- Coverage of prior inductives is needed when a new block specializes
external container constructors. The uniform K rule only requires the
verdict in the direction from a set bit to the store. -/
structure Inv (V : Type u) [SetTheory V] (env : Env .anon) : Prop where
  model : EnvModelUT V .verified env
  store : Ix.Kernel.Open.StoreInv env
  thmTyped : ThmTyped env
  recK : RecKU env
  kCap : KCapCtors env
  etaTowers : EtaTowers env
  tables : TableBodies env
  recShape : RecShape env
  clean : Clean env

/-- Registry-carrying uniform invariant: bundles `EnvModelUTReg V env Reg` with the
model-free store invariant `UniformStoreInv env`. -/
structure InvReg (V : Type u) [SetTheory V] (Reg : NativeFam .anon → Prop)
    (env : Env .anon) : Prop where
  model : EnvModelUTReg V env Reg
  storeInv : UniformStoreInv env

theorem InvReg.toInv {Reg : NativeFam .anon → Prop} (h : InvReg V Reg env) : Inv V env :=
  ⟨h.model.toUT, h.storeInv.store, h.storeInv.thmTyped, h.storeInv.recK, h.storeInv.kCap,
    h.storeInv.etaTowers, h.storeInv.tables, h.storeInv.recShape, h.storeInv.clean⟩

theorem InvReg.ofInv_empty (h : Inv V env) : InvReg V (fun _ => False) env :=
  ⟨EnvModelUTReg.ofUT_empty h.model,
    ⟨h.store, h.thmTyped, h.recK, h.kCap, h.etaTowers, h.tables, h.recShape, h.clean⟩⟩

theorem InvReg.empty : InvReg V (fun _ => False) Env.empty :=
  ⟨.empty, .empty⟩

theorem InvReg.mono {Reg Reg' : NativeFam .anon → Prop} (h : InvReg V Reg env)
    (hsub : ∀ f, Reg' f → Reg f) : InvReg V Reg' env :=
  ⟨h.model.mono hsub, h.storeInv⟩

theorem Inv.toStoreInv (h : Inv V env) : UniformStoreInv env :=
  ⟨h.store, h.thmTyped, h.recK, h.kCap, h.etaTowers, h.tables, h.recShape, h.clean⟩

theorem Inv.empty : Inv V Env.empty :=
  ⟨.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, fun _ h => nomatch h⟩

theorem Inv.strong (h : Inv V env) :
    EnvModelOk V .verified env ∧ StrongEnvProps env := by
  obtain ⟨⟨mp, -⟩, eta⟩ := h.model.toT
  exact ⟨⟨⟨mp⟩, eta⟩, h.clean.strong h.tables⟩

theorem InvReg.strong {Reg : NativeFam .anon → Prop} (h : InvReg V Reg env) :
    EnvModelOk V .verified env ∧ StrongEnvProps env :=
  h.toInv.strong

private theorem Clean.cons (h : Clean env) {ci : ConstantInfo .anon}
    (key : NonAuxKey ci.name) : Clean ⟨ci :: env.consts⟩ := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact clean_of_name key
  · exact h x old

private theorem Clean.basis (h : Clean env) {kind : BasisKind}
    (step : DeclBasisRun env kind next) : Clean next := by
  suffices ∀ (ds : List (ConstantInfo .anon)) (s t : Env .anon),
      (∀ ci ∈ ds, ConstantInfoNonAux ci) → Clean s → BasisInstallRun s ds t → Clean t from
    this _ _ _ (basisDeclsA_nonAux kind) h step.2
  intro ds
  induction ds with
  | nil =>
    intro s t _ hs eq
    change t = s at eq
    exact eq.symm ▸ hs
  | cons ci rest ih =>
    intro s t names hs run
    exact ih _ _ (fun x hx => names x (List.mem_cons_of_mem _ hx))
      (hs.cons (names ci List.mem_cons_self).1) run.2

private theorem Clean.step (h : Clean env) {d : Declaration .anon} (names : DeclNonAux d)
    (run : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d next) : Clean next := by
  cases d with
  | defnDecl cv body hint =>
    obtain ⟨_, _, _, _, rfl, -⟩ := run
    exact h.cons (names.1 (.defnInfo cv body hint) List.mem_cons_self).1
  | thmDecl cv body =>
    obtain ⟨_, _, _, _, _, rfl⟩ := run
    exact h.cons (names.1 (.thmInfo cv body) List.mem_cons_self).1
  | opaqueDecl cv body =>
    obtain ⟨_, _, _, _, rfl⟩ := run
    exact h.cons (names.1 (.axiomInfo cv) List.mem_cons_self).1
  | axiomDecl cv =>
    rcases run with ⟨-, rfl⟩ | ⟨ty, -, ⟨ok, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · exact h
    · apply h.cons
      change NonAuxKey cv.name
      unfold stdAxiomOk at ok
      split at ok
      · rename_i eq
        change cv.name = propextName at eq
        rw [eq]; exact fun _ _ e => nomatch e
      · split at ok
        · rename_i eq
          change cv.name = choiceName at eq
          rw [eq]; exact fun _ _ e => nomatch e
        · cases ok
    · exact h
  | basisDecl kind => exact h.basis run
  | quotDecl k _ =>
    simp only [DeclRunJ] at run
    split at run
    · exact h.basis run
    · subst run; exact h
  | indDecl blk n =>
    simp only [DeclRunJ] at run
    cases pin : basisPinHit blk with
    | some kind => rw [pin] at run; exact h.basis run
    | none =>
      rw [pin] at run
      refine h.install (fun ci hc => (names.1 ci ?_).1) run
      simpa only [IxVM.Consistency.installs, pin]

private theorem UniformStoreInv.advance (h : UniformStoreInv env) {d : Declaration .anon}
    (decl : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d next) (clean : Clean next) :
    UniformStoreInv next :=
  ⟨storeFoldRoutesU (.cons decl .nil) h.store,
    thmTyped_declRunJU h.thmTyped decl, recK_declRunJU h.kCap h.recK decl,
    kCapCtors_declRunJU h.kCap decl, etaTowers_declRunJU h.etaTowers decl,
    tableBodies_declRunJU h.tables decl, recShape_declRunJU h.store h.recShape decl, clean⟩

theorem UniformStoreInv.step (h : UniformStoreInv env) {d : Declaration .anon}
    (names : DeclNonAux d)
    (decl : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d next) : UniformStoreInv next :=
  h.advance decl (h.clean.step names decl)

theorem UniformStoreInv.install (h : UniformStoreInv env) (names : ∀ ci ∈ block, NonAuxKey ci.name)
    (unpinned : basisPinHit block = none)
    (step : BlockRouteJ rulesJ env block nP next) : UniformStoreInv next := by
  have decl : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env (.indDecl block nP) next := by
    simp only [DeclRunJ, unpinned]
    exact step
  exact h.advance decl (h.clean.install names step)

theorem UniformStoreInv.fold (h : UniformStoreInv env) {ds : List (Declaration .anon)}
    (names : ∀ d ∈ ds, DeclNonAux d)
    (run : DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds next) : UniformStoreInv next := by
  induction run with
  | nil => exact h
  | cons head _ ih =>
    exact ih (h.step (names _ List.mem_cons_self) head) (fun d hd => names d (List.mem_cons_of_mem _ hd))

private theorem Inv.advance (h : Inv V env) {d : Declaration .anon}
    (decl : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d next) (clean : Clean next) :
    Inv V next :=
  ⟨foldRulesU (.cons decl .nil) h.model,
    storeFoldRoutesU (.cons decl .nil) h.store,
    thmTyped_declRunJU h.thmTyped decl, recK_declRunJU h.kCap h.recK decl,
    kCapCtors_declRunJU h.kCap decl, etaTowers_declRunJU h.etaTowers decl,
    tableBodies_declRunJU h.tables decl, recShape_declRunJU h.store h.recShape decl, clean⟩

theorem Inv.step (h : Inv V env) {d : Declaration .anon} (names : DeclNonAux d)
    (decl : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d next) : Inv V next :=
  h.advance decl (h.clean.step names decl)

theorem Inv.install (h : Inv V env) (names : ∀ ci ∈ block, NonAuxKey ci.name)
    (unpinned : basisPinHit block = none)
    (step : BlockRouteJ rulesJ env block nP next) : Inv V next := by
  have decl : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env (.indDecl block nP) next := by
    simp only [DeclRunJ, unpinned]
    exact step
  exact h.advance decl (h.clean.install names step)

theorem Inv.fold (h : Inv V env) {ds : List (Declaration .anon)}
    (names : ∀ d ∈ ds, DeclNonAux d)
    (run : DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds next) : Inv V next := by
  induction run with
  | nil => exact h
  | cons head _ ih =>
    exact ih (h.step (names _ List.mem_cons_self) head) (fun d hd => names d (List.mem_cons_of_mem _ hd))

theorem InvReg.step {Reg : NativeFam .anon → Prop} (h : InvReg V Reg env)
    {d : Declaration .anon} (names : DeclNonAux d)
    (decl : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d next) : InvReg V Reg next :=
  ⟨declStep_preservesUJ_reg h.model decl, h.storeInv.step names decl⟩

theorem InvReg.install {Reg : NativeFam .anon → Prop} (h : InvReg V Reg env)
    (names : ∀ ci ∈ block, NonAuxKey ci.name)
    (unpinned : basisPinHit block = none)
    (step : BlockRouteJ rulesJ env block nP next) : InvReg V Reg next :=
  ⟨blockRouteJ_preserves_envModelUTReg h.model step, h.storeInv.install names unpinned step⟩

theorem InvReg.fold {Reg : NativeFam .anon → Prop} (h : InvReg V Reg env)
    {ds : List (Declaration .anon)} (names : ∀ d ∈ ds, DeclNonAux d)
    (run : DeclsRunJ rulesJ (BlockRouteJ rulesJ) env ds next) : InvReg V Reg next :=
  ⟨foldRulesU_reg run h.model, h.storeInv.fold names run⟩

/-- A first-order installer success gives the uniform derivation and keeps
the complete claimed store. No advice definitions or iota theorems are required. -/
theorem checkBlockFO_preserves (h : Inv V env) (names : ∀ ci ∈ block, NonAuxKey ci.name)
    (unpinned : basisPinHit block = none) {records : Option (BlockRecords .anon)} {natOps : Bool}
    {p : BlockParts .anon} (parts : blockParts? nP block = some p)
    (run : checkBlockFO records natOps env block p = .ok next) :
    BlockRouteJ rulesJ env block nP next ∧ Inv V next ∧ claimedEnv next = next ∧
      (∀ k, ¬ HasModel next k) ∧ Nonempty (Ix.Kernel.Model V (claimedEnv next)) := by
  rw [BlockFast.checkBlockFO_eq] at run
  have route : BlockRouteJ rulesJ env block nP next :=
    ⟨p, parts, checkBlock_fast_rulesJ
      (fastOpsPackNat_of_rulesPack natOps rulesPack_rulesJ fastCheckFuel false)
      h.store.storeClosed run⟩
  have inv := h.install names unpinned route
  refine ⟨route, inv, inv.clean.claimed, inv.clean.noModel, ?_⟩
  rw [inv.clean.claimed]
  exact IxVM.Consistency.model_of_envModelOk inv.strong.1


/-- A checked pinned or generated block keeps the same invariant. -/
theorem checkDeclU_preserves {records : Option (BlockRecords .anon)} {fuel : Nat}
    {ev : Evidences .anon} (h : Inv V env) (names : DeclNonAux (.indDecl block nP))
    (run : checkDeclU .verified (fueledOps .verified fuel) ev env (.indDecl block nP) records =
      .ok next) : Inv V next := by
  apply h.step names
  obtain ⟨_, _, cases⟩ := checkDeclU_indDecl_inv run
  simp only [DeclRunJ]
  rcases cases with ⟨kind, hit, hb⟩ | ⟨none, _, p, hp, hblk⟩
  · rw [hit]
    exact declBasisRunOf hb
  · rw [none]
    exact ⟨p, hp, declBlockRunJ_of_checkBlock (opsJudged_fueledOps_rulesJ rfl fuel) hblk⟩

/-- The route-specific obligations are the installed-record relation and
the uniform derivation. The environment invariant and its preservation
do not depend on a model-family witness. -/
theorem declsStrong
    {Checked : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F) →
      Env .anon → Declaration .anon → Prop}
    (step : ∀ calls env d, IxVM.Consistency.Bounded calls → Checked calls env d →
      DeclNonAux d ∧ ∃ next,
        IxVM.Consistency.InstallStep env d next ∧
        DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d next) :
    DeclsStrong.{u} Checked := by
  refine ⟨Inv, fun _ _ => .empty, fun _ _ _ h => h.strong, ?_⟩
  intro calls env d bounded checked
  obtain ⟨names, next, installed, run⟩ := step calls env d bounded checked
  exact ⟨next, installed, fun _ _ h => h.step names run⟩

theorem fold_model {ds : List (Declaration .anon)} (names : ∀ d ∈ ds, DeclNonAux d)
    (run : DeclsRunJ rulesJ (BlockRouteJ rulesJ) Env.empty ds next) :
    claimedEnv next = next ∧ (∀ k, ¬ HasModel next k) ∧
    ∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W next) := by
  have clean : Clean next := by
    have erase : ∀ {start stop ds}, Clean start → (∀ d ∈ ds, DeclNonAux d) →
        DeclsRunJ rulesJ (BlockRouteJ rulesJ) start ds stop → Clean stop := by
      intro start stop ds h ns r
      induction r with
      | nil => exact h
      | cons hd _ ih =>
        exact ih (h.step (ns _ List.mem_cons_self) hd)
          (fun d mem => ns d (List.mem_cons_of_mem _ mem))
    exact erase (start := Env.empty) (fun _ h => nomatch h) names run
  exact ⟨clean.claimed, clean.noModel, fun W _ =>
    IxVM.Consistency.model_of_envModelOk ((Inv.empty (V := W)).fold names run).strong.1⟩

end IxVM.Refinement.Decl.Uniform

#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.declStep_preservesUJ_reg [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.blockRouteJ_preserves_envModelUTReg [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.foldRulesU_reg [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.InvReg.step [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.InvReg.install [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.InvReg.fold [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.checkBlockFO_preserves [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.checkDeclU_preserves [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.declsStrong [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM.Refinement.Decl.Uniform.fold_model [propext, Classical.choice, Quot.sound]
