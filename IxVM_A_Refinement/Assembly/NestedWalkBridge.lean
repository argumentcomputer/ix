import IxVM_A_Refinement.Decl.ModeledBlockPos
import IxVM_A_Refinement.Binding.FamilyFlatObs
import IxVM_A_Refinement.Subst.Steps
import IxVM_A_Refinement.Core.Open
import IxVM_A_Refinement.Core.Det
import IxVM_A.Obs.KernelModeled
import IxVM_A.Obs.KernelCheck

/-! # Pass-2 (`nested_walk`) to Pass-4 (`check_aux_members`) Bridge

Bridges the Pass-2 `KernelCheck::build_flat_originals` + `KernelModeled::nested_walk` observations
carried inside `ModeledBlockInfoOut.sub_obs` directly to the Pass-4 `check_aux_members_spec`
preconditions (`AuxDerivedEntryRep cS₁.κ nP (fun _ => .sort .zero)` + `cS₀.κ (ixAddr e.addr) ≠
unresolvedKey` + `ConstsAtLevels memberNames (lps.map .param)` on every auxiliary parameter term),
eliminating the external `hderived_spec` hypothesis of `modeled_block_pos_of_info_obs`:

1. **Section 1 (`ConstsAtLevels` algebra)**: derives `ConstsAtLevels` from `exprMemberFree`, from
   Gate G2 (`uNestCanonCrest` + `uNestOcc = false`), and shows preservation under `instantiate1`,
   `instantiateLevelParams`, `mkAppN`, and `uInstPisWith`.
2. **Section 2 (`Tm` transport & nested-walk sub-calls)**: `tm_map_key`, `tm_d_zero_to`,
   `collect_spine_zeta_tm`, `peel_n_foralls_zeta_tm`, `inst_ctor_params_tm`, `occ_params_lower_tm`,
   and `OccSeenTm` (bounding binder depth `d ≤ 2^39` via `ROMAddressesAtMost`).
3. **Section 3 (`nested_walk_bridge` & headline `modeled_block_pos_full_of_info_obs`)**: tracks
   `AuxDerivedEntryRep cS₁.κ nP (fun _ => .sort .zero)` and `AuxBridgeInv` through
   `build_flat_originals`, `add_block_members`, `occ_scan`, `occ_scan_list`, `ctors_scan`, and
   `nested_walk`, discharging Pass 4 unconditionally from `ModeledBlockInfoOut`. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IxVM.Refinement.Decl

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Core
open IxVM.Refinement.Core.Specs.Subst (NoIdx NoIdxF)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList repKLevel_heapMono₂)
open IxVM.Refinement.Binding.FamilyFlat (exprSize)
open IxVM.Refinement.Binding.FamilyRecon (exprSize_getAppFn_lt exprSize_getAppArgs_lt
  shapeOf exprSize_shapeOf shapeOf_liftLooseBVars shapeOf_instantiate1Lift
  build_param_lvls_range_spec)
open Ix.Kernel (Mode ConstantInfo ConstantVal Expr Level LevelParam BinderMeta
  IndCaps Env EnvExt Key openPisAtFvars)
open Ix.Kernel.Model.Uniform (exprMemberFree)

/-! ## Section 1: `ConstsAtLevels` Algebra -/

theorem constsAtLevels_of_exprMemberFree {md : Mode}
    {names : List (Key md)} {us : List Level} :
    ∀ {e : Expr md}, exprMemberFree names e = true → ConstsAtLevels names us e
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => trivial
  | .const c _, h => by
    intro hc
    simp only [exprMemberFree, Bool.not_eq_true'] at h
    have hc' := List.contains_iff_mem.mpr hc
    rw [h] at hc'; cases hc'
  | .app f a, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_exprMemberFree h.1, constsAtLevels_of_exprMemberFree h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_exprMemberFree h.1, constsAtLevels_of_exprMemberFree h.2⟩
  | .letE t v b _, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    exact ⟨constsAtLevels_of_exprMemberFree h.1.1, constsAtLevels_of_exprMemberFree h.1.2,
      constsAtLevels_of_exprMemberFree h.2⟩
  | .proj _ _ e, h => by
    simp only [exprMemberFree, Bool.and_eq_true] at h
    exact constsAtLevels_of_exprMemberFree (e := e) h.2

theorem exprMemberFree_instantiateLevelParams {md : Mode}
    {names : List (Key md)} {ks : List LevelParam} {vs : List Level} :
    ∀ {e : Expr md}, exprMemberFree names e = true →
      exprMemberFree names (e.instantiateLevelParams ks vs) = true
  | .bvar _, _ | .sort _, _ | .lit _, _ => rfl
  | .fvar _ _, _ => rfl
  | .const _ _, h => h
  | .app f a, h => by
    simp only [Expr.instantiateLevelParams, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_instantiateLevelParams h.1, exprMemberFree_instantiateLevelParams h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.instantiateLevelParams, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_instantiateLevelParams h.1, exprMemberFree_instantiateLevelParams h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.instantiateLevelParams, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprMemberFree_instantiateLevelParams h.1.1,
      exprMemberFree_instantiateLevelParams h.1.2⟩,
      exprMemberFree_instantiateLevelParams h.2⟩
  | .proj _ _ e, h => by
    simp only [Expr.instantiateLevelParams, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprMemberFree_instantiateLevelParams (e := e) h.2⟩

theorem constsAtLevels_instantiate1_gen {md : Mode} {names : List (Key md)} {us : List Level}
    {V : Expr md} (hV : ConstsAtLevels names us V) :
    ∀ {B : Expr md} {k : Nat},
      ConstsAtLevels names us B → ConstsAtLevels names us (B.instantiate1 V k)
  | .bvar i, k, _ => by
    unfold Expr.instantiate1
    split
    · exact hV
    · split <;> trivial
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => trivial
  | .const _ _, _, h => h
  | .app f a, k, h =>
    ⟨constsAtLevels_instantiate1_gen hV h.1, constsAtLevels_instantiate1_gen hV h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h =>
    ⟨constsAtLevels_instantiate1_gen hV h.1, constsAtLevels_instantiate1_gen hV h.2⟩
  | .letE t v b _, k, h =>
    ⟨constsAtLevels_instantiate1_gen hV h.1, constsAtLevels_instantiate1_gen hV h.2.1,
      constsAtLevels_instantiate1_gen hV h.2.2⟩
  | .proj _ _ e, k, h => constsAtLevels_instantiate1_gen hV (B := e) h

theorem constsAtLevels_of_mkAppN {md : Mode} {names : List (Key md)} {us : List Level} :
    ∀ {As : List (Expr md)} {H : Expr md},
      ConstsAtLevels names us (Expr.mkAppN H As) →
      ConstsAtLevels names us H ∧ ∀ a ∈ As, ConstsAtLevels names us a
  | [], _, h => ⟨h, fun _ hm => nomatch hm⟩
  | a :: As, H, h => by
    have ⟨hHa, hAs⟩ := constsAtLevels_of_mkAppN (As := As) (H := .app H a) h
    refine ⟨hHa.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hHa.2
    · exact hAs x hx'

private theorem constsAtLevels_getApp_split {md : Mode} {names : List (Key md)} {us : List Level} :
    ∀ {e : Expr md}, ConstsAtLevels names us e →
      ConstsAtLevels names us e.getAppFn ∧ ∀ a ∈ e.getAppArgs, ConstsAtLevels names us a
  | .app f a, h => by
    obtain ⟨hfn, hargs⟩ := constsAtLevels_getApp_split h.1
    refine ⟨hfn, fun x hx => ?_⟩
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact hargs x hx1
    · exact h.2
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h =>
    ⟨h, fun _ hm => nomatch hm⟩

private theorem constsAtLevels_of_uPhApp?_some {md : Mode} {names : List (Key md)}
    {us : List Level} {b : Nat} :
    ∀ {n : Nat} {e : Expr md} {c : Key md} {vs : List Level},
      uPhApp? b e n = some (c, vs) →
      (c ∈ names → vs = us) →
      ConstsAtLevels names us e
  | 0, e, c', vs', h, hvs => by
    cases e with
    | const c vs =>
      simp only [uPhApp?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hvs
    | _ => simp [uPhApp?] at h
  | n + 1, e, c', vs', h, hvs => by
    cases e with
    | app f a =>
      cases a with
      | fvar j _ =>
        simp only [uPhApp?] at h
        split at h
        · exact ⟨constsAtLevels_of_uPhApp?_some h hvs, trivial⟩
        · simp at h
      | _ => simp [uPhApp?] at h
    | _ => simp [uPhApp?] at h

private theorem constsAtLevels_of_uAppHole?_some {md : Mode}
    {names : List (Key md)} {us : List Level} {b n : Nat} {e r : Expr md}
    (hh : uAppHole? (uNestCanonSub names us n) b n e = some r) :
    ConstsAtLevels names us e := by
  unfold uAppHole? at hh
  cases hp : uPhApp? b e n with
  | none => rw [hp] at hh; exact nomatch hh
  | some p =>
    rw [hp, Option.bind_some] at hh
    unfold uNestCanonSub at hh
    split at hh
    · rename_i heq
      exact constsAtLevels_of_uPhApp?_some hp (fun _ => beq_iff_eq.mp heq)
    · exact nomatch hh

theorem constsAtLevels_of_uReplaceApps_uNestOcc {md : Mode}
    {names : List (Key md)} {us : List Level} {b n : Nat} :
    ∀ {e : Expr md},
      uNestOcc names 0 0 (uReplaceApps (uNestCanonSub names us n) b n e) = false →
      ConstsAtLevels names us e
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => trivial
  | .const c vs, h => by
    unfold uReplaceApps at h
    cases hh : uAppHole? (uNestCanonSub names us n) b n (.const c vs) with
    | some r => exact constsAtLevels_of_uAppHole?_some hh
    | none =>
      rw [hh, Option.getD_none] at h
      simp only [uNestOcc] at h
      intro hc
      have hc' := List.contains_iff_mem.mpr hc
      rw [h] at hc'; cases hc'
  | .app f a, h => by
    unfold uReplaceApps at h
    cases hh : uAppHole? (uNestCanonSub names us n) b n (.app f a) with
    | some r => exact constsAtLevels_of_uAppHole?_some hh
    | none =>
      rw [hh, Option.getD_none] at h
      simp only [uNestOcc, Bool.or_eq_false_iff] at h
      exact ⟨constsAtLevels_of_uReplaceApps_uNestOcc h.1,
        constsAtLevels_of_uReplaceApps_uNestOcc h.2⟩
  | .lam t bo _, h | .forallE t bo _, h => by
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at h
    exact ⟨constsAtLevels_of_uReplaceApps_uNestOcc h.1,
      constsAtLevels_of_uReplaceApps_uNestOcc h.2⟩
  | .letE t v bo _, h => by
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at h
    exact ⟨constsAtLevels_of_uReplaceApps_uNestOcc h.1.1,
      constsAtLevels_of_uReplaceApps_uNestOcc h.1.2,
      constsAtLevels_of_uReplaceApps_uNestOcc h.2⟩
  | .proj s i e, h => by
    simp only [uReplaceApps, uNestOcc, Bool.or_eq_false_iff] at h
    exact constsAtLevels_of_uReplaceApps_uNestOcc (e := e) h.2

theorem constsAtLevels_of_uNestCanonCrest {md : Mode}
    {names : List (Key md)} {us : List Level} {nP : Nat} {ty canon : Expr md}
    (hc : uNestCanonCrest names us nP ty = some canon)
    (ho : uNestOcc names 0 0 canon = false) :
    ∃ body, uInstPisWith (uNestPhs nP) ty = some body ∧ ConstsAtLevels names us body := by
  unfold uNestCanonCrest at hc
  simp only [Option.map_eq_some_iff] at hc
  obtain ⟨body, hu, rfl⟩ := hc
  exact ⟨body, hu, constsAtLevels_of_uReplaceApps_uNestOcc ho⟩

/-! ## Section 2: `Tm` Transport, Nesting Depth Bound, and Nested-Walk Sub-Calls -/

/-- Lift `Tm` across a keying extension `κ₀ → κ₁` preserving every resolved key. -/
theorem tm_map_key {κ₀ κ₁ : _root_.Address → KKey}
    (hkeep : ∀ a, κ₀ a ≠ unresolvedKey → κ₁ a = κ₀ a)
    {d : Nat} {Γ : Nat → KExpr} {h : Heap F} {k : Nat} {E : KExpr} {p : SourceValue F}
    (rep : Tm κ₀ d Γ h k E p) : Tm κ₁ d Γ h k E p := by
  induction rep with
  | bvarLocal cell hs hi => exact .bvarLocal cell hs hi
  | bvarFree cell hs hk hd => exact .bvarFree cell hs hk hd
  | sort cell rl hu => exact .sort cell rl hu
  | @const k' addr ap lsp a ls us res cell ra rls hus =>
    have heq : κ₁ (ixAddr a) = κ₀ (ixAddr a) := hkeep _ res.ne
    have : Resolved (κ₁ (ixAddr a)) := ⟨by rw [heq]; exact res.ne⟩
    rw [← heq]
    exact .const cell ra rls hus
  | app cell _ _ ihf iha => exact .app cell ihf iha
  | lam cell _ _ rl iht ihb => exact .lam cell iht ihb rl
  | forallE cell _ _ rl iht ihb => exact .forallE cell iht ihb rl
  | letE cell _ _ _ iht ihv ihb => exact .letE cell iht ihv ihb
  | litNat cell rl hc => exact .litNat cell rl hc
  | litStr cell rb hs => exact .litStr cell rb hs
  | @proj k' addr ap ep a i E' res perm cell ra _ ihe =>
    have heq : κ₁ (ixAddr a) = κ₀ (ixAddr a) := hkeep _ res.ne
    have : Resolved (κ₁ (ixAddr a)) := ⟨by rw [heq]; exact res.ne⟩
    have : ProjPermitted κ₁ (ixAddr a) := ProjPermitted.of_keep hkeep perm
    rw [← heq]
    exact .proj cell ra ihe

/-- A closed term at opening depth `0` is represented at any opening depth `d` and context `Γ'`. -/
theorem tm_d_zero_to {κ : _root_.Address → KKey} {Γ Γ' : Nat → KExpr} {h : Heap F}
    {d : Nat} {k : Nat} {E : KExpr} {p : SourceValue F}
    (rep : Tm κ 0 Γ h k E p) : Tm κ d Γ' h k E p := by
  induction rep with
  | bvarLocal cell hs hi => exact .bvarLocal cell hs hi
  | bvarFree _ _ _ hd => omega
  | sort cell rl hu => exact .sort cell rl hu
  | const cell ra rls hus => exact .const cell ra rls hus
  | app cell _ _ ihf iha => exact .app cell ihf iha
  | lam cell _ _ rl iht ihb => exact .lam cell iht ihb rl
  | forallE cell _ _ rl iht ihb => exact .forallE cell iht ihb rl
  | letE cell _ _ _ iht ihv ihb => exact .letE cell iht ihv ihb
  | litNat cell rl hc => exact .litNat cell rl hc
  | litStr cell rb hs => exact .litStr cell rb hs
  | proj cell ra _ ihe => exact .proj cell ra ihe

/-- Congruence of `Tm` on a constant ghost context `fun _ => .sort .zero` (1-step opening). -/
private theorem tm_open_ph {κ : _root_.Address → KKey} {d : Nat} {h : Heap F}
    {B : KExpr} {p : SourceValue F}
    (rep : Tm κ d (fun _ => .sort .zero) h 1 B p) :
    Tm κ (d + 1) (fun _ => .sort .zero) h 0 (B.instantiate1 (.fvar d (.sort .zero)) 0) p :=
  Tm.open (Γ := fun _ => .sort .zero) (Γ' := fun _ => .sort .zero) rfl (fun _ _ => rfl) rep 0 rfl

private theorem liftLooseBVars_of_lbb :
    ∀ {e : KExpr} {s c : Nat}, e.looseBVarsBounded c = true → e.liftLooseBVars s c = e
  | .bvar i, _, c, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp [Expr.liftLooseBVars, Nat.not_le.mpr h]
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, s, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, liftLooseBVars_of_lbb h.1, liftLooseBVars_of_lbb h.2]
  | .lam t b _, s, c, h | .forallE t b _, s, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, liftLooseBVars_of_lbb h.1, liftLooseBVars_of_lbb h.2]
  | .letE t v b _, s, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, liftLooseBVars_of_lbb h.1.1, liftLooseBVars_of_lbb h.1.2,
      liftLooseBVars_of_lbb h.2]
  | .proj _ _ e, s, c, h => by
    simp [Expr.liftLooseBVars, liftLooseBVars_of_lbb (e := e) h]

private theorem instantiate1Lift_eq_instantiate1_of_lbb {V : KExpr}
    (hlbb : V.looseBVarsBounded 0 = true) :
    ∀ (B : KExpr) (j : Nat), B.instantiate1Lift V j = B.instantiate1 V j
  | .bvar i, j => by
    simp only [Expr.instantiate1Lift, Expr.instantiate1]
    split
    · exact liftLooseBVars_of_lbb hlbb
    · rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, j => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
      instantiate1Lift_eq_instantiate1_of_lbb hlbb f j,
      instantiate1Lift_eq_instantiate1_of_lbb hlbb a j]
  | .lam t b _, j | .forallE t b _, j => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
      instantiate1Lift_eq_instantiate1_of_lbb hlbb t j,
      instantiate1Lift_eq_instantiate1_of_lbb hlbb b (j + 1)]
  | .letE t v b _, j => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
      instantiate1Lift_eq_instantiate1_of_lbb hlbb t j,
      instantiate1Lift_eq_instantiate1_of_lbb hlbb v j,
      instantiate1Lift_eq_instantiate1_of_lbb hlbb b (j + 1)]
  | .proj _ _ e, j => by
    simp [Expr.instantiate1Lift, Expr.instantiate1,
      instantiate1Lift_eq_instantiate1_of_lbb hlbb e j]

private theorem tm_expr_inst1_zero {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {B A : KExpr} {pb pa r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hbnd : Bounded cs) (hB : Tm κ d Γ h 1 B pb) (hA : Tm κ d Γ h 0 A pa)
    (ev : ObsFn W "KernelSubst::expr_inst1" [pb, pa, .field 0] h r h' cs) :
    Tm κ d Γ h' 0 (B.instantiate1 A 0) r := by
  have h1 := SubstAux.gall κ .expr_inst1 _ _ _ _ _ ev pb pa (0 : F) rfl hbnd d Γ B A
  simpa [ZMod.val_zero] using h1 hB hA

private theorem tm_expr_inst_levels_zero {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {E : KExpr} {us : List KLevel} {pe pus r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hbnd : Bounded cs) (hE : Tm κ 0 Γ h 0 E pe) (hus : LvListRep h us pus)
    (ev : ObsFn W "KernelLevels::expr_inst_levels" [pe, pus] h r h' cs) :
    Tm κ 0 Γ h' 0 (E.instantiateLevelParams (List.range us.length) us) r :=
  SubstAux.gall κ .expr_inst_levels _ _ _ _ _ ev pe pus rfl hbnd Γ 0 E us hE hus

/-- `KernelCheck::collect_spine_zeta_acc` on `Tm κ d Γ h 0`. -/
private theorem collect_spine_zeta_acc_tm {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h h' : Heap F} {E : KExpr} {Acc : List KExpr} {p acc hd args : SourceValue F}
    {cs : List (Call F)}
    (hp : Tm κ d Γ h 0 E p)
    (hacc : RepList kexprListEnum (fun hp A q => Tm κ d Γ hp 0 A q) h Acc acc)
    (bd : Bounded cs)
    (ev : ObsFn W "KernelCheck::collect_spine_zeta_acc" [p, acc] h (.tuple [hd, args]) h' cs) :
    Tm κ d Γ h' 0 E.getAppFn hd ∧
      RepList kexprListEnum (fun hp A q => Tm κ d Γ hp 0 A q) h' (E.getAppArgs ++ Acc) args := by
  have sub : ∀ {cs' : List (Call F)}, (∀ c ∈ cs', c ∈ cs) → Bounded cs' :=
    fun hs => RomBound.bounded_mono bd hs
  match Obs.«KernelCheck::collect_spine_zeta_acc».obs ev with
  | .App (x_f := xf) (x_a := xa) (cs_kagrtcnv := cs1) (ld_bolbylmd := ld) (hm_kuahfmom := hm)
      (ev_bfwtwchv := e1) (hc_xkhdrnsx := hc) .. =>
    subst hm
    obtain ⟨Ef, Ea, rfl, hf, ha⟩ := hp.app_of_load ld
    have hlt : cs1.length < cs.length := by rw [hc]; simp only [List.length_cons]; omega
    have ext : Heap.Extends h
        (h ++ [.construct kexprListEnum "Cons" [xa, acc]]) := Heap.Extends.snoc _ _
    have hacc' : RepList kexprListEnum (fun hp A q => Tm κ d Γ hp 0 A q)
        (h ++ [.construct kexprListEnum "Cons" [xa, acc]]) (Ea :: Acc)
        (.ptr (.enum kexprListEnum) h.length) :=
      .cons (by simp [kexprListEnum]) (ha.mono ext)
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) ext hacc)
    obtain ⟨hfn, hlist⟩ := collect_spine_zeta_acc_tm (hf.mono ext) hacc'
      (sub fun c hc' => by rw [hc]; simp [hc']) e1
    have hgetFn : (Expr.app Ef Ea).getAppFn = Ef.getAppFn := rfl
    have hgetArgs : (Expr.app Ef Ea).getAppArgs ++ Acc = Ef.getAppArgs ++ Ea :: Acc := by
      show (Ef.getAppArgs ++ [Ea]) ++ Acc = Ef.getAppArgs ++ Ea :: Acc
      simp [List.append_assoc]
    rw [hgetFn, hgetArgs]
    exact ⟨hfn, hlist⟩
  | .Let (x_v := xv) (x_b := xb) (cs_niixsajb := cs2) (v_cpmozruk := v') (m_fhppzpwh := m')
      (cs_yqrxeseo := cs1) (ld_bolbylmd := ld) (ev_gemvpjgn := e1) (ev_eyocrmig := e2)
      (hc_qubwlzze := hc) .. =>
    obtain ⟨T, V, B, rfl, -, hv, hb⟩ := hp.letE_of_load ld
    have hv' : Tm κ d Γ m' 0 (instShift V 0 B) v' := by
      have h1 := tm_expr_inst1_zero (sub fun c hc' => by rw [hc]; simp [hc']) hb hv e1
      rwa [← instantiate1Lift_eq_instantiate1_of_lbb (tm_looseBVarsBounded hv) B 0] at h1
    have hlt : cs2.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    exact collect_spine_zeta_acc_tm hv'
      (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) e1.heap_extends hacc)
      (sub fun c hc' => by rw [hc]; simp [hc']) e2
  | .other (v_hirlhoca := v) (ld_bolbylmd := ld) (hne_ebjedqqk := hneApp)
      (hne_ttotnwna := hneLet) (he_jjavcari := hres) (he_yrjjshnd := hh) .. =>
    injection hres with hpair
    injection hpair with hhd hpair2
    injection hpair2 with hargs
    subst hhd hargs hh
    have hna : E.getAppFn = E ∧ E.getAppArgs = [] := by
      cases hp with
      | app cell _ _ =>
        rw [Core.loadValue_enum_cell cell] at ld
        exact (hneApp _ rfl (Except.ok.inj ld).symm).elim
      | letE cell _ _ _ =>
        rw [Core.loadValue_enum_cell cell] at ld
        exact (hneLet _ rfl (Except.ok.inj ld).symm).elim
      | bvarLocal _ _ _ | bvarFree _ _ _ _ | sort _ _ _ | const _ _ _ _
      | lam _ _ _ _ | forallE _ _ _ _ | litNat _ _ _ | litStr _ _ _ | proj _ _ _ => exact ⟨rfl, rfl⟩
    rw [hna.1, hna.2, List.nil_append]
    exact ⟨hp, hacc⟩
termination_by cs.length

/-- `KernelCheck::collect_spine_zeta` on `Tm κ d Γ h 0`: splits `E` into `(E.getAppFn, E.getAppArgs)`. -/
private theorem collect_spine_zeta_tm {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h h' : Heap F} {E : KExpr} {p hd args : SourceValue F} {cs : List (Call F)}
    (hp : Tm κ d Γ h 0 E p) (bd : Bounded cs)
    (ev : ObsFn W "KernelCheck::collect_spine_zeta" [p] h (.tuple [hd, args]) h' cs) :
    Tm κ d Γ h' 0 E.getAppFn hd ∧
      RepList kexprListEnum (fun hp A q => Tm κ d Γ hp 0 A q) h' E.getAppArgs args := by
  have sub : ∀ {cs' : List (Call F)}, (∀ c ∈ cs', c ∈ cs) → Bounded cs' :=
    fun hs => RomBound.bounded_mono bd hs
  match Obs.«KernelCheck::collect_spine_zeta».obs ev with
  | .App (x_f := xf) (x_a := xa) (cs_kagrtcnv := cs1) (ld_bolbylmd := ld) (hm_kuahfmom := hm2)
      (hm_ximulagv := hm1) (ev_bfwtwchv := e1) (hc_xkhdrnsx := hc) .. =>
    subst hm1 hm2
    obtain ⟨Ef, Ea, rfl, hf, ha⟩ := hp.app_of_load ld
    have ext1 : Heap.Extends h (h ++ [.construct kexprListEnum "Nil" []]) := Heap.Extends.snoc _ _
    have ext2 : Heap.Extends (h ++ [.construct kexprListEnum "Nil" []])
        ((h ++ [.construct kexprListEnum "Nil" []]) ++
          [.construct kexprListEnum "Cons" [xa, .ptr (.enum kexprListEnum) h.length]]) :=
      Heap.Extends.snoc _ _
    have ext12 := ext1.trans ext2
    have hnil : RepList kexprListEnum (fun hp A q => Tm κ d Γ hp 0 A q)
        (h ++ [.construct kexprListEnum "Nil" []]) [] (.ptr (.enum kexprListEnum) h.length) :=
      .nil (by simp [kexprListEnum])
    have hcons : RepList kexprListEnum (fun hp A q => Tm κ d Γ hp 0 A q)
        ((h ++ [.construct kexprListEnum "Nil" []]) ++
          [.construct kexprListEnum "Cons" [xa, .ptr (.enum kexprListEnum) h.length]]) [Ea]
        (.ptr (.enum kexprListEnum) (h ++ ([Value.construct kexprListEnum "Nil" []] : List (SourceValue F))).length) :=
      .cons (by simp [kexprListEnum]) (ha.mono ext12)
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) ext2 hnil)
    obtain ⟨hfn, hlist⟩ := collect_spine_zeta_acc_tm (hf.mono ext12) hcons
      (sub fun c hc' => by rw [hc]; simp [hc']) e1
    have hgetFn : (Expr.app Ef Ea).getAppFn = Ef.getAppFn := rfl
    have hgetArgs : (Expr.app Ef Ea).getAppArgs = Ef.getAppArgs ++ [Ea] := rfl
    rw [hgetFn, hgetArgs]
    exact ⟨hfn, hlist⟩
  | .Let (x_v := xv) (x_b := xb) (v_boczwtnf := v') (m_fhppzpwh := m')
      (cs_yqrxeseo := cs1) (cs_vizhzyfr := cs2) (ld_bolbylmd := ld)
      (ev_gemvpjgn := e1) (ev_tmtbszvp := e2) (hc_qubwlzze := hc) .. =>
    obtain ⟨T, V, B, rfl, -, hv, hb⟩ := hp.letE_of_load ld
    have hv' : Tm κ d Γ m' 0 (instShift V 0 B) v' := by
      have h1 := tm_expr_inst1_zero (sub fun c hc' => by rw [hc]; simp [hc']) hb hv e1
      rwa [← instantiate1Lift_eq_instantiate1_of_lbb (tm_looseBVarsBounded hv) B 0] at h1
    have hlt : cs2.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    exact collect_spine_zeta_tm hv' (sub fun c hc' => by rw [hc]; simp [hc']) e2
  | .other (v_hirlhoca := v) (m_ffdijcfq := m1) (ld_bolbylmd := ld)
      (hne_ebjedqqk := hneApp) (hne_ttotnwna := hneLet) (he_jjavcari := hres)
      (hm_gscsglcu := hm1) (he_yrjjshnd := hh) .. =>
    injection hres with hpair
    injection hpair with hhd hpair2
    injection hpair2 with hargs
    subst hhd hargs hh hm1
    have hna : E.getAppFn = E ∧ E.getAppArgs = [] := by
      cases hp with
      | app cell _ _ =>
        rw [Core.loadValue_enum_cell cell] at ld
        exact (hneApp _ rfl (Except.ok.inj ld).symm).elim
      | letE cell _ _ _ =>
        rw [Core.loadValue_enum_cell cell] at ld
        exact (hneLet _ rfl (Except.ok.inj ld).symm).elim
      | bvarLocal _ _ _ | bvarFree _ _ _ _ | sort _ _ _ | const _ _ _ _
      | lam _ _ _ _ | forallE _ _ _ _ | litNat _ _ _ | litStr _ _ _ | proj _ _ _ => exact ⟨rfl, rfl⟩
    rw [hna.1, hna.2]
    have ext : Heap.Extends h (h ++ [.construct kexprListEnum "Nil" []]) := Heap.Extends.snoc _ _
    exact ⟨hp.mono ext, .nil (by simp [kexprListEnum])⟩
termination_by cs.length

/-- `KernelCheck::peel_n_foralls_zeta` on `Tm κ d (fun _ => .sort .zero) h 0`: opens `n` binders
to placeholder fvars `d ..< d + n`, matching `uInstPisWith`. -/
private theorem peel_n_foralls_zeta_tm {κ : _root_.Address → KKey}
    (n d : Nat) {h h' : Heap F} {E : KExpr} {p r : SourceValue F} {cs : List (Call F)}
    (hn : n < 18446744069414584321)
    (hp : Tm κ d (fun _ => .sort .zero) h 0 E p) (bd : Bounded cs)
    (ev : ObsFn W "KernelCheck::peel_n_foralls_zeta" [p, .field (n : F)] h r h' cs) :
    ∃ body,
      uInstPisWith ((List.range n).map fun i => .fvar (d + i) (.sort .zero)) E = some body ∧
      Tm κ (d + n) (fun _ => .sort .zero) h' 0 body r := by
  have sub : ∀ {cs' : List (Call F)}, (∀ c ∈ cs', c ∈ cs) → Bounded cs' :=
    fun hs => RomBound.bounded_mono bd hs
  cases n with
  | zero =>
    match Obs.«KernelCheck::peel_n_foralls_zeta».obs ev with
    | .n0 (he_whiproaa := hr) (he_bzwoglyf := hh) .. =>
      subst hr hh
      exact ⟨E, rfl, hp⟩
    | .other_Forall (hne_xjnibfzs := hne) .. | .other_Let (hne_xjnibfzs := hne) .. =>
      exact (hne (by simp)).elim
  | succ n =>
    match Obs.«KernelCheck::peel_n_foralls_zeta».obs ev with
    | .n0 (hv_fdljvuxp := hv) .. =>
      exact (Binding.FamilyRecon.field_succ_ne_zero n (by omega) hv).elim
    | .other_Forall (x_body := xb) (v_fpjmyxdi := vn) (cs_eadgpktx := cs1)
        (ld_hdultwxn := ld) (op_czjgbwao := op) (ev_imkwftmt := e1) (hc_ydqmxojp := hc) .. =>
      obtain ⟨D, B, ℓ, rfl, -, hb, -⟩ := hp.forallE_of_load ld
      have hvn := Binding.FamilyRecon.evalBinOp_sub_succ n op
      subst hvn
      have hb_open := tm_open_ph hb
      have hlt : cs1.length < cs.length := by rw [hc]; simp
      obtain ⟨body, hu, htm⟩ := peel_n_foralls_zeta_tm n (d + 1) (by omega) hb_open
        (sub fun c hc' => by rw [hc]; simp [hc']) e1
      refine ⟨body, ?_, by rwa [Nat.add_right_comm, Nat.add_assoc] at htm⟩
      have hmap : ((List.range (n + 1)).map fun i => Expr.fvar (md := .anon) (d + i) (.sort .zero)) =
          .fvar d (.sort .zero) ::
            (List.range n).map fun i => .fvar ((d + 1) + i) (.sort .zero) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
      rw [hmap]
      simpa [uInstPisWith] using hu
    | .other_Let (x_v := xv) (x_b := xb) (v_qsxgsldq := v') (m_vopdadin := m')
        (cs_cuwzkjio := cs1) (cs_webebuuu := cs2) (ld_hdultwxn := ld)
        (ev_mtsqvowg := e1) (ev_vgbqehni := e2) (hc_thparjte := hc) .. =>
      obtain ⟨T, V, B, rfl, -, hv, hb⟩ := hp.letE_of_load ld
      have hv' : Tm κ d (fun _ => .sort .zero) m' 0 (instShift V 0 B) v' := by
        have h1 := tm_expr_inst1_zero (sub fun c hc' => by rw [hc]; simp [hc']) hb hv e1
        rwa [← instantiate1Lift_eq_instantiate1_of_lbb (tm_looseBVarsBounded hv) B 0] at h1
      have hlt : cs2.length < cs.length := by
        rw [hc]; simp only [List.length_cons, List.length_append]; omega
      exact peel_n_foralls_zeta_tm (n + 1) d hn hv'
        (sub fun c hc' => by rw [hc]; simp [hc']) e2
termination_by cs.length

/-- `KernelModeled::inst_ctor_params` on `Tm κ nP (fun _ => .sort .zero) h 0`, preserving
`ConstsAtLevels`. -/
private theorem inst_ctor_params_tm {κ : _root_.Address → KKey} {names : List KKey}
    {us : List KLevel} {nP : Nat} {E : KExpr} {sp : List KExpr}
    {xt xsp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::inst_ctor_params" [xt, xsp] h r h' cs)
    (hbnd : Bounded cs)
    (hE : Tm κ nP (fun _ => .sort .zero) h 0 E xt)
    (hcalE : ConstsAtLevels names us E)
    (hsp : RepList kexprListEnum (fun hp A q => Tm κ nP (fun _ => .sort .zero) hp 0 A q) h sp xsp)
    (hcalSp : ∀ s ∈ sp, ConstsAtLevels names us s) :
    ∃ E', Tm κ nP (fun _ => .sort .zero) h' 0 E' r ∧ ConstsAtLevels names us E' := by
  have sub : ∀ {cs' : List (Call F)}, (∀ c ∈ cs', c ∈ cs) → Bounded cs' :=
    fun hs => RomBound.bounded_mono hbnd hs
  match Obs.«KernelModeled::inst_ctor_params».obs ev with
  | .Nil (ld12 := ld) (he21 := hr0) (he22 := hh0) .. =>
    cases hr0; cases hh0
    exact ⟨E, hE, hcalE⟩
  | .Cons_Forall (cs_mfoyspyn := cs2) (cs_wqqnejsp := cs1) (ld12 := ld1) (ld_txwzgqvr := ld2)
      (ev_moovuzip := evi) (ev_bvxpnrar := evrec) (hc_ufdvkrjv := hc) .. =>
    obtain ⟨v, vs, rfl, hv, hvs⟩ := RepList.cons_of_load hsp ld1
    obtain ⟨D, B, ℓ, rfl, -, hB, -⟩ := hE.forallE_of_load ld2
    have hinst := tm_expr_inst1_zero (sub fun c hc' => by rw [hc]; simp [hc']) hB hv evi
    have hcal_inst : ConstsAtLevels names us (B.instantiate1 v 0) :=
      constsAtLevels_instantiate1_gen (hcalSp v (List.mem_cons_self ..)) hcalE.2
    have hlt : cs2.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    exact inst_ctor_params_tm evrec (sub fun c hc' => by rw [hc]; simp [hc']) hinst hcal_inst
      (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) evi.heap_extends hvs)
      (fun s hs => hcalSp s (List.mem_cons_of_mem _ hs))
  | .Cons_Let (cs_jrhgsmcn := cs2) (cs_pshylesg := cs1) (ld12 := ld1)
      (ld_txwzgqvr := ld2) (ev_cnnmbauo := evi) (ev_ttnheqnu := evrec) (hc_qxidxcae := hc) .. =>
    obtain ⟨T, V0, B, rfl, -, hV, hB⟩ := hE.letE_of_load ld2
    have hinst := tm_expr_inst1_zero (sub fun c hc' => by rw [hc]; simp [hc']) hB hV evi
    rw [← instantiate1Lift_eq_instantiate1_of_lbb (tm_looseBVarsBounded hV) B 0] at hinst
    have hlt : cs2.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    exact inst_ctor_params_tm evrec (sub fun c hc' => by rw [hc]; simp [hc']) hinst hcalE
      (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) evi.heap_extends hsp)
      hcalSp
termination_by cs.length

/-- `KernelModeled::occ_params_lower` on `Tm κ (nP + d) (fun _ => .sort .zero) h 0`: drops opening
depth back to `nP` while keeping the exact same kernel terms `ds`. -/
private theorem occ_params_lower_tm {κ : _root_.Address → KKey} {nP d : Nat}
    (hd : d < 4611686018427387904) :
    ∀ (ds : List KExpr) {xds r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      ObsFn W "KernelModeled::occ_params_lower" [xds, .field (d : F)] h r h' cs →
      Bounded cs →
      RepList kexprListEnum (fun hp A q => Tm κ (nP + d) (fun _ => .sort .zero) hp 0 A q) h ds xds →
      RepList kexprListEnum (fun hp A q => Tm κ nP (fun _ => .sort .zero) hp 0 A q) h' ds r := by
  intro ds
  induction ds with
  | nil =>
    intro xds r h h' cs ev _ hds
    match Obs.«KernelModeled::occ_params_lower».obs ev with
    | .Nil (he24 := hr0) (hm23 := hm0) .. =>
      cases hr0; cases hm0
      exact .nil (by simp [kexprListEnum])
    | .Cons (ld12 := ld) .. =>
      obtain ⟨_, _, hcons, -, -⟩ := RepList.cons_of_load hds ld
      cases hcons
  | cons x rest ih =>
    intro xds r h h' cs ev hbnd hds
    match Obs.«KernelModeled::occ_params_lower».obs ev with
    | .Nil (ld12 := ld) .. => cases RepList.nil_of_load hds ld
    | .Cons (x_x := xx) (x_rest := xrest) (m60 := m1) (cs68 := cs1) (v109 := vx')
        (v110 := vrest') (m112 := m2) (cs120 := cs2) (m147 := m3) (cs155 := cs3)
        (ld12 := ld) (ev70 := evhb) (heq100 := heq0) (he105 := hr0) (hm104 := hm0)
        (ev122 := evlow) (ev157 := evrec) (hc174 := hc) .. =>
      cases hr0; cases hm0
      obtain ⟨x', rest', h1, hx, hrest⟩ := RepList.cons_of_load hds ld
      injection h1 with h1x h1r; subst h1x h1r
      have bnd1 : Bounded cs1 := RomBound.bounded_mono hbnd (fun c hc' => by rw [hc]; simp [hc'])
      have bnd2 : Bounded cs2 := RomBound.bounded_mono hbnd (fun c hc' => by rw [hc]; simp [hc'])
      have bnd3 : Bounded cs3 := RomBound.bounded_mono hbnd (fun c hc' => by rw [hc]; simp [hc'])
      have hval_d : ZMod.val (d : F) = d :=
        ZMod.val_natCast_of_lt (Nat.lt_trans hd (by decide))
      have evhb' : ObsFn W "KernelSubst::has_bvar_in_range"
          [xx, .field (0 : F), .field (d : F)] h (.field 0) m1 cs1 := by
        simpa [heq0] using evhb
      obtain ⟨hm1, -, hnf_fn⟩ := SubstAux.gall κ .has_bvar_in_range _ _ _ _ _ evhb' xx (0 : F) (d : F)
        rfl bnd1
      subst m1
      have hnf := hnf_fn rfl (nP + d) (fun _ => .sort .zero) 0 x hx
      rw [ZMod.val_zero, hval_d] at hnf
      have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
      have hno : NoIdx h 0 d xx := SubstAux.noIdx_of_noIdxF_tm hx (by omega) hnf
      have evlow' : ObsFn W "KernelSubst::expr_lower"
          [xx, .field (d : F), .field (0 : F)] h vx' m2 cs2 := by simpa using evlow
      have hlow_raw := SubstAux.gall κ .expr_lower _ _ _ _ _ evlow' xx (d : F) (0 : F) rfl bnd2
        0 d (by rw [hval_d]; omega) (by rw [ZMod.val_zero])
        (nP + d) (fun _ => .sort .zero) x (Nat.le_add_left d nP)
        (by simpa [ZMod.val_zero] using hx)
        (by simpa [ZMod.val_zero] using hno)
      have hlow : Tm κ nP (fun _ => .sort .zero) m2 0 x vx' := by
        simpa [ZMod.val_zero] using hlow_raw
      have hrest_m2 := repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e)
        evlow.heap_extends hrest
      have hrec := ih evrec bnd3 hrest_m2
      exact .cons (by simp [kexprListEnum])
        (hlow.mono (evrec.heap_extends.trans (Heap.Extends.snoc _ _)))
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) (Heap.Extends.snoc _ _) hrec)

/-- `exprSize` is invariant under substituting a free variable for a bound variable. -/
private theorem exprSize_instantiate1_fvar (j : Nat) (ty : KExpr) :
    ∀ (B : KExpr) (k : Nat), exprSize (B.instantiate1 (.fvar j ty) k) = exprSize B
  | .bvar i, k => by
    unfold Expr.instantiate1
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, k => by
    simp [Expr.instantiate1, exprSize, exprSize_instantiate1_fvar j ty f k,
      exprSize_instantiate1_fvar j ty a k]
  | .lam t b _, k | .forallE t b _, k => by
    simp [Expr.instantiate1, exprSize, exprSize_instantiate1_fvar j ty t k,
      exprSize_instantiate1_fvar j ty b (k + 1)]
  | .letE t v b _, k => by
    simp [Expr.instantiate1, exprSize, exprSize_instantiate1_fvar j ty t k,
      exprSize_instantiate1_fvar j ty v k, exprSize_instantiate1_fvar j ty b (k + 1)]
  | .proj _ _ e, k => by
    simp [Expr.instantiate1, exprSize, exprSize_instantiate1_fvar j ty e k]

private theorem represents_ptr_inv_nb {rom : ROM F} {h : Heap F} {t : Aiur.Ty} {loc : Nat}
    {w : Value F} (r : Represents rom h (.ptr t loc) w) :
    ∃ stored address encoded, h[loc]? = some stored ∧ (address, encoded) ∈ rom.entries ∧
      Represents rom h stored encoded ∧ w = .ptr encoded.type address := by
  generalize hp : (Value.ptr t loc : SourceValue F) = p at r
  cases r with
  | ptr source cell contents =>
    injection hp with _ hl; subst hl
    exact ⟨_, _, _, source, cell, contents, rfl⟩
  | field => cases hp
  | tuple _ => cases hp
  | construct _ => cases hp

private theorem represents_construct_inv_nb {rom : ROM F} {h : Heap F} {en tag : String}
    {args : List (SourceValue F)} {w : Value F}
    (r : Represents rom h (.construct en tag args) w) :
    ∃ encArgs, w = .construct en tag encArgs ∧ List.Forall₂ (Represents rom h) args encArgs := by
  generalize hv : (Value.construct en tag args : SourceValue F) = v at r
  cases r with
  | construct items =>
    injection hv with h1 h2 h3; subst h1 h2 h3
    exact ⟨_, rfl, items⟩
  | field => cases hv
  | tuple _ => cases hv
  | ptr _ _ _ => cases hv

/-- Structural shape of a `Tm` term (ignoring bvar/fvar distinction, levels, and constant keys),
preserved across equal ROM encodings so `exprSize` is uniquely determined by ROM address. -/
private def shapeOfTm : KExpr → KExpr
  | .app f a => .app (shapeOfTm f) (shapeOfTm a)
  | .lam t b _ => .lam (shapeOfTm t) (shapeOfTm b) (bmeta .zero)
  | .forallE t b _ => .forallE (shapeOfTm t) (shapeOfTm b) (bmeta .zero)
  | .letE t v b m => .letE (shapeOfTm t) (shapeOfTm v) (shapeOfTm b) m
  | .proj _ _ e => .proj (.id default) 0 (shapeOfTm e)
  | _ => .sort .zero

private theorem exprSize_shapeOfTm : ∀ E : KExpr, exprSize (shapeOfTm E) = exprSize E
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [shapeOfTm, exprSize, exprSize_shapeOfTm f, exprSize_shapeOfTm a]
  | .lam t b _ | .forallE t b _ => by
    simp [shapeOfTm, exprSize, exprSize_shapeOfTm t, exprSize_shapeOfTm b]
  | .letE t v b _ => by
    simp [shapeOfTm, exprSize, exprSize_shapeOfTm t, exprSize_shapeOfTm v, exprSize_shapeOfTm b]
  | .proj _ _ e => by simp [shapeOfTm, exprSize, exprSize_shapeOfTm e]

private theorem exprSize_instShift_eq_shapeOfTm (V B : KExpr) :
    ∀ k : Nat, exprSize (B.instantiate1Lift V k) = exprSize (B.instantiate1Lift V k) :=
  fun _ => rfl

/-- Shape skeleton for `Tm` (`bvar` vs `fvar` vs `sort` vs `const` vs `lit` all have size 1,
while `letE` uses `instShift` whose `shapeOf` only cares about `bvar` indices for `instantiate1Lift`).
To make `shapeOf` commute with `instShift`, we keep `bvar` indices and collapse `fvar`/`sort`/`const`/`lit`
to `.sort .zero` (and lift `.fvar` is identity, just like `.sort .zero`). -/
private def shapeOfB : KExpr → KExpr
  | .bvar i => .bvar i
  | .app f a => .app (shapeOfB f) (shapeOfB a)
  | .lam t b _ => .lam (shapeOfB t) (shapeOfB b) (bmeta .zero)
  | .forallE t b _ => .forallE (shapeOfB t) (shapeOfB b) (bmeta .zero)
  | .letE t v b m => .letE (shapeOfB t) (shapeOfB v) (shapeOfB b) m
  | .proj _ _ e => .proj (.id default) 0 (shapeOfB e)
  | _ => .sort .zero

private theorem shapeOfB_eq_shapeOf : ∀ E : KExpr, shapeOfB E = shapeOf E
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [shapeOfB, shapeOf, shapeOfB_eq_shapeOf f, shapeOfB_eq_shapeOf a]
  | .lam t b _ | .forallE t b _ => by
    simp [shapeOfB, shapeOf, shapeOfB_eq_shapeOf t, shapeOfB_eq_shapeOf b]
  | .letE t v b _ => by
    simp [shapeOfB, shapeOf, shapeOfB_eq_shapeOf t, shapeOfB_eq_shapeOf v, shapeOfB_eq_shapeOf b]
  | .proj _ _ e => by simp [shapeOfB, shapeOf, shapeOfB_eq_shapeOf e]

private theorem shapeOf_lift_tm (s c : Nat) (E : KExpr) :
    shapeOf (E.liftLooseBVars s c) = (shapeOf E).liftLooseBVars s c :=
  shapeOf_liftLooseBVars s E c

/-- Same ROM value determines `exprSize` of any `Tm` at local depth `k = 0` (modulo `k`-matching
`bvar` cells: at `k₁ = k₂`, every `BVar(i)` cell produces either `.bvar i` on both sides or a
size-1 leaf on both sides; under `Let`, both sides share the same `k`!). -/
private theorem shapeOf_eq_of_represents_tm {rom : ROM F} (hvalid : rom.Valid)
    {κ : _root_.Address → KKey} {d₁ : Nat} {Γ₁ : Nat → KExpr} {h₁ : Heap F}
    {k : Nat} {E₁ : KExpr} {p₁ : SourceValue F}
    (rep₁ : Tm κ d₁ Γ₁ h₁ k E₁ p₁) :
    ∀ {d₂ : Nat} {Γ₂ : Nat → KExpr} {h₂ : Heap F} {E₂ : KExpr} {p₂ : SourceValue F} {w : Value F},
      Represents rom h₁ p₁ w → Represents rom h₂ p₂ w →
      Tm κ d₂ Γ₂ h₂ k E₂ p₂ → shapeOf E₁ = shapeOf E₂ := by
  induction rep₁ with
  | @bvarLocal k' addr₁ i₁ cell₁ _ hi₁ =>
    intro d₂ Γ₂ h₂ E₂ p₂ w r₁ r₂ rep₂
    obtain ⟨s₁, a₁, enc₁, hs₁, hmem₁, hrep₁, rfl⟩ := represents_ptr_inv_nb r₁
    rw [cell₁] at hs₁; cases hs₁
    obtain ⟨ea₁, rfl, hf₁⟩ := represents_construct_inv_nb hrep₁
    cases hf₁ with
    | cons hfi hfn =>
      cases hfn
      cases rep₂ with
      | @bvarLocal _ addr₂ i₂ cell₂ _ _ =>
        obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
        rw [cell₂] at hs₂; cases hs₂
        injection hweq with hty ha; subst ha
        obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
        obtain ⟨ea₂, henc, hf₂⟩ := represents_construct_inv_nb hrep₂
        injection henc with _ _ hea; subst hea
        cases hf₂ with
        | cons hfi2 hfn2 =>
          cases hfn2
          cases hfi; cases hfi2; rfl
      | @bvarFree _ addr₂ i₂ cell₂ _ hk₂ _ =>
        obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
        rw [cell₂] at hs₂; cases hs₂
        injection hweq with hty ha; subst ha
        obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
        obtain ⟨ea₂, henc, hf₂⟩ := represents_construct_inv_nb hrep₂
        injection henc with _ _ hea; subst hea
        cases hf₂ with
        | cons hfi2 hfn2 =>
          cases hfn2; cases hfi; cases hfi2; omega
      | @sort _ addr₂ _ _ _ cell₂ _ _ | @const _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
      | @app _ addr₂ _ _ _ _ cell₂ _ _ | @lam _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
      | @forallE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @letE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
      | @litNat _ addr₂ _ _ cell₂ _ _ | @litStr _ addr₂ _ _ _ cell₂ _ _
      | @proj _ addr₂ _ _ _ _ _ _ _ cell₂ _ _ =>
        obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
        rw [cell₂] at hs₂; cases hs₂
        injection hweq with hty ha; subst ha
        obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
        obtain ⟨_, henc, _⟩ := represents_construct_inv_nb hrep₂
        simp at henc
  | @bvarFree k' addr₁ i₁ cell₁ _ hk₁ _ =>
    intro d₂ Γ₂ h₂ E₂ p₂ w r₁ r₂ rep₂
    obtain ⟨s₁, a₁, enc₁, hs₁, hmem₁, hrep₁, rfl⟩ := represents_ptr_inv_nb r₁
    rw [cell₁] at hs₁; cases hs₁
    obtain ⟨ea₁, rfl, hf₁⟩ := represents_construct_inv_nb hrep₁
    cases hf₁ with
    | cons hfi hfn =>
      cases hfn
      cases rep₂ with
      | @bvarFree _ _ _ _ _ _ _ => rfl
      | @bvarLocal _ addr₂ i₂ cell₂ _ hi₂ =>
        obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
        rw [cell₂] at hs₂; cases hs₂
        injection hweq with hty ha; subst ha
        obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
        obtain ⟨ea₂, henc, hf₂⟩ := represents_construct_inv_nb hrep₂
        injection henc with _ _ hea; subst hea
        cases hf₂ with
        | cons hfi2 hfn2 =>
          cases hfn2; cases hfi; cases hfi2; omega
      | @sort _ addr₂ _ _ _ cell₂ _ _ | @const _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
      | @app _ addr₂ _ _ _ _ cell₂ _ _ | @lam _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
      | @forallE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @letE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
      | @litNat _ addr₂ _ _ cell₂ _ _ | @litStr _ addr₂ _ _ _ cell₂ _ _
      | @proj _ addr₂ _ _ _ _ _ _ _ cell₂ _ _ =>
        obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
        rw [cell₂] at hs₂; cases hs₂
        injection hweq with hty ha; subst ha
        obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
        obtain ⟨_, henc, _⟩ := represents_construct_inv_nb hrep₂
        simp at henc
  | @sort _ addr₁ _ _ _ cell₁ _ _ =>
    intro d₂ Γ₂ h₂ E₂ p₂ w r₁ r₂ rep₂
    obtain ⟨s₁, a₁, enc₁, hs₁, hmem₁, hrep₁, rfl⟩ := represents_ptr_inv_nb r₁
    rw [cell₁] at hs₁; cases hs₁
    obtain ⟨_, rfl, _⟩ := represents_construct_inv_nb hrep₁
    cases rep₂ with
    | sort _ _ _ => rfl
    | @bvarLocal _ addr₂ _ cell₂ _ _ | @bvarFree _ addr₂ _ cell₂ _ _ _
    | @const _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @app _ addr₂ _ _ _ _ cell₂ _ _
    | @lam _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @forallE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
    | @letE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @litNat _ addr₂ _ _ cell₂ _ _
    | @litStr _ addr₂ _ _ _ cell₂ _ _ | @proj _ addr₂ _ _ _ _ _ _ _ cell₂ _ _ =>
      obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
      rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
      obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
      obtain ⟨_, henc, _⟩ := represents_construct_inv_nb hrep₂; simp at henc
  | @const _ addr₁ _ _ _ _ _ _ cell₁ _ _ _ =>
    intro d₂ Γ₂ h₂ E₂ p₂ w r₁ r₂ rep₂
    obtain ⟨s₁, a₁, enc₁, hs₁, hmem₁, hrep₁, rfl⟩ := represents_ptr_inv_nb r₁
    rw [cell₁] at hs₁; cases hs₁
    obtain ⟨_, rfl, _⟩ := represents_construct_inv_nb hrep₁
    cases rep₂ with
    | const _ _ _ _ => rfl
    | @bvarLocal _ addr₂ _ cell₂ _ _ | @bvarFree _ addr₂ _ cell₂ _ _ _
    | @sort _ addr₂ _ _ _ cell₂ _ _ | @app _ addr₂ _ _ _ _ cell₂ _ _
    | @lam _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @forallE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
    | @letE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @litNat _ addr₂ _ _ cell₂ _ _
    | @litStr _ addr₂ _ _ _ cell₂ _ _ | @proj _ addr₂ _ _ _ _ _ _ _ cell₂ _ _ =>
      obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
      rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
      obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
      obtain ⟨_, henc, _⟩ := represents_construct_inv_nb hrep₂; simp at henc
  | @app _ addr₁ _ _ _ _ cell₁ _ _ ihf iha =>
    intro d₂ Γ₂ h₂ E₂ p₂ w r₁ r₂ rep₂
    obtain ⟨s₁, a₁, enc₁, hs₁, hmem₁, hrep₁, rfl⟩ := represents_ptr_inv_nb r₁
    rw [cell₁] at hs₁; cases hs₁
    obtain ⟨ea₁, rfl, hf₁⟩ := represents_construct_inv_nb hrep₁
    cases hf₁ with
    | cons hrf1 hf1' =>
      cases hf1' with
      | cons hra1 hfn =>
        cases hfn
        cases rep₂ with
        | @app _ addr₂ _ _ _ _ cell₂ rf₂ ra₂ =>
          obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
          rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
          obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
          obtain ⟨ea₂, henc, hf₂⟩ := represents_construct_inv_nb hrep₂
          injection henc with _ _ hea; subst hea
          cases hf₂ with
          | cons hrf2 hf2' =>
            cases hf2' with
            | cons hra2 hfn2 =>
              cases hfn2
              simp [shapeOf, ihf hrf1 hrf2 rf₂, iha hra1 hra2 ra₂]
        | @bvarLocal _ addr₂ _ cell₂ _ _ | @bvarFree _ addr₂ _ cell₂ _ _ _
        | @sort _ addr₂ _ _ _ cell₂ _ _ | @const _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
        | @lam _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @forallE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
        | @letE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @litNat _ addr₂ _ _ cell₂ _ _
        | @litStr _ addr₂ _ _ _ cell₂ _ _ | @proj _ addr₂ _ _ _ _ _ _ _ cell₂ _ _ =>
          obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
          rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
          obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
          obtain ⟨_, henc, _⟩ := represents_construct_inv_nb hrep₂; simp at henc
  | @lam _ addr₁ _ _ _ _ _ _ cell₁ _ _ _ iht ihb =>
    intro d₂ Γ₂ h₂ E₂ p₂ w r₁ r₂ rep₂
    obtain ⟨s₁, a₁, enc₁, hs₁, hmem₁, hrep₁, rfl⟩ := represents_ptr_inv_nb r₁
    rw [cell₁] at hs₁; cases hs₁
    obtain ⟨ea₁, rfl, hf₁⟩ := represents_construct_inv_nb hrep₁
    cases hf₁ with
    | cons hrt1 hf1' =>
      cases hf1' with
      | cons hrb1 hf1'' =>
        cases hf1'' with
        | cons _ hfn =>
          cases hfn
          cases rep₂ with
          | @lam _ addr₂ _ _ _ _ _ _ cell₂ rt₂ rb₂ _ =>
            obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
            rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
            obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
            obtain ⟨ea₂, henc, hf₂⟩ := represents_construct_inv_nb hrep₂
            injection henc with _ _ hea; subst hea
            cases hf₂ with
            | cons hrt2 hf2' =>
              cases hf2' with
              | cons hrb2 hf2'' =>
                cases hf2'' with
                | cons _ hfn2 =>
                  cases hfn2
                  simp [shapeOf, iht hrt1 hrt2 rt₂, ihb hrb1 hrb2 rb₂]
          | @bvarLocal _ addr₂ _ cell₂ _ _ | @bvarFree _ addr₂ _ cell₂ _ _ _
          | @sort _ addr₂ _ _ _ cell₂ _ _ | @const _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
          | @app _ addr₂ _ _ _ _ cell₂ _ _ | @forallE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
          | @letE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @litNat _ addr₂ _ _ cell₂ _ _
          | @litStr _ addr₂ _ _ _ cell₂ _ _ | @proj _ addr₂ _ _ _ _ _ _ _ cell₂ _ _ =>
            obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
            rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
            obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
            obtain ⟨_, henc, _⟩ := represents_construct_inv_nb hrep₂; simp at henc
  | @forallE _ addr₁ _ _ _ _ _ _ cell₁ _ _ _ iht ihb =>
    intro d₂ Γ₂ h₂ E₂ p₂ w r₁ r₂ rep₂
    obtain ⟨s₁, a₁, enc₁, hs₁, hmem₁, hrep₁, rfl⟩ := represents_ptr_inv_nb r₁
    rw [cell₁] at hs₁; cases hs₁
    obtain ⟨ea₁, rfl, hf₁⟩ := represents_construct_inv_nb hrep₁
    cases hf₁ with
    | cons hrt1 hf1' =>
      cases hf1' with
      | cons hrb1 hf1'' =>
        cases hf1'' with
        | cons _ hfn =>
          cases hfn
          cases rep₂ with
          | @forallE _ addr₂ _ _ _ _ _ _ cell₂ rt₂ rb₂ _ =>
            obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
            rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
            obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
            obtain ⟨ea₂, henc, hf₂⟩ := represents_construct_inv_nb hrep₂
            injection henc with _ _ hea; subst hea
            cases hf₂ with
            | cons hrt2 hf2' =>
              cases hf2' with
              | cons hrb2 hf2'' =>
                cases hf2'' with
                | cons _ hfn2 =>
                  cases hfn2
                  simp [shapeOf, iht hrt1 hrt2 rt₂, ihb hrb1 hrb2 rb₂]
          | @bvarLocal _ addr₂ _ cell₂ _ _ | @bvarFree _ addr₂ _ cell₂ _ _ _
          | @sort _ addr₂ _ _ _ cell₂ _ _ | @const _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
          | @app _ addr₂ _ _ _ _ cell₂ _ _ | @lam _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
          | @letE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @litNat _ addr₂ _ _ cell₂ _ _
          | @litStr _ addr₂ _ _ _ cell₂ _ _ | @proj _ addr₂ _ _ _ _ _ _ _ cell₂ _ _ =>
            obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
            rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
            obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
            obtain ⟨_, henc, _⟩ := represents_construct_inv_nb hrep₂; simp at henc
  | @letE _ addr₁ _ _ _ _ V₁ B₁ cell₁ _ _ _ _ ihv ihb =>
    intro d₂ Γ₂ h₂ E₂ p₂ w r₁ r₂ rep₂
    obtain ⟨s₁, a₁, enc₁, hs₁, hmem₁, hrep₁, rfl⟩ := represents_ptr_inv_nb r₁
    rw [cell₁] at hs₁; cases hs₁
    obtain ⟨ea₁, rfl, hf₁⟩ := represents_construct_inv_nb hrep₁
    cases hf₁ with
    | cons _ hf1' =>
      cases hf1' with
      | cons hrv1 hf1'' =>
        cases hf1'' with
        | cons hrb1 hfn =>
          cases hfn
          cases rep₂ with
          | @letE _ addr₂ _ _ _ _ V₂ B₂ cell₂ _ rv₂ rb₂ =>
            obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
            rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
            obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
            obtain ⟨ea₂, henc, hf₂⟩ := represents_construct_inv_nb hrep₂
            injection henc with _ _ hea; subst hea
            cases hf₂ with
            | cons _ hf2' =>
              cases hf2' with
              | cons hrv2 hf2'' =>
                cases hf2'' with
                | cons hrb2 hfn2 =>
                  cases hfn2
                  change shapeOf (B₁.instantiate1Lift V₁ 0) = shapeOf (B₂.instantiate1Lift V₂ 0)
                  rw [shapeOf_instantiate1Lift, shapeOf_instantiate1Lift,
                    ihv hrv1 hrv2 rv₂, ihb hrb1 hrb2 rb₂]
          | @bvarLocal _ addr₂ _ cell₂ _ _ | @bvarFree _ addr₂ _ cell₂ _ _ _
          | @sort _ addr₂ _ _ _ cell₂ _ _ | @const _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
          | @app _ addr₂ _ _ _ _ cell₂ _ _ | @lam _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
          | @forallE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @litNat _ addr₂ _ _ cell₂ _ _
          | @litStr _ addr₂ _ _ _ cell₂ _ _ | @proj _ addr₂ _ _ _ _ _ _ _ cell₂ _ _ =>
            obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
            rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
            obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
            obtain ⟨_, henc, _⟩ := represents_construct_inv_nb hrep₂; simp at henc
  | @litNat _ addr₁ _ _ cell₁ _ _ =>
    intro d₂ Γ₂ h₂ E₂ p₂ w r₁ r₂ rep₂
    obtain ⟨s₁, a₁, enc₁, hs₁, hmem₁, hrep₁, rfl⟩ := represents_ptr_inv_nb r₁
    rw [cell₁] at hs₁; cases hs₁
    obtain ⟨_, rfl, _⟩ := represents_construct_inv_nb hrep₁
    cases rep₂ with
    | litNat _ _ _ | litStr _ _ _ => rfl
    | @bvarLocal _ addr₂ _ cell₂ _ _ | @bvarFree _ addr₂ _ cell₂ _ _ _
    | @sort _ addr₂ _ _ _ cell₂ _ _ | @const _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
    | @app _ addr₂ _ _ _ _ cell₂ _ _ | @lam _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
    | @forallE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @letE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
    | @proj _ addr₂ _ _ _ _ _ _ _ cell₂ _ _ =>
      obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
      rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
      obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
      obtain ⟨_, henc, _⟩ := represents_construct_inv_nb hrep₂; simp at henc
  | @litStr _ addr₁ _ _ _ cell₁ _ _ =>
    intro d₂ Γ₂ h₂ E₂ p₂ w r₁ r₂ rep₂
    obtain ⟨s₁, a₁, enc₁, hs₁, hmem₁, hrep₁, rfl⟩ := represents_ptr_inv_nb r₁
    rw [cell₁] at hs₁; cases hs₁
    obtain ⟨_, rfl, _⟩ := represents_construct_inv_nb hrep₁
    cases rep₂ with
    | litNat _ _ _ | litStr _ _ _ => rfl
    | @bvarLocal _ addr₂ _ cell₂ _ _ | @bvarFree _ addr₂ _ cell₂ _ _ _
    | @sort _ addr₂ _ _ _ cell₂ _ _ | @const _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
    | @app _ addr₂ _ _ _ _ cell₂ _ _ | @lam _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
    | @forallE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @letE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
    | @proj _ addr₂ _ _ _ _ _ _ _ cell₂ _ _ =>
      obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
      rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
      obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
      obtain ⟨_, henc, _⟩ := represents_construct_inv_nb hrep₂; simp at henc
  | @proj _ addr₁ _ _ _ _ _ _ _ cell₁ _ _ ihe =>
    intro d₂ Γ₂ h₂ E₂ p₂ w r₁ r₂ rep₂
    obtain ⟨s₁, a₁, enc₁, hs₁, hmem₁, hrep₁, rfl⟩ := represents_ptr_inv_nb r₁
    rw [cell₁] at hs₁; cases hs₁
    obtain ⟨ea₁, rfl, hf₁⟩ := represents_construct_inv_nb hrep₁
    cases hf₁ with
    | cons _ hf1' =>
      cases hf1' with
      | cons _ hf1'' =>
        cases hf1'' with
        | cons hre1 hfn =>
          cases hfn
          cases rep₂ with
          | @proj _ addr₂ _ _ _ _ _ _ _ cell₂ _ re₂ =>
            obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
            rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
            obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
            obtain ⟨ea₂, henc, hf₂⟩ := represents_construct_inv_nb hrep₂
            injection henc with _ _ hea; subst hea
            cases hf₂ with
            | cons _ hf2' =>
              cases hf2' with
              | cons _ hf2'' =>
                cases hf2'' with
                | cons hre2 hfn2 =>
                  cases hfn2
                  simp [shapeOf, ihe hre1 hre2 re₂]
          | @bvarLocal _ addr₂ _ cell₂ _ _ | @bvarFree _ addr₂ _ cell₂ _ _ _
          | @sort _ addr₂ _ _ _ cell₂ _ _ | @const _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
          | @app _ addr₂ _ _ _ _ cell₂ _ _ | @lam _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
          | @forallE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _ | @letE _ addr₂ _ _ _ _ _ _ cell₂ _ _ _
          | @litNat _ addr₂ _ _ cell₂ _ _ | @litStr _ addr₂ _ _ _ cell₂ _ _ =>
            obtain ⟨s₂, a₂, enc₂, hs₂, hmem₂, hrep₂, hweq⟩ := represents_ptr_inv_nb r₂
            rw [cell₂] at hs₂; cases hs₂; injection hweq with hty ha; subst ha
            obtain rfl : enc₂ = _ := hvalid _ hmem₂ _ hmem₁ rfl hty.symm
            obtain ⟨_, henc, _⟩ := represents_construct_inv_nb hrep₂; simp at henc

private theorem exprSize_eq_of_represents_tm {rom : ROM F} (hvalid : rom.Valid)
    {κ : _root_.Address → KKey} {d₁ d₂ : Nat} {Γ₁ Γ₂ : Nat → KExpr} {h₁ h₂ : Heap F}
    {E₁ E₂ : KExpr} {p₁ p₂ : SourceValue F} {w : Value F}
    (r₁ : Represents rom h₁ p₁ w) (r₂ : Represents rom h₂ p₂ w)
    (hE₁ : Tm κ d₁ Γ₁ h₁ 0 E₁ p₁) (hE₂ : Tm κ d₂ Γ₂ h₂ 0 E₂ p₂) :
    exprSize E₁ = exprSize E₂ := by
  rw [← exprSize_shapeOf E₁, ← exprSize_shapeOf E₂,
    shapeOf_eq_of_represents_tm hvalid hE₁ r₁ r₂ hE₂]

private theorem represents_ptr_of_tm {rom : ROM F} {κ : _root_.Address → KKey}
    {d : Nat} {Γ : Nat → KExpr} {h : Heap F} {E : KExpr} {p : SourceValue F} {w : Value F}
    (hE : Tm κ d Γ h 0 E p) (r : Represents rom h p w) :
    ∃ addr enc, (addr, enc) ∈ rom.entries ∧ w = .ptr (.enum kexprEnum) addr := by
  cases hE with
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
    obtain ⟨s, addr, enc, hs, hmem, hrep, rfl⟩ := represents_ptr_inv_nb r
    rw [cell] at hs; cases hs
    obtain ⟨_, rfl, _⟩ := represents_construct_inv_nb hrep
    exact ⟨addr, _, hmem, by simp [Value.type]⟩

private def OccSeenTm (rom : ROM F) (κ : _root_.Address → KKey) (E : KExpr)
    (seen : List (F × Nat)) : Prop :=
  (seen.map Prod.fst).Nodup ∧
  (∀ p ∈ seen, ∃ v, (p.1, v) ∈ rom.entries) ∧
  (∀ p ∈ seen, ∀ (d_x : Nat) (Γ_x : Nat → KExpr) (h_x : Heap F) (E_x : KExpr) (px : SourceValue F),
    Represents rom h_x px (.ptr (.enum kexprEnum) p.1) →
    Tm κ d_x Γ_x h_x 0 E_x px → exprSize E_x = p.2) ∧
  (∀ p ∈ seen, exprSize E < p.2)

private theorem occSeenTm_lt {rom : ROM F} {κ : _root_.Address → KKey} {E E' : KExpr}
    {seen : List (F × Nat)} (hs : OccSeenTm rom κ E seen) (hlt : exprSize E' < exprSize E) :
    OccSeenTm rom κ E' seen :=
  ⟨hs.1, hs.2.1, hs.2.2.1, fun p hp => Nat.lt_trans hlt (hs.2.2.2 p hp)⟩

private theorem occSeenTm_cons {rom : ROM F} (hvalid : rom.Valid) {κ : _root_.Address → KKey}
    {d : Nat} {Γ : Nat → KExpr} {h : Heap F} {E B : KExpr} {xe : SourceValue F} {w : Value F}
    {seen : List (F × Nat)}
    (hs : OccSeenTm rom κ E seen) (hE : Tm κ d Γ h 0 E xe) (hrep : Represents rom h xe w)
    (hlt : exprSize B < exprSize E) :
    ∃ addr, OccSeenTm rom κ B ((addr, exprSize E) :: seen) := by
  obtain ⟨addr, enc, hmem, rfl⟩ := represents_ptr_of_tm hE hrep
  refine ⟨addr, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hin => ?_, hs.1⟩
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hin
    have hsz := hs.2.2.1 p hp d Γ h E xe (by rw [hpeq]; exact hrep) hE
    have hlt' := hs.2.2.2 p hp
    omega
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨enc, hmem⟩
    · exact hs.2.1 p hp
  · intro p hp d_x Γ_x h_x E_x px hrx hEx
    rcases List.mem_cons.mp hp with rfl | hp
    · exact exprSize_eq_of_represents_tm hvalid hrx hrep hEx hE
    · exact hs.2.2.1 p hp d_x Γ_x h_x E_x px hrx hEx
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hlt
    · exact Nat.lt_trans hlt (hs.2.2.2 p hp)

private theorem occSeenTm_length_le {rom : ROM F} {κ : _root_.Address → KKey} {E : KExpr}
    {seen : List (F × Nat)} (hbound : ROMAddressesAtMost rom (2 ^ 39))
    (hs : OccSeenTm rom κ E seen) : seen.length ≤ 2 ^ 39 := by
  have h1 := RomBound.length_le_of_nodup hbound hs.1 (fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact hs.2.1 p hp)
  simpa using h1

/-! ## Section 3: `AuxBridgeInv`, `nested_walk_bridge`, and Full Pass-3 + Pass-4 Inversion -/

private abbrev nwDerivedEnum : String :=
  Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»

private abbrev nwEntryTy : Generic.Ty :=
  .tuple [(.ptr (.array .field 32)), .field,
    (.ptr (.named "Lists::Node" [(.ptr (.named "KernelTypes::KExprNode" []))])),
    (.ptr (.named "Lists::Node" [(.ptr (.named "KernelTypes::KLevelNode" []))]))]

/-- Strengthened entry rep carrying exact `RepKLevelList h e.us x_us` unconditionally (for both
root and auxiliary entries during `nested_walk`), weakening directly to `AuxDerivedEntryRep`. -/
def AuxBridgeRep (κ : _root_.Address → KKey) (nP : Nat)
    (h : Heap F) (e : AuxDerivedEntry) (v : SourceValue F) : Prop :=
  ∃ (x_a x_flag x_sp x_us : SourceValue F),
    v = .tuple [x_a, x_flag, x_sp, x_us] ∧
    Bytes.RepAddressRef addrTy h e.addr x_a ∧
    (e.isAux = false ↔ x_flag = .field 0) ∧
    RepKLevelList h e.us x_us ∧
    (e.isAux = true →
      RepList kexprListEnum (fun hp A p => Tm κ nP (fun _ => .sort .zero) hp 0 A p) h e.sp x_sp)

private theorem lvEqList_refl_nb : ∀ (us : List KLevel), LvEqList us us
  | [], _ => trivial
  | _ :: tl, φ => ⟨rfl, lvEqList_refl_nb tl φ⟩

theorem auxBridgeRep_toDerived {κ : _root_.Address → KKey} {nP : Nat}
    {h : Heap F} {e : AuxDerivedEntry} {v : SourceValue F}
    (hr : AuxBridgeRep κ nP h e v) :
    AuxDerivedEntryRep κ nP (fun _ => .sort .zero) h e v := by
  rcases hr with ⟨xa, xf, xs, xu, hv, hra, hfl, hus, hsp⟩
  exact ⟨xa, xf, xs, xu, hv, hra, hfl, fun ht => ⟨hsp ht, ⟨e.us, hus, lvEqList_refl_nb e.us⟩⟩⟩

theorem auxBridgeRep_mono {κ : _root_.Address → KKey} {nP : Nat}
    {h₁ h₂ : Heap F} {e : AuxDerivedEntry} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (h : AuxBridgeRep κ nP h₁ e v) :
    AuxBridgeRep κ nP h₂ e v := by
  rcases h with ⟨xa, xf, xs, xu, hv, hra, hfl, hus, hsp⟩
  exact ⟨xa, xf, xs, xu, hv, Bytes.repAddressRef_heapMono₂ addrTy ext hra, hfl, hus.mono ext,
    fun ht => repList_heapMono₂ kexprListEnum (fun _ _ _ _ e' r => r.mono e') ext (hsp ht)⟩

theorem auxBridgeList_mono {κ : _root_.Address → KKey} {nP : Nat}
    {h₁ h₂ : Heap F} {es : List AuxDerivedEntry} {p : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (h : RepList nwDerivedEnum (AuxBridgeRep κ nP) h₁ es p) :
    RepList nwDerivedEnum (AuxBridgeRep κ nP) h₂ es p :=
  repList_heapMono₂ nwDerivedEnum (R := AuxBridgeRep κ nP)
    (fun _ _ _ _ e r => auxBridgeRep_mono e r) ext h

theorem auxBridgeList_toDerived {κ : _root_.Address → KKey} {nP : Nat}
    {h : Heap F} {es : List AuxDerivedEntry} {p : SourceValue F}
    (hl : RepList nwDerivedEnum (AuxBridgeRep κ nP) h es p) :
    RepList nwDerivedEnum (AuxDerivedEntryRep κ nP (fun _ => .sort .zero)) h es p := by
  induction hl with
  | nil cell => exact .nil cell
  | cons cell hd _ ih => exact .cons cell (auxBridgeRep_toDerived hd) ih

private theorem auxBridge_length_spec {κ : _root_.Address → KKey} {nP : Nat}
    {es : List AuxDerivedEntry} {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [l] h r h' cs)
    (hl : RepList nwDerivedEnum (AuxBridgeRep κ nP) h es l) :
    r = .field (es.length : F) ∧ h' = h :=
  Lib.Lists.length_spec (t := nwEntryTy)
    (by rw [Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact hl)

private theorem auxBridge_lookup_spec {κ : _root_.Address → KKey} {nP : Nat}
    {es : List AuxDerivedEntry} {l r : SourceValue F} {i : F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::lookup<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [l, .field i] h r h' cs)
    (hl : RepList nwDerivedEnum (AuxBridgeRep κ nP) h es l) :
    (∃ e, es[i.val]? = some e ∧ AuxBridgeRep κ nP h e r) ∧ h' = h :=
  Lib.Lists.lookup_spec (t := nwEntryTy)
    (by rw [Obs.Names.«Lists::lookup<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact hl)

private theorem auxBridge_snoc_spec {κ : _root_.Address → KKey} {nP : Nat}
    {es : List AuxDerivedEntry} {e : AuxDerivedEntry} {l v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::snoc<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [l, v] h r h' cs)
    (hl : RepList nwDerivedEnum (AuxBridgeRep κ nP) h es l)
    (he : AuxBridgeRep κ nP h e v) :
    RepList nwDerivedEnum (AuxBridgeRep κ nP) h' (es ++ [e]) r := by
  have h1 := Lib.Lists.snoc_spec (t := nwEntryTy) (R := AuxBridgeRep κ nP)
    (fun _ _ _ _ ext rep => auxBridgeRep_mono ext rep)
    (by rw [Obs.Names.«Lists::snoc<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact hl) he
  rwa [Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol] at h1

private theorem kexpr_take_tm_spec {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {xs : List KExpr} {l r : SourceValue F} {n : F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::take<&KernelTypes::KExprNode>» [l, .field n] h r h' cs)
    (hl : RepList kexprListEnum (fun hp A q => Tm κ d Γ hp 0 A q) h xs l) :
    n.val ≤ xs.length ∧
      RepList kexprListEnum (fun hp A q => Tm κ d Γ hp 0 A q) h' (xs.take n.val) r := by
  have h1 := Lib.Lists.take_spec (t := .ptr (.named "KernelTypes::KExprNode" []))
    (R := fun hp A q => Tm κ d Γ hp 0 A q)
    (fun _ _ _ _ ext rep => rep.mono ext)
    (by rw [Obs.Names.«Lists::take<&KernelTypes::KExprNode>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hl)
  refine ⟨h1.1, ?_⟩
  simpa [kexprListEnum, Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] using h1.2

private theorem scopedKey_inj_nb {c : ScopedCtx} (hef : CoreEnvFacts c.toCtx) {a₁ a₂ : _root_.Address}
    (h1 : c.κ a₁ ≠ unresolvedKey) (heq : c.κ a₁ = c.κ a₂) : a₁ = a₂ := by
  have h2 : c.κ a₂ ≠ unresolvedKey := by rwa [← heq]
  have hk1 : Core.keyOf c.t a₁ = Core.keyOf c.t a₂ := by
    rw [← c.key_eq h1, ← c.key_eq h2, heq]
  exact Core.keyOf_inj hef.tableWf hk1

private theorem nat_eq_of_field_eq_nb {a b : Nat}
    (ha : a < 18446744069414584321) (hb : b < 18446744069414584321)
    (h : (.field (a : F) : SourceValue F) = .field (b : F)) : a = b := by
  injection h with hf
  have h1 := congrArg ZMod.val hf
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1

private theorem get_ci_ind_nctors {addr ptr : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {a : Bytes.Address}
    {nl ty np ni nc u blk idx : SourceValue F}
    (ev : ObsFn W "Ingress::get_ci" [addr] h ptr h' cs)
    (hbounded : Bounded cs)
    (ha : Bytes.RepAddressRef addrTy h a addr)
    (hld_ind : loadValue h' ptr =
      .ok (.construct kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx])) :
    ∃ (blkBytes : ByteArray) (cb : Ixon.Constant) (xs : Array Ixon.MutConst)
      (ind : Ixon.Inductive) (b : Bytes.Address) (i : F),
      Hashed cs blkBytes ∧
      IxVM.V05.blake3 blkBytes = ixAddr b ∧
      IxVM.V05.Ixon.deConstantExact blkBytes = .ok cb ∧
      Bytes.RepAddressRef addrTy h' b blk ∧
      idx = .field i ∧
      ZMod.val i < 2 ^ 56 ∧
      cb.info = .muts xs ∧
      xs[ZMod.val i]? = some (.indc ind) ∧
      nc = .field (ind.ctors.size : F) ∧
      ind.ctors.size < 2 ^ 56 := by
  obtain ⟨_, rawBytes, cm, _, _, _, _, _, _, _, hres⟩ := Ingress.get_ci_spec hbounded ha ev
  unfold Ingress.GetCIRawResult at hres
  cases hinfo : cm.info with
  | defn d =>
    rw [hinfo] at hres
    obtain ⟨_, hld, _, _, _, _, rfl, _, _⟩ := hres
    have heq := Except.ok.inj (hld.symm.trans hld_ind)
    unfold Ingress.defnValShape at heq
    cases hk : d.kind <;> simp [hk, Core.kciEnum] at heq
  | axio _ =>
    rw [hinfo] at hres; obtain ⟨_, hld, _, _, rfl, _⟩ := hres
    have heq := Except.ok.inj (hld.symm.trans hld_ind); simp [Core.kciEnum] at heq
  | quot _ =>
    rw [hinfo] at hres; obtain ⟨_, hld, _, _, rfl, _⟩ := hres
    have heq := Except.ok.inj (hld.symm.trans hld_ind); simp [Core.kciEnum] at heq
  | recr _ =>
    rw [hinfo] at hres
    obtain ⟨_, hld, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _, _⟩ := hres
    have heq := Except.ok.inj (hld.symm.trans hld_ind); simp [Core.kciEnum] at heq
  | dPrj _ =>
    rw [hinfo] at hres
    obtain ⟨_, _, _, _, d, _, _, _, _, _, _, _, hld, _, _, _, _, rfl, _, _⟩ := hres
    have heq := Except.ok.inj (hld.symm.trans hld_ind)
    unfold Ingress.defnValShape at heq
    cases hk : d.kind <;> simp [hk, Core.kciEnum] at heq
  | cPrj _ =>
    rw [hinfo] at hres
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hld,
      _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := hres
    have heq := Except.ok.inj (hld.symm.trans hld_ind); simp [Core.kciEnum] at heq
  | rPrj _ =>
    rw [hinfo] at hres
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hld,
      _, _, _, _, _, _, _, _, _, _, _, _, rfl, _, _⟩ := hres
    have heq := Except.ok.inj (hld.symm.trans hld_ind); simp [Core.kciEnum] at heq
  | muts _ =>
    rw [hinfo] at hres; exact False.elim hres
  | iPrj p =>
    rw [hinfo] at hres
    obtain ⟨hidx56, blkBytes, cb, xs, ind, _,
      hhB, haB, hexB, _, hcb, hxs, hld,
      _, _, _, hctors56, _, _, _, b, hb_eq, hb_rep, rfl, _⟩ := hres
    have hv_eq := Except.ok.inj (hld.symm.trans hld_ind)
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hv_eq
    rcases hv_eq with ⟨_, _, _, _, _, _, hnc_eq, _, hblk_eq, hidx_eq⟩
    subst hblk_eq
    let i : F := (p.idx.toNat : F)
    have hpow56 : (72057594037927936 : Nat) = 2 ^ 56 := by decide
    have hval_i : ZMod.val i = p.idx.toNat :=
      ZMod.val_natCast_of_lt (Nat.lt_trans hidx56 (by decide))
    refine ⟨blkBytes, cb, xs, ind, b, i, hhB, by rw [hb_eq]; exact haB, hexB, hb_rep,
      hidx_eq.symm, by rw [hval_i, ← hpow56]; exact hidx56, hcb,
      by rw [hval_i]; simpa only [Array.getElem?_toList] using hxs,
      hnc_eq.symm, by rw [← hpow56]; exact hctors56⟩

/-- Invariant on Pass-2 `derived` entries during `KernelModeled::nested_walk`:
- non-auxiliary entries are members of the root block `B` at `e.us = (List.range ind.lvls.toNat).map .param`;
- auxiliary entries resolve in `cS₀.env` and have uniform own-level occurrences (`ConstsAtLevels`)
  on every parameter expression. -/
def AuxBridgeInv (cS₀ : ScopedCtx) (B : _root_.Address)
    (memberNames : List KKey) (lps : List LevelParam) (nP : Nat)
    (members : List ModeledMemberData) (e : AuxDerivedEntry) : Prop :=
  (e.isAux = false →
    (∃ mIdx < members.length, ixAddr e.addr = iprjAddr B mIdx) ∧
    e.us = lps.map .param) ∧
  (e.isAux = true →
    cS₀.κ (ixAddr e.addr) ≠ unresolvedKey ∧
    ∀ s ∈ e.sp, ConstsAtLevels memberNames (lps.map .param) s)

/-- `KernelCheck::flat_originals_walk` at `off = 0`: produces `AuxDerivedEntry` entries whose
addresses are `iprjAddr (ixAddr ba) pos` and levels are `(List.range ind.lvls.toNat).map .param`
for each `.indc` in `cur`. -/
private theorem flat_originals_walk_bridge {cS₁ : ScopedCtx} {nP : Nat}
    {ba : Bytes.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hcbMuts : cb.info = .muts ms) :
    ∀ (cur : List Ixon.MutConst) (pos : Nat)
      {xall xcur xba r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      Bounded cs →
      (∀ {bytes : ByteArray} {cb' : Ixon.Constant} {cs' : List (Call F)},
        (∀ cl ∈ cs', cl ∈ cs) →
        Hashed cs' bytes → IxVM.V05.blake3 bytes = ixAddr ba →
        IxVM.V05.Ixon.deConstantExact bytes = .ok cb' → cb' = cb) →
      pos + cur.length = ms.size →
      (∀ i m, cur[i]? = some m → ms[pos + i]? = some m) →
      Specs.Callees.MembersRep h ms.toList xall →
      Specs.Callees.MembersRep h cur xcur →
      Bytes.RepAddressRef addrTy h ba xba →
      ObsFn W "KernelCheck::flat_originals_walk"
        [xall, xcur, xba, .field 0, .field (pos : F)] h r h' cs →
      ∃ os : List AuxDerivedEntry,
        RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h' os r ∧
        ∀ e ∈ os, e.isAux = false ∧
          ∃ idx ind, idx < ms.size ∧ ms[idx]? = some (.indc ind) ∧
            ixAddr e.addr = iprjAddr (ixAddr ba) idx ∧
            e.us = (List.range ind.lvls.toNat).map .param := by
  intro cur
  induction cur with
  | nil =>
    intro pos xall xcur xba r h h' cs _ _ _ _ _ hcur _ ev
    match Obs.«KernelCheck::flat_originals_walk».obs ev with
    | .Nil (he24 := hr0) (hm23 := hm0) .. =>
      cases hr0; cases hm0
      exact ⟨[], .nil (by simp [nwDerivedEnum]), fun _ hm => nomatch hm⟩
    | .Cons_Indc (ld12 := ld) .. | .Cons_other (ld12 := ld) .. =>
      obtain ⟨_, _, hcons, -, -⟩ := RepList.cons_of_load hcur ld
      cases hcons
  | cons m rest ih =>
    intro pos xall xcur xba r h h' cs hbd hdec_eq hlen hidx hall hcur rba ev
    have hm_at : ms[pos]? = some m := by simpa using hidx 0 m rfl
    have hidx' : ∀ i m', rest[i]? = some m' → ms[(pos + 1) + i]? = some m' := fun i m' hi => by
      have h1 := hidx (i + 1) m' (by simpa using hi)
      rwa [show pos + (i + 1) = (pos + 1) + i by omega] at h1
    match Obs.«KernelCheck::flat_originals_walk».obs ev with
    | .Nil (ld12 := ld) .. => cases RepList.nil_of_load hcur ld
    | .Cons_Indc (x_rest := xrest) (v68 := xpaddr) (m69 := m1) (cs79 := cs1)
        (v106 := vci) (m107 := m2) (p114 := pci) (cs120 := cs2)
        (v213 := vnl) (m214 := m3) (cs216 := cs3) (v222 := vlvls) (m223 := m4) (cs233 := cs4)
        (v268 := vtail) (m295 := m5) (m315 := m6) (cs323 := cs5) (v330 := vpos1)
        (ld12 := ld) (ev81 := evpa) (ev122 := eviprj) (ld116 := ldci) (sg221 := sg)
        (ev235 := evlvls) (he263 := hr0) (hm262 := hm0) (hm303 := hm1) (op372 := op1)
        (ev325 := evrec) (hc374 := hc) .. =>
      cases hr0; cases hm0; cases hm1
      obtain ⟨m', rest', h1, hm', hrest⟩ := RepList.cons_of_load hcur ld
      injection h1 with h1m h1r; subst h1m h1r
      cases m with
      | defn _ => obtain ⟨_, hshape⟩ := hm'; simp [Core.Specs.Callees.mutCtor] at hshape
      | recr _ => obtain ⟨_, hshape⟩ := hm'; simp [Core.Specs.Callees.mutCtor] at hshape
      | indc ind =>
        obtain ⟨ext1, -, -, mc, ma, hmc, rma, hma, -⟩ :=
          Ingress.projection_addr_hashed_spec hall rba evpa
        have hbd2 : Bounded cs2 := RomBound.bounded_mono hbd (fun c hc' => by rw [hc]; simp [hc'])
        obtain ⟨ext2, -, blkBytes, cb', ms', ind', _, vci', hhB, haB, hexB, -, hcb', hms',
          -, hld', hrawI⟩ :=
          Ingress.get_ci_iprj_spec hbd2 (Bytes.repAddressRef_heapMono₂ addrTy ext1 rba) eviprj
        have hcb_eq : cb' = cb := hdec_eq (fun cl hcl => by rw [hc]; simp [hcl]) hhB haB hexB
        subst cb'
        have hms_eq := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hcbMuts)
        subst ms'
        have hpos_val : ZMod.val (pos : F) = pos := by
          have hsz : pos < ms.size := (Array.getElem?_eq_some_iff.mp hm_at).1
          obtain ⟨c0, hc0, -, inp, hargs, hrep⟩ := hhB
          have hbl : blkBytes.size < 2 ^ 39 := by
            have hlt := RomBound.bounded_length_lt hbd2 hc0 (by rw [hargs]; simp) hrep
            change blkBytes.data.toList.length < 2 ^ 39 at hlt
            have hsz' : blkBytes.size = blkBytes.data.toList.length := by
              simp only [ByteArray.size, Array.length_toList]
            omega
          have := IxVM.V05.Ixon.deConstantExact_resource_bound blkBytes cb hexB
          have := Claim.muts_size_le hcbMuts
          have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
          exact ZMod.val_natCast_of_lt (by omega)
        rw [hpos_val] at hmc hma hms' hrawI
        have hmc' : ms[pos]? = some mc := by rw [← Array.getElem?_toList]; exact hmc
        have hmc_eq : mc = .indc ind := Option.some.inj (hmc'.symm.trans hm_at)
        subst hmc_eq
        have hind_eq : ind' = ind := by
          have : ms[pos]? = some (.indc ind') := by rw [← Array.getElem?_toList]; exact hms'
          exact Ixon.MutConst.indc.inj (Option.some.inj (this.symm.trans hm_at))
        subst ind'
        rw [hld'] at ldci; injection ldci with hv; subst hv
        obtain ⟨hnl_lt, _, _, _, _, _, _, _, _, _, hshape, _⟩ := hrawI
        have hsg : vnl = .field (ind.lvls.toNat : F) ∧ m3 = m2 := by
          cases sg with
          | Induct _ _ _ _ _ _ _ _ hv hr hh _ =>
            rw [hshape] at hv
            injection hv with _ _ hl; injection hl with h1 _; exact ⟨hr.trans h1.symm, hh⟩
          | other hne _ _ _ => exact (hne _ rfl hshape).elim
        obtain ⟨rfl, hm3⟩ := hsg; subst m3
        have evlvls' : ObsFn W "KernelCheck::build_param_lvls_range"
            [.field ((0 : Nat) : F), .field (ind.lvls.toNat : F), .field ((0 : Nat) : F)]
            m2 vlvls m4 cs4 := by simpa using evlvls
        have hlvls := Binding.FamilyRecon.build_param_lvls_range_spec 0 ind.lvls.toNat (by omega)
          ind.lvls.toNat 0 (by omega) evlvls'
        simp only [List.drop_zero, Nat.zero_add] at hlvls
        have hma_iprj : ixAddr ma = iprjAddr (ixAddr ba) pos := hma
        have hop1 : vpos1 = .field ((pos + 1 : Nat) : F) := by
          simp only [evalBinOp, Except.ok.injEq] at op1
          rw [← op1]; push_cast; rfl
        subst hop1
        have ext14 := ext1.trans (ext2.trans evlvls.heap_extends)
        have ext45 : Heap.Extends m4 (m4 ++ [.construct kexprListEnum "Nil" []]) := Heap.Extends.snoc _ _
        have ext15 := ext14.trans ext45
        obtain ⟨os, hrep_os, hos_inv⟩ := ih (pos + 1)
          (RomBound.bounded_mono hbd (fun c hc' => by rw [hc]; simp [hc']))
          (fun hsub' hh' ha' hex' => hdec_eq (fun cl hcl => by rw [hc]; simp [hsub' cl hcl]) hh' ha' hex')
          (by simp at hlen; omega) hidx'
          (repList_heapMono₂ _ (fun _ _ _ _ _ h => h) ext15 hall)
          (repList_heapMono₂ _ (fun _ _ _ _ _ h => h) ext15 hrest)
          (Bytes.repAddressRef_heapMono₂ addrTy ext15 rba) evrec
        have ext_m4_m6 := ext45.trans evrec.heap_extends
        have ext_m1_m6 := ext2.trans (evlvls.heap_extends.trans ext_m4_m6)
        let us₀ : List KLevel := (List.range ind.lvls.toNat).map .param
        have hus₀_rep : RepKLevelList m6 us₀ vlvls := hlvls.mono ext_m4_m6
        have hentry : AuxBridgeRep cS₁.κ nP m6 ⟨ma, false, [], us₀⟩
            (.tuple [xpaddr, .field 0, .ptr (.enum kexprListEnum) m4.length, vlvls]) :=
          ⟨xpaddr, .field 0, .ptr (.enum kexprListEnum) m4.length, vlvls, rfl,
            Bytes.repAddressRef_heapMono₂ addrTy ext_m1_m6 rma, ⟨fun _ => rfl, fun _ => rfl⟩,
            hus₀_rep, fun hf => nomatch hf⟩
        have hcons_rep : RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP)
            (m6 ++ [.construct nwDerivedEnum "Cons"
              [.tuple [xpaddr, .field 0, .ptr (.enum kexprListEnum) m4.length, vlvls], vtail]])
            (⟨ma, false, [], us₀⟩ :: os) (.ptr (.enum nwDerivedEnum) m6.length) :=
          .cons (by simp [nwDerivedEnum])
            (auxBridgeRep_mono (Heap.Extends.snoc _ _) hentry)
            (auxBridgeList_mono (Heap.Extends.snoc _ _) hrep_os)
        refine ⟨⟨ma, false, [], us₀⟩ :: os, hcons_rep, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hmem
        · exact ⟨rfl, pos, ind, (Array.getElem?_eq_some_iff.mp hm_at).1, hm_at, hma_iprj, rfl⟩
        · exact hos_inv e hmem
    | .Cons_other (x_m := xm) (x_rest := xrest) (cs382 := cs1) (v389 := vpos1) (ld12 := ld)
        (hne375 := hne) (op431 := op1) (ev384 := evrec) (hc433 := hc) .. =>
      obtain ⟨m', rest', h1, hm', hrest⟩ := RepList.cons_of_load hcur ld
      injection h1 with h1m h1r; subst h1m h1r
      cases m with
      | indc _ => obtain ⟨_, hshape⟩ := hm'; exact (hne _ rfl hshape).elim
      | defn _ | recr _ =>
        have hop1 : vpos1 = .field ((pos + 1 : Nat) : F) := by
          simp only [evalBinOp, Except.ok.injEq] at op1
          rw [← op1]; push_cast; rfl
        subst hop1
        exact ih (pos + 1) (RomBound.bounded_mono hbd (fun c hc' => by rw [hc]; simp [hc']))
          (fun hsub' hh' ha' hex' => hdec_eq (fun cl hcl => by rw [hc]; simp [hsub' cl hcl]) hh' ha' hex')
          (by simp at hlen; omega) hidx' hall hrest rba evrec

/-- `KernelCheck::build_flat_originals(ba, 0)` on a `.muts ms` block. -/
private theorem build_flat_originals_bridge {cS₁ : ScopedCtx} {nP : Nat}
    {ba : Bytes.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {xba r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hbd : Bounded cs)
    (hcbMuts : cb.info = .muts ms)
    (hdec_eq : ∀ {bytes : ByteArray} {cb' : Ixon.Constant} {cs' : List (Call F)},
      (∀ cl ∈ cs', cl ∈ cs) →
      Hashed cs' bytes → IxVM.V05.blake3 bytes = ixAddr ba →
      IxVM.V05.Ixon.deConstantExact bytes = .ok cb' → cb' = cb)
    (rba : Bytes.RepAddressRef addrTy h ba xba)
    (ev : ObsFn W "KernelCheck::build_flat_originals" [xba, .field 0] h r h' cs) :
    ∃ os : List AuxDerivedEntry,
      RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h' os r ∧
      ∀ e ∈ os, e.isAux = false ∧
        ∃ idx ind, idx < ms.size ∧ ms[idx]? = some (.indc ind) ∧
          ixAddr e.addr = iprjAddr (ixAddr ba) idx ∧
          e.us = (List.range ind.lvls.toNat).map .param := by
  match Obs.«KernelCheck::build_flat_originals».obs ev with
  | .Muts (m2 := m2) (cs12 := cs1) (x_members := xmem) (cs92 := cs2) (ev14 := evld)
      (ev94 := evwalk) (hc134 := hc) .. =>
    obtain ⟨_, bytes, cb', hh, ha, hex, _, _, _, _, _, _, rep⟩ :=
      Ingress.load_verified_constant_decode rba evld
    have hcb_eq : cb' = cb := hdec_eq (fun cl hcl => by rw [hc]; simp [hcl]) hh ha hex
    subst cb'
    obtain ⟨iv, _, _, _, _, hv, hinfo⟩ := rep.toConstShapeRep
    rw [hcbMuts] at hinfo
    obtain ⟨xm, hshape, hms⟩ := hinfo
    injection hv with _ _ hl; injection hl with hm _
    rw [hshape] at hm
    injection hm with _ _ hml; injection hml with hx; subst hx
    have evwalk' : ObsFn W "KernelCheck::flat_originals_walk"
        [xmem, xmem, xba, .field 0, .field ((0 : Nat) : F)] m2 r h' cs2 := by simpa using evwalk
    exact flat_originals_walk_bridge hcbMuts ms.toList 0
      (RomBound.bounded_mono hbd (fun c hc' => by rw [hc]; simp [hc']))
      (fun hsub' hh' ha' hex' => hdec_eq (fun cl hcl => by rw [hc]; simp [hsub' cl hcl]) hh' ha' hex')
      (by simp) (fun i m hm => by simpa [← Array.getElem?_toList] using hm)
      hms hms (Bytes.repAddressRef_heapMono₂ addrTy evld.heap_extends rba) evwalk'
  | .other_Induct (cs12 := cs1) (ev14 := evld) (hne135 := hne) (hc332 := hc) ..
  | .other_other (cs12 := cs1) (ev14 := evld) (hne135 := hne) (hc345 := hc) .. =>
    obtain ⟨_, bytes, cb', hh, ha, hex, _, _, _, _, _, _, rep⟩ :=
      Ingress.load_verified_constant_decode rba evld
    have hcb_eq : cb' = cb := hdec_eq (fun cl hcl => by rw [hc]; simp [hcl]) hh ha hex
    subst cb'
    obtain ⟨iv, _, _, _, _, hv, hinfo⟩ := rep.toConstShapeRep
    rw [hcbMuts] at hinfo
    obtain ⟨xm, hshape, -⟩ := hinfo
    injection hv with _ _ hl; injection hl with hm _
    rw [hshape] at hm
    exact (hne [xm] rfl hm).elim

/-- `KernelModeled::add_block_members` preserves `AuxBridgeRep` and `AuxBridgeInv` without
needing `aux_entry_in_spec` (in the `.n1` branch `acc` is unchanged; in `.other` a valid auxiliary
entry is appended). -/
private theorem add_block_members_bridge {cS₀ cS₁ : ScopedCtx} {B : _root_.Address}
    {memberNames : List KKey} {lps : List LevelParam} {nP : Nat}
    {members : List ModeledMemberData} :
    ∀ (ms acc : List AuxDerivedEntry) {sp : List KExpr} {us : List KLevel}
      {xm xsp xus xacc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      ObsFn W "KernelModeled::add_block_members" [xm, xsp, xus, xacc] h r h' cs →
      RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h ms xm →
      RepList kexprListEnum (fun hp A q => Tm cS₁.κ nP (fun _ => .sort .zero) hp 0 A q) h sp xsp →
      RepKLevelList h us xus →
      RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h acc xacc →
      (∀ e ∈ ms, cS₀.κ (ixAddr e.addr) ≠ unresolvedKey) →
      (∀ s ∈ sp, ConstsAtLevels memberNames (lps.map .param) s) →
      (∀ e ∈ acc, AuxBridgeInv cS₀ B memberNames lps nP members e) →
      ∃ res : List AuxDerivedEntry,
        RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h' res r ∧
        acc.length ≤ res.length ∧
        ∀ e ∈ res, AuxBridgeInv cS₀ B memberNames lps nP members e := by
  intro ms
  induction ms with
  | nil =>
    intro acc sp us xm xsp xus xacc r h h' cs ev hms _ _ hacc _ _ hinv
    match Obs.«KernelModeled::add_block_members».obs ev with
    | .Nil (he21 := hr0) (he22 := hh0) .. =>
      cases hr0; cases hh0
      exact ⟨acc, hacc, Nat.le_refl _, hinv⟩
    | .Cons (ld12 := ld) .. =>
      obtain ⟨_, _, hcons, -, -⟩ := RepList.cons_of_load hms ld
      cases hcons
  | cons m rest ih =>
    intro acc sp us xm xsp xus xacc r h h' cs ev hms hsp hus hacc hms_res hsp_cal hinv
    match Obs.«KernelModeled::add_block_members».obs ev with
    | .Nil (ld12 := ld) .. => cases RepList.nil_of_load hms ld
    | .Cons (x_rest := xrest) (x_maddr := xmaddr) (v194 := vacc') (m195 := m1)
        (cs197 := cs1) (cs206 := cs2) (ld12 := ld) (sg202 := sg) (ev208 := evrec)
        (hc241 := hc) .. =>
      obtain ⟨m', rest', h1, hm', hrest⟩ := RepList.cons_of_load hms ld
      injection h1 with h1m h1r; subst h1m h1r
      obtain ⟨xmaddr', _, _, _, htup, rma, -, -, -⟩ := hm'
      injection htup with hl; injection hl with h1 _; subst h1
      have hstep : ∃ (acc1 : List AuxDerivedEntry) (ext : Heap.Extends h m1),
          RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) m1 acc1 vacc' ∧
          acc.length ≤ acc1.length ∧
          ∀ e ∈ acc1, AuxBridgeInv cS₀ B memberNames lps nP members e := by
        cases sg with
        | n1 m81 cs92 evin hr hh _ =>
          subst hr hh
          exact ⟨acc, evin.heap_extends, auxBridgeList_mono evin.heap_extends hacc,
            Nat.le_refl _, hinv⟩
        | other v80 m81 cs92 cs142 evin _ evsn _ =>
          have ext1 := evin.heap_extends
          have hentry : AuxBridgeRep cS₁.κ nP m81
              ⟨m.addr, true, sp, us⟩ (.tuple [xmaddr, .field 1, xsp, xus]) :=
            ⟨xmaddr, .field 1, xsp, xus, rfl,
              Bytes.repAddressRef_heapMono₂ addrTy ext1 rma,
              Iff.intro (fun hf => by cases hf) (fun h10 => absurd (Value.field.inj h10) (by decide)),
              hus.mono ext1,
              fun _ => repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) ext1 hsp⟩
          have hsn := auxBridge_snoc_spec evsn (auxBridgeList_mono ext1 hacc) hentry
          refine ⟨acc ++ [⟨m.addr, true, sp, us⟩], ext1.trans evsn.heap_extends, hsn,
            by simp, fun e he => ?_⟩
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with hm | rfl
          · exact hinv e hm
          · exact ⟨(fun hf => nomatch hf), fun _ => ⟨hms_res m (List.mem_cons_self ..), hsp_cal⟩⟩
      obtain ⟨acc1, ext1, hacc1, hlen1, hinv1⟩ := hstep
      obtain ⟨res, hrep_res, hlen_res, hinv_res⟩ := ih acc1 evrec
        (auxBridgeList_mono ext1 hrest)
        (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) ext1 hsp)
        (hus.mono ext1) hacc1
        (fun e he => hms_res e (List.mem_cons_of_mem _ he)) hsp_cal hinv1
      exact ⟨res, hrep_res, hlen1.trans hlen_res, hinv_res⟩

mutual

/-- `KernelModeled::occ_scan` preserves `AuxDerivedEntryRep cS₁.κ nP (fun _ => .sort .zero)` and
`AuxBridgeInv`, using `OccSeenTm` to keep binder depth `d ≤ 2^39`. -/
private theorem occ_scan_bridge {cS₀ cS₁ : ScopedCtx} {rom : ROM F}
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {lps : List LevelParam} {nP : Nat} {members : List ModeledMemberData}
    {cs_root : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hκ₁_mems : ∀ i < memberNames.length, memberNames[i]? = some (cS₁.κ (iprjAddr B i)))
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hef₁ : CoreEnvFacts cS₁.toCtx)
    (hlf₀ : ScopedLoadFacts cS₀) (hcont₀ : InstalledContFacts cS₀)
    (hgood_root : CoreGood cS₀ cs_root)
    (hvalid : rom.Valid) (hbound : ROMAddressesAtMost rom (2 ^ 39))
    (hmload : ModeledMemberLoadAt cS₀.κ cS₁.κ cS₀.t b₀ nP cs_root members)
    {E : KExpr} {d : Nat} {acc : List AuxDerivedEntry} {seen : List (F × Nat)}
    {xblk xe xacc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ c ∈ cs, c ∈ cs_root) (hcar : CallsInROM rom cs)
    (hrep : ∃ w, Represents rom h xe w) (hseen : OccSeenTm rom cS₁.κ E seen)
    (hd_eq : seen.length = d)
    (rba : Bytes.RepAddressRef addrTy h b₀ xblk)
    (hE : Tm cS₁.κ (nP + d) (fun _ => .sort .zero) h 0 E xe)
    (hcalE : ConstsAtLevels memberNames (lps.map .param) E)
    (hacc : RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h acc xacc)
    (hinv : ∀ e ∈ acc, AuxBridgeInv cS₀ B memberNames lps nP members e)
    (ev : ObsFn W "KernelModeled::occ_scan" [xblk, xe, .field (d : F), xacc] h r h' cs) :
    ∃ res : List AuxDerivedEntry,
      RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h' res r ∧
      acc.length ≤ res.length ∧
      ∀ e ∈ res, AuxBridgeInv cS₀ B memberNames lps nP members e := by
  have sub : ∀ {cs' : List (Call F)}, (∀ c ∈ cs', c ∈ cs) → ∀ c ∈ cs', c ∈ cs_root :=
    fun hs c hc => hsub c (hs c hc)
  have car : ∀ {cs' : List (Call F)}, (∀ c ∈ cs', c ∈ cs) → CallsInROM rom cs' :=
    fun hs c hc => hcar c (hs c hc)
  have bnd_sub : ∀ {cs' : List (Call F)}, (∀ c ∈ cs', c ∈ cs) → Bounded cs' :=
    fun hs => RomBound.bounded_mono hgood_root.bounded (sub hs)
  have hd_le : d ≤ 2 ^ 39 := by rw [← hd_eq]; exact occSeenTm_length_le hbound hseen
  have mkExt : ∀ (m26 m2 : Heap F),
      m26 = h ++ [.construct addrListEnum "Nil" []] →
      m2 = m26 ++ [.construct addrListEnum "Cons" [xblk, .ptr (.enum addrListEnum) h.length]] →
      Heap.Extends h m2 := fun m26 m2 h1 h2 => by
    subst h1 h2; exact (Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)
  match Obs.«KernelModeled::occ_scan».obs ev with
  | .n0 (m2 := m2) (m26 := m26) (hm12 := hm12) (hm34 := hm34) (ev_yanxknqt := evm)
      (he74 := hr0) (he75 := hh0) .. =>
    cases hr0; cases hh0
    exact ⟨acc, auxBridgeList_mono ((mkExt m26 m2 hm34 hm12).trans evm.heap_extends) hacc,
      Nat.le_refl _, hinv⟩
  | .other_App_Const_Induct_n1 (m2 := m2) (m26 := m26) (m39 := m3) (cs_ejheattv := cs1)
      (m113 := m4) (cs_lffdlqmw := cs2) (x_head := xhd) (x_args := xargs)
      (x_c := xc) (x_us := xus) (m177 := m5) (p185 := pci) (cs191 := cs3)
      (x_cnp := xcnp) (x_cblk := xcblk) (m396 := m6) (cs398 := cs4) (cs421 := cs8)
      (v424 := vorig) (v425 := vsp) (m429 := m7) (cs437 := cs5) (m456 := m9) (cs464 := cs7)
      (v467 := vtake) (m470 := m8) (cs478 := cs6)
      (hm12 := hm12) (hm34 := hm34) (ev_yanxknqt := evm) (ld92 := ldapp) (ev_catkzrqk := evsp)
      (ld158 := ldh) (ev193 := evci) (ld187 := ldci) (sg403 := sg)
      (ev439 := evorig) (ev480 := evtake) (ev466 := evlow) (ev423 := evadd) (hc518 := hc) .. =>
    have ext03 := (mkExt m26 m2 hm34 hm12).trans evm.heap_extends
    obtain ⟨hfn, hargs⟩ := collect_spine_zeta_tm (hE.mono ext03)
      (bnd_sub fun c hc' => by rw [hc]; simp [hc']) evsp
    obtain ⟨ca, us, hfn_eq, rca, rus⟩ := hfn.const_of_load ldh
    have hcal_args : ∀ a ∈ E.getAppArgs, ConstsAtLevels memberNames (lps.map .param) a :=
      (constsAtLevels_getApp_split hcalE).2
    have hres_ca₁ : cS₁.κ (ixAddr ca) ≠ unresolvedKey := by
      rw [hfn_eq] at hfn; exact hfn.const_key_ne
    -- Prove `cS₁.κ (ixAddr ca)` is not in `memberNames` because `sg` proved `cblk ≠ B`.
    have hsg_ne : Heap.Extends m5 m6 ∧
        ∀ (bC : Bytes.Address), Bytes.RepAddressRef addrTy m5 bC xcblk → ixAddr bC ≠ B := by
      cases sg with
      | n1 _ _ _ hr _ _ => exact absurd (Value.field.inj hr) (by decide)
      | other_n1 _ _ _ _ _ _ _ _ _ _ _ _ hr _ _ => exact absurd (Value.field.inj hr) (by decide)
      | other_other _ _ _ _ _ _ _ _ _ _ _ _ _ evaeq hne1 evlen evlt _ evtk evam _ =>
        refine ⟨evaeq.heap_extends.trans (evlen.heap_extends.trans (evlt.heap_extends.trans
          (evtk.heap_extends.trans evam.heap_extends))), fun bC rbC heqB => ?_⟩
        obtain ⟨hva, _⟩ := Lib.address_eq_spec evaeq rbC
          (Bytes.repAddressRef_heapMono₂ addrTy (ext03.trans (evsp.heap_extends.trans evci.heap_extends)) rba)
        have hbeq : bC = b₀ := Claim.ixAddr_injective (heqB.trans hb₀.symm)
        rw [hbeq] at hva
        simp only [↓reduceIte] at hva
        exact hne1 hva
    obtain ⟨ext56, hblk_ne_fn⟩ := hsg_ne
    have hnot_mem : memberNames.contains (cS₁.κ (ixAddr ca)) = false := by
      by_contra hmem
      have hm_true : memberNames.contains (cS₁.κ (ixAddr ca)) = true := by
        cases h : memberNames.contains (cS₁.κ (ixAddr ca)) <;> simp_all
      have hm_in : cS₁.κ (ixAddr ca) ∈ memberNames := List.contains_iff_mem.mp hm_true
      obtain ⟨mIdx, hmIdx, hget⟩ := List.mem_iff_getElem.mp hm_in
      have hm_at : memberNames[mIdx]? = some (cS₁.κ (ixAddr ca)) := by
        rw [List.getElem?_eq_getElem hmIdx, hget]
      have hκm := hκ₁_mems mIdx hmIdx
      rw [hκm] at hm_at
      injection hm_at with hκ_eq
      have hca_eq : ixAddr ca = iprjAddr (ixAddr b₀) mIdx := by
        rw [hb₀]
        exact scopedKey_inj_nb hef₁ hres_ca₁ hκ_eq.symm
      obtain ⟨M, -, -, -, hload_m⟩ := hmload mIdx (by omega)
      obtain ⟨_, _, _, _, _, mblk', b_m, hld_m, hb_m_rep, hb_m_ix, -, -, -, -, -, -⟩ :=
        hload_m xc pci ca m4 m5 cs3 (sub fun c hc' => by rw [hc]; simp [hc']) rca hca_eq evci
      rw [ldci] at hld_m
      injection hld_m with hv; injection hv with _ _ hl
      injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
      injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
      injection hl with hblk_eq _
      subst hblk_eq
      exact hblk_ne_fn b_m hb_m_rep (hb_m_ix.trans hb₀)
    have hκ0_eq : cS₀.κ (ixAddr ca) = cS₁.κ (ixAddr ca) :=
      hκ_off_mems (ixAddr ca) (not_isProjMarker_of_size (ixAddr_size ca)) hres_ca₁ hnot_mem
    have hres_ca0 : cS₀.κ (ixAddr ca) ≠ unresolvedKey := by rwa [hκ0_eq]
    have hcg3 : CoreGood cS₀ cs3 := hgood_root.sub (sub fun c hc' => by rw [hc]; simp [hc'])
    have hall3 : cS₀.allowedTop "Ingress::get_ci" [xc] m4 :=
      hgood_root.allowedTop (hsub _ (by rw [hc]; simp))
    obtain ⟨ciC, hfind_ciC, hciC_rep⟩ := hlf₀.getCI xc pci m4 m5 cs3 ca evci hall3 hres_ca0 hcg3 rca
    rcases hciC_rep with ⟨ci_v, hld_ciC, hciC_v⟩
    rw [ldci] at hld_ciC; injection hld_ciC with hveq
    match hciC_v with
    | .induct (cv := cvC) (caps := capsC) _ hcounts_ci hkey_ci =>
      injection hveq with _ _ hargs_ci
      injection hargs_ci with _ hargs_ci; injection hargs_ci with _ hargs_ci
      injection hargs_ci with hnp_eq hargs_ci; injection hargs_ci with _ hargs_ci
      injection hargs_ci with _ hargs_ci; injection hargs_ci with _ hargs_ci
      injection hargs_ci with hblk_eq hargs_ci; injection hargs_ci with hidx_eq _
      subst hnp_eq hblk_eq hidx_eq
      obtain ⟨bCblk, iv_a, hbCblk, hiv_eq, hcvC_key⟩ := hkey_ci
      subst hiv_eq
      have hC_name : cvC.name = cS₀.κ (ixAddr ca) := by
        have h0 := List.find?_some hfind_ciC
        simpa [Ix.Kernel.ConstantInfo.name, Ix.Kernel.ConstantInfo.toConstantVal] using h0
      have hca_iprj : ixAddr ca = iprjAddr (ixAddr bCblk) (ZMod.val iv_a) :=
        scopedKey_inj_nb hef₀ hres_ca0 (hC_name.symm.trans hcvC_key)
      obtain ⟨cm_ir, b_ir, i_ir, hcm_ir, hb_ir, _, hcm_ir_info⟩ :=
        hlf₀.inductRecord xc pci m4 m5 cs3 ca _ _ _ _ _ _ _ _
          evci hall3 hres_ca0 hcg3.raw rca ldci
      have hbir_eq : ixAddr b_ir = ixAddr bCblk :=
        Decl.repAddressRef_ixAddr_unique hb_ir hbCblk
      have hhas_mem : ∃ i cm ip cv caps,
          cS₀.env.find? (cS₀.κ (iprjAddr (ixAddr bCblk) i)) = some (.indInfo cv caps) ∧
          Ix.Cert.recordAt cS₀.E (iprjAddr (ixAddr bCblk) i) = some cm ∧
          cm.info = .iPrj ip ∧ ip.block = ixAddr bCblk :=
        ⟨ZMod.val iv_a, cm_ir, ⟨(ZMod.val i_ir).toUInt64, ixAddr b_ir⟩, cvC, capsC,
          by rwa [← hca_iprj], by rwa [← hca_iprj], hcm_ir_info, hbir_eq⟩
      obtain ⟨nPc, _, _, hnp_f, _, _, hnp_lt, _, _⟩ := hcounts_ci
      subst hnp_f
      -- Decode `bCblk` from `evorig` (`build_flat_originals`) via `hcont₀.muts_block`!
      have hblk_muts : ∃ (cbC : Ixon.Constant) (msC : Array Ixon.MutConst) (ak : Nat),
          Ix.Cert.recordAt cS₀.E (ixAddr bCblk) = some cbC ∧
          cbC.info = .muts msC ∧
          0 < ak ∧ ak ≤ msC.size ∧ ak < 72057594037927936 ∧
          (∀ i < msC.size, (∃ ind, msC[i]? = some (.indc ind)) ↔ i < ak) ∧
          (∀ i < ak, ∀ ind, msC[i]? = some (.indc ind) →
            cS₀.κ (iprjAddr (ixAddr bCblk) i) ≠ unresolvedKey) := by
        -- Extract hashed bytes of `bCblk` from `evci` via `get_ci_ind_nctors`!
        obtain ⟨blkBytes, cbC, msC, _, bC', _, hhB, haB, hexB, hbC'_rep, -, -, hcbC_muts, -, -, -⟩ :=
          get_ci_ind_nctors evci (bnd_sub fun c hc' => by rw [hc]; simp [hc']) rca ldci
        have hbC'_eq : ixAddr bC' = ixAddr bCblk :=
          Decl.repAddressRef_ixAddr_unique hbC'_rep hbCblk
        rw [hbC'_eq] at haB
        obtain ⟨msC', ak, hrecC, hmutsC, hak_pos, hak_le, hak_lt, hpref, hmemsC⟩ :=
          hcont₀.muts_block hhas_mem hcg3.raw hhB haB hexB
        exact ⟨cbC, msC', ak, hrecC, hmutsC, hak_pos, hak_le, hak_lt, hpref,
          fun i hi ind hind => (hmemsC i hi ind hind).1⟩
      obtain ⟨cbC, msC, ak, hrecC, hcbC_muts, hak_pos, hak_le, hak_lt, hpref, hmems_res⟩ := hblk_muts
      have hdec_eq : ∀ {bytes : ByteArray} {cb' : Ixon.Constant} {cs' : List (Call F)},
          (∀ cl ∈ cs', cl ∈ cs5) →
          Hashed cs' bytes → IxVM.V05.blake3 bytes = ixAddr bCblk →
          IxVM.V05.Ixon.deConstantExact bytes = .ok cb' → cb' = cbC := by
        intro bytes cb' cs' hsub' hh' ha' hex'
        have hcg' : CoreGood cS₀ cs' :=
          hgood_root.sub (fun cl hcl => sub (fun cl' hcl' => by rw [hc]; simp [hcl']) cl (hsub' cl hcl))
        obtain ⟨_, _, hrec', _, _, _, _, _, _⟩ := hcont₀.muts_block hhas_mem hcg'.raw hh' ha' hex'
        exact Option.some.inj (hrec'.symm.trans hrecC)
      obtain ⟨osC, hrep_osC, hosC_inv⟩ := build_flat_originals_bridge (cS₁ := cS₁) (nP := nP)
        (bnd_sub fun c hc' => by rw [hc]; simp [hc']) hcbC_muts hdec_eq
        (Bytes.repAddressRef_heapMono₂ addrTy ext56 hbCblk) evorig
      have hargs7 := repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e)
        (evci.heap_extends.trans (ext56.trans evorig.heap_extends)) hargs
      obtain ⟨-, htk⟩ := kexpr_take_tm_spec evtake hargs7
      have hlow := occ_params_lower_tm (by omega : d < 4611686018427387904)
        (E.getAppArgs.take (ZMod.val (nPc : F))) evlow
        (bnd_sub fun c hc' => by rw [hc]; simp [hc']) htk
      have ext_o_l := evorig.heap_extends.trans (evtake.heap_extends.trans evlow.heap_extends)
      have ext_5_l := ext56.trans ext_o_l
      have ext_0_l := ext03.trans (evsp.heap_extends.trans (evci.heap_extends.trans ext_5_l))
      obtain ⟨us_ex, rus_ex, -⟩ := rus
      refine add_block_members_bridge osC acc evadd
        (auxBridgeList_mono (evtake.heap_extends.trans evlow.heap_extends) hrep_osC)
        hlow (rus_ex.mono (evci.heap_extends.trans ext_5_l))
        (auxBridgeList_mono ext_0_l hacc) ?_ ?_ hinv
      · intro e he
        obtain ⟨-, idx, ind, hidx_lt, hind, haddr_eq, -⟩ := hosC_inv e he
        have hidx_ak : idx < ak := (hpref idx hidx_lt).mp ⟨ind, hind⟩
        rw [haddr_eq]
        exact hmems_res idx hidx_ak ind hind
      · intro s hs
        exact hcal_args s (List.mem_of_mem_take hs)
    | .axio _ | .opaq _ | .defn _ _ | .thm _ _ | .quot _ _ | .ctor _ _ _ _ _
    | .recr _ _ _ _ _ _ _ _ _ _ _ => simp [kciEnum] at hveq
  | .other_App_Const_Induct_other (m2 := m2) (m26 := m26) (m39 := m3) (cs_ejheattv := cs1)
      (m113 := m4) (cs_lffdlqmw := cs2) (x_head := xhd) (x_args := xargs)
      (m177 := m5) (cs191 := cs3) (m396 := m6) (cs398 := cs4) (cs526 := cs5)
      (hm12 := hm12) (hm34 := hm34) (ev_yanxknqt := evm) (ld92 := ldapp) (ev_catkzrqk := evsp)
      (ev193 := evci) (sg403 := sg) (ev528 := evlist) (hc561 := hc) .. =>
    have ext03 := (mkExt m26 m2 hm34 hm12).trans evm.heap_extends
    obtain ⟨-, hargs⟩ := collect_spine_zeta_tm (hE.mono ext03)
      (bnd_sub fun c hc' => by rw [hc]; simp [hc']) evsp
    have ext56 : Heap.Extends m5 m6 := by
      cases sg with
      | n1 _ _ evaeq _ hh _ => subst hh; exact evaeq.heap_extends
      | other_n1 _ _ _ _ _ _ _ _ evaeq _ evlen evlt _ hh _ =>
        subst hh; exact evaeq.heap_extends.trans (evlen.heap_extends.trans evlt.heap_extends)
      | other_other _ _ _ _ _ _ _ _ _ _ _ _ _ evaeq _ evlen evlt _ evtk evam _ =>
        exact evaeq.heap_extends.trans (evlen.heap_extends.trans (evlt.heap_extends.trans
          (evtk.heap_extends.trans evam.heap_extends)))
    have ext06 := ext03.trans (evsp.heap_extends.trans (evci.heap_extends.trans ext56))
    have hlt : cs5.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    exact occ_scan_list_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems hef₀ hef₁ hlf₀ hcont₀
      hgood_root hvalid hbound hmload
      (sub fun c hc' => by rw [hc]; simp [hc']) (car fun c hc' => by rw [hc]; simp [hc'])
      (fun x hx => occSeenTm_lt hseen (exprSize_getAppArgs_lt E x hx)) hd_eq
      (Bytes.repAddressRef_heapMono₂ addrTy ext06 rba)
      (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) (evci.heap_extends.trans ext56) hargs)
      (constsAtLevels_getApp_split hcalE).2
      (auxBridgeList_mono ext06 hacc) hinv evlist
  | .other_App_Const_other (m2 := m2) (m26 := m26) (m39 := m3) (cs_ejheattv := cs1)
      (m113 := m4) (cs_lffdlqmw := cs2) (m177 := m5) (cs191 := cs3) (cs569 := cs4)
      (hm12 := hm12) (hm34 := hm34) (ev_yanxknqt := evm) (ev_catkzrqk := evsp)
      (ev193 := evci) (ev571 := evlist) (hc604 := hc) .. =>
    have ext03 := (mkExt m26 m2 hm34 hm12).trans evm.heap_extends
    obtain ⟨-, hargs⟩ := collect_spine_zeta_tm (hE.mono ext03)
      (bnd_sub fun c hc' => by rw [hc]; simp [hc']) evsp
    have ext05 := ext03.trans (evsp.heap_extends.trans evci.heap_extends)
    have hlt : cs4.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    exact occ_scan_list_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems hef₀ hef₁ hlf₀ hcont₀
      hgood_root hvalid hbound hmload
      (sub fun c hc' => by rw [hc]; simp [hc']) (car fun c hc' => by rw [hc]; simp [hc'])
      (fun x hx => occSeenTm_lt hseen (exprSize_getAppArgs_lt E x hx)) hd_eq
      (Bytes.repAddressRef_heapMono₂ addrTy ext05 rba)
      (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) evci.heap_extends hargs)
      (constsAtLevels_getApp_split hcalE).2
      (auxBridgeList_mono ext05 hacc) hinv evlist
  | .other_App_other (m2 := m2) (m26 := m26) (m39 := m3) (cs_ejheattv := cs1)
      (m113 := m4) (cs_lffdlqmw := cs2) (x_head := xhd) (x_args := xargs) (cs612 := cs4)
      (v618 := vac1) (m641 := m5) (cs649 := cs3)
      (hm12 := hm12) (hm34 := hm34) (ev_yanxknqt := evm) (ld92 := ldapp) (ev_catkzrqk := evsp)
      (ev651 := evhd) (ev614 := evlist) (hc684 := hc) .. =>
    have ext03 := (mkExt m26 m2 hm34 hm12).trans evm.heap_extends
    obtain ⟨Ef, Ea, hE_app, -, -⟩ := (hE.mono ext03).app_of_load ldapp
    obtain ⟨hfn, hargs⟩ := collect_spine_zeta_tm (hE.mono ext03)
      (bnd_sub fun c hc' => by rw [hc]; simp [hc']) evsp
    have ext04 := ext03.trans evsp.heap_extends
    have hfn_lt : exprSize E.getAppFn < exprSize E := by rw [hE_app]; exact exprSize_getAppFn_lt Ef Ea
    have hrep_hd : ∃ w, Represents rom m4 xhd w :=
      hcar ⟨"KernelModeled::occ_scan", [xblk, xhd, .field (d : F), xacc], m4⟩ (by rw [hc]; simp) xhd (by simp)
    have hcal_split := constsAtLevels_getApp_split hcalE
    have hlt1 : cs3.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    have hlt2 : cs4.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    obtain ⟨acc1, hrep1, hlen1, hinv1⟩ := occ_scan_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems
      hef₀ hef₁ hlf₀ hcont₀ hgood_root hvalid hbound hmload
      (sub fun c hc' => by rw [hc]; simp [hc']) (car fun c hc' => by rw [hc]; simp [hc'])
      hrep_hd (occSeenTm_lt hseen hfn_lt) hd_eq
      (Bytes.repAddressRef_heapMono₂ addrTy ext04 rba) hfn hcal_split.1
      (auxBridgeList_mono ext04 hacc) hinv evhd
    obtain ⟨res, hrep_res, hlen_res, hinv_res⟩ := occ_scan_list_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems
      hef₀ hef₁ hlf₀ hcont₀ hgood_root hvalid hbound hmload
      (sub fun c hc' => by rw [hc]; simp [hc']) (car fun c hc' => by rw [hc]; simp [hc'])
      (fun x hx => occSeenTm_lt hseen (exprSize_getAppArgs_lt E x hx)) hd_eq
      (Bytes.repAddressRef_heapMono₂ addrTy (ext04.trans evhd.heap_extends) rba)
      (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) evhd.heap_extends hargs)
      hcal_split.2 hrep1 hinv1 evlist
    exact ⟨res, hrep_res, hlen1.trans hlen_res, hinv_res⟩
  | .other_Lam (m2 := m2) (m26 := m26) (m39 := m3) (cs_ejheattv := cs1)
      (x_t := xt) (x_b := xb) (cs711 := cs3) (v716 := vd1) (v717 := vac1) (m748 := m4)
      (cs756 := cs2) (hm12 := hm12) (hm34 := hm34) (ev_yanxknqt := evm)
      (ld92 := ld) (op745 := op1) (ev758 := evt) (ev713 := evb) (hc791 := hc) .. =>
    have ext03 := (mkExt m26 m2 hm34 hm12).trans evm.heap_extends
    obtain ⟨T, B, ℓ, hE_lam, hT, hB, -⟩ := (hE.mono ext03).lam_of_load ld
    subst hE_lam
    have hvd1 : vd1 = .field ((d + 1 : Nat) : F) := by
      simp only [evalBinOp, Except.ok.injEq] at op1; rw [← op1]; push_cast; rfl
    subst hvd1
    have hrep_t : ∃ w, Represents rom m3 xt w :=
      hcar ⟨"KernelModeled::occ_scan", [xblk, xt, .field (d : F), xacc], m3⟩ (by rw [hc]; simp) xt (by simp)
    have hrep_b : ∃ w, Represents rom m4 xb w :=
      hcar ⟨"KernelModeled::occ_scan", [xblk, xb, .field ((d + 1 : Nat) : F), vac1], m4⟩
        (by rw [hc]; simp) xb (by simp)
    have hB_open := tm_open_ph hB
    have hlt_t : exprSize T < exprSize (.lam T B (bmeta ℓ)) := by simp [exprSize]
    have hlt_b : exprSize (B.instantiate1 (.fvar (nP + d) (.sort .zero)) 0) <
        exprSize (.lam T B (bmeta ℓ)) := by
      rw [exprSize_instantiate1_fvar]; simp [exprSize]
    obtain ⟨w0, hr0⟩ := hrep
    obtain ⟨addr, hseen_b⟩ := occSeenTm_cons hvalid hseen hE hr0 hlt_b
    have hlt1 : cs2.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    have hlt2 : cs3.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    obtain ⟨acc1, hrep1, hlen1, hinv1⟩ := occ_scan_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems
      hef₀ hef₁ hlf₀ hcont₀ hgood_root hvalid hbound hmload
      (sub fun c hc' => by rw [hc]; simp [hc']) (car fun c hc' => by rw [hc]; simp [hc'])
      hrep_t (occSeenTm_lt hseen hlt_t) hd_eq
      (Bytes.repAddressRef_heapMono₂ addrTy ext03 rba) hT hcalE.1
      (auxBridgeList_mono ext03 hacc) hinv evt
    have hcal_b : ConstsAtLevels memberNames (lps.map .param)
        (B.instantiate1 (.fvar (nP + d) (.sort .zero)) 0) :=
      (constsAtLevels_instantiate1_fvar (k := 0)).mpr hcalE.2
    obtain ⟨res, hrep_res, hlen_res, hinv_res⟩ := occ_scan_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems
      hef₀ hef₁ hlf₀ hcont₀ hgood_root hvalid hbound hmload
      (sub fun c hc' => by rw [hc]; simp [hc']) (car fun c hc' => by rw [hc]; simp [hc'])
      hrep_b hseen_b (by simp [hd_eq])
      (Bytes.repAddressRef_heapMono₂ addrTy (ext03.trans evt.heap_extends) rba)
      (by simpa [Nat.add_assoc] using hB_open.mono evt.heap_extends) hcal_b hrep1 hinv1 evb
    exact ⟨res, hrep_res, hlen1.trans hlen_res, hinv_res⟩
  | .other_Forall (m2 := m2) (m26 := m26) (m39 := m3) (cs_ejheattv := cs1)
      (x_t := xt) (x_b := xb) (cs818 := cs3) (v823 := vd1) (v824 := vac1) (m855 := m4)
      (cs863 := cs2) (hm12 := hm12) (hm34 := hm34) (ev_yanxknqt := evm)
      (ld92 := ld) (op852 := op1) (ev865 := evt) (ev820 := evb) (hc898 := hc) .. =>
    have ext03 := (mkExt m26 m2 hm34 hm12).trans evm.heap_extends
    obtain ⟨T, B, ℓ, hE_all, hT, hB, -⟩ := (hE.mono ext03).forallE_of_load ld
    subst hE_all
    have hvd1 : vd1 = .field ((d + 1 : Nat) : F) := by
      simp only [evalBinOp, Except.ok.injEq] at op1; rw [← op1]; push_cast; rfl
    subst hvd1
    have hrep_t : ∃ w, Represents rom m3 xt w :=
      hcar ⟨"KernelModeled::occ_scan", [xblk, xt, .field (d : F), xacc], m3⟩ (by rw [hc]; simp) xt (by simp)
    have hrep_b : ∃ w, Represents rom m4 xb w :=
      hcar ⟨"KernelModeled::occ_scan", [xblk, xb, .field ((d + 1 : Nat) : F), vac1], m4⟩
        (by rw [hc]; simp) xb (by simp)
    have hB_open := tm_open_ph hB
    have hlt_t : exprSize T < exprSize (.forallE T B (bmeta ℓ)) := by simp [exprSize]
    have hlt_b : exprSize (B.instantiate1 (.fvar (nP + d) (.sort .zero)) 0) <
        exprSize (.forallE T B (bmeta ℓ)) := by
      rw [exprSize_instantiate1_fvar]; simp [exprSize]
    obtain ⟨w0, hr0⟩ := hrep
    obtain ⟨addr, hseen_b⟩ := occSeenTm_cons hvalid hseen hE hr0 hlt_b
    have hlt1 : cs2.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    have hlt2 : cs3.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    obtain ⟨acc1, hrep1, hlen1, hinv1⟩ := occ_scan_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems
      hef₀ hef₁ hlf₀ hcont₀ hgood_root hvalid hbound hmload
      (sub fun c hc' => by rw [hc]; simp [hc']) (car fun c hc' => by rw [hc]; simp [hc'])
      hrep_t (occSeenTm_lt hseen hlt_t) hd_eq
      (Bytes.repAddressRef_heapMono₂ addrTy ext03 rba) hT hcalE.1
      (auxBridgeList_mono ext03 hacc) hinv evt
    have hcal_b : ConstsAtLevels memberNames (lps.map .param)
        (B.instantiate1 (.fvar (nP + d) (.sort .zero)) 0) :=
      (constsAtLevels_instantiate1_fvar (k := 0)).mpr hcalE.2
    obtain ⟨res, hrep_res, hlen_res, hinv_res⟩ := occ_scan_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems
      hef₀ hef₁ hlf₀ hcont₀ hgood_root hvalid hbound hmload
      (sub fun c hc' => by rw [hc]; simp [hc']) (car fun c hc' => by rw [hc]; simp [hc'])
      hrep_b hseen_b (by simp [hd_eq])
      (Bytes.repAddressRef_heapMono₂ addrTy (ext03.trans evt.heap_extends) rba)
      (by simpa [Nat.add_assoc] using hB_open.mono evt.heap_extends) hcal_b hrep1 hinv1 evb
    exact ⟨res, hrep_res, hlen1.trans hlen_res, hinv_res⟩
  | .other_Let (m2 := m2) (m26 := m26) (m39 := m3) (cs_ejheattv := cs1)
      (cs924 := cs3) (v_bscvpeug := v') (m_zpsiogvj := m4) (cs_kvpezkmc := cs2)
      (hm12 := hm12) (hm34 := hm34) (ev_yanxknqt := evm)
      (ld92 := ld) (ev_kgfsfvov := evi) (ev926 := evrec) (hc1041 := hc) .. =>
    have ext03 := (mkExt m26 m2 hm34 hm12).trans evm.heap_extends
    obtain ⟨T, V0, B, rfl, -, hV, hB⟩ := (hE.mono ext03).letE_of_load ld
    have hv' : Tm cS₁.κ (nP + d) (fun _ => .sort .zero) m4 0 (instShift V0 0 B) v' := by
      have h1 := tm_expr_inst1_zero (bnd_sub fun c hc' => by rw [hc]; simp [hc']) hB hV evi
      rwa [← instantiate1Lift_eq_instantiate1_of_lbb (tm_looseBVarsBounded hV) B 0] at h1
    have hrep' : ∃ w, Represents rom m4 v' w :=
      hcar ⟨"KernelModeled::occ_scan", [xblk, v', .field (d : F), xacc], m4⟩
        (by rw [hc]; simp) v' (by simp)
    have hlt : cs3.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    exact occ_scan_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems hef₀ hef₁ hlf₀ hcont₀
      hgood_root hvalid hbound hmload
      (sub fun c hc' => by rw [hc]; simp [hc']) (car fun c hc' => by rw [hc]; simp [hc'])
      hrep' hseen hd_eq
      (Bytes.repAddressRef_heapMono₂ addrTy (ext03.trans evi.heap_extends) rba) hv' hcalE
      (auxBridgeList_mono (ext03.trans evi.heap_extends) hacc) hinv evrec
  | .other_Proj (m2 := m2) (m26 := m26) (m39 := m3) (cs_ejheattv := cs1)
      (x_x := xx) (cs1069 := cs2) (hm12 := hm12) (hm34 := hm34) (ev_yanxknqt := evm)
      (ld92 := ld) (ev1071 := evrec) (hc1104 := hc) .. =>
    have ext03 := (mkExt m26 m2 hm34 hm12).trans evm.heap_extends
    obtain ⟨pa, idx, E1, -, hE_p, -, hE1⟩ := (hE.mono ext03).proj_of_load ld
    subst hE_p
    have hrep1 : ∃ w, Represents rom m3 xx w :=
      hcar ⟨"KernelModeled::occ_scan", [xblk, xx, .field (d : F), xacc], m3⟩
        (by rw [hc]; simp) xx (by simp)
    have hlt_p : exprSize E1 < exprSize (.proj (cS₁.κ (ixAddr pa)) idx.val E1) := by simp [exprSize]
    have hlt : cs2.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    exact occ_scan_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems hef₀ hef₁ hlf₀ hcont₀
      hgood_root hvalid hbound hmload
      (sub fun c hc' => by rw [hc]; simp [hc']) (car fun c hc' => by rw [hc]; simp [hc'])
      hrep1 (occSeenTm_lt hseen hlt_p) hd_eq
      (Bytes.repAddressRef_heapMono₂ addrTy ext03 rba) hE1 hcalE
      (auxBridgeList_mono ext03 hacc) hinv evrec
  | .other_other (m2 := m2) (m26 := m26) (m39 := m3) (hm12 := hm12) (hm34 := hm34)
      (ev_yanxknqt := evm) (he1110 := hr0) (he1111 := hh0) .. =>
    cases hr0; cases hh0
    exact ⟨acc, auxBridgeList_mono ((mkExt m26 m2 hm34 hm12).trans evm.heap_extends) hacc,
      Nat.le_refl _, hinv⟩
termination_by cs.length

private theorem occ_scan_list_bridge {cS₀ cS₁ : ScopedCtx} {rom : ROM F}
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {lps : List LevelParam} {nP : Nat} {members : List ModeledMemberData}
    {cs_root : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hκ₁_mems : ∀ i < memberNames.length, memberNames[i]? = some (cS₁.κ (iprjAddr B i)))
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hef₁ : CoreEnvFacts cS₁.toCtx)
    (hlf₀ : ScopedLoadFacts cS₀) (hcont₀ : InstalledContFacts cS₀)
    (hgood_root : CoreGood cS₀ cs_root)
    (hvalid : rom.Valid) (hbound : ROMAddressesAtMost rom (2 ^ 39))
    (hmload : ModeledMemberLoadAt cS₀.κ cS₁.κ cS₀.t b₀ nP cs_root members)
    {es : List KExpr} {d : Nat} {acc : List AuxDerivedEntry} {seen : List (F × Nat)}
    {xblk xes xacc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ c ∈ cs, c ∈ cs_root) (hcar : CallsInROM rom cs)
    (hseen : ∀ x ∈ es, OccSeenTm rom cS₁.κ x seen) (hd_eq : seen.length = d)
    (rba : Bytes.RepAddressRef addrTy h b₀ xblk)
    (hes : RepList kexprListEnum (fun hp A q => Tm cS₁.κ (nP + d) (fun _ => .sort .zero) hp 0 A q) h es xes)
    (hcalEs : ∀ x ∈ es, ConstsAtLevels memberNames (lps.map .param) x)
    (hacc : RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h acc xacc)
    (hinv : ∀ e ∈ acc, AuxBridgeInv cS₀ B memberNames lps nP members e)
    (ev : ObsFn W "KernelModeled::occ_scan_list" [xblk, xes, .field (d : F), xacc] h r h' cs) :
    ∃ res : List AuxDerivedEntry,
      RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h' res r ∧
      acc.length ≤ res.length ∧
      ∀ e ∈ res, AuxBridgeInv cS₀ B memberNames lps nP members e := by
  match Obs.«KernelModeled::occ_scan_list».obs ev with
  | .Nil (ld12 := ld) (he21 := hr0) (he22 := hh0) .. =>
    cases hr0; cases hh0
    exact ⟨acc, hacc, Nat.le_refl _, hinv⟩
  | .Cons (x_x := xx) (x_rest := xrest) (cs44 := cs2) (v50 := vac1) (m73 := m1)
      (cs81 := cs1) (ld12 := ld) (ev83 := ev1) (ev46 := ev2) (hc116 := hc) .. =>
    obtain ⟨x, rest, rfl, hx, hrest⟩ := RepList.cons_of_load hes ld
    have hrep_x : ∃ w, Represents rom h xx w :=
      hcar ⟨"KernelModeled::occ_scan", [xblk, xx, .field (d : F), xacc], h⟩ (by rw [hc]; simp) xx (by simp)
    have hlt1 : cs1.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    have hlt2 : cs2.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    obtain ⟨acc1, hrep1, hlen1, hinv1⟩ := occ_scan_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems
      hef₀ hef₁ hlf₀ hcont₀ hgood_root hvalid hbound hmload
      (fun c hc' => hsub c (by rw [hc]; simp [hc']))
      (fun c hc' => hcar c (by rw [hc]; simp [hc']))
      hrep_x (hseen x (List.mem_cons_self ..)) hd_eq rba hx
      (hcalEs x (List.mem_cons_self ..)) hacc hinv ev1
    obtain ⟨res, hrep_res, hlen_res, hinv_res⟩ := occ_scan_list_bridge hb₀ hmem_len hκ₁_mems hκ_off_mems
      hef₀ hef₁ hlf₀ hcont₀ hgood_root hvalid hbound hmload
      (fun c hc' => hsub c (by rw [hc]; simp [hc']))
      (fun c hc' => hcar c (by rw [hc]; simp [hc']))
      (fun y hy => hseen y (List.mem_cons_of_mem _ hy)) hd_eq
      (Bytes.repAddressRef_heapMono₂ addrTy ev1.heap_extends rba)
      (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) ev1.heap_extends hrest)
      (fun y hy => hcalEs y (List.mem_cons_of_mem _ hy)) hrep1 hinv1 ev2
    exact ⟨res, hrep_res, hlen1.trans hlen_res, hinv_res⟩
termination_by cs.length

end

/-- `KernelModeled::ctors_scan` preserves `AuxDerivedEntryRep` and `AuxBridgeInv` on BOTH
root block members (`isAux = false`, via `hmload` + Gate G2 `canon_g2`) and outside container
members (`isAux = true`, via `hlf₀.getCprj` + `hfresh_κ₀` + `inst_ctor_params_tm`). -/
private theorem ctors_scan_bridge {cS₀ cS₁ : ScopedCtx}
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {lps : List LevelParam} {nP : Nat} {members : List ModeledMemberData}
    {cs_root : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hlps : lps = List.range lps.length)
    (hnP_lt : nP < 72057594037927936)
    (hfresh_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      memberNames.contains (cS₀.κ (ixAddr a)) = false)
    (hκ₁_mems : ∀ i < memberNames.length, memberNames[i]? = some (cS₁.κ (iprjAddr B i)))
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (hκ_keep : ∀ a : _root_.Address, cS₀.κ a ≠ unresolvedKey → cS₁.κ a = cS₀.κ a)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hef₁ : CoreEnvFacts cS₁.toCtx)
    (hlf₀ : ScopedLoadFacts cS₀) (hcont₀ : InstalledContFacts cS₀)
    (hgood_root : CoreGood cS₀ cs_root)
    (hmload : ModeledMemberLoadAt cS₀.κ cS₁.κ cS₀.t b₀ nP cs_root members)
    (hlps_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.levelParams = lps)
    (hg2_all : ∀ mIdx < members.length, ∀ M, members[mIdx]? = some M →
      ∀ j < M.ctors.length, ∃ cA canon,
        M.ctorsA[j]? = some cA ∧
        uNestCanonCrest memberNames (lps.map .param) nP cA.1.type = some canon ∧
        uNestOcc memberNames 0 0 canon = false)
    {mba : Bytes.Address} {midx nctors np_info : Nat} {isAux : Bool}
    {xflag : SourceValue F} {sp : List KExpr} {us : List KLevel}
    (hnct_lt : nctors < 72057594037927936)
    (hflag : isAux = false ↔ xflag = .field 0)
    (hroot_case : isAux = false →
      ixAddr mba = B ∧ midx < members.length ∧ np_info = nP ∧
      ∃ M, members[midx]? = some M ∧ nctors = M.ctors.length)
    (haux_case : isAux = true →
      midx < 72057594037927936 ∧
      (∃ cvM capsM, cS₀.env.find? (cS₀.κ (iprjAddr (ixAddr mba) midx)) = some (.indInfo cvM capsM)) ∧
      (∀ c < nctors, ∃ cvC nPc nFj,
        cS₀.env.find? (cS₀.κ (cprjAddr (ixAddr mba) midx c)) = some (.ctorInfo cvC nPc nFj)) ∧
      (∀ s ∈ sp, ConstsAtLevels memberNames (lps.map .param) s)) :
    ∀ (k c : Nat) {acc : List AuxDerivedEntry}
      {xblk xmblk xsp xus xacc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      c + k = nctors →
      (∀ c' ∈ cs, c' ∈ cs_root) →
      Bytes.RepAddressRef addrTy h b₀ xblk →
      Bytes.RepAddressRef addrTy h mba xmblk →
      (isAux = true →
        RepList kexprListEnum (fun hp A q => Tm cS₁.κ nP (fun _ => .sort .zero) hp 0 A q) h sp xsp ∧
        LvListRep h us xus) →
      (isAux = false → LvListRep h (lps.map .param) xus) →
      RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h acc xacc →
      (∀ e ∈ acc, AuxBridgeInv cS₀ B memberNames lps nP members e) →
      ObsFn W "KernelModeled::ctors_scan"
        [xblk, xmblk, .field (midx : F), .field (nctors : F), .field (c : F),
          .field (np_info : F), xflag, xsp, xus, xacc] h r h' cs →
      ∃ res : List AuxDerivedEntry,
        RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h' res r ∧
        acc.length ≤ res.length ∧
        ∀ e ∈ res, AuxBridgeInv cS₀ B memberNames lps nP members e := by
  intro k
  induction k with
  | zero =>
    intro c acc xblk xmblk xsp xus xacc r h h' cs hck _ _ _ _ _ hacc hinv ev
    have hc : c = nctors := by omega
    subst hc
    match Obs.«KernelModeled::ctors_scan».obs ev with
    | .n0 (he25 := hr0) (he26 := hh0) .. =>
      cases hr0; cases hh0; exact ⟨acc, hacc, Nat.le_refl _, hinv⟩
    | .other (op17 := op) (hne28 := hne) .. =>
      simp only [evalBinOp, sub_self, Except.ok.injEq] at op
      exact (hne op.symm).elim
  | succ k ih =>
    intro c acc xblk xmblk xsp xus xacc r h h' cs hck hsub rba rmba hsp_aux hus_root hacc hinv ev
    match Obs.«KernelModeled::ctors_scan».obs ev with
    | .n0 (op17 := op) .. =>
      have h0 : ((nctors : F) - (c : F)) = 0 := by
        simp only [evalBinOp, Except.ok.injEq, Value.field.injEq] at op; exact op
      have h1 : (nctors : F) = (c : F) := sub_eq_zero.mp h0
      have h2 := nat_eq_of_field_eq_nb (by omega) (by omega) (congrArg Value.field h1)
      omega
    | .other (m33 := m1) (p41 := pci) (cs47 := cs1) (x_cty := xcty)
        (v127 := vinst) (m128 := m2) (cs138 := cs2) (v221 := vbody) (m222 := m3) (cs224 := cs3)
        (cs233 := cs5) (v240 := vc1) (v245 := vacc1) (m318 := m4) (cs326 := cs4)
        (ev49 := evct) (ld43 := ldct) (ev140 := evinst) (sg229 := sg)
        (op287 := opc1) (ev328 := evocc) (ev235 := evrec) (hc360 := hc) .. =>
      have sub : ∀ {cs' : List (Call F)}, (∀ c' ∈ cs', c' ∈ cs) → ∀ c' ∈ cs', c' ∈ cs_root :=
        fun hs c' hc' => hsub c' (hs c' hc')
      have bnd_sub : ∀ {cs' : List (Call F)}, (∀ c' ∈ cs', c' ∈ cs) → Bounded cs' :=
        fun hs => RomBound.bounded_mono hgood_root.bounded (sub hs)
      have hbody : ∃ body,
          Tm cS₁.κ nP (fun _ => .sort .zero) m3 0 body vbody ∧
          ConstsAtLevels memberNames (lps.map .param) body ∧
          Heap.Extends m2 m3 := by
        cases haux_b : isAux with
        | false =>
          obtain ⟨hmba_B, hmidx_lt, hnp_eq, M, hM_get, hnct_eq⟩ := hroot_case haux_b
          subst np_info
          have hmba_eq : mba = b₀ := Claim.ixAddr_injective (hmba_B.trans hb₀.symm)
          subst hmba_eq
          obtain ⟨M', hM'_get, -, hcload, -⟩ := hmload midx hmidx_lt
          rw [hM_get] at hM'_get; injection hM'_get with hMeq; subst hMeq
          have hc_lt : c < M.ctors.length := by omega
          obtain ⟨cSpec, cvCa₀, hc_at, hcA_at, hvs_c, hload_c⟩ := hcload.2 c hc_lt
          obtain ⟨nl_c, cty_c, cblk_c, cnp_c, cnf_c, b_c, hld_c, -, -, -, hv_c, -, -⟩ :=
            hload_c xmblk pci h m1 cs1 (sub fun c' hc' => by rw [hc]; simp [hc']) rmba evct
          rw [ldct] at hld_c
          injection hld_c with hv; injection hv with _ _ hl
          injection hl with _ hl; injection hl with hcty_eq _; subst hcty_eq
          have hlps_cA : cvCa₀.levelParams = List.range lps.length := by
            rw [hvs_c.2.1, hlps_ctors M (List.mem_of_getElem? hM_get) cSpec (List.mem_of_getElem? hc_at)]
            exact hlps
          have htm_cty : Tm cS₁.κ 0 (fun _ => .sort .zero) m1 0 cvCa₀.type xcty := by
            have h0 := (hv_c.2.2.2 0 (fun _ => .sort .zero)).toTm
            rwa [hlps_cA, posOf_range] at h0
          have hus_r := (hus_root haux_b).mono evct.heap_extends
          have hinst_raw := tm_expr_inst_levels_zero (bnd_sub fun c' hc' => by rw [hc]; simp [hc'])
            htm_cty hus_r evinst
          have hinst_eq : cvCa₀.type.instantiateLevelParams (List.range (lps.map Level.param).length)
              (lps.map Level.param) = cvCa₀.type := by
            rw [List.length_map, hlps, List.length_range]
            exact Ix.Kernel.Expr.instantiateLevelParams_self (List.range lps.length) cvCa₀.type
          rw [hinst_eq] at hinst_raw
          cases sg with
          | n0 cs_p _ evpeel hcs =>
            obtain ⟨body, hu_body, htm_body⟩ := peel_n_foralls_zeta_tm nP 0 (by omega) hinst_raw
              (bnd_sub fun c' hc' => by rw [hc, hcs]; simp [hc']) evpeel
            rw [Nat.zero_add] at htm_body
            obtain ⟨cA', canon, hcA'_at, hcanon, hocc⟩ := hg2_all midx hmidx_lt M hM_get c hc_lt
            rw [hcA_at] at hcA'_at; injection hcA'_at with hcA_eq; subst hcA_eq
            obtain ⟨body2, hu2, hcal2⟩ := constsAtLevels_of_uNestCanonCrest hcanon hocc
            have hphs_eq : ((List.range nP).map fun i => Expr.fvar (md := .anon) (0 + i) (.sort .zero)) =
                uNestPhs nP := by simp [uNestPhs]
            rw [hphs_eq] at hu_body
            have hbeq : body = body2 := Option.some.inj (hu_body.symm.trans hu2)
            subst hbeq
            exact ⟨body, htm_body, hcal2, evpeel.heap_extends⟩
          | other _ hne0 _ _ => exact (hne0 (hflag.mp haux_b)).elim
        | true =>
          obtain ⟨hmidx_lt, ⟨cvM, capsM, hfindM⟩, hctors_cS0, hcal_sp⟩ := haux_case haux_b
          obtain ⟨hsp_rep, hus_rep⟩ := hsp_aux haux_b
          obtain ⟨cvC, nPc, nFj, hfindC⟩ := hctors_cS0 c (by omega)
          have hv_midx : ZMod.val (midx : F) = midx :=
            ZMod.val_natCast_of_lt (Nat.lt_trans hmidx_lt (by decide))
          have hv_c : ZMod.val (c : F) = c :=
            ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : c < 72057594037927936) (by decide))
          have hfam : cS₀.FamAt (ixAddr mba) (ZMod.val (midx : F)) := by
            rw [hv_midx]; exact Or.inl ⟨cvM, capsM, hfindM⟩
          have hcg1 : CoreGood cS₀ cs1 := hgood_root.sub (sub fun c' hc' => by rw [hc]; simp [hc'])
          have hall1 : cS₀.allowedTop "Ingress::get_ci_cprj" [xmblk, .field (midx : F), .field (c : F)] h :=
            hgood_root.allowedTop (hsub _ (by rw [hc]; simp))
          have hci_rep : CIPtrRep cS₀.κ m1 pci (.ctorInfo cvC nPc nFj) :=
            (hlf₀.getCprj xmblk pci (midx : F) (c : F) h m1 cs1 mba evct hall1 hfam hcg1 rmba).2
              cvC nPc nFj (by rwa [hv_midx, hv_c])
          rcases hci_rep with ⟨ci_v, hld_ci, hci_v⟩
          rw [ldct] at hld_ci; injection hld_ci with hveq
          match hci_v with
          | .ctor hv_c _ _ _ _ =>
            injection hveq with _ _ hargs_c
            injection hargs_c with _ hargs_c; injection hargs_c with hty_eq _; subst hty_eq
            have htm_cS0 : Tm cS₀.κ 0 (fun _ => .sort .zero) m1 0 cvC.type xcty := by
              have h0 := hv_c.2.2.2 0 (fun _ => .sort .zero)
              rwa [hcont₀.ctor_pos_lps hfindC, posOf_range] at h0
            have hmf_cty : exprMemberFree memberNames cvC.type = true :=
              tm_exprMemberFree hfresh_κ₀ htm_cS0
            have htm_cS1 : Tm cS₁.κ 0 (fun _ => .sort .zero) m1 0 cvC.type xcty :=
              tm_map_key hκ_keep htm_cS0
            have hinst := tm_expr_inst_levels_zero (bnd_sub fun c' hc' => by rw [hc]; simp [hc'])
              htm_cS1 (hus_rep.mono evct.heap_extends) evinst
            have hcal_inst : ConstsAtLevels memberNames (lps.map .param)
                (cvC.type.instantiateLevelParams (List.range us.length) us) :=
              constsAtLevels_of_exprMemberFree (exprMemberFree_instantiateLevelParams hmf_cty)
            cases sg with
            | n0 _ hv0 _ _ => exact absurd (hflag.mpr hv0) (by rw [haux_b]; decide)
            | other cs_i _ evip hcs =>
              have ext02 := evct.heap_extends.trans evinst.heap_extends
              obtain ⟨body, htm_body, hcal_body⟩ := inst_ctor_params_tm evip
                (bnd_sub fun c' hc' => by rw [hc, hcs]; simp [hc'])
                (tm_d_zero_to hinst) hcal_inst
                (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) ext02 hsp_rep)
                hcal_sp
              exact ⟨body, htm_body, hcal_body, evip.heap_extends⟩
          | .quot _ _ => simp [kciEnum] at hveq
      obtain ⟨body, hbtm, hcal_body, ext23⟩ := hbody
      have ext03 := evct.heap_extends.trans (evinst.heap_extends.trans ext23)
      obtain ⟨rom, hvalid, hbound, hcarried⟩ := hgood_root.bounded
      have hrep_body : ∃ w, Represents rom m3 vbody w :=
        hcarried ⟨"KernelModeled::occ_scan", [xblk, vbody, .field (0 : F), xacc], m3⟩
          (hsub _ (by rw [hc]; simp)) vbody (by simp)
      have evocc' : ObsFn W "KernelModeled::occ_scan"
          [xblk, vbody, .field ((0 : Nat) : F), xacc] m3 vacc1 m4 cs4 := by simpa using evocc
      obtain ⟨acc1, hrep1, hlen1, hinv1⟩ := occ_scan_bridge (seen := []) hb₀ hmem_len hκ₁_mems hκ_off_mems
        hef₀ hef₁ hlf₀ hcont₀ hgood_root hvalid hbound hmload
        (sub fun c' hc' => by rw [hc]; simp [hc'])
        (fun c' hc' => hcarried c' (sub (fun cl hcl => by rw [hc]; simp [hcl]) c' hc'))
        hrep_body (by simp [OccSeenTm]) rfl
        (Bytes.repAddressRef_heapMono₂ addrTy ext03 rba)
        (by simpa [Nat.add_zero] using hbtm) hcal_body
        (auxBridgeList_mono ext03 hacc) hinv evocc'
      have hopc1 : vc1 = .field ((c + 1 : Nat) : F) := by
        simp only [evalBinOp, Except.ok.injEq] at opc1; rw [← opc1]; push_cast; rfl
      subst hopc1
      have ext04 := ext03.trans evocc.heap_extends
      obtain ⟨res, hrep_res, hlen_res, hinv_res⟩ := ih (c + 1) (by omega)
        (sub fun c' hc' => by rw [hc]; simp [hc'])
        (Bytes.repAddressRef_heapMono₂ addrTy ext04 rba)
        (Bytes.repAddressRef_heapMono₂ addrTy ext04 rmba)
        (fun ht => let ⟨hs, hu⟩ := hsp_aux ht;
          ⟨repList_heapMono₂ kexprListEnum (fun _ _ _ _ e r => r.mono e) ext04 hs, hu.mono ext04⟩)
        (fun hf => (hus_root hf).mono ext04) hrep1 hinv1 evrec
      exact ⟨res, hrep_res, hlen1.trans hlen_res, hinv_res⟩

/-- `KernelModeled::nested_walk` preserves `AuxBridgeRep cS₁.κ nP` and `AuxBridgeInv`. -/
private theorem nested_walk_bridge_go {cS₀ cS₁ : ScopedCtx}
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {lps : List LevelParam} {nP : Nat} {members : List ModeledMemberData}
    {cs_root : List (Call F)}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hlps : lps = List.range lps.length)
    (hnP_lt : nP < 72057594037927936)
    (hnCtors_lt : ∀ M ∈ members, M.ctors.length < 72057594037927936)
    (hfresh_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      memberNames.contains (cS₀.κ (ixAddr a)) = false)
    (hκ₁_mems : ∀ i < memberNames.length, memberNames[i]? = some (cS₁.κ (iprjAddr B i)))
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (hκ_keep : ∀ a : _root_.Address, cS₀.κ a ≠ unresolvedKey → cS₁.κ a = cS₀.κ a)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hef₁ : CoreEnvFacts cS₁.toCtx)
    (hlf₀ : ScopedLoadFacts cS₀) (hcont₀ : InstalledContFacts cS₀)
    (hgood_root : CoreGood cS₀ cs_root)
    (hmload : ModeledMemberLoadAt cS₀.κ cS₁.κ cS₀.t b₀ nP cs_root members)
    (hlps_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.levelParams = lps)
    (hg2_all : ∀ mIdx < members.length, ∀ M, members[mIdx]? = some M →
      ∀ j < M.ctors.length, ∃ cA canon,
        M.ctorsA[j]? = some cA ∧
        uNestCanonCrest memberNames (lps.map .param) nP cA.1.type = some canon ∧
        uNestOcc memberNames 0 0 canon = false)
    {acc : List AuxDerivedEntry} {i : Nat}
    {xblk xacc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hi_le : i ≤ acc.length) (hsub : ∀ c ∈ cs, c ∈ cs_root)
    (rba : Bytes.RepAddressRef addrTy h b₀ xblk)
    (hacc : RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h acc xacc)
    (hinv : ∀ e ∈ acc, AuxBridgeInv cS₀ B memberNames lps nP members e)
    (ev : ObsFn W "KernelModeled::nested_walk" [xblk, xacc, .field (i : F)] h r h' cs) :
    ∃ res : List AuxDerivedEntry,
      RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h' res r ∧
      ∀ e ∈ res, AuxBridgeInv cS₀ B memberNames lps nP members e := by
  have sub : ∀ {cs' : List (Call F)}, (∀ c ∈ cs', c ∈ cs) → ∀ c ∈ cs', c ∈ cs_root :=
    fun hs c hc => hsub c (hs c hc)
  have bnd_sub : ∀ {cs' : List (Call F)}, (∀ c ∈ cs', c ∈ cs) → Bounded cs' :=
    fun hs => RomBound.bounded_mono hgood_root.bounded (sub hs)
  match Obs.«KernelModeled::nested_walk».obs ev with
  | .n0 (ev23 := evlen) (he38 := hr0) (he39 := hh0) .. =>
    cases hr0; cases hh0
    obtain ⟨-, rfl⟩ := auxBridge_length_spec evlen hacc
    exact ⟨acc, hacc, hinv⟩
  | .other (m12 := m1) (m46 := m2) (x_addr := xaddr) (x_is_aux := xaux)
      (x_sp := xsp) (x_us := xus) (m99 := m3) (p107 := pci) (cs113 := cs3)
      (x_np := xnp) (x_nctors := xnct) (x_mblk := xmblk) (x_midx := xmidx)
      (cs177 := cs5) (v181 := vacc1) (v182 := vi1) (m191 := m4) (cs199 := cs4)
      (ev23 := evlen) (op17 := op) (hne41 := hne) (ev58 := evlk) (ev115 := evci)
      (ld109 := ldci) (ev201 := evct) (op294 := opi1) (ev179 := evrec) (hc296 := hc) .. =>
    obtain ⟨rfl, hm1_eq⟩ := auxBridge_length_spec evlen hacc
    subst m1
    have hlen_lt : acc.length < 2 ^ 39 :=
      RomBound.bounded_length_lt hgood_root.bounded
        (c := ⟨Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»,
          [xacc], h⟩)
        (hsub _ (by rw [hc]; simp)) List.mem_cons_self hacc
    have hi_lt : i < acc.length := by
      by_contra hge
      have heq : acc.length = i := by omega
      subst heq
      simp only [evalBinOp, sub_self, Except.ok.injEq] at op
      exact hne op.symm
    obtain ⟨⟨e, he_at, he_rep⟩, hm2_eq⟩ := auxBridge_lookup_spec evlk hacc
    subst m2
    rw [ZMod.val_natCast_of_lt (by omega : i < 18446744069414584321)] at he_at
    obtain ⟨xa', xaux', xsp', xus', htup, rea, hflag, hus, hsp⟩ := he_rep
    injection htup with hl; injection hl with h1 hl; injection hl with h2 hl
    injection hl with h3 hl; injection hl with h4; subst h1 h2 h3 h4
    have he_mem : e ∈ acc := List.mem_of_getElem? he_at
    have hinv_e := hinv e he_mem
    have ext03 := evci.heap_extends
    have hstep : ∃ (mba : Bytes.Address) (midx nctors np_info : Nat),
        xmblk = xmblk ∧
        Bytes.RepAddressRef addrTy m3 mba xmblk ∧
        xmidx = .field (midx : F) ∧
        xnct = .field (nctors : F) ∧
        xnp = .field (np_info : F) ∧
        nctors < 72057594037927936 ∧
        (e.isAux = false →
          ixAddr mba = B ∧ midx < members.length ∧ np_info = nP ∧
          ∃ M, members[midx]? = some M ∧ nctors = M.ctors.length) ∧
        (e.isAux = true →
          midx < 72057594037927936 ∧
          (∃ cvM capsM, cS₀.env.find? (cS₀.κ (iprjAddr (ixAddr mba) midx)) = some (.indInfo cvM capsM)) ∧
          (∀ c < nctors, ∃ cvC nPc nFj,
            cS₀.env.find? (cS₀.κ (cprjAddr (ixAddr mba) midx c)) = some (.ctorInfo cvC nPc nFj)) ∧
          (∀ s ∈ e.sp, ConstsAtLevels memberNames (lps.map .param) s)) := by
      cases haux_e : e.isAux with
      | false =>
        obtain ⟨⟨mIdx, hmIdx, he_iprj⟩, -⟩ := hinv_e.1 haux_e
        obtain ⟨M, hM_get, -, -, hload_m⟩ := hmload mIdx hmIdx
        obtain ⟨_, _, np', _, nctors', mblk', b_m, hld_m, hb_m_rep, hb_m_ix, -, -, -, hnp', -, hnct'⟩ :=
          hload_m xaddr pci e.addr h m3 cs3 (sub fun c hc' => by rw [hc]; simp [hc'])
            rea (by rw [hb₀]; exact he_iprj) evci
        rw [ldci] at hld_m
        injection hld_m with hv; injection hv with _ _ hl
        injection hl with _ hl; injection hl with _ hl; injection hl with hnp_e hl
        injection hl with _ hl; injection hl with hnct_e hl; injection hl with _ hl
        injection hl with hblk_e hl; injection hl with hidx_e _
        subst hnp_e hnct_e hblk_e hidx_e
        exact ⟨b_m, mIdx, M.ctors.length, nP, rfl, hb_m_rep, rfl, hnct', hnp',
          hnCtors_lt M (List.mem_of_getElem? hM_get),
          fun _ => ⟨hb_m_ix.trans hb₀, hmIdx, rfl, M, hM_get, rfl⟩,
          fun ht => nomatch ht⟩
      | true =>
        obtain ⟨hres_e, hcal_sp⟩ := hinv_e.2 haux_e
        have hcg3 : CoreGood cS₀ cs3 := hgood_root.sub (sub fun c hc' => by rw [hc]; simp [hc'])
        have hall3 : cS₀.allowedTop "Ingress::get_ci" [xaddr] h :=
          hgood_root.allowedTop (hsub _ (by rw [hc]; simp))
        obtain ⟨ciM, hfind_ciM, hciM_rep⟩ := hlf₀.getCI xaddr pci h m3 cs3 e.addr evci hall3 hres_e hcg3 rea
        rcases hciM_rep with ⟨ci_v, hld_ciM, hciM_v⟩
        rw [ldci] at hld_ciM; injection hld_ciM with hveq
        match hciM_v with
        | .induct (cv := cvM) (caps := capsM) _ hcounts_ci hkey_ci =>
          injection hveq with _ _ hargs_ci
          injection hargs_ci with _ hargs_ci; injection hargs_ci with _ hargs_ci
          injection hargs_ci with hnp_e hargs_ci; injection hargs_ci with _ hargs_ci
          injection hargs_ci with hnct_e hargs_ci; injection hargs_ci with _ hargs_ci
          injection hargs_ci with hblk_e hargs_ci; injection hargs_ci with hidx_e _
          subst hnp_e hnct_e hblk_e hidx_e
          obtain ⟨nPc, _, nCc, hnp_f, _, _, _, _, _⟩ := hcounts_ci
          subst hnp_f
          obtain ⟨bCblk, iv_a, hbCblk, hiv_eq, hcvM_key⟩ := hkey_ci
          subst hiv_eq
          have hM_name : cvM.name = cS₀.κ (ixAddr e.addr) := by
            have h0 := List.find?_some hfind_ciM
            simpa [Ix.Kernel.ConstantInfo.name, Ix.Kernel.ConstantInfo.toConstantVal] using h0
          have he_iprj : ixAddr e.addr = iprjAddr (ixAddr bCblk) (ZMod.val iv_a) :=
            scopedKey_inj_nb hef₀ hres_e (hM_name.symm.trans hcvM_key)
          obtain ⟨cm_ir, b_ir, i_ir, hcm_ir, hb_ir, _, hcm_ir_info⟩ :=
            hlf₀.inductRecord xaddr pci h m3 cs3 e.addr _ _ _ _ _ _ _ _
              evci hall3 hres_e hcg3.raw rea ldci
          have hbir_eq : ixAddr b_ir = ixAddr bCblk :=
            Decl.repAddressRef_ixAddr_unique hb_ir hbCblk
          have hhas_mem : ∃ idx cm ip cv caps,
              cS₀.env.find? (cS₀.κ (iprjAddr (ixAddr bCblk) idx)) = some (.indInfo cv caps) ∧
              Ix.Cert.recordAt cS₀.E (iprjAddr (ixAddr bCblk) idx) = some cm ∧
              cm.info = .iPrj ip ∧ ip.block = ixAddr bCblk :=
            ⟨ZMod.val iv_a, cm_ir, ⟨(ZMod.val i_ir).toUInt64, ixAddr b_ir⟩, cvM, capsM,
              by rwa [← he_iprj], by rwa [← he_iprj], hcm_ir_info, hbir_eq⟩
          obtain ⟨blkBytes, cbC, msC, indC, bC', iC', hhB, haB, hexB, hbC'_rep, hidxC_eq,
              _, hcbC_muts, hmsC_at, hncC_eq, hncC_lt⟩ :=
            get_ci_ind_nctors evci (bnd_sub fun c hc' => by rw [hc]; simp [hc']) rea ldci
          have hbC'_eq : ixAddr bC' = ixAddr bCblk :=
            Decl.repAddressRef_ixAddr_unique hbC'_rep hbCblk
          injection hidxC_eq with hiC_eq; subst hiC_eq
          rw [hbC'_eq] at haB
          obtain ⟨msC', ak, _, hmutsC', _, hak_le, hak_lt, hpref, hmemsC⟩ :=
            hcont₀.muts_block hhas_mem hcg3.raw hhB haB hexB
          have hms_eq := Ixon.ConstantInfo.muts.inj (hcbC_muts.symm.trans hmutsC')
          subst msC'
          have hidx_lt_sz : ZMod.val iv_a < msC.size := (Array.getElem?_eq_some_iff.mp hmsC_at).1
          have hidx_ak : ZMod.val iv_a < ak := (hpref _ hidx_lt_sz).mp ⟨indC, hmsC_at⟩
          obtain ⟨-, hfind_m, hctors_m⟩ := hmemsC (ZMod.val iv_a) hidx_ak indC hmsC_at
          obtain ⟨cvM, capsM, hfm, -⟩ := hfind_m
          have hpow56 : (72057594037927936 : Nat) = 2 ^ 56 := by decide
          refine ⟨bCblk, ZMod.val iv_a, indC.ctors.size, nPc, rfl, hbCblk,
            by rw [ZMod.natCast_zmod_val], hncC_eq, rfl, by omega,
            (fun hf => nomatch hf), fun _ => ⟨by omega, ⟨cvM, capsM, hfm⟩, fun c hc_lt => ?_, hcal_sp⟩⟩
          obtain ⟨cvC, nPc', nFj', hfc, -⟩ := hctors_m c hc_lt
          exact ⟨cvC, nPc', nFj', hfc⟩
        | .axio _ | .opaq _ | .defn _ _ | .thm _ _ | .quot _ _ | .ctor _ _ _ _ _
        | .recr _ _ _ _ _ _ _ _ _ _ _ => simp [kciEnum] at hveq
    obtain ⟨mba, midx, nctors, np_info, -, rmba, rfl, rfl, rfl, hnct_lt, hroot_case, haux_case⟩ := hstep
    have evct' : ObsFn W "KernelModeled::ctors_scan"
        [xblk, xmblk, .field (midx : F), .field (nctors : F), .field ((0 : Nat) : F),
          .field (np_info : F), xaux, xsp, xus, xacc] m3 vacc1 m4 cs4 := by simpa using evct
    obtain ⟨acc1, hrep1, hlen1, hinv1⟩ := ctors_scan_bridge hb₀ hmem_len hlps hnP_lt
      hfresh_κ₀ hκ₁_mems hκ_off_mems hκ_keep hef₀ hef₁ hlf₀ hcont₀ hgood_root hmload hlps_ctors
      hg2_all hnct_lt hflag hroot_case haux_case nctors 0 (by omega)
      (sub fun c hc' => by rw [hc]; simp [hc'])
      (Bytes.repAddressRef_heapMono₂ addrTy ext03 rba) rmba
      (fun ht => ⟨repList_heapMono₂ kexprListEnum (fun _ _ _ _ e' r' => r'.mono e') ext03 (hsp ht),
        ⟨e.us, hus.mono ext03, lvEqList_refl_nb e.us⟩⟩)
      (fun hf => by rw [← (hinv_e.1 hf).2]; exact ⟨e.us, hus.mono ext03, lvEqList_refl_nb e.us⟩)
      (auxBridgeList_mono ext03 hacc) hinv evct'
    have hvi1 : vi1 = .field ((i + 1 : Nat) : F) := by
      simp only [evalBinOp, Except.ok.injEq] at opi1; rw [← opi1]; push_cast; rfl
    subst hvi1
    have hlt_cs : cs5.length < cs.length := by
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    exact nested_walk_bridge_go hb₀ hmem_len hlps hnP_lt hnCtors_lt
      hfresh_κ₀ hκ₁_mems hκ_off_mems hκ_keep hef₀ hef₁ hlf₀ hcont₀ hgood_root hmload hlps_ctors
      hg2_all (by omega : i + 1 ≤ acc1.length) (sub fun c hc' => by rw [hc]; simp [hc'])
      (Bytes.repAddressRef_heapMono₂ addrTy (ext03.trans evct.heap_extends) rba) hrep1 hinv1 evrec
termination_by cs.length

private theorem build_root_holes_typesLen_nb {d₀ nP : Nat} {x_pl : SourceValue F}
    (hd₀ : d₀ ≤ nP) :
    ∀ (as_suf : List Bytes.Address) (pos : Nat)
      {x_ta x_acc_types x_acc_ars x_acc_vals x_rt x_ra x_rv : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h as_suf x_ta →
      RepList kexprListEnum (fun _ _ _ => True) h (List.replicate (nP + pos - d₀) ()) x_acc_types →
      ObsFn W "KernelModeled::build_root_holes"
        [x_ta, .field (nP : F), x_pl, .field (pos : F), x_acc_types, x_acc_ars, x_acc_vals]
        h (.tuple [x_rt, x_ra, x_rv]) h' cs →
      RepList kexprListEnum (fun _ _ _ => True) h'
        (List.replicate (nP + pos + as_suf.length - d₀) ()) x_rt := by
  intro as_suf
  induction as_suf with
  | nil =>
    intro pos x_ta x_acc_types x_acc_ars x_acc_vals x_rt x_ra x_rv h h' cs hta hlen ev
    match Obs.«KernelModeled::build_root_holes».obs ev with
    | .Nil _ hr hh' _ =>
      subst hh'
      injection hr with hl; injection hl with h1 _; subst h1
      simpa using hlen
    | .Cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ld .. =>
      exact absurd (RepList.cons_of_load hta ld).choose_spec.choose_spec.1 (by simp)
  | cons a_pos rest ih =>
    intro pos x_ta x_acc_types x_acc_ars x_acc_vals x_rt x_ra x_rv h h' cs hta hlen ev
    match Obs.«KernelModeled::build_root_holes».obs ev with
    | .Nil ld .. => exact absurd (RepList.nil_of_load hta ld) (by simp)
    | .Cons _ x_rest m1 _ _ _ _ _ _ _ _ _ _ _ m2 _ v_lift m3 _ _ m4 _ _ m_c _ _ _ vpos' m_ty m_ar m_vl
        ld ev_ci _ ev_peel ev_lift hm_c ev_bv ev_app op_add hm_ty hm_ar hm_vl ev_rec _ =>
      obtain ⟨_, rest', hcons, _, hrest⟩ := RepList.cons_of_load hta ld
      injection hcons with _ hrest'; subst hrest'
      have e_c : Heap.Extends m3 m_c := by rw [hm_c]; exact Heap.Extends.snoc _ _
      have e04 : Heap.Extends h m4 :=
        ev_ci.heap_extends.trans (ev_peel.heap_extends.trans
          (ev_lift.heap_extends.trans (e_c.trans (ev_bv.heap_extends.trans ev_app.heap_extends))))
      have e_ty : Heap.Extends m4 m_ty := by rw [hm_ty]; exact Heap.Extends.snoc _ _
      have e_ar : Heap.Extends m_ty m_ar := by rw [hm_ar]; exact Heap.Extends.snoc _ _
      have e_vl : Heap.Extends m_ar m_vl := by rw [hm_vl]; exact Heap.Extends.snoc _ _
      have hlen_ty : RepList kexprListEnum (fun _ _ _ => True) m_ty
          (List.replicate (nP + (pos + 1) - d₀) ()) (.ptr (.enum kexprListEnum) m4.length) := by
        have hsub : nP + (pos + 1) - d₀ = (nP + pos - d₀) + 1 := by omega
        rw [hsub, List.replicate_succ, hm_ty]
        have hcell : (m4 ++ [.construct kexprListEnum "Cons" [v_lift, x_acc_types]])[m4.length]? =
            some (.construct kexprListEnum "Cons" [v_lift, x_acc_types]) := by simp [kexprListEnum]
        exact .cons hcell trivial
          (repList_heapMono₂ kexprListEnum (R := fun _ _ _ => True)
            (fun _ _ _ _ _ _ => trivial) (e04.trans (Heap.Extends.snoc _ _)) hlen)
      have hvpos : vpos' = .field ((pos + 1 : Nat) : F) := by
        simp only [evalBinOp, Except.ok.injEq] at op_add; rw [← op_add]; push_cast; rfl
      subst hvpos
      have hrec := ih (pos + 1)
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
          (e04.trans (e_ty.trans (e_ar.trans e_vl))) hrest)
        (repList_heapMono₂ kexprListEnum (R := fun _ _ _ => True)
          (fun _ _ _ _ _ _ => trivial) (e_ar.trans e_vl) hlen_ty) ev_rec
      simpa [Nat.add_assoc, Nat.add_comm 1] using hrec

/-- **Full unconditional Pass-3 + Pass-4 positivity & aux-seed inversion from `ModeledBlockInfoOut`**:
discharges `check_aux_members_spec` directly from `ModeledBlockInfoOut.sub_obs`'s `build_flat_originals`
+ `nested_walk` observations, with NO external `hderived_spec` hypothesis. Also returns the exact
Pass-2 `x_derived` heap representation (`AuxDerivedEntryRep`) so callers can align `entries`
position-by-position with `FamilyFlat.derivedFlatAt`. -/
theorem modeled_block_pos_full_of_info_obs {cS₀ cS₁ cR : ScopedCtx} [cR.TableKeyed]
    {WsGoal : KExpr → KExpr → Prop} {addrOk : _root_.Address → Prop}
    (ht₁ : cS₁.t = cS₀.t) (htR : cR.t = cS₀.t)
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List KKey}
    {lps : List LevelParam} {nP : Nat} {memberNIdxs memberNCtors : List Nat}
    {members : List ModeledMemberData} {xrc xb : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    {cb : Ixon.Constant} {msB : Array Ixon.MutConst} {ind₀ : Ixon.Inductive}
    {as_t : List Bytes.Address} {resSort : KLevel} {off : Nat}
    {isortss : List (List KLevel)} {sortsss : List (List (List KLevel))}
    (hb₀ : ixAddr b₀ = B)
    (hmem_len : members.length = memberNames.length)
    (hmem_keyOf : ∀ i < memberNames.length, memberNames[i]? = some (Core.keyOf cS₀.t (iprjAddr B i)))
    (hmem_nodup : memberNames.Nodup)
    (hlps : lps = List.range lps.length)
    (hnP_lt : nP < 72057594037927936)
    (hnh_lt : memberNames.length < 72057594037927936)
    (hroot_hi_lt : nP + memberNames.length < 144115188075855872)
    (hnIdx_lt : ∀ M ∈ members, M.nIdx < 72057594037927936)
    (hnCtors_lt : ∀ M ∈ members, M.ctors.length < 72057594037927936)
    (hnF_lt : ∀ M ∈ members, ∀ c ∈ M.ctors, c.2 < 72057594037927936)
    (hcb_muts : cb.info = .muts msB)
    (hcb_dec_eq : ∀ {bytes : ByteArray} {cb' : Ixon.Constant} {cs' : List (Call F)},
      (∀ cl ∈ cs', cl ∈ cs) →
      Hashed cs' bytes → IxVM.V05.blake3 bytes = B →
      IxVM.V05.Ixon.deConstantExact bytes = .ok cb' → cb' = cb)
    (hroot_nl : ∀ idx ind, idx < msB.size → msB[idx]? = some (.indc ind) → ind.lvls.toNat = lps.length)
    (hfresh_mems : ∀ T ∈ memberNames, cS₀.env.find? T = none)
    (hfresh_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      memberNames.contains (cS₀.κ (ixAddr a)) = false)
    (haddrOk_κ₀ : ∀ a : Bytes.Address, cS₀.κ (ixAddr a) ≠ unresolvedKey →
      Binding.FamilyRecon.KeyIn addrOk (Core.keyOf cS₀.t) (Core.keyOf cS₀.t (ixAddr a)))
    (haddrOk_mems : ∀ T ∈ memberNames, Binding.FamilyRecon.KeyIn addrOk (Core.keyOf cS₀.t) T)
    (hwt : ∀ {xty xtys r : SourceValue F} {h_w h_w' : Heap F} {cs_w : List (Call F)} {E : KExpr},
      RCRep cS₀.t cS₀.lim h_w xrc →
      (∀ cl ∈ cs_w, cl ∈ cs) →
      Binding.FamilyRecon.TmOExact (Core.keyOf cS₀.t) h_w E xty →
      Binding.FamilyRecon.AddrIn addrOk (Core.keyOf cS₀.t) E →
      ObsFn W "KernelCheck::whnf_tele" [xrc, xty, xtys] h_w r h_w' cs_w →
      ∃ ws : KExpr, WsGoal E ws ∧ Binding.FamilyRecon.TmOExact (Core.keyOf cS₀.t) h_w' ws r)
    (hκ₁_mems : ∀ i < memberNames.length, memberNames[i]? = some (cS₁.κ (iprjAddr B i)))
    (hκ_off_mems : ∀ a : _root_.Address, ¬ IsProjMarker a → cS₁.κ a ≠ unresolvedKey →
      memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a)
    (hκ_keep : ∀ a : _root_.Address, cS₀.κ a ≠ unresolvedKey → cS₁.κ a = cS₀.κ a)
    (hproj_transfer : ∀ a : _root_.Address, cS₁.κ a ≠ unresolvedKey → ProjPermitted cS₁.κ a →
      cS₀.κ a = cS₁.κ a ∧ ProjPermitted cS₀.κ a)
    (hef₀ : CoreEnvFacts cS₀.toCtx) (hef₁ : CoreEnvFacts cS₁.toCtx)
    (hlf₀ : ScopedLoadFacts cS₀)
    (hcont₀ : InstalledContFacts cS₀) (hraw : RawRecordFacts cR)
    (hpeer : BlockPeerReads cR B memberNames lps.length nP memberNIdxs memberNCtors)
    (hgood : CoreGood cS₀ cs) (hgoodR : Good cR.toCtx cs)
    (hscopeR : RawRecordCoverage cR cs)
    (hmload : ModeledMemberLoadAt cS₀.κ cS₁.κ cS₀.t b₀ nP cs members)
    (hlps_mems : ∀ M ∈ members, M.cv.levelParams = lps)
    (hlps_ctors : ∀ M ∈ members, ∀ c ∈ M.ctors, c.1.levelParams = lps)
    (hinfo : ModeledBlockInfoOut cS₀.env cS₁.env cS₀.t B memberNames lps nP members
      cS₀.κ cS₀.lim xrc xb h h' cs cb msB ind₀ as_t resSort off isortss sortsss) :
    ∃ (M₀ : ModeledMemberData) (fvsP : List KExpr) (rest₀ : KExpr) (Γ_root : Nat → KExpr)
      (holes0 : List KExpr) (entries : List AuxDerivedEntry)
      (x_orig x_derived : SourceValue F) (m_pa m_bo m_nw : Heap F)
      (cs_bo cs_nw : List (Call F)),
      members[0]? = some M₀ ∧
      openPisAtFvars nP M₀.cvA.type 0 = some (fvsP, rest₀) ∧
      fvsP.length = nP ∧
      (∀ p < nP, fvsP[p]? = some (.fvar p (Γ_root p))) ∧
      holes0 = (List.range memberNames.length).map (fun m => .fvar (nP + m) (Γ_root (nP + m))) ∧
      (∀ m < members.length, ∃ M, members[m]? = some M ∧
        uInstPisWith fvsP M.cvA.type = some (Γ_root (nP + m))) ∧
      (∀ mIdx < members.length, ∃ M, members[mIdx]? = some M ∧
        ∀ j < M.ctors.length, ∃ c cA, M.ctors[j]? = some c ∧ M.ctorsA[j]? = some cA ∧
          ModeledCtorPosOut WsGoal cS₀.env memberNames lps nP (members.map ModeledMemberData.nIdx)
            resSort fvsP holes0 mIdx c cA) ∧
      Heap.Extends m_pa m_bo ∧
      Heap.Extends m_bo m_nw ∧
      (∀ cl ∈ cs_bo, cl ∈ cs) ∧
      (∀ cl ∈ cs_nw, cl ∈ cs) ∧
      Bytes.RepAddressRef addrTy m_pa b₀ xb ∧
      ObsFn W "KernelCheck::build_flat_originals" [xb, .field 0] m_pa x_orig m_bo cs_bo ∧
      ObsFn W "KernelModeled::nested_walk" [xb, x_orig, .field 0] m_bo x_derived m_nw cs_nw ∧
      RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) m_nw entries x_derived ∧
      ∀ e ∈ entries, e.isAux = true →
        ModeledAuxEntryOut WsGoal cS₀ B memberNames lps nP (members.map ModeledMemberData.nIdx)
          resSort fvsP holes0 e := by
  obtain ⟨x_ta, x_lvl0, x_ptypes, x_orig, x_derived, x_param_lvls,
      x_types_root, x_root_ars, x_root_vals,
      m_pt, m_pa, m_bo, m_nw, m_pl, m_n1, m_n2, m_brh, m_pc,
      cs_bo, cs_nw, cs_brh, cs_pc, cs_au, fvsP, rest₀, ΓP, M₀, r_pc, r_au,
      hM0, e_h_pt, e_pt_pa, e_pa_bo, e_bo_nw, e_nw_pl, e_pl_n1, e_n1_n2, e_n2_brh, e_brh_pc, _,
      hsub_bo, hsub_nw, hsub_brh, hsub_pc, hsub_au, hrc_nw, ⟨b_pa, hb_pa_ix, hb_pa_rep⟩,
      hta_nw, hlvl0_nw, hpl_pl, hm_n1, hm_n2, hopP, hΓP, htyP_nw, hscP,
      ev_bo, ev_nw, ev_brh, ev_pc, ev_au⟩ := hinfo.sub_obs
  have hb_pa_eq : b_pa = b₀ := Claim.ixAddr_injective (hb_pa_ix.trans hb₀.symm)
  subst hb_pa_eq
  have hg2_all : ∀ mIdx < members.length, ∀ M, members[mIdx]? = some M →
      ∀ j < M.ctors.length, ∃ cA canon,
        M.ctorsA[j]? = some cA ∧
        uNestCanonCrest memberNames (lps.map .param) nP cA.1.type = some canon ∧
        uNestOcc memberNames 0 0 canon = false := by
    intro mIdx hm M hM j hj
    obtain ⟨_, M', _, _, _, _, hM', _, _, _, hshape⟩ := hinfo.members_out mIdx hm
    rw [hM] at hM'; injection hM' with hMeq; subst hMeq
    obtain ⟨_, cA, _, _, hcA, _, hcs⟩ := hshape.ctors_out j hj
    obtain ⟨canon, hcanon, hocc⟩ := hcs.canon_g2
    exact ⟨cA, canon, hcA, hcanon, hocc⟩
  -- 1. Pass 2 bridge: `build_flat_originals` + `nested_walk` → `entries` with `AuxBridgeRep` & `AuxBridgeInv`
  obtain ⟨os, hrep_os, hos_inv⟩ := build_flat_originals_bridge (cS₁ := cS₁) (nP := nP)
    (RomBound.bounded_mono hgood.bounded hsub_bo) hcb_muts
    (fun hsub' hh ha hex => hcb_dec_eq (fun cl hcl => hsub_bo cl (hsub' cl hcl)) hh (hb₀ ▸ ha) hex)
    hb_pa_rep ev_bo
  have hos_bridge : ∀ e ∈ os, AuxBridgeInv cS₀ B memberNames lps nP members e := by
    intro e he
    obtain ⟨hf, idx, ind, hidx_lt, hind, haddr_eq, hus_eq⟩ := hos_inv e he
    have hms_sz : msB.size = members.length := hinfo.ms_size
    refine ⟨fun _ => ⟨⟨idx, by omega, by rwa [hb₀] at haddr_eq⟩, ?_⟩, fun ht => by rw [hf] at ht; cases ht⟩
    rw [hus_eq, hroot_nl idx ind hidx_lt hind, ← hlps]
  have ev_nw' : ObsFn W "KernelModeled::nested_walk" [xb, x_orig, .field ((0 : Nat) : F)]
      m_bo x_derived m_nw cs_nw := by simpa using ev_nw
  obtain ⟨entries, hrep_entries, hentries_inv⟩ := nested_walk_bridge_go hb₀ hmem_len hlps hnP_lt
    hnCtors_lt hfresh_κ₀ hκ₁_mems hκ_off_mems hκ_keep hef₀ hef₁ hlf₀ hcont₀ hgood hmload
    hlps_ctors hg2_all (Nat.zero_le _) hsub_nw
    (Bytes.repAddressRef_heapMono₂ addrTy e_pa_bo hb_pa_rep) hrep_os hos_bridge ev_nw'
  -- 2. Pass 3 (`build_root_holes` + `peers_check_pos`)
  have e_nw_n2 := e_nw_pl.trans (e_pl_n1.trans e_n1_n2)
  have e_nw_brh := e_nw_n2.trans e_n2_brh
  have e_pl_brh := (e_pl_n1.trans e_n1_n2).trans e_n2_brh
  have e_pa_nw := e_pa_bo.trans e_bo_nw
  have e_nw_pc := e_nw_brh.trans e_brh_pc
  have hta_len : as_t.length = members.length := hinfo.as_t_len.trans hinfo.ms_size
  have hnil_ars : RepList (Obs.Names.«Lists::Node<Field>») (fun _ (n : Nat) v => v = .field (n : F)) m_n2 []
      (.ptr (.enum Obs.Names.«Lists::Node<Field>») m_pl.length) := by
    have hcell : m_n1[m_pl.length]? = some (.construct Obs.Names.«Lists::Node<Field>» "Nil" []) := by
      rw [hm_n1]; simp
    exact .nil (e_n1_n2.getElem?_eq hcell)
  have hnil_vals : RepList kexprListEnum (Binding.FamilyRecon.TmOExact (Core.keyOf cS₀.t)) m_n2 []
      (.ptr (.enum kexprListEnum) m_n1.length) := by
    rw [hm_n2]; exact .nil (by simp [kexprListEnum])
  obtain ⟨Γ_root, x_rt', x_ra', x_rv', htup_brh, hΓ_root_below, hΓ_root_mems,
      hty_root_m, hsc_root_m, hars_root_m, hvals_root_m⟩ :=
    build_root_holes_spec hmem_len (by simpa [hb₀] using hmem_keyOf) hlps hlps_mems hnP_lt (by rwa [hmem_len])
      hmload as_t 0 [] [] ΓP
      (by omega) (fun t_idx a ha => by rw [Nat.zero_add, hb₀]; exact hinfo.as_t_iprj t_idx a ha)
      (fun _ _ => rfl) (RomBound.bounded_mono hgood.bounded hsub_brh) hsub_brh
      (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ (e_pl_n1.trans e_n1_n2) hpl_pl)
      (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e_nw_n2 hta_nw)
      (by simpa using htyP_nw.mono e_nw_n2) (by simpa using hscP) hnil_ars hnil_vals ev_brh
  injection htup_brh with hl; injection hl with hxrt hl; injection hl with hxra hl
  injection hl with hxrv _; subst hxrt hxra hxrv
  have htypesRep_to_len : ∀ {d : Nat} {x_types : SourceValue F},
      TypesRep cS₀.κ ΓP m_nw d x_types →
      ∃ d₀, d₀ ≤ d ∧ RepList kexprListEnum (fun _ _ _ => True) m_nw (List.replicate (d - d₀) ()) x_types := by
    intro d x_types htr
    induction htr with
    | @nil d' _ cell => exact ⟨d', Nat.le_refl _, by rw [Nat.sub_self]; exact .nil cell⟩
    | @cons d' _ _ _ cell _ _ ih =>
      obtain ⟨d₀, hd₀, hrep⟩ := ih
      refine ⟨d₀, by omega, ?_⟩
      have hsub : d' + 1 - d₀ = (d' - d₀) + 1 := by omega
      rw [hsub, List.replicate_succ]
      exact .cons cell trivial hrep
  obtain ⟨d₀, hd₀_le, hlenP_nw⟩ := htypesRep_to_len htyP_nw
  have hlen_root_m : RepList kexprListEnum (fun _ _ _ => True) m_brh
      (List.replicate (nP + memberNames.length - d₀) ()) x_types_root := by
    have hlenP_n2 : RepList kexprListEnum (fun _ _ _ => True) m_n2
        (List.replicate (nP + 0 - d₀) ()) x_ptypes := by
      simpa using repList_heapMono₂ kexprListEnum (R := fun _ _ _ => True)
        (fun _ _ _ _ _ _ => trivial) e_nw_n2 hlenP_nw
    have h0 := build_root_holes_typesLen_nb hd₀_le as_t 0
      (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e_nw_n2 hta_nw)
      hlenP_n2 ev_brh
    simpa [hta_len, hmem_len] using h0
  obtain ⟨hfvsP_len, -, hfvsP_sh⟩ := Decl.openPisAtFvars_spec nP _ 0 hopP
  have hfvsP_eq_P : ∀ p < nP, fvsP[p]? = some (.fvar p (ΓP p)) := by
    intro p hp
    have hp' : p < fvsP.length := by omega
    have hty : fvsP[p]? = some (.fvar p (fvsP[p]'hp').fvarTypeD) := by
      rw [List.getElem?_eq_getElem hp']
      simpa using congrArg some (hfvsP_sh p hp')
    obtain ⟨fv, hfv, hΓp⟩ := hΓP p hp
    rw [hty] at hfv; injection hfv with hfv_eq; subst hfv_eq
    rw [hΓp]; exact hty
  have hfvsP_eq : ∀ p < nP, fvsP[p]? = some (.fvar p (Γ_root p)) := by
    intro p hp
    rw [hΓ_root_below p (by omega)]; exact hfvsP_eq_P p hp
  have hfvsP_map : fvsP = (List.range nP).map fun p => .fvar p (ΓP p) := by
    apply List.ext_getElem (by simp [hfvsP_len])
    intro p hp1 hp2
    have hp : p < nP := by omega
    have h1 := hfvsP_eq_P p hp
    rw [List.getElem?_eq_getElem hp1] at h1
    injection h1 with h2; simp [h2]
  have hty_root : TypesRep cS₀.κ Γ_root m_brh (nP + memberNames.length) x_types_root := by
    rwa [← hmem_len]
  have hsc_root : GhostScoped Γ_root (nP + memberNames.length) := by
    rwa [← hmem_len]
  have hars_root : RepList (Obs.Names.«Lists::Node<Field>») (fun _ (n : Nat) v => v = .field (n : F)) m_brh
      (members.map ModeledMemberData.nIdx).reverse x_root_ars := by
    simpa using hars_root_m
  have hvals_root : RepList kexprListEnum (Binding.FamilyRecon.TmOExact (Core.keyOf cS₀.t)) m_brh
      (rootHoleTargets memberNames (lps.map .param) nP).reverse x_root_vals := by
    simpa using hvals_root_m
  have hpass3 := peers_check_pos_spec ht₁ htR hb₀ hmem_len hmem_nodup hlps hd₀_le hnP_lt hnh_lt
    hroot_hi_lt hnIdx_lt hnCtors_lt hnF_lt hfvsP_len hfvsP_eq hfresh_mems hfresh_κ₀
    haddrOk_κ₀ haddrOk_mems hwt hκ₁_mems
    hκ_off_mems hproj_transfer hef₀ hlf₀ hcont₀ hraw hpeer hgood hgoodR hscopeR hmload
    hlps_ctors hg2_all (hrc_nw.mono e_nw_brh)
    (Bytes.repAddressRef_heapMono₂ addrTy (e_pa_nw.trans e_nw_brh) hb_pa_rep)
    (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e_pl_brh hpl_pl)
    (repKLevel_heapMono₂ e_nw_brh hlvl0_nw) hty_root hlen_root_m hsc_root hars_root hvals_root
    as_t 0 (by omega) (fun t_idx a ha => by rw [Nat.zero_add]; exact hinfo.as_t_iprj t_idx a ha)
    (Heap.Extends.refl m_brh) hsub_pc
    (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) e_nw_brh hta_nw) ev_pc
  -- 3. Pass 4 (`check_aux_members_spec`) discharged directly via `hrep_entries` + `hentries_inv`!
  have hrep_derived_nw := auxBridgeList_toDerived hrep_entries
  have hpass4 := check_aux_members_spec ht₁ htR hb₀ hmem_len hmem_nodup hd₀_le hnP_lt hnh_lt
    hroot_hi_lt hnIdx_lt hfvsP_len hfvsP_eq hfresh_mems hfresh_κ₀ haddrOk_κ₀ haddrOk_mems hwt
    hκ₁_mems hκ_off_mems
    hproj_transfer hef₀ hlf₀ hcont₀ hraw hpeer hgood hgoodR hscopeR
    (hrc_nw.mono e_nw_brh)
    (Bytes.repAddressRef_heapMono₂ addrTy (e_pa_nw.trans e_nw_brh) hb_pa_rep)
    (repList_heapMono₂ KernelLevels.klevelListEnum repKLevel_heapMono₂ e_pl_brh hpl_pl)
    (repKLevel_heapMono₂ e_nw_brh hlvl0_nw) hty_root hlen_root_m hsc_root hars_root hvals_root
    entries e_brh_pc hsub_au
    (fun e he haux => (hentries_inv e he).2 haux)
    (auxBridgeList_toDerived (auxBridgeList_mono e_nw_pc hrep_entries)) ev_au
  refine ⟨M₀, fvsP, rest₀, Γ_root,
    (List.range memberNames.length).map (fun m => .fvar (nP + m) (Γ_root (nP + m))),
    entries, x_orig, x_derived, m_pa, m_bo, m_nw, cs_bo, cs_nw,
    hM0, hopP, hfvsP_len, hfvsP_eq, rfl, ?_, fun mIdx hm => hpass3 mIdx (Nat.zero_le _) hm,
    e_pa_bo, e_bo_nw, hsub_bo, hsub_nw, hb_pa_rep, ev_bo, ev_nw, hrep_entries, hpass4⟩
  intro m hm
  obtain ⟨M, hM, hinst⟩ := hΓ_root_mems m (by omega)
  rw [Nat.zero_add] at hM; rw [Nat.add_zero] at hinst
  exact ⟨M, hM, by rw [hfvsP_map]; exact hinst⟩

/-! ## Section 4: `derivedFlatAt` Level-Shift Algebra & `AuxBridgeRep` ↔ `FlatEntryRepExact` Alignment -/

section LevelShiftAndAlign

open IxVM.Refinement.Binding.FamilyFlat
  (FlatEntry FlatView derivedFlatAt originals nestedWalk ctorsScan ctorsLoop ctorScan ctorBody
   instCtorParams peelForalls occScanF appCase scanList addBlockMembers auxEntryIn occParamsLower
   hasBVarIn nestedAt mentionsList mentions constOf exprInstLevels exprInstLevelsWalk)
open IxVM.Refinement.Binding.FamilyRecon
  (FlatEntryRepExact flatListEnum TmOExact ghost0 auxVal)
open IxVM.Refinement.KernelLevels
  (substLevel substLevelList levelMax levelMaxGo levelMaxOffsets levelMaxSubsumes
   levelExplicitVal levelOffsetOf levelIMax)

/-! ### 4.1 Uniform level-parameter shift on `derivedFlatAt` -/

/-- Shift every universe level parameter `.param i` to `.param (off + i)`. -/
def shiftLevel (off : Nat) : KLevel → KLevel
  | .zero => .zero
  | .succ u => .succ (shiftLevel off u)
  | .max a b => .max (shiftLevel off a) (shiftLevel off b)
  | .imax a b => .imax (shiftLevel off a) (shiftLevel off b)
  | .param i => .param (off + i)

/-- Shift universe level parameters inside a `PropWhen` witness (`p ↦ off + p`). -/
def shiftPW (off : Nat) (pw : Ix.Kernel.PropWhen) : Ix.Kernel.PropWhen :=
  pw.bindZ (fun p => .ifAllZero [off + p])

private theorem shiftLevel_eval (off : Nat) (φ : LevelParam → Nat) :
    ∀ u : KLevel, (shiftLevel off u).eval φ = u.eval (fun p => φ (off + p))
  | .zero => rfl
  | .succ u => by simp [shiftLevel, Level.eval, shiftLevel_eval off φ u]
  | .max a b => by
    simp [shiftLevel, Level.eval, shiftLevel_eval off φ a, shiftLevel_eval off φ b]
  | .imax a b => by
    simp [shiftLevel, Level.eval, shiftLevel_eval off φ a, shiftLevel_eval off φ b]
  | .param _ => rfl

private theorem shiftPW_holds (off : Nat) (φ : LevelParam → Nat) (pw : Ix.Kernel.PropWhen) :
    (shiftPW off pw).holds φ = pw.holds (fun p => φ (off + p)) := by
  cases pw with
  | never => rfl
  | ifAllZero ps =>
    unfold shiftPW
    rw [Ix.Kernel.PropWhen.bindZ_ifAllZero, Ix.Kernel.PropWhen.holds_bindZ_go,
      Ix.Kernel.PropWhen.holds_ifAllZero]
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      simp [List.all_cons, Ix.Kernel.PropWhen.holds_ifAllZero, ih]

/-- Shift universe level parameters throughout an expression (including `BinderMeta.pw`). -/
def shiftExpr (off : Nat) : KExpr → KExpr
  | .bvar i => .bvar i
  | .fvar i ty => .fvar i (shiftExpr off ty)
  | .sort u => .sort (shiftLevel off u)
  | .const k us => .const k (us.map (shiftLevel off))
  | .app f a => .app (shiftExpr off f) (shiftExpr off a)
  | .lam t b m => .lam (shiftExpr off t) (shiftExpr off b) { m with pw := shiftPW off m.pw }
  | .forallE t b m => .forallE (shiftExpr off t) (shiftExpr off b) { m with pw := shiftPW off m.pw }
  | .letE t v b l => .letE (shiftExpr off t) (shiftExpr off v) (shiftExpr off b) l
  | .lit l => .lit l
  | .proj s i e => .proj s i (shiftExpr off e)

/-- Shift universe level parameters throughout a `FlatEntry`. -/
def shiftFlatEntry (off : Nat) (e : FlatEntry) : FlatEntry :=
  { e with params := e.params.map (shiftExpr off), levels := e.levels.map (shiftLevel off) }

theorem shiftLevel_injective (off : Nat) : Function.Injective (shiftLevel off) := by
  intro a
  induction a with
  | zero => intro b h; cases b <;> simp [shiftLevel] at h; rfl
  | succ u ih =>
    intro b h; cases b <;> simp [shiftLevel] at h; exact congrArg Level.succ (ih h)
  | max a b iha ihb =>
    intro c h; cases c <;> simp [shiftLevel] at h
    exact congrArg₂ Level.max (iha h.1) (ihb h.2)
  | imax a b iha ihb =>
    intro c h; cases c <;> simp [shiftLevel] at h
    exact congrArg₂ Level.imax (iha h.1) (ihb h.2)
  | param i =>
    intro b h; cases b <;> simp [shiftLevel] at h; exact congrArg Level.param h

theorem shiftPW_injective (off : Nat) : Function.Injective (shiftPW off) := by
  intro a b h
  apply Ix.Kernel.PropWhen.eq_of_holds
  intro φ
  have h1 := congrArg (fun p => p.holds (fun n => φ (n - off))) h
  rw [shiftPW_holds, shiftPW_holds] at h1
  simpa [Nat.add_sub_cancel_left] using h1

theorem shiftExpr_injective (off : Nat) : Function.Injective (shiftExpr off) := by
  intro a
  induction a with
  | bvar i => intro b h; cases b <;> simp [shiftExpr] at h; subst h; rfl
  | fvar i t iht =>
    intro b h; cases b <;> simp [shiftExpr] at h
    exact congrArg₂ Expr.fvar h.1 (iht h.2)
  | sort u =>
    intro b h; cases b <;> simp [shiftExpr] at h
    exact congrArg Expr.sort (shiftLevel_injective off h)
  | const k us =>
    intro b h; cases b <;> simp [shiftExpr] at h
    exact congrArg₂ Expr.const h.1 (List.map_injective_iff.mpr (shiftLevel_injective off) h.2)
  | app f a ihf iha =>
    intro b h; cases b <;> simp [shiftExpr] at h
    exact congrArg₂ Expr.app (ihf h.1) (iha h.2)
  | lam t b m iht ihb =>
    intro c h; cases c with
    | lam t' b' m' =>
      simp only [shiftExpr, Expr.lam.injEq] at h
      have hpw : m.pw = m'.pw := shiftPW_injective off (congrArg BinderMeta.pw h.2.2)
      have hm : m = m' := by
        cases m; cases m'
        simp only [BinderMeta.mk.injEq] at h hpw ⊢
        exact ⟨hpw, h.2.2.2⟩
      rw [iht h.1, ihb h.2.1, hm]
    | _ => simp [shiftExpr] at h
  | forallE t b m iht ihb =>
    intro c h; cases c with
    | forallE t' b' m' =>
      simp only [shiftExpr, Expr.forallE.injEq] at h
      have hpw : m.pw = m'.pw := shiftPW_injective off (congrArg BinderMeta.pw h.2.2)
      have hm : m = m' := by
        cases m; cases m'
        simp only [BinderMeta.mk.injEq] at h hpw ⊢
        exact ⟨hpw, h.2.2.2⟩
      rw [iht h.1, ihb h.2.1, hm]
    | _ => simp [shiftExpr] at h
  | letE t v b l iht ihv ihb =>
    intro c h; cases c <;> simp [shiftExpr] at h
    rw [iht h.1, ihv h.2.1, ihb h.2.2.1, h.2.2.2]
  | lit l => intro b h; cases b <;> simp [shiftExpr] at h; subst h; rfl
  | proj s i e ihe =>
    intro b h; cases b <;> simp [shiftExpr] at h
    rw [h.1, h.2.1, ihe h.2.2]

private theorem shiftLevel_isNeverZero (off : Nat) :
    ∀ u : KLevel, (shiftLevel off u).isNeverZero = u.isNeverZero
  | .zero => rfl
  | .succ _ => rfl
  | .max a b => by
    simp [shiftLevel, Level.isNeverZero, shiftLevel_isNeverZero off a, shiftLevel_isNeverZero off b]
  | .imax _ b => by
    simp [shiftLevel, Level.isNeverZero, shiftLevel_isNeverZero off b]
  | .param _ => rfl

private theorem shiftLevel_levelExplicitVal (off : Nat) :
    ∀ u : KLevel, levelExplicitVal (shiftLevel off u) = levelExplicitVal u
  | .zero => rfl
  | .succ u => by simp [shiftLevel, levelExplicitVal, shiftLevel_levelExplicitVal off u]
  | .max _ _ | .imax _ _ | .param _ => rfl

private theorem shiftLevel_levelOffsetOf (off : Nat) :
    ∀ u : KLevel, levelOffsetOf (shiftLevel off u) =
      (shiftLevel off (levelOffsetOf u).1, (levelOffsetOf u).2)
  | .zero | .max _ _ | .imax _ _ | .param _ => rfl
  | .succ u => by
    simp only [shiftLevel, levelOffsetOf]
    rw [shiftLevel_levelOffsetOf off u]

private theorem shiftLevel_levelMaxSubsumes (off : Nat) (m x : KLevel) :
    levelMaxSubsumes (shiftLevel off m) (shiftLevel off x) = levelMaxSubsumes m x := by
  cases m with
  | max l r =>
    simp only [shiftLevel, levelMaxSubsumes, (shiftLevel_injective off).eq_iff]
  | zero | succ _ | imax _ _ | param _ => rfl

private theorem shiftLevel_levelMaxOffsets (off : Nat) (a b : KLevel) :
    levelMaxOffsets (shiftLevel off a) (shiftLevel off b) = shiftLevel off (levelMaxOffsets a b) := by
  unfold levelMaxOffsets
  rw [shiftLevel_levelOffsetOf, shiftLevel_levelOffsetOf]
  simp only [(shiftLevel_injective off).eq_iff]
  split
  · split <;> rfl
  · rfl

private theorem shiftLevel_levelMaxGo (off : Nat) (a b : KLevel) :
    levelMaxGo (shiftLevel off a) (shiftLevel off b) = shiftLevel off (levelMaxGo a b) := by
  unfold levelMaxGo
  simp only [(shiftLevel_injective off).eq_iff]
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ↓reduceIte]
    have hrest :
        (if levelMaxSubsumes (shiftLevel off b) (shiftLevel off a) = true then shiftLevel off b
         else if levelMaxSubsumes (shiftLevel off a) (shiftLevel off b) = true then shiftLevel off a
         else levelMaxOffsets (shiftLevel off a) (shiftLevel off b)) =
        shiftLevel off
          (if levelMaxSubsumes b a = true then b
           else if levelMaxSubsumes a b = true then a
           else levelMaxOffsets a b) := by
      rw [shiftLevel_levelMaxSubsumes, shiftLevel_levelMaxSubsumes, shiftLevel_levelMaxOffsets]
      split_ifs <;> rfl
    cases a <;> cases b <;> first | rfl | exact hrest

private theorem shiftLevel_levelMax (off : Nat) (a b : KLevel) :
    levelMax (shiftLevel off a) (shiftLevel off b) = shiftLevel off (levelMax a b) := by
  unfold levelMax
  rw [shiftLevel_levelExplicitVal, shiftLevel_levelExplicitVal]
  cases levelExplicitVal a <;> cases levelExplicitVal b
  · exact shiftLevel_levelMaxGo off a b
  · exact shiftLevel_levelMaxGo off a b
  · exact shiftLevel_levelMaxGo off a b
  · dsimp only; split_ifs <;> rfl

private theorem shiftLevel_levelIMax (off : Nat) (a b : KLevel) :
    levelIMax (shiftLevel off a) (shiftLevel off b) = shiftLevel off (levelIMax a b) := by
  have hElse : ∀ x y : KLevel,
      (match shiftLevel off x with
       | .zero => shiftLevel off y
       | _ => if shiftLevel off x = shiftLevel off y then shiftLevel off x
              else .imax (shiftLevel off x) (shiftLevel off y)) =
      shiftLevel off
        (match x with
         | .zero => y
         | _ => if x = y then x else .imax x y) := by
    intro x y
    cases x with
    | zero => rfl
    | succ u =>
      change (if shiftLevel off (.succ u) = shiftLevel off y then shiftLevel off (.succ u)
        else .imax (shiftLevel off (.succ u)) (shiftLevel off y)) =
        shiftLevel off (if Level.succ u = y then .succ u else .imax (.succ u) y)
      by_cases h : Level.succ u = y
      · subst h; simp
      · have hne : shiftLevel off (.succ u) ≠ shiftLevel off y := fun e => h (shiftLevel_injective off e)
        simp only [hne, h, ↓reduceIte]; rfl
    | max u v =>
      change (if shiftLevel off (.max u v) = shiftLevel off y then shiftLevel off (.max u v)
        else .imax (shiftLevel off (.max u v)) (shiftLevel off y)) =
        shiftLevel off (if Level.max u v = y then .max u v else .imax (.max u v) y)
      by_cases h : Level.max u v = y
      · subst h; simp
      · have hne : shiftLevel off (.max u v) ≠ shiftLevel off y := fun e => h (shiftLevel_injective off e)
        simp only [hne, h, ↓reduceIte]; rfl
    | imax u v =>
      change (if shiftLevel off (.imax u v) = shiftLevel off y then shiftLevel off (.imax u v)
        else .imax (shiftLevel off (.imax u v)) (shiftLevel off y)) =
        shiftLevel off (if Level.imax u v = y then .imax u v else .imax (.imax u v) y)
      by_cases h : Level.imax u v = y
      · subst h; simp
      · have hne : shiftLevel off (.imax u v) ≠ shiftLevel off y := fun e => h (shiftLevel_injective off e)
        simp only [hne, h, ↓reduceIte]; rfl
    | param n =>
      change (if shiftLevel off (.param n) = shiftLevel off y then shiftLevel off (.param n)
        else .imax (shiftLevel off (.param n)) (shiftLevel off y)) =
        shiftLevel off (if Level.param n = y then .param n else .imax (.param n) y)
      by_cases h : Level.param n = y
      · subst h; simp
      · have hne : shiftLevel off (.param n) ≠ shiftLevel off y := fun e => h (shiftLevel_injective off e)
        simp only [hne, h, ↓reduceIte]; rfl
  have hNonTriv : ∀ (y : KLevel),
      (∀ (x : KLevel), levelIMax x y =
        if y.isNeverZero = true then levelMax x y
        else match x with | .zero => y | _ => if x = y then x else .imax x y) →
      (∀ (x : KLevel), levelIMax x (shiftLevel off y) =
        if (shiftLevel off y).isNeverZero = true then levelMax x (shiftLevel off y)
        else match x with | .zero => shiftLevel off y | _ => if x = shiftLevel off y then x else .imax x (shiftLevel off y)) →
      levelIMax (shiftLevel off a) (shiftLevel off y) = shiftLevel off (levelIMax a y) := by
    intro y hy hsy
    rw [hy, hsy, shiftLevel_isNeverZero]
    by_cases hnz : y.isNeverZero = true
    · simp only [hnz, ↓reduceIte]; exact shiftLevel_levelMax off a y
    · simp only [hnz, ↓reduceIte]; exact hElse a y
  cases b with
  | zero => rfl
  | succ u =>
    simp only [shiftLevel, levelIMax]
    exact shiftLevel_levelMax off a (.succ u)
  | max u v => exact hNonTriv (.max u v) (fun _ => rfl) (fun _ => rfl)
  | imax u v => exact hNonTriv (.imax u v) (fun _ => rfl) (fun _ => rfl)
  | param n => exact hNonTriv (.param n) (fun _ => rfl) (fun _ => rfl)

private theorem shiftLevel_substLevel (off : Nat) {us : List KLevel} :
    ∀ {l : KLevel}, l.allParamsDefined (List.range us.length) = true →
      substLevel l (us.map (shiftLevel off)) = shiftLevel off (substLevel l us)
  | .zero, _ => rfl
  | .succ u, h => by
    simp only [Level.allParamsDefined] at h
    simp only [substLevel, shiftLevel, shiftLevel_substLevel off h]
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [substLevel, shiftLevel_substLevel off h.1, shiftLevel_substLevel off h.2,
      shiftLevel_levelMax]
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [substLevel, shiftLevel_substLevel off h.1, shiftLevel_substLevel off h.2,
      shiftLevel_levelIMax]
  | .param i, h => by
    simp only [Level.allParamsDefined] at h
    have hi : i < us.length := List.mem_range.mp (List.contains_iff_mem.mp h)
    simp only [substLevel, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some]

private theorem levelSubst_go_range_shift (off : Nat) :
    ∀ (us : List KLevel) (k i : Nat), i < us.length →
      Level.subst.go ((List.range us.length).map (· + k)) (us.map (shiftLevel off)) (k + i) =
        shiftLevel off (Level.subst.go ((List.range us.length).map (· + k)) us (k + i))
  | [], _, _, hi => nomatch hi
  | u :: rest, k, i, hi => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map]
    simp only [Nat.zero_add, Level.subst.go]
    cases i with
    | zero => simp
    | succ j =>
      have hne : k ≠ k + (j + 1) := by omega
      simp only [hne, ↓reduceIte]
      have hmap : ((List.range rest.length).map ((· + k) ∘ (· + 1))) =
          (List.range rest.length).map (· + (k + 1)) := by
        apply List.map_congr_left
        intro x _; simp only [Function.comp_def]; omega
      rw [hmap, show k + (j + 1) = (k + 1) + j by omega]
      exact levelSubst_go_range_shift off rest (k + 1) j (by simpa using hi)

private theorem shiftLevel_levelSubst (off : Nat) {us : List KLevel} :
    ∀ {l : KLevel}, l.allParamsDefined (List.range us.length) = true →
      Level.subst (List.range us.length) (us.map (shiftLevel off)) l =
        shiftLevel off (Level.subst (List.range us.length) us l)
  | .zero, _ => rfl
  | .succ u, h => by
    simp only [Level.allParamsDefined] at h
    simp only [Level.subst, shiftLevel, shiftLevel_levelSubst off h]
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [Level.subst, shiftLevel, shiftLevel_levelSubst off h.1, shiftLevel_levelSubst off h.2]
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [Level.subst, shiftLevel, shiftLevel_levelSubst off h.1, shiftLevel_levelSubst off h.2]
  | .param i, h => by
    simp only [Level.allParamsDefined] at h
    have hi : i < us.length := List.mem_range.mp (List.contains_iff_mem.mp h)
    have h0 := levelSubst_go_range_shift off us 0 i hi
    simpa [Level.subst] using h0

private theorem shiftLevel_of_allParamsDefined_nil (off : Nat) :
    ∀ {l : KLevel}, l.allParamsDefined [] = true → shiftLevel off l = l
  | .zero, _ => rfl
  | .succ u, h => congrArg Level.succ (shiftLevel_of_allParamsDefined_nil off h)
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Level.max (shiftLevel_of_allParamsDefined_nil off h.1)
      (shiftLevel_of_allParamsDefined_nil off h.2)
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Level.imax (shiftLevel_of_allParamsDefined_nil off h.1)
      (shiftLevel_of_allParamsDefined_nil off h.2)
  | .param _, h => by simp [Level.allParamsDefined] at h

private theorem shiftPW_of_paramsDefined_nil (off : Nat) :
    ∀ {pw : Ix.Kernel.PropWhen}, pw.paramsDefined [] = true → shiftPW off pw = pw := by
  intro pw h
  apply Ix.Kernel.PropWhen.eq_of_holds
  intro φ
  rw [shiftPW_holds]
  exact Ix.Kernel.PropWhen.holds_ext h fun p hp => by simp at hp

private theorem shiftPW_substPW (off : Nat) {us : List KLevel} {pw : Ix.Kernel.PropWhen}
    (h : pw.paramsDefined (List.range us.length) = true) :
    Level.substPW (List.range us.length) (us.map (shiftLevel off)) pw =
      shiftPW off (Level.substPW (List.range us.length) us pw) := by
  apply Ix.Kernel.PropWhen.eq_of_holds
  intro φ
  rw [Level.holds_substPW, shiftPW_holds, Level.holds_substPW]
  exact Ix.Kernel.PropWhen.holds_ext h fun p hp => by
    have h1 := congrArg (Level.eval φ)
      (shiftLevel_levelSubst off (l := .param p) (by simpa [Level.allParamsDefined] using hp))
    simpa [Level.eval_subst, Level.eval, shiftLevel_eval] using h1

private theorem list_map_id_nb {α : Type*} {f : α → α} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x (List.mem_cons_self ..),
      list_map_id_nb (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem shiftExpr_of_allLevelParamsDefined_nil (off : Nat) :
    ∀ {e : KExpr}, e.allLevelParamsDefined [] = true → shiftExpr off e = e
  | .bvar _, _ | .lit _, _ => rfl
  | .fvar i ty, h => by
    simp only [Expr.allLevelParamsDefined] at h
    exact congrArg (Expr.fvar i) (shiftExpr_of_allLevelParamsDefined_nil off h)
  | .sort u, h => by
    simp only [Expr.allLevelParamsDefined] at h
    exact congrArg Expr.sort (shiftLevel_of_allParamsDefined_nil off h)
  | .const k us, h => by
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [shiftExpr]
    congr 1
    exact list_map_id_nb (fun u hu => shiftLevel_of_allParamsDefined_nil off (h u hu))
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Expr.app (shiftExpr_of_allLevelParamsDefined_nil off h.1)
      (shiftExpr_of_allLevelParamsDefined_nil off h.2)
  | .lam t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, shiftExpr_of_allLevelParamsDefined_nil off h.1.1,
      shiftExpr_of_allLevelParamsDefined_nil off h.1.2,
      shiftPW_of_paramsDefined_nil off h.2]
  | .forallE t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, shiftExpr_of_allLevelParamsDefined_nil off h.1.1,
      shiftExpr_of_allLevelParamsDefined_nil off h.1.2,
      shiftPW_of_paramsDefined_nil off h.2]
  | .letE t v b l, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, shiftExpr_of_allLevelParamsDefined_nil off h.1.1,
      shiftExpr_of_allLevelParamsDefined_nil off h.1.2,
      shiftExpr_of_allLevelParamsDefined_nil off h.2]
  | .proj s i e, h => by
    simp only [Expr.allLevelParamsDefined] at h
    exact congrArg (Expr.proj s i) (shiftExpr_of_allLevelParamsDefined_nil off h)

private theorem shiftExpr_exprInstLevelsWalk (off : Nat) {us : List KLevel} :
    ∀ {e : KExpr}, e.allLevelParamsDefined (List.range us.length) = true →
      exprInstLevelsWalk (us.map (shiftLevel off)) e = shiftExpr off (exprInstLevelsWalk us e)
  | .bvar _, _ | .lit _, _ => rfl
  | .fvar i ty, h => by
    simp only [Expr.allLevelParamsDefined] at h
    simp only [exprInstLevelsWalk, shiftExpr, shiftExpr_exprInstLevelsWalk off h]
  | .sort u, h => by
    simp only [Expr.allLevelParamsDefined] at h
    simp only [exprInstLevelsWalk, shiftExpr, shiftLevel_substLevel off h]
  | .const k ls, h => by
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [exprInstLevelsWalk, shiftExpr, substLevelList, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l hl
    exact shiftLevel_substLevel off (h l hl)
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprInstLevelsWalk, shiftExpr, shiftExpr_exprInstLevelsWalk off h.1,
      shiftExpr_exprInstLevelsWalk off h.2]
  | .lam t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprInstLevelsWalk, shiftExpr, shiftExpr_exprInstLevelsWalk off h.1.1,
      shiftExpr_exprInstLevelsWalk off h.1.2, List.length_map, shiftPW_substPW off h.2]
  | .forallE t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprInstLevelsWalk, shiftExpr, shiftExpr_exprInstLevelsWalk off h.1.1,
      shiftExpr_exprInstLevelsWalk off h.1.2, List.length_map, shiftPW_substPW off h.2]
  | .letE t v b l, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprInstLevelsWalk, shiftExpr, shiftExpr_exprInstLevelsWalk off h.1.1,
      shiftExpr_exprInstLevelsWalk off h.1.2, shiftExpr_exprInstLevelsWalk off h.2]
  | .proj s i e, h => by
    simp only [Expr.allLevelParamsDefined] at h
    simp only [exprInstLevelsWalk, shiftExpr, shiftExpr_exprInstLevelsWalk off h]

theorem shiftExpr_exprInstLevels (off : Nat) {us : List KLevel} {e : KExpr}
    (h : e.allLevelParamsDefined (List.range us.length) = true) :
    exprInstLevels (us.map (shiftLevel off)) e = shiftExpr off (exprInstLevels us e) := by
  unfold exprInstLevels
  cases us with
  | nil =>
    simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte]
    simp only [List.length_nil, List.range_zero] at h
    exact (shiftExpr_of_allLevelParamsDefined_nil off h).symm
  | cons u rest =>
    simp only [List.map_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact shiftExpr_exprInstLevelsWalk off h

private theorem shiftExpr_liftLooseBVars (off n : Nat) :
    ∀ (e : KExpr) (c : Nat),
      shiftExpr off (e.liftLooseBVars n c) = (shiftExpr off e).liftLooseBVars n c
  | .bvar i, c => by simp only [Expr.liftLooseBVars, shiftExpr]; split <;> rfl
  | .fvar _ ty, c => by simp [Expr.liftLooseBVars, shiftExpr, shiftExpr_liftLooseBVars off n ty c]
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [Expr.liftLooseBVars, shiftExpr, shiftExpr_liftLooseBVars off n f c,
      shiftExpr_liftLooseBVars off n a c]
  | .lam t b _, c | .forallE t b _, c => by
    simp [Expr.liftLooseBVars, shiftExpr, shiftExpr_liftLooseBVars off n t c,
      shiftExpr_liftLooseBVars off n b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.liftLooseBVars, shiftExpr, shiftExpr_liftLooseBVars off n t c,
      shiftExpr_liftLooseBVars off n v c, shiftExpr_liftLooseBVars off n b (c + 1)]
  | .proj _ _ e, c => by simp [Expr.liftLooseBVars, shiftExpr, shiftExpr_liftLooseBVars off n e c]

private theorem shiftExpr_instantiate1Lift (off : Nat) (v : KExpr) :
    ∀ (b : KExpr) (j : Nat),
      shiftExpr off (b.instantiate1Lift v j) =
        (shiftExpr off b).instantiate1Lift (shiftExpr off v) j
  | .bvar i, j => by
    simp only [Expr.instantiate1Lift, shiftExpr]
    split
    · exact shiftExpr_liftLooseBVars off j v 0
    · split <;> rfl
  | .fvar _ ty, j => by
    simp [Expr.instantiate1Lift, shiftExpr, shiftExpr_instantiate1Lift off v ty j]
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, j => by
    simp [Expr.instantiate1Lift, shiftExpr, shiftExpr_instantiate1Lift off v f j,
      shiftExpr_instantiate1Lift off v a j]
  | .lam t b _, j | .forallE t b _, j => by
    simp [Expr.instantiate1Lift, shiftExpr, shiftExpr_instantiate1Lift off v t j,
      shiftExpr_instantiate1Lift off v b (j + 1)]
  | .letE t val b _, j => by
    simp [Expr.instantiate1Lift, shiftExpr, shiftExpr_instantiate1Lift off v t j,
      shiftExpr_instantiate1Lift off v val j, shiftExpr_instantiate1Lift off v b (j + 1)]
  | .proj _ _ e, j => by
    simp [Expr.instantiate1Lift, shiftExpr, shiftExpr_instantiate1Lift off v e j]

private theorem shiftExpr_lowerBVars (off n : Nat) :
    ∀ (e : KExpr) (c : Nat),
      shiftExpr off (e.lowerBVars n c) = (shiftExpr off e).lowerBVars n c
  | .bvar i, c => by simp only [Expr.lowerBVars, shiftExpr]; split <;> rfl
  | .fvar _ ty, c => by simp [Expr.lowerBVars, shiftExpr, shiftExpr_lowerBVars off n ty c]
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, c => by
    simp [Expr.lowerBVars, shiftExpr, shiftExpr_lowerBVars off n f c,
      shiftExpr_lowerBVars off n a c]
  | .lam t b _, c | .forallE t b _, c => by
    simp [Expr.lowerBVars, shiftExpr, shiftExpr_lowerBVars off n t c,
      shiftExpr_lowerBVars off n b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.lowerBVars, shiftExpr, shiftExpr_lowerBVars off n t c,
      shiftExpr_lowerBVars off n v c, shiftExpr_lowerBVars off n b (c + 1)]
  | .proj _ _ e, c => by simp [Expr.lowerBVars, shiftExpr, shiftExpr_lowerBVars off n e c]

private theorem shiftExpr_hasBVarIn (off : Nat) :
    ∀ (e : KExpr) (lo hi : Nat), hasBVarIn lo hi (shiftExpr off e) = hasBVarIn lo hi e
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, lo, hi => by
    simp [shiftExpr, hasBVarIn, shiftExpr_hasBVarIn off f lo hi, shiftExpr_hasBVarIn off a lo hi]
  | .lam t b _, lo, hi | .forallE t b _, lo, hi => by
    simp [shiftExpr, hasBVarIn, shiftExpr_hasBVarIn off t lo hi,
      shiftExpr_hasBVarIn off b (lo + 1) (hi + 1)]
  | .letE t v b _, lo, hi => by
    simp [shiftExpr, hasBVarIn, shiftExpr_hasBVarIn off t lo hi, shiftExpr_hasBVarIn off v lo hi,
      shiftExpr_hasBVarIn off b (lo + 1) (hi + 1)]
  | .proj _ _ e, lo, hi => shiftExpr_hasBVarIn off e lo hi

private theorem shiftExpr_mentions (V : FlatView) (B : _root_.Address) (off : Nat) :
    ∀ (e : KExpr), mentions V B (shiftExpr off e) = mentions V B e
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by
    simp [shiftExpr, mentions, shiftExpr_mentions V B off f, shiftExpr_mentions V B off a]
  | .lam t b _ | .forallE t b _ => by
    simp [shiftExpr, mentions, shiftExpr_mentions V B off t, shiftExpr_mentions V B off b]
  | .letE t v b _ => by
    simp [shiftExpr, mentions, shiftExpr_mentions V B off t, shiftExpr_mentions V B off v,
      shiftExpr_mentions V B off b]
  | .proj _ _ e => shiftExpr_mentions V B off e

private theorem shiftExpr_mentionsList (V : FlatView) (B : _root_.Address) (off : Nat) :
    ∀ (es : List KExpr), mentionsList V B (es.map (shiftExpr off)) = mentionsList V B es
  | [] => rfl
  | e :: es => by
    simp [mentionsList, shiftExpr_mentions V B off e, shiftExpr_mentionsList V B off es]

private theorem shiftExpr_getAppFn (off : Nat) :
    ∀ (e : KExpr), (shiftExpr off e).getAppFn = shiftExpr off e.getAppFn
  | .app f _ => by simp [shiftExpr, Expr.getAppFn, shiftExpr_getAppFn off f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem shiftExpr_getAppArgs (off : Nat) :
    ∀ (e : KExpr), (shiftExpr off e).getAppArgs = e.getAppArgs.map (shiftExpr off)
  | .app f a => by
    simp [shiftExpr, Expr.getAppArgs, shiftExpr_getAppArgs off f]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem shiftExpr_exprSize (off : Nat) :
    ∀ (e : KExpr), exprSize (shiftExpr off e) = exprSize e
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by simp [shiftExpr, exprSize, shiftExpr_exprSize off f, shiftExpr_exprSize off a]
  | .lam t b _ | .forallE t b _ => by
    simp [shiftExpr, exprSize, shiftExpr_exprSize off t, shiftExpr_exprSize off b]
  | .letE t v b _ => by
    simp [shiftExpr, exprSize, shiftExpr_exprSize off t, shiftExpr_exprSize off v,
      shiftExpr_exprSize off b]
  | .proj _ _ e => by simp [shiftExpr, exprSize, shiftExpr_exprSize off e]

private theorem shiftExpr_occParamsLower (off : Nat) :
    ∀ (xs : List KExpr) (d : Nat),
      occParamsLower (xs.map (shiftExpr off)) d =
        (occParamsLower xs d).map (List.map (shiftExpr off))
  | [], _ => rfl
  | x :: xs, d => by
    simp only [List.map_cons, occParamsLower, shiftExpr_hasBVarIn]
    split
    · rfl
    · rw [shiftExpr_occParamsLower off xs d]
      cases occParamsLower xs d with
      | none => rfl
      | some ys => simp [shiftExpr_lowerBVars]

private theorem shiftExpr_auxEntryIn (off : Nat) (acc : List FlatEntry) (a : _root_.Address)
    (sp : List KExpr) (us : List KLevel) :
    auxEntryIn (acc.map (shiftFlatEntry off)) a (sp.map (shiftExpr off)) (us.map (shiftLevel off)) =
      auxEntryIn acc a sp us := by
  unfold auxEntryIn
  rw [List.any_map]
  congr 1
  funext e
  simp only [Function.comp_def, shiftFlatEntry]
  have hsp : (e.params.map (shiftExpr off) == sp.map (shiftExpr off)) = (e.params == sp) := by
    cases h : (e.params == sp)
    · simp only [beq_eq_false_iff_ne] at h ⊢
      exact fun heq => h ((List.map_injective_iff.mpr (shiftExpr_injective off)) heq)
    · simp only [beq_iff_eq] at h ⊢; rw [h]
  have hus : (e.levels.map (shiftLevel off) == us.map (shiftLevel off)) = (e.levels == us) := by
    cases h : (e.levels == us)
    · simp only [beq_eq_false_iff_ne] at h ⊢
      exact fun heq => h ((List.map_injective_iff.mpr (shiftLevel_injective off)) heq)
    · simp only [beq_iff_eq] at h ⊢; rw [h]
  rw [hsp, hus]

private theorem shiftExpr_addBlockMembers (off : Nat) (ms : List _root_.Address) (sp : List KExpr)
    (us : List KLevel) :
    ∀ (acc : List FlatEntry),
      addBlockMembers ms (sp.map (shiftExpr off)) (us.map (shiftLevel off))
          (acc.map (shiftFlatEntry off)) =
        (addBlockMembers ms sp us acc).map (shiftFlatEntry off) := by
  induction ms with
  | nil => intro acc; rfl
  | cons m rest ih =>
    intro acc
    simp only [addBlockMembers, shiftExpr_auxEntryIn]
    split
    · exact ih acc
    · have happ : acc.map (shiftFlatEntry off) ++
          [FlatEntry.mk m true (sp.map (shiftExpr off)) (us.map (shiftLevel off))] =
          (acc ++ [FlatEntry.mk m true sp us]).map (shiftFlatEntry off) := by
        simp [shiftFlatEntry]
      rw [happ]
      exact ih (acc ++ [FlatEntry.mk m true sp us])

private theorem shiftExpr_scanList (off : Nat)
    {rec : KExpr → List FlatEntry → Option (List FlatEntry)}
    (ih : ∀ x acc, rec (shiftExpr off x) (acc.map (shiftFlatEntry off)) =
      (rec x acc).map (List.map (shiftFlatEntry off))) :
    ∀ (xs : List KExpr) (acc : List FlatEntry),
      scanList rec (xs.map (shiftExpr off)) (acc.map (shiftFlatEntry off)) =
        (scanList rec xs acc).map (List.map (shiftFlatEntry off))
  | [], _ => rfl
  | x :: xs, acc => by
    simp only [List.map_cons, scanList, ih]
    cases rec x acc with
    | none => rfl
    | some a => exact shiftExpr_scanList off ih xs a

private theorem shiftExpr_occScanF (V : FlatView) (B : _root_.Address) (off : Nat) :
    ∀ (n : Nat) (e : KExpr) (d : Nat) (acc : List FlatEntry),
      occScanF V B n (shiftExpr off e) d (acc.map (shiftFlatEntry off)) =
        (occScanF V B n e d acc).map (List.map (shiftFlatEntry off))
  | 0, _, _, _ => rfl
  | n + 1, e, d, acc => by
    simp only [occScanF, shiftExpr_mentions]
    cases mentions V B e with
    | none => rfl
    | some b =>
      cases b with
      | false => rfl
      | true =>
        cases e with
        | app f a =>
          simp only [shiftExpr, appCase]
          rw [show Expr.app (shiftExpr off f) (shiftExpr off a) = shiftExpr off (Expr.app f a) from rfl,
            shiftExpr_getAppFn, shiftExpr_getAppArgs]
          have hscan := fun (args : List KExpr) (a0 : List FlatEntry) =>
            shiftExpr_scanList off (rec := fun x acc => occScanF V B n x d acc)
              (fun x acc => shiftExpr_occScanF V B off n x d acc) args a0
          cases hfn : (Expr.app f a).getAppFn with
          | const c us =>
            simp only [shiftExpr, constOf]
            cases V.addr c with
            | none => rfl
            | some ca =>
              dsimp only
              cases V.ci ca with
              | none => rfl
              | some x =>
                cases x with
                | none => exact hscan _ acc
                | some i =>
                  simp only [nestedAt, List.length_map, ← List.map_take, shiftExpr_mentionsList]
                  cases (i.blk == B || decide ((Expr.app f a).getAppArgs.length < i.np)) with
                  | true => exact hscan _ acc
                  | false =>
                    dsimp only
                    cases mentionsList V B ((Expr.app f a).getAppArgs.take i.np) with
                    | none => rfl
                    | some nb =>
                      cases nb with
                      | false => exact hscan _ acc
                      | true =>
                        dsimp only
                        cases V.members i.blk with
                        | none => rfl
                        | some ms =>
                          dsimp only
                          rw [shiftExpr_occParamsLower]
                          cases occParamsLower ((Expr.app f a).getAppArgs.take i.np) d with
                          | none => rfl
                          | some sp => simp [shiftExpr_addBlockMembers]
          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
          | letE _ _ _ _ | lit _ | proj _ _ _ =>
            have hfn_rec := shiftExpr_occScanF V B off n (Expr.app f a).getAppFn d acc
            rw [hfn] at hfn_rec
            simp only [constOf]
            change (match occScanF V B n (shiftExpr off _) d (acc.map (shiftFlatEntry off)) with
              | none => none
              | some a1 => scanList (fun x acc => occScanF V B n x d acc)
                  ((Expr.app f a).getAppArgs.map (shiftExpr off)) a1) = _
            rw [hfn_rec]
            cases occScanF V B n _ d acc with
            | none => rfl
            | some a1 => exact hscan _ a1
        | lam t b m =>
          simp only [shiftExpr, shiftExpr_occScanF V B off n t d acc]
          cases occScanF V B n t d acc with
          | none => rfl
          | some a1 => exact shiftExpr_occScanF V B off n b (d + 1) a1
        | forallE t b m =>
          simp only [shiftExpr, shiftExpr_occScanF V B off n t d acc]
          cases occScanF V B n t d acc with
          | none => rfl
          | some a1 => exact shiftExpr_occScanF V B off n b (d + 1) a1
        | letE t v b l =>
          simp only [shiftExpr, shiftExpr_occScanF V B off n t d acc]
          cases occScanF V B n t d acc with
          | none => rfl
          | some a1 =>
            simp only [Option.map_some, shiftExpr_occScanF V B off n v d a1]
            cases occScanF V B n v d a1 with
            | none => rfl
            | some a2 => exact shiftExpr_occScanF V B off n b (d + 1) a2
        | proj s i x =>
          simp only [shiftExpr]
          exact shiftExpr_occScanF V B off n x d acc
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ => rfl

private theorem shiftExpr_peelForalls (off : Nat) :
    ∀ (n : Nat) (e : KExpr),
      peelForalls n (shiftExpr off e) = (peelForalls n e).map (shiftExpr off)
  | 0, _ => rfl
  | n + 1, .forallE _ b _ => shiftExpr_peelForalls off n b
  | _ + 1, .bvar _ | _ + 1, .fvar _ _ | _ + 1, .sort _ | _ + 1, .const _ _
  | _ + 1, .app _ _ | _ + 1, .lam _ _ _ | _ + 1, .letE _ _ _ _
  | _ + 1, .lit _ | _ + 1, .proj _ _ _ => rfl

private theorem shiftExpr_instCtorParams (off : Nat) :
    ∀ (sp : List KExpr) (t : KExpr),
      instCtorParams (shiftExpr off t) (sp.map (shiftExpr off)) =
        (instCtorParams t sp).map (shiftExpr off)
  | [], _ => rfl
  | v :: vs, .forallE _ b _ => by
    simp only [List.map_cons, shiftExpr, instCtorParams, ← shiftExpr_instantiate1Lift]
    exact shiftExpr_instCtorParams off vs (b.instantiate1Lift v 0)
  | _ :: _, .bvar _ | _ :: _, .fvar _ _ | _ :: _, .sort _ | _ :: _, .const _ _
  | _ :: _, .app _ _ | _ :: _, .lam _ _ _ | _ :: _, .letE _ _ _ _
  | _ :: _, .lit _ | _ :: _, .proj _ _ _ => rfl

private theorem shiftExpr_ctorBody (off : Nat) (aux : Bool) (np : Nat) (sp : List KExpr)
    (ty : KExpr) :
    ctorBody aux np (sp.map (shiftExpr off)) (shiftExpr off ty) =
      (ctorBody aux np sp ty).map (shiftExpr off) := by
  cases aux
  · exact shiftExpr_peelForalls off np ty
  · exact shiftExpr_instCtorParams off sp ty

private theorem shiftExpr_ctorsLoop (V : FlatView) (B : _root_.Address) (off : Nat)
    (info : Binding.FamilyFlat.IndInfo) (aux : Bool) (sp : List KExpr) (us : List KLevel)
    (hlps : ∀ c cty, V.ctorType info.blk info.idx c = some cty →
      cty.allLevelParamsDefined (List.range us.length) = true) :
    ∀ (cs : List Nat) (acc : List FlatEntry),
      ctorsLoop V B info aux (sp.map (shiftExpr off)) (us.map (shiftLevel off)) cs
          (acc.map (shiftFlatEntry off)) =
        (ctorsLoop V B info aux sp us cs acc).map (List.map (shiftFlatEntry off))
  | [], _ => rfl
  | c :: cs, acc => by
    simp only [ctorsLoop, ctorScan]
    cases hct : V.ctorType info.blk info.idx c with
    | none => rfl
    | some cty =>
      simp only [shiftExpr_exprInstLevels off (hlps c cty hct), shiftExpr_ctorBody]
      cases hb : ctorBody aux info.np sp (exprInstLevels us cty) with
      | none => rfl
      | some body =>
        simp only [Option.map_some, shiftExpr_exprSize, shiftExpr_occScanF]
        cases occScanF V B (exprSize body + 1) body 0 acc with
        | none => rfl
        | some a => exact shiftExpr_ctorsLoop V B off info aux sp us hlps cs a

private theorem occScanF_prefix {V : FlatView} {B : _root_.Address} :
    ∀ (n : Nat) (e : KExpr) (d : Nat) (acc res : List FlatEntry),
      occScanF V B n e d acc = some res → ∃ suf, res = acc ++ suf := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; simp [occScanF] at h
  | succ n ih =>
    have hadd : ∀ (ms : List _root_.Address) sp us acc,
        ∃ suf, addBlockMembers ms sp us acc = acc ++ suf := by
      intro ms
      induction ms with
      | nil => intro _ _ acc; exact ⟨[], by simp [addBlockMembers]⟩
      | cons m rest ih' =>
        intro sp us acc
        simp only [addBlockMembers]
        split
        · exact ih' sp us acc
        · obtain ⟨s, hs⟩ := ih' sp us (acc ++ [⟨m, true, sp, us⟩])
          exact ⟨⟨m, true, sp, us⟩ :: s, by rw [hs, List.append_assoc]; rfl⟩
    have hscan : ∀ (d : Nat) (xs : List KExpr) (acc res : List FlatEntry),
        scanList (fun x a => occScanF V B n x d a) xs acc = some res →
        ∃ suf, res = acc ++ suf := by
      intro d xs
      induction xs with
      | nil => intro acc res h; injection h with h; exact ⟨[], by simp [h]⟩
      | cons x xs ihs =>
        intro acc res h
        simp only [scanList] at h
        cases h1 : occScanF V B n x d acc with
        | none => simp [h1] at h
        | some a1 =>
          rw [h1] at h
          obtain ⟨s1, rfl⟩ := ih x d acc a1 h1
          obtain ⟨s2, rfl⟩ := ihs _ res h
          exact ⟨s1 ++ s2, by rw [List.append_assoc]⟩
    intro e d acc res h
    simp only [occScanF] at h
    cases hm : mentions V B e with
    | none => simp [hm] at h
    | some mb =>
      rw [hm] at h
      cases mb with
      | false => injection h with h; exact ⟨[], by simp [h]⟩
      | true =>
        cases e with
        | app f a =>
          simp only [appCase] at h
          cases hcf : constOf (Expr.app f a).getAppFn with
          | none =>
            simp only [hcf] at h
            cases h1 : occScanF V B n (Expr.app f a).getAppFn d acc with
            | none => simp [h1] at h
            | some a1 =>
              simp only [h1] at h
              obtain ⟨s1, rfl⟩ := ih _ d acc a1 h1
              obtain ⟨s2, rfl⟩ := hscan d _ _ res h
              exact ⟨s1 ++ s2, by rw [List.append_assoc]⟩
          | some p =>
            rcases p with ⟨c, us⟩
            simp only [hcf] at h
            cases ha : V.addr c with
            | none => simp [ha] at h
            | some ca =>
              simp only [ha] at h
              cases hci : V.ci ca with
              | none => simp [hci] at h
              | some ci =>
                simp only [hci] at h
                cases ci with
                | none => exact hscan d _ acc res h
                | some info =>
                  cases hna : nestedAt V B info (Expr.app f a).getAppArgs with
                  | none => simp [hna] at h
                  | some nb =>
                    simp only [hna] at h
                    cases nb with
                    | false => exact hscan d _ acc res h
                    | true =>
                      cases hmb : V.members info.blk with
                      | none => simp [hmb] at h
                      | some ms =>
                        simp only [hmb] at h
                        cases hlo : occParamsLower ((Expr.app f a).getAppArgs.take info.np) d with
                        | none => simp [hlo] at h
                        | some sp =>
                          simp only [hlo] at h
                          injection h with h; subst h; exact hadd ms sp us acc
        | lam t b _ =>
          cases h1 : occScanF V B n t d acc with
          | none => simp [h1] at h
          | some a1 =>
            simp only [h1] at h
            obtain ⟨s1, rfl⟩ := ih t d acc a1 h1
            obtain ⟨s2, rfl⟩ := ih b (d + 1) _ res h
            exact ⟨s1 ++ s2, by rw [List.append_assoc]⟩
        | forallE t b _ =>
          cases h1 : occScanF V B n t d acc with
          | none => simp [h1] at h
          | some a1 =>
            simp only [h1] at h
            obtain ⟨s1, rfl⟩ := ih t d acc a1 h1
            obtain ⟨s2, rfl⟩ := ih b (d + 1) _ res h
            exact ⟨s1 ++ s2, by rw [List.append_assoc]⟩
        | letE t v b _ =>
          cases h1 : occScanF V B n t d acc with
          | none => simp [h1] at h
          | some a1 =>
            simp only [h1] at h
            cases h2 : occScanF V B n v d a1 with
            | none => simp [h2] at h
            | some a2 =>
              simp only [h2] at h
              obtain ⟨s1, rfl⟩ := ih t d acc a1 h1
              obtain ⟨s2, rfl⟩ := ih v d _ a2 h2
              obtain ⟨s3, rfl⟩ := ih b (d + 1) _ res h
              exact ⟨s1 ++ s2 ++ s3, by simp [List.append_assoc]⟩
        | proj _ _ x => exact ih x d acc res h
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
          injection h with h; exact ⟨[], by simp [h]⟩

private theorem ctorsLoop_prefix {V : FlatView} {B : _root_.Address}
    {info : Binding.FamilyFlat.IndInfo} {aux : Bool} {sp : List KExpr} {us : List KLevel} :
    ∀ (cs : List Nat) (acc res : List FlatEntry),
      ctorsLoop V B info aux sp us cs acc = some res → ∃ suf, res = acc ++ suf
  | [], acc, res, h => by injection h with h; exact ⟨[], by simp [h]⟩
  | c :: cs, acc, res, h => by
    simp only [ctorsLoop] at h
    cases h1 : ctorScan V B info aux sp us acc c with
    | none => simp [h1] at h
    | some a1 =>
      simp only [h1] at h
      unfold ctorScan at h1
      cases hct : V.ctorType info.blk info.idx c with
      | none => simp [hct] at h1
      | some cty =>
        simp only [hct] at h1
        cases hb : ctorBody aux info.np sp (exprInstLevels us cty) with
        | none => simp [hb] at h1
        | some body =>
          simp only [hb] at h1
          obtain ⟨s1, rfl⟩ := occScanF_prefix _ body 0 acc a1 h1
          obtain ⟨s2, rfl⟩ := ctorsLoop_prefix cs _ res h
          exact ⟨s1 ++ s2, by rw [List.append_assoc]⟩

private theorem nestedWalk_prefix {V : FlatView} {B : _root_.Address} :
    ∀ (n i : Nat) (acc res : List FlatEntry),
      nestedWalk V B n i acc = some res → ∃ suf, res = acc ++ suf
  | 0, _, _, _, h => by simp [nestedWalk] at h
  | n + 1, i, acc, res, h => by
    simp only [nestedWalk] at h
    cases hi : acc[i]? with
    | none => simp only [hi] at h; injection h with h; exact ⟨[], by simp [h]⟩
    | some e =>
      simp only [hi] at h
      cases hci : V.ci e.addr with
      | none => simp [hci] at h
      | some x =>
        simp only [hci] at h
        cases x with
        | none => simp at h
        | some info =>
          cases hct : ctorsScan V B info e.aux e.params e.levels acc with
          | none => simp [hct] at h
          | some a1 =>
            simp only [hct] at h
            obtain ⟨s1, rfl⟩ := ctorsLoop_prefix (List.range info.nctors) acc a1 hct
            obtain ⟨s2, rfl⟩ := nestedWalk_prefix n (i + 1) _ res h
            exact ⟨s1 ++ s2, by rw [List.append_assoc]⟩

private theorem shiftExpr_nestedWalk (V : FlatView) (B : _root_.Address) (off : Nat) :
    ∀ (n i : Nat) (acc res : List FlatEntry),
      nestedWalk V B n i acc = some res →
      (∀ e ∈ res, ∀ info, V.ci e.addr = some (some info) →
        e.levels.length = info.nl ∧
        ∀ c cty, V.ctorType info.blk info.idx c = some cty →
          cty.allLevelParamsDefined (List.range info.nl) = true) →
      nestedWalk V B n i (acc.map (shiftFlatEntry off)) = some (res.map (shiftFlatEntry off))
  | 0, _, _, _, h, _ => by simp [nestedWalk] at h
  | n + 1, i, acc, res, h, hlps => by
    simp only [nestedWalk] at h ⊢
    rw [List.getElem?_map]
    cases hi : acc[i]? with
    | none =>
      simp only [hi] at h
      injection h with h; subst h; rfl
    | some e =>
      simp only [hi] at h
      simp only [Option.map_some, shiftFlatEntry]
      cases hci : V.ci e.addr with
      | none => simp [hci] at h
      | some x =>
        simp only [hci] at h
        cases x with
        | none => simp at h
        | some info =>
          cases hct : ctorsScan V B info e.aux e.params e.levels acc with
          | none => simp [hct] at h
          | some a1 =>
            simp only [hct] at h
            obtain ⟨s1, rfl⟩ := ctorsLoop_prefix (List.range info.nctors) acc a1 hct
            obtain ⟨s2, hres_eq⟩ := nestedWalk_prefix n (i + 1) (acc ++ s1) res h
            have he_res : e ∈ res := by
              rw [hres_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? hi))
            obtain ⟨hlen_e, hct_lps⟩ := hlps e he_res info hci
            have hct_shift : ctorsScan V B info e.aux (e.params.map (shiftExpr off))
                (e.levels.map (shiftLevel off)) (acc.map (shiftFlatEntry off)) =
                some ((acc ++ s1).map (shiftFlatEntry off)) := by
              unfold ctorsScan
              rw [shiftExpr_ctorsLoop V B off info e.aux e.params e.levels
                (fun c cty hcty => by rw [hlen_e]; exact hct_lps c cty hcty)]
              unfold ctorsScan at hct
              rw [hct]; rfl
            simp only [hct_shift]
            exact shiftExpr_nestedWalk V B off n (i + 1) (acc ++ s1) res h hlps

private theorem shiftExpr_originals (V : FlatView) (off : Nat) :
    ∀ (as : List _root_.Address) (os : List FlatEntry),
      originals V 0 as = some os → originals V off as = some (os.map (shiftFlatEntry off))
  | [], os, h => by injection h with h; subst h; rfl
  | a :: as, os, h => by
    simp only [originals] at h ⊢
    cases hci : V.ci a with
    | none => simp [hci] at h
    | some x =>
      simp only [hci] at h
      cases x with
      | none => simp at h
      | some info =>
        cases ho : originals V 0 as with
        | none => simp [ho] at h
        | some os' =>
          simp only [ho] at h
          injection h with h; subst h
          rw [shiftExpr_originals V off as os' ho]
          simp only [List.map_cons, Option.some.injEq, List.cons.injEq, and_true, shiftFlatEntry,
            List.map_nil, List.map_map, Function.comp_def, shiftLevel, Nat.zero_add]

/-- **Shifting `derivedFlatAt` from elimination offset `0` to `off`**: whenever every entry of the
`off = 0` derivation has `e.levels.length = info.nl` and every accessed constructor type has its
level parameters in `List.range info.nl`, running `derivedFlatAt` at `off` produces the exact
level-shifted entry list `es.map (shiftFlatEntry off)`. -/
theorem derivedFlatAt_level_shift {V : FlatView} {B : _root_.Address} {off n : Nat}
    {es : List FlatEntry}
    (h : derivedFlatAt V B 0 n = some es)
    (hlps : ∀ e ∈ es, ∀ info, V.ci e.addr = some (some info) →
      e.levels.length = info.nl ∧
      ∀ c cty, V.ctorType info.blk info.idx c = some cty →
        cty.allLevelParamsDefined (List.range info.nl) = true) :
    derivedFlatAt V B off n = some (es.map (shiftFlatEntry off)) := by
  unfold derivedFlatAt at h ⊢
  cases hm : V.members B with
  | none => simp [hm] at h
  | some ms =>
    simp only [hm] at h
    cases ho : originals V 0 ms with
    | none => simp [ho] at h
    | some os =>
      simp only [ho] at h
      simp only [shiftExpr_originals V off ms os ho]
      exact shiftExpr_nestedWalk V B off n 0 os es h hlps

/-- `invPosLevel` for `recLevelParams bnl off` cancels `shiftLevel off` on levels whose parameters
all lie in `List.range bnl`. -/
theorem invPosLevel_shiftLevel_cancel {bnl off : Nat} (hoff : off ≤ 1) :
    ∀ {u : KLevel}, u.allParamsDefined (List.range bnl) = true →
      let lpsR : List LevelParam := if off = 1 then bnl :: List.range bnl else List.range bnl
      Level.subst (List.range lpsR.length) (lpsR.map .param) (shiftLevel off u) = u
  | .zero, _ => rfl
  | .succ u, h => congrArg Level.succ (invPosLevel_shiftLevel_cancel hoff h)
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Level.max (invPosLevel_shiftLevel_cancel hoff h.1)
      (invPosLevel_shiftLevel_cancel hoff h.2)
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Level.imax (invPosLevel_shiftLevel_cancel hoff h.1)
      (invPosLevel_shiftLevel_cancel hoff h.2)
  | .param i, h => by
    simp only [Level.allParamsDefined] at h
    have hi : i < bnl := List.mem_range.mp (List.contains_iff_mem.mp h)
    have hgo : ∀ (lps : List LevelParam) (k j : Nat), (hj : j < lps.length) →
        Level.subst.go ((List.range lps.length).map (· + k)) (lps.map Level.param) (k + j) =
          .param lps[j] := by
      intro lps
      induction lps with
      | nil => intro _ _ hj; nomatch hj
      | cons hd tl ih =>
        intro k j hj
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map]
        simp only [Nat.zero_add, Level.subst.go]
        cases j with
        | zero => simp
        | succ m =>
          have hne : k ≠ k + (m + 1) := by omega
          simp only [hne, ↓reduceIte]
          have hmap : ((List.range tl.length).map ((· + k) ∘ (· + 1))) =
              (List.range tl.length).map (· + (k + 1)) := by
            apply List.map_congr_left
            intro x _; simp only [Function.comp_def]; omega
          rw [hmap, show k + (m + 1) = (k + 1) + m by omega]
          exact ih (k + 1) m (by simpa using hj)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hoff with rfl | rfl
    · simp only [Nat.zero_add, OfNat.zero_ne_ofNat, ↓reduceIte, shiftLevel, Level.subst]
      have h1 := hgo (List.range bnl) 0 i (by simpa using hi)
      simpa using h1
    · simp only [↓reduceIte, shiftLevel, Level.subst]
      have h1 := hgo (bnl :: List.range bnl) 0 (1 + i)
        (by simp only [List.length_cons, List.length_range]
            exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hi 1) (Nat.add_comm 1 bnl))
      simpa [Nat.add_comm 1 i] using h1

private theorem invPos_shiftPW_cancel {bnl off : Nat} (hoff : off ≤ 1)
    {pw : Ix.Kernel.PropWhen} (h : pw.paramsDefined (List.range bnl) = true) :
    let lpsR : List LevelParam := if off = 1 then bnl :: List.range bnl else List.range bnl
    Level.substPW (List.range lpsR.length) (lpsR.map .param) (shiftPW off pw) = pw := by
  intro lpsR
  apply Ix.Kernel.PropWhen.eq_of_holds
  intro φ
  rw [Level.holds_substPW, shiftPW_holds]
  exact Ix.Kernel.PropWhen.holds_ext h fun p hp => by
    have h1 := congrArg (Level.eval φ)
      (invPosLevel_shiftLevel_cancel hoff (u := .param p) (by simpa [Level.allParamsDefined] using hp))
    simpa [shiftLevel, Level.eval_subst, Level.eval] using h1

/-- `invPosOf` for `recLevelParams bnl off` cancels `shiftExpr off` on expressions whose level
parameters all lie in `List.range bnl`. -/
theorem invPosOf_shiftExpr_cancel {bnl off : Nat} (hoff : off ≤ 1) :
    ∀ {e : KExpr}, e.allLevelParamsDefined (List.range bnl) = true →
      let lpsR : List LevelParam := if off = 1 then bnl :: List.range bnl else List.range bnl
      (shiftExpr off e).instantiateLevelParams (List.range lpsR.length) (lpsR.map .param) = e
  | .bvar _, _ | .lit _, _ => rfl
  | .fvar i ty, h => by
    simp only [Expr.allLevelParamsDefined] at h
    exact congrArg (Expr.fvar i) (invPosOf_shiftExpr_cancel hoff h)
  | .sort u, h => by
    simp only [Expr.allLevelParamsDefined] at h
    exact congrArg Expr.sort (invPosLevel_shiftLevel_cancel hoff h)
  | .const k us, h => by
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [shiftExpr, Expr.instantiateLevelParams, List.map_map]
    congr 1
    exact list_map_id_nb (fun u hu => invPosLevel_shiftLevel_cancel hoff (h u hu))
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact congrArg₂ Expr.app (invPosOf_shiftExpr_cancel hoff h.1)
      (invPosOf_shiftExpr_cancel hoff h.2)
  | .lam t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, Expr.instantiateLevelParams, invPosOf_shiftExpr_cancel hoff h.1.1,
      invPosOf_shiftExpr_cancel hoff h.1.2, invPos_shiftPW_cancel hoff h.2]
  | .forallE t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, Expr.instantiateLevelParams, invPosOf_shiftExpr_cancel hoff h.1.1,
      invPosOf_shiftExpr_cancel hoff h.1.2, invPos_shiftPW_cancel hoff h.2]
  | .letE t v b l, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [shiftExpr, Expr.instantiateLevelParams, invPosOf_shiftExpr_cancel hoff h.1.1,
      invPosOf_shiftExpr_cancel hoff h.1.2, invPosOf_shiftExpr_cancel hoff h.2]
  | .proj s i e, h => by
    simp only [Expr.allLevelParamsDefined] at h
    exact congrArg (Expr.proj s i) (invPosOf_shiftExpr_cancel hoff h)

/-! ### 4.2 `allLevelParamsDefined (List.range bnl)` preservation through `derivedFlatAt` -/

private theorem levelMaxOffsets_allParamsDefined {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelMaxOffsets a b).allParamsDefined ps = true := by
  unfold levelMaxOffsets; dsimp only
  split
  · split <;> assumption
  · simp [Level.allParamsDefined, ha, hb]

private theorem levelMaxGo_allParamsDefined {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelMaxGo a b).allParamsDefined ps = true := by
  unfold levelMaxGo
  split
  · exact ha
  · have hrest : (if levelMaxSubsumes b a = true then b
        else if levelMaxSubsumes a b = true then a else levelMaxOffsets a b).allParamsDefined ps = true := by
      split_ifs
      · exact hb
      · exact ha
      · exact levelMaxOffsets_allParamsDefined ha hb
    cases a <;> cases b <;> first | exact ha | exact hb | exact hrest

private theorem levelMax_allParamsDefined {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelMax a b).allParamsDefined ps = true := by
  unfold levelMax
  cases levelExplicitVal a <;> cases levelExplicitVal b
  · exact levelMaxGo_allParamsDefined ha hb
  · exact levelMaxGo_allParamsDefined ha hb
  · exact levelMaxGo_allParamsDefined ha hb
  · dsimp only; split_ifs <;> assumption

private theorem levelIMax_allParamsDefined {ps : List LevelParam} {a b : KLevel}
    (ha : a.allParamsDefined ps = true) (hb : b.allParamsDefined ps = true) :
    (levelIMax a b).allParamsDefined ps = true := by
  unfold levelIMax
  cases b with
  | zero => rfl
  | succ _ => exact levelMax_allParamsDefined ha hb
  | max _ _ | imax _ _ | param _ =>
    dsimp only
    split
    · exact levelMax_allParamsDefined ha hb
    · cases a with
      | zero => exact hb
      | succ _ | max _ _ | imax _ _ | param _ =>
        dsimp only; split
        · exact ha
        · change (Level.allParamsDefined ps _ && Level.allParamsDefined ps _) = true
          rw [ha, hb]; rfl

private theorem substLevel_allParamsDefined {ps : List LevelParam} {us : List KLevel}
    (hus : ∀ u ∈ us, u.allParamsDefined ps = true) :
    ∀ {l : KLevel}, l.allParamsDefined (List.range us.length) = true →
      (substLevel l us).allParamsDefined ps = true
  | .zero, _ => rfl
  | .succ u, h => by
    simp only [Level.allParamsDefined] at h
    exact substLevel_allParamsDefined hus (l := u) h
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact levelMax_allParamsDefined (substLevel_allParamsDefined hus (l := a) h.1)
      (substLevel_allParamsDefined hus (l := b) h.2)
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    exact levelIMax_allParamsDefined (substLevel_allParamsDefined hus (l := a) h.1)
      (substLevel_allParamsDefined hus (l := b) h.2)
  | .param i, h => by
    simp only [Level.allParamsDefined] at h
    have hi : i < us.length := List.mem_range.mp (List.contains_iff_mem.mp h)
    simp only [substLevel, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hus _ (List.getElem_mem hi)

private theorem exprInstLevelsWalk_allLevelParamsDefined {ps : List LevelParam} {us : List KLevel}
    (hus : ∀ u ∈ us, u.allParamsDefined ps = true) :
    ∀ {e : KExpr}, e.allLevelParamsDefined (List.range us.length) = true →
      (exprInstLevelsWalk us e).allLevelParamsDefined ps = true
  | .bvar _, _ | .lit _, _ => rfl
  | .fvar _ ty, h => by
    simp only [Expr.allLevelParamsDefined] at h
    exact exprInstLevelsWalk_allLevelParamsDefined hus (e := ty) h
  | .sort _, h => substLevel_allParamsDefined hus h
  | .const _ ls, h => by
    simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h
    simp only [exprInstLevelsWalk, Expr.allLevelParamsDefined, substLevelList, List.all_eq_true,
      List.mem_map]
    rintro _ ⟨l, hl, rfl⟩
    exact substLevel_allParamsDefined hus (h l hl)
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [exprInstLevelsWalk, Expr.allLevelParamsDefined,
      exprInstLevelsWalk_allLevelParamsDefined hus (e := f) h.1,
      exprInstLevelsWalk_allLevelParamsDefined hus (e := a) h.2]
  | .lam t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprInstLevelsWalk, Expr.allLevelParamsDefined, Bool.and_eq_true,
      exprInstLevelsWalk_allLevelParamsDefined hus (e := t) h.1.1,
      exprInstLevelsWalk_allLevelParamsDefined hus (e := b) h.1.2, true_and]
    exact Level.substPW_paramsDefined (by simp) hus h.2
  | .forallE t b m, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [exprInstLevelsWalk, Expr.allLevelParamsDefined, Bool.and_eq_true,
      exprInstLevelsWalk_allLevelParamsDefined hus (e := t) h.1.1,
      exprInstLevelsWalk_allLevelParamsDefined hus (e := b) h.1.2, true_and]
    exact Level.substPW_paramsDefined (by simp) hus h.2
  | .letE t v b _, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [exprInstLevelsWalk, Expr.allLevelParamsDefined,
      exprInstLevelsWalk_allLevelParamsDefined hus (e := t) h.1.1,
      exprInstLevelsWalk_allLevelParamsDefined hus (e := v) h.1.2,
      exprInstLevelsWalk_allLevelParamsDefined hus (e := b) h.2]
  | .proj _ _ e, h => by
    simp only [Expr.allLevelParamsDefined] at h
    exact exprInstLevelsWalk_allLevelParamsDefined hus (e := e) h

private theorem exprInstLevels_allLevelParamsDefined {ps : List LevelParam} {us : List KLevel}
    (hus : ∀ u ∈ us, u.allParamsDefined ps = true) {e : KExpr}
    (h : e.allLevelParamsDefined (List.range us.length) = true) :
    (exprInstLevels us e).allLevelParamsDefined ps = true := by
  unfold exprInstLevels
  cases us with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    simp only [List.length_nil, List.range_zero] at h
    have hnil : ∀ {x : KExpr}, x.allLevelParamsDefined [] = true → x.allLevelParamsDefined ps = true := by
      have hl : ∀ {u : KLevel}, u.allParamsDefined [] = true → u.allParamsDefined ps = true := by
        intro u; induction u with
        | zero => intro _; rfl
        | succ _ ih => exact ih
        | max _ _ iha ihb =>
          intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
        | imax _ _ iha ihb =>
          intro h; simp only [Level.allParamsDefined, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
        | param _ => intro h; simp [Level.allParamsDefined] at h
      have hpw_nil : ∀ {pw : Ix.Kernel.PropWhen}, pw.paramsDefined [] = true → pw.paramsDefined ps = true := by
        intro pw h
        cases pw with
        | never => rfl
        | ifAllZero qs =>
          simp only [Ix.Kernel.PropWhen.paramsDefined_ifAllZero, List.all_eq_true] at h ⊢
          intro q hq; have := h q hq; simp at this
      intro x; induction x with
      | bvar _ | lit _ => intro _; rfl
      | fvar _ _ ih => exact ih
      | sort _ => exact hl
      | const _ ls =>
        intro h; simp only [Expr.allLevelParamsDefined, List.all_eq_true] at h ⊢
        exact fun u hu => hl (h u hu)
      | app _ _ ihf iha =>
        intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢; exact ⟨ihf h.1, iha h.2⟩
      | lam _ _ m iht ihb | forallE _ _ m iht ihb =>
        intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
        exact ⟨⟨iht h.1.1, ihb h.1.2⟩, hpw_nil h.2⟩
      | letE _ _ _ _ iht ihv ihb =>
        intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
        exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
      | proj _ _ _ ih => exact ih
    exact hnil h
  | cons _ _ =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact exprInstLevelsWalk_allLevelParamsDefined hus h

private theorem liftLooseBVars_allLevelParamsDefined {ps : List LevelParam} (n : Nat) :
    ∀ {e : KExpr} (c : Nat), e.allLevelParamsDefined ps = true →
      (e.liftLooseBVars n c).allLevelParamsDefined ps = true
  | .bvar i, c, _ => by simp only [Expr.liftLooseBVars]; split <;> rfl
  | .fvar _ _, _, h => h
  | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined,
      liftLooseBVars_allLevelParamsDefined n (e := f) c h.1,
      liftLooseBVars_allLevelParamsDefined n (e := a) c h.2]
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined,
      liftLooseBVars_allLevelParamsDefined n (e := t) c h.1.1,
      liftLooseBVars_allLevelParamsDefined n (e := b) (c + 1) h.1.2, h.2]
  | .letE t v b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.allLevelParamsDefined,
      liftLooseBVars_allLevelParamsDefined n (e := t) c h.1.1,
      liftLooseBVars_allLevelParamsDefined n (e := v) c h.1.2,
      liftLooseBVars_allLevelParamsDefined n (e := b) (c + 1) h.2]
  | .proj _ _ e, c, h => by
    simp only [Expr.allLevelParamsDefined] at h
    exact liftLooseBVars_allLevelParamsDefined n (e := e) c h

private theorem instantiate1Lift_allLevelParamsDefined {ps : List LevelParam} {v : KExpr}
    (hv : v.allLevelParamsDefined ps = true) :
    ∀ {b : KExpr} (j : Nat), b.allLevelParamsDefined ps = true →
      (b.instantiate1Lift v j).allLevelParamsDefined ps = true
  | .bvar i, j, _ => by
    simp only [Expr.instantiate1Lift]
    split
    · exact liftLooseBVars_allLevelParamsDefined j 0 hv
    · split <;> rfl
  | .fvar _ _, _, h => h
  | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, j, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.allLevelParamsDefined,
      instantiate1Lift_allLevelParamsDefined hv (b := f) j h.1,
      instantiate1Lift_allLevelParamsDefined hv (b := a) j h.2]
  | .lam t b _, j, h | .forallE t b _, j, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.allLevelParamsDefined,
      instantiate1Lift_allLevelParamsDefined hv (b := t) j h.1.1,
      instantiate1Lift_allLevelParamsDefined hv (b := b) (j + 1) h.1.2, h.2]
  | .letE t val b _, j, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.allLevelParamsDefined,
      instantiate1Lift_allLevelParamsDefined hv (b := t) j h.1.1,
      instantiate1Lift_allLevelParamsDefined hv (b := val) j h.1.2,
      instantiate1Lift_allLevelParamsDefined hv (b := b) (j + 1) h.2]
  | .proj _ _ e, j, h => by
    simp only [Expr.allLevelParamsDefined] at h
    exact instantiate1Lift_allLevelParamsDefined hv (b := e) j h

private theorem lowerBVars_allLevelParamsDefined {ps : List LevelParam} (n : Nat) :
    ∀ {e : KExpr} (c : Nat), e.allLevelParamsDefined ps = true →
      (e.lowerBVars n c).allLevelParamsDefined ps = true
  | .bvar i, c, _ => by simp only [Expr.lowerBVars]; split <;> rfl
  | .fvar _ _, _, h => h
  | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined,
      lowerBVars_allLevelParamsDefined n (e := f) c h.1,
      lowerBVars_allLevelParamsDefined n (e := a) c h.2]
  | .lam t b _, c, h | .forallE t b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined,
      lowerBVars_allLevelParamsDefined n (e := t) c h.1.1,
      lowerBVars_allLevelParamsDefined n (e := b) (c + 1) h.1.2, h.2]
  | .letE t v b _, c, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [Expr.lowerBVars, Expr.allLevelParamsDefined,
      lowerBVars_allLevelParamsDefined n (e := t) c h.1.1,
      lowerBVars_allLevelParamsDefined n (e := v) c h.1.2,
      lowerBVars_allLevelParamsDefined n (e := b) (c + 1) h.2]
  | .proj _ _ e, c, h => by
    simp only [Expr.allLevelParamsDefined] at h
    exact lowerBVars_allLevelParamsDefined n (e := e) c h

private theorem getApp_allLevelParamsDefined {ps : List LevelParam} :
    ∀ {e : KExpr}, e.allLevelParamsDefined ps = true →
      e.getAppFn.allLevelParamsDefined ps = true ∧
      ∀ a ∈ e.getAppArgs, a.allLevelParamsDefined ps = true
  | .app f a, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    obtain ⟨hfn, hargs⟩ := getApp_allLevelParamsDefined h.1
    refine ⟨hfn, fun x hx => ?_⟩
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx1 | rfl
    · exact hargs x hx1
    · exact h.2
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _ _, h
  | .forallE _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h =>
    ⟨h, fun _ hm => nomatch hm⟩

private theorem occParamsLower_allLevelParamsDefined {ps : List LevelParam} :
    ∀ {xs ys : List KExpr} {d : Nat},
      (∀ x ∈ xs, x.allLevelParamsDefined ps = true) →
      occParamsLower xs d = some ys →
      ∀ y ∈ ys, y.allLevelParamsDefined ps = true
  | [], ys, _, _, h => by injection h with h; subst h; intro _ hm; nomatch hm
  | x :: xs, ys, d, hxs, h => by
    simp only [occParamsLower] at h
    split at h
    · cases h
    · cases hl : occParamsLower xs d with
      | none => simp [hl] at h
      | some zs =>
        rw [hl] at h; injection h with h; subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact lowerBVars_allLevelParamsDefined d 0 (hxs x (List.mem_cons_self ..))
        · exact occParamsLower_allLevelParamsDefined
            (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hl y hy'

private theorem addBlockMembers_allLevelParamsDefined {ps : List LevelParam}
    (ms : List _root_.Address) {sp : List KExpr} {us : List KLevel}
    (hsp : ∀ p ∈ sp, p.allLevelParamsDefined ps = true)
    (hus : ∀ u ∈ us, u.allParamsDefined ps = true) :
    ∀ {acc : List FlatEntry},
      (∀ e ∈ acc, (∀ u ∈ e.levels, u.allParamsDefined ps = true) ∧
        (∀ p ∈ e.params, p.allLevelParamsDefined ps = true)) →
      ∀ e ∈ addBlockMembers ms sp us acc,
        (∀ u ∈ e.levels, u.allParamsDefined ps = true) ∧
        (∀ p ∈ e.params, p.allLevelParamsDefined ps = true) := by
  induction ms with
  | nil => intro acc hacc; exact hacc
  | cons m rest ih =>
    intro acc hacc
    simp only [addBlockMembers]
    split
    · exact ih hacc
    · refine ih fun e he => ?_
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with hm | rfl
      · exact hacc e hm
      · exact ⟨hus, hsp⟩

private theorem occScanF_allLevelParamsDefined {V : FlatView} {B : _root_.Address}
    {ps : List LevelParam} :
    ∀ (n : Nat) (e : KExpr) (d : Nat) (acc res : List FlatEntry),
      e.allLevelParamsDefined ps = true →
      (∀ ent ∈ acc, (∀ u ∈ ent.levels, u.allParamsDefined ps = true) ∧
        (∀ p ∈ ent.params, p.allLevelParamsDefined ps = true)) →
      occScanF V B n e d acc = some res →
      ∀ ent ∈ res, (∀ u ∈ ent.levels, u.allParamsDefined ps = true) ∧
        (∀ p ∈ ent.params, p.allLevelParamsDefined ps = true) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; simp [occScanF] at h
  | succ n ih =>
    have hscan : ∀ (d : Nat) (xs : List KExpr) (acc res : List FlatEntry),
        (∀ x ∈ xs, x.allLevelParamsDefined ps = true) →
        (∀ ent ∈ acc, (∀ u ∈ ent.levels, u.allParamsDefined ps = true) ∧
          (∀ p ∈ ent.params, p.allLevelParamsDefined ps = true)) →
        scanList (fun x a => occScanF V B n x d a) xs acc = some res →
        ∀ ent ∈ res, (∀ u ∈ ent.levels, u.allParamsDefined ps = true) ∧
          (∀ p ∈ ent.params, p.allLevelParamsDefined ps = true) := by
      intro d xs
      induction xs with
      | nil => intro acc res _ hacc h; injection h with h; subst h; exact hacc
      | cons x xs ihs =>
        intro acc res hxs hacc h
        simp only [scanList] at h
        cases h1 : occScanF V B n x d acc with
        | none => simp [h1] at h
        | some a1 =>
          rw [h1] at h
          exact ihs a1 res (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
            (ih x d acc a1 (hxs x (List.mem_cons_self ..)) hacc h1) h
    intro e d acc res he hacc h
    simp only [occScanF] at h
    cases hm : mentions V B e with
    | none => simp [hm] at h
    | some mb =>
      rw [hm] at h
      cases mb with
      | false => injection h with h; subst h; exact hacc
      | true =>
        cases e with
        | app f a =>
          obtain ⟨hfn, hargs⟩ := getApp_allLevelParamsDefined he
          simp only [appCase] at h
          cases hcf : constOf (Expr.app f a).getAppFn with
          | none =>
            simp only [hcf] at h
            cases h1 : occScanF V B n (Expr.app f a).getAppFn d acc with
            | none => simp [h1] at h
            | some a1 =>
              simp only [h1] at h
              exact hscan d _ a1 res hargs (ih _ d acc a1 hfn hacc h1) h
          | some p =>
            rcases p with ⟨c, us⟩
            simp only [hcf] at h
            have hp_lps : ∀ u ∈ us, u.allParamsDefined ps = true := by
              cases hg : (Expr.app f a).getAppFn with
              | const _ us' =>
                rw [hg] at hcf hfn
                injection hcf with hpeq; injection hpeq with _ hus_eq; subst hus_eq
                simpa [Expr.allLevelParamsDefined, List.all_eq_true] using hfn
              | _ => rw [hg] at hcf; cases hcf
            cases ha : V.addr c with
            | none => simp [ha] at h
            | some ca =>
              simp only [ha] at h
              cases hci : V.ci ca with
              | none => simp [hci] at h
              | some ci =>
                simp only [hci] at h
                cases ci with
                | none => exact hscan d _ acc res hargs hacc h
                | some info =>
                  cases hna : nestedAt V B info (Expr.app f a).getAppArgs with
                  | none => simp [hna] at h
                  | some nb =>
                    simp only [hna] at h
                    cases nb with
                    | false => exact hscan d _ acc res hargs hacc h
                    | true =>
                      cases hmb : V.members info.blk with
                      | none => simp [hmb] at h
                      | some ms =>
                        simp only [hmb] at h
                        cases hlow : occParamsLower ((Expr.app f a).getAppArgs.take info.np) d with
                        | none => simp [hlow] at h
                        | some sp =>
                          simp only [hlow] at h; injection h with h; subst h
                          exact addBlockMembers_allLevelParamsDefined ms
                            (occParamsLower_allLevelParamsDefined
                              (fun x hx => hargs x (List.mem_of_mem_take hx)) hlow)
                            hp_lps hacc
        | lam t b _ =>
          simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
          cases h1 : occScanF V B n t d acc with
          | none => simp [h1] at h
          | some a1 => simp only [h1] at h; exact ih b (d + 1) a1 res he.1.2 (ih t d acc a1 he.1.1 hacc h1) h
        | forallE t b _ =>
          simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
          cases h1 : occScanF V B n t d acc with
          | none => simp [h1] at h
          | some a1 => simp only [h1] at h; exact ih b (d + 1) a1 res he.1.2 (ih t d acc a1 he.1.1 hacc h1) h
        | letE t v b _ =>
          simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
          cases h1 : occScanF V B n t d acc with
          | none => simp [h1] at h
          | some a1 =>
            simp only [h1] at h
            cases h2 : occScanF V B n v d a1 with
            | none => simp [h2] at h
            | some a2 =>
              simp only [h2] at h
              exact ih b (d + 1) a2 res he.2
                (ih v d a1 a2 he.1.2 (ih t d acc a1 he.1.1 hacc h1) h2) h
        | proj _ _ x =>
          simp only [Expr.allLevelParamsDefined] at he
          exact ih x d acc res he hacc h
        | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
          injection h with h; subst h; exact hacc

private theorem peelForalls_allLevelParamsDefined {ps : List LevelParam} :
    ∀ (n : Nat) {e r : KExpr}, e.allLevelParamsDefined ps = true →
      peelForalls n e = some r → r.allLevelParamsDefined ps = true
  | 0, _, _, he, h => by injection h with h; subst h; exact he
  | n + 1, .forallE _ b _, _, he, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
    exact peelForalls_allLevelParamsDefined n he.1.2 h
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h =>
    nomatch h

private theorem instCtorParams_allLevelParamsDefined {ps : List LevelParam} :
    ∀ {sp : List KExpr} {t r : KExpr},
      t.allLevelParamsDefined ps = true →
      (∀ s ∈ sp, s.allLevelParamsDefined ps = true) →
      instCtorParams t sp = some r →
      r.allLevelParamsDefined ps = true
  | [], _, _, ht, _, h => by injection h with h; subst h; exact ht
  | v :: vs, .forallE _ b _, _, ht, hsp, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at ht
    exact instCtorParams_allLevelParamsDefined
      (instantiate1Lift_allLevelParamsDefined (hsp v (List.mem_cons_self ..)) 0 ht.1.2)
      (fun s hs => hsp s (List.mem_cons_of_mem _ hs)) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const _ _, _, _, _, h | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _ _, _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj _ _ _, _, _, _, h =>
    nomatch h

private theorem ctorsLoop_allLevelParamsDefined {V : FlatView} {B : _root_.Address}
    {ps : List LevelParam} {info : Binding.FamilyFlat.IndInfo} {aux : Bool}
    {sp : List KExpr} {us : List KLevel}
    (hsp : ∀ p ∈ sp, p.allLevelParamsDefined ps = true)
    (hus : ∀ u ∈ us, u.allParamsDefined ps = true)
    (hlps : ∀ c cty, V.ctorType info.blk info.idx c = some cty →
      cty.allLevelParamsDefined (List.range us.length) = true) :
    ∀ (cs : List Nat) (acc res : List FlatEntry),
      (∀ ent ∈ acc, (∀ u ∈ ent.levels, u.allParamsDefined ps = true) ∧
        (∀ p ∈ ent.params, p.allLevelParamsDefined ps = true)) →
      ctorsLoop V B info aux sp us cs acc = some res →
      ∀ ent ∈ res, (∀ u ∈ ent.levels, u.allParamsDefined ps = true) ∧
        (∀ p ∈ ent.params, p.allLevelParamsDefined ps = true)
  | [], acc, res, hacc, h => by injection h with h; subst h; exact hacc
  | c :: cs, acc, res, hacc, h => by
    simp only [ctorsLoop] at h
    cases h1 : ctorScan V B info aux sp us acc c with
    | none => simp [h1] at h
    | some a1 =>
      simp only [h1] at h
      unfold ctorScan at h1
      cases hct : V.ctorType info.blk info.idx c with
      | none => simp [hct] at h1
      | some cty =>
        simp only [hct] at h1
        cases hb : ctorBody aux info.np sp (exprInstLevels us cty) with
        | none => simp [hb] at h1
        | some body =>
          simp only [hb] at h1
          have hinst := exprInstLevels_allLevelParamsDefined hus (hlps c cty hct)
          have hbody : body.allLevelParamsDefined ps = true := by
            cases aux
            · exact peelForalls_allLevelParamsDefined info.np hinst hb
            · exact instCtorParams_allLevelParamsDefined hinst hsp hb
          exact ctorsLoop_allLevelParamsDefined hsp hus hlps cs a1 res
            (occScanF_allLevelParamsDefined _ body 0 acc a1 hbody hacc h1) h

private theorem nestedWalk_allLevelParamsDefined {V : FlatView} {B : _root_.Address}
    {ps : List LevelParam} :
    ∀ (n i : Nat) (acc res : List FlatEntry),
      (∀ ent ∈ acc, (∀ u ∈ ent.levels, u.allParamsDefined ps = true) ∧
        (∀ p ∈ ent.params, p.allLevelParamsDefined ps = true)) →
      nestedWalk V B n i acc = some res →
      (∀ e ∈ res, ∀ info, V.ci e.addr = some (some info) →
        e.levels.length = info.nl ∧
        ∀ c cty, V.ctorType info.blk info.idx c = some cty →
          cty.allLevelParamsDefined (List.range info.nl) = true) →
      ∀ ent ∈ res, (∀ u ∈ ent.levels, u.allParamsDefined ps = true) ∧
        (∀ p ∈ ent.params, p.allLevelParamsDefined ps = true)
  | 0, _, _, _, _, h, _ => by simp [nestedWalk] at h
  | n + 1, i, acc, res, hacc, h, hlps => by
    simp only [nestedWalk] at h
    cases hi : acc[i]? with
    | none => simp only [hi] at h; injection h with h; subst h; exact hacc
    | some e =>
      simp only [hi] at h
      cases hci : V.ci e.addr with
      | none => simp [hci] at h
      | some x =>
        simp only [hci] at h
        cases x with
        | none => simp at h
        | some info =>
          cases hct : ctorsScan V B info e.aux e.params e.levels acc with
          | none => simp [hct] at h
          | some a1 =>
            simp only [hct] at h
            obtain ⟨s1, rfl⟩ := ctorsLoop_prefix (List.range info.nctors) acc a1 hct
            obtain ⟨s2, hres_eq⟩ := nestedWalk_prefix n (i + 1) (acc ++ s1) res h
            have he_acc : e ∈ acc := List.mem_of_getElem? hi
            have he_res : e ∈ res := by
              rw [hres_eq]; exact List.mem_append_left _ (List.mem_append_left _ he_acc)
            obtain ⟨hlen_e, hct_lps⟩ := hlps e he_res info hci
            obtain ⟨he_us, he_sp⟩ := hacc e he_acc
            have ha1 := ctorsLoop_allLevelParamsDefined he_sp he_us
              (fun c cty hcty => by rw [hlen_e]; exact hct_lps c cty hcty)
              (List.range info.nctors) acc (acc ++ s1) hacc hct
            exact nestedWalk_allLevelParamsDefined n (i + 1) (acc ++ s1) res ha1 h hlps

/-- Every entry produced by `derivedFlatAt V B 0 n = some es` has all level parameters in
`List.range bnl`, provided every original member of `B` has `info.nl ≤ bnl` and every accessed
constructor type has its level parameters in `List.range info.nl`. -/
theorem derivedFlatAt_allLevelParamsDefined {V : FlatView} {B : _root_.Address} {bnl n : Nat}
    {es : List FlatEntry}
    (h : derivedFlatAt V B 0 n = some es)
    (horig_nl : ∀ ms, V.members B = some ms → ∀ a ∈ ms, ∀ info, V.ci a = some (some info) →
      info.nl ≤ bnl)
    (hlps : ∀ e ∈ es, ∀ info, V.ci e.addr = some (some info) →
      e.levels.length = info.nl ∧
      ∀ c cty, V.ctorType info.blk info.idx c = some cty →
        cty.allLevelParamsDefined (List.range info.nl) = true) :
    ∀ e ∈ es, (∀ u ∈ e.levels, u.allParamsDefined (List.range bnl) = true) ∧
      (∀ p ∈ e.params, p.allLevelParamsDefined (List.range bnl) = true) := by
  unfold derivedFlatAt at h
  cases hm : V.members B with
  | none => simp [hm] at h
  | some ms =>
    simp only [hm] at h
    cases ho : originals V 0 ms with
    | none => simp [ho] at h
    | some os =>
      simp only [ho] at h
      have hos_lps : ∀ e ∈ os, (∀ u ∈ e.levels, u.allParamsDefined (List.range bnl) = true) ∧
          (∀ p ∈ e.params, p.allLevelParamsDefined (List.range bnl) = true) := by
        have hgo : ∀ (as : List _root_.Address) (os' : List FlatEntry),
            (∀ a ∈ as, ∀ info, V.ci a = some (some info) → info.nl ≤ bnl) →
            originals V 0 as = some os' →
            ∀ e ∈ os', (∀ u ∈ e.levels, u.allParamsDefined (List.range bnl) = true) ∧
              (∀ p ∈ e.params, p.allLevelParamsDefined (List.range bnl) = true) := by
          intro as
          induction as with
          | nil => intro os' _ h1; injection h1 with h1; subst h1; intro _ hm'; nomatch hm'
          | cons a rest ih =>
            intro os' hnl h1
            simp only [originals] at h1
            cases hci : V.ci a with
            | none => simp [hci] at h1
            | some x =>
              rw [hci] at h1
              cases x with
              | none => simp at h1
              | some info =>
                cases ho' : originals V 0 rest with
                | none => simp [ho'] at h1
                | some os1 =>
                  rw [ho'] at h1; injection h1 with h1; subst h1
                  intro e he
                  rcases List.mem_cons.mp he with rfl | he'
                  · refine ⟨fun u hu => ?_, fun _ hp => nomatch hp⟩
                    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
                    have hj_lt : j < info.nl := List.mem_range.mp hj
                    have hle := hnl a (List.mem_cons_self ..) info hci
                    simp only [Nat.zero_add, Level.allParamsDefined]
                    exact List.contains_iff_mem.mpr (List.mem_range.mpr (Nat.lt_of_lt_of_le hj_lt hle))
                  · exact ih os1 (fun b hb => hnl b (List.mem_cons_of_mem _ hb)) ho' e he'
        exact hgo ms os (horig_nl ms hm) ho
      exact nestedWalk_allLevelParamsDefined n 0 os es hos_lps h hlps

/-! ### 4.3 `Tm` ↔ `TmExact` / `TmOExact` and `AuxBridgeRep` ↔ `FlatEntryRepExact` Alignment -/

/-- Open loose bvars `[c, c + vs.length)` using `vs` (outermost-first), matching
`ModeledRecsSpec.substBVars` definitionally. -/
def substBVarsNb (vs : List KExpr) : Nat → KExpr → KExpr
  | c, .bvar j =>
    if c ≤ j ∧ j < c + vs.length then vs.getD (c + vs.length - 1 - j) (.bvar j)
    else .bvar j
  | _, .fvar i ty => .fvar i ty
  | _, .sort u => .sort u
  | _, .const n us => .const n us
  | c, .app f a => .app (substBVarsNb vs c f) (substBVarsNb vs c a)
  | c, .lam ty b m => .lam (substBVarsNb vs c ty) (substBVarsNb vs (c + 1) b) m
  | c, .forallE ty b m => .forallE (substBVarsNb vs c ty) (substBVarsNb vs (c + 1) b) m
  | c, .letE ty v b l => .letE (substBVarsNb vs c ty) (substBVarsNb vs c v) (substBVarsNb vs (c + 1) b) l
  | _, .lit l => .lit l
  | c, .proj s i e => .proj s i (substBVarsNb vs c e)

private theorem substBVarsNb_liftLooseBVars {vs : List KExpr}
    (hvs : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) (n : Nat) :
    ∀ (e : KExpr) (k c : Nat), c ≤ k →
      substBVarsNb vs (k + n) (e.liftLooseBVars n c) =
        (substBVarsNb vs k e).liftLooseBVars n c
  | .bvar i, k, c, hck => by
    simp only [Expr.liftLooseBVars]
    by_cases hic : c ≤ i
    · simp only [hic, ↓reduceIte]
      by_cases h1 : k ≤ i ∧ i < k + vs.length
      · have h2 : k + n ≤ i + n ∧ i + n < (k + n) + vs.length := by omega
        simp only [substBVarsNb, h1, h2, ↓reduceIte]
        have hidx : (k + n) + vs.length - 1 - (i + n) = k + vs.length - 1 - i := by omega
        rw [hidx]
        have hlt : k + vs.length - 1 - i < vs.length := by omega
        simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact (liftLooseBVars_of_lbb
          (Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le c) (hvs _ (List.getElem_mem hlt)))).symm
      · have h2 : ¬ (k + n ≤ i + n ∧ i + n < (k + n) + vs.length) := by omega
        simp only [substBVarsNb, h1, h2, ↓reduceIte, Expr.liftLooseBVars, hic]
    · have h1 : ¬ (k ≤ i ∧ i < k + vs.length) := by omega
      have h2 : ¬ (k + n ≤ i ∧ i < (k + n) + vs.length) := by omega
      simp only [hic, substBVarsNb, h1, h2, ↓reduceIte, Expr.liftLooseBVars]
  | .fvar _ _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, k, c, hck => by
    simp [Expr.liftLooseBVars, substBVarsNb, substBVarsNb_liftLooseBVars hvs n f k c hck,
      substBVarsNb_liftLooseBVars hvs n a k c hck]
  | .lam t b _, k, c, hck | .forallE t b _, k, c, hck => by
    have h1 := substBVarsNb_liftLooseBVars hvs n b (k + 1) (c + 1) (by omega)
    rw [show (k + 1) + n = (k + n) + 1 by omega] at h1
    simp [Expr.liftLooseBVars, substBVarsNb, substBVarsNb_liftLooseBVars hvs n t k c hck, h1]
  | .letE t v b _, k, c, hck => by
    have h1 := substBVarsNb_liftLooseBVars hvs n b (k + 1) (c + 1) (by omega)
    rw [show (k + 1) + n = (k + n) + 1 by omega] at h1
    simp [Expr.liftLooseBVars, substBVarsNb, substBVarsNb_liftLooseBVars hvs n t k c hck,
      substBVarsNb_liftLooseBVars hvs n v k c hck, h1]
  | .proj _ _ e, k, c, hck => by
    simp [Expr.liftLooseBVars, substBVarsNb, substBVarsNb_liftLooseBVars hvs n e k c hck]

private theorem instantiate1Lift_of_lbb {v : KExpr} :
    ∀ {e : KExpr} (j : Nat), e.looseBVarsBounded j = true → e.instantiate1Lift v j = e
  | .bvar i, j, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1Lift]
    have hne : i ≠ j := by omega
    have hng : ¬ (j < i) := by omega
    simp [hne, hng]
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, j, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, instantiate1Lift_of_lbb j h.1, instantiate1Lift_of_lbb j h.2]
  | .lam t b _, j, h | .forallE t b _, j, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, instantiate1Lift_of_lbb j h.1, instantiate1Lift_of_lbb (j + 1) h.2]
  | .letE t val b _, j, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, instantiate1Lift_of_lbb j h.1.1, instantiate1Lift_of_lbb j h.1.2,
      instantiate1Lift_of_lbb (j + 1) h.2]
  | .proj _ _ e, j, h => by
    simp only [Expr.looseBVarsBounded] at h
    exact congrArg (Expr.proj _ _) (instantiate1Lift_of_lbb (e := e) j h)

private theorem substBVarsNb_instantiate1Lift {vs : List KExpr}
    (hvs : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) (v : KExpr) :
    ∀ (b : KExpr) (k j : Nat),
      substBVarsNb vs (k + j) (b.instantiate1Lift v j) =
        (substBVarsNb vs (k + j + 1) b).instantiate1Lift (substBVarsNb vs k v) j
  | .bvar i, k, j => by
    simp only [Expr.instantiate1Lift]
    by_cases hij : i = j
    · subst hij
      have h1 : ¬ (k + i + 1 ≤ i ∧ i < k + i + 1 + vs.length) := by omega
      simp only [substBVarsNb, h1, ↓reduceIte, Expr.instantiate1Lift]
      exact substBVarsNb_liftLooseBVars hvs i v k 0 (Nat.zero_le k)
    · by_cases hji : j < i
      · simp only [hij, hji, ↓reduceIte]
        by_cases hr : k + j ≤ i - 1 ∧ i - 1 < k + j + vs.length
        · have hr' : k + j + 1 ≤ i ∧ i < k + j + 1 + vs.length := by omega
          simp only [substBVarsNb, hr, hr', ↓reduceIte]
          have hidx : k + j + 1 + vs.length - 1 - i = k + j + vs.length - 1 - (i - 1) := by omega
          rw [hidx]
          have hlt : k + j + vs.length - 1 - (i - 1) < vs.length := by omega
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact (instantiate1Lift_of_lbb j
            (Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le j) (hvs _ (List.getElem_mem hlt)))).symm
        · have hr' : ¬ (k + j + 1 ≤ i ∧ i < k + j + 1 + vs.length) := by omega
          simp only [substBVarsNb, hr, hr', ↓reduceIte, Expr.instantiate1Lift, hij, hji]
      · have hr : ¬ (k + j ≤ i ∧ i < k + j + vs.length) := by omega
        have hr' : ¬ (k + j + 1 ≤ i ∧ i < k + j + 1 + vs.length) := by omega
        simp only [hij, hji, substBVarsNb, hr, hr', ↓reduceIte, Expr.instantiate1Lift]
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, k, j => by
    simp [Expr.instantiate1Lift, substBVarsNb, substBVarsNb_instantiate1Lift hvs v f k j,
      substBVarsNb_instantiate1Lift hvs v a k j]
  | .lam t b _, k, j | .forallE t b _, k, j => by
    have hb := substBVarsNb_instantiate1Lift hvs v b k (j + 1)
    rw [show k + (j + 1) = (k + j) + 1 by omega,
        show (k + j) + 1 + 1 = (k + j + 1) + 1 by omega] at hb
    simp [Expr.instantiate1Lift, substBVarsNb, substBVarsNb_instantiate1Lift hvs v t k j, hb]
  | .letE t val b _, k, j => by
    have hb := substBVarsNb_instantiate1Lift hvs v b k (j + 1)
    rw [show k + (j + 1) = (k + j) + 1 by omega,
        show (k + j) + 1 + 1 = (k + j + 1) + 1 by omega] at hb
    simp [Expr.instantiate1Lift, substBVarsNb, substBVarsNb_instantiate1Lift hvs v t k j,
      substBVarsNb_instantiate1Lift hvs v val k j, hb]
  | .proj _ _ e, k, j => by
    simp [Expr.instantiate1Lift, substBVarsNb, substBVarsNb_instantiate1Lift hvs v e k j]

private theorem looseBVarsBounded_liftLooseBVars_nb (n : Nat) :
    ∀ {e : KExpr} (c b : Nat), c ≤ b → e.looseBVarsBounded b = true →
      (e.liftLooseBVars n c).looseBVarsBounded (b + n) = true
  | .bvar i, c, b, hcb, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.liftLooseBVars]
    split <;> simp [Expr.looseBVarsBounded] <;> omega
  | .fvar _ _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _ | .lit _, _, _, _, _ => rfl
  | .app _ _, c, b, hcb, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      looseBVarsBounded_liftLooseBVars_nb n c b hcb h.1,
      looseBVarsBounded_liftLooseBVars_nb n c b hcb h.2]
  | .lam _ _ _, c, b, hcb, h | .forallE _ _ _, c, b, hcb, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := looseBVarsBounded_liftLooseBVars_nb n (c + 1) (b + 1) (by omega) h.2
    rw [show (b + 1) + n = (b + n) + 1 by omega] at hb
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      looseBVarsBounded_liftLooseBVars_nb n c b hcb h.1, hb]
  | .letE _ _ _ _, c, b, hcb, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := looseBVarsBounded_liftLooseBVars_nb n (c + 1) (b + 1) (by omega) h.2
    rw [show (b + 1) + n = (b + n) + 1 by omega] at hb
    simp [Expr.liftLooseBVars, Expr.looseBVarsBounded,
      looseBVarsBounded_liftLooseBVars_nb n c b hcb h.1.1,
      looseBVarsBounded_liftLooseBVars_nb n c b hcb h.1.2, hb]
  | .proj _ _ e, c, b, hcb, h => by
    simp only [Expr.looseBVarsBounded] at h
    exact looseBVarsBounded_liftLooseBVars_nb n (e := e) c b hcb h

private theorem looseBVarsBounded_instantiate1Lift_nb {v : KExpr} {b0 : Nat}
    (hv : v.looseBVarsBounded b0 = true) :
    ∀ {e : KExpr} (j : Nat), e.looseBVarsBounded (b0 + j + 1) = true →
      (e.instantiate1Lift v j).looseBVarsBounded (b0 + j) = true
  | .bvar i, j, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp only [Expr.instantiate1Lift]
    split
    · exact looseBVarsBounded_liftLooseBVars_nb j 0 b0 (Nat.zero_le _) hv
    · split <;> simp [Expr.looseBVarsBounded] <;> omega
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app _ _, j, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp [Expr.instantiate1Lift, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1Lift_nb hv j h.1,
      looseBVarsBounded_instantiate1Lift_nb hv j h.2]
  | .lam _ _ _, j, h | .forallE _ _ _, j, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := looseBVarsBounded_instantiate1Lift_nb hv (j + 1) (by simpa [Nat.add_assoc] using h.2)
    rw [show b0 + (j + 1) = b0 + j + 1 by omega] at hb
    simp [Expr.instantiate1Lift, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1Lift_nb hv j h.1, hb]
  | .letE _ _ _ _, j, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have hb := looseBVarsBounded_instantiate1Lift_nb hv (j + 1) (by simpa [Nat.add_assoc] using h.2)
    rw [show b0 + (j + 1) = b0 + j + 1 by omega] at hb
    simp [Expr.instantiate1Lift, Expr.looseBVarsBounded,
      looseBVarsBounded_instantiate1Lift_nb hv j h.1.1,
      looseBVarsBounded_instantiate1Lift_nb hv j h.1.2, hb]
  | .proj _ _ e, j, h => by
    simp only [Expr.looseBVarsBounded] at h
    exact looseBVarsBounded_instantiate1Lift_nb hv (e := e) j h

/-- **Exact heap-pointer alignment between `Tm cS₁.κ nP ghost0` and `TmExact (Core.keyOf cS₁.t) 0 ghost0`**:
two representations of the same heap pointer agree up to `ExprLvEq` once the `nP` parameter bvars
of the exact open term are instantiated with `uNestPhs nP`, and the exact open term is bounded at
`k + nP`. -/
theorem tm_align_tmExact {cS₁ : ScopedCtx} {nP : Nat} {h : Heap F} {k k' : Nat}
    {s sF : KExpr} {q : SourceValue F}
    (r₁ : Tm cS₁.κ nP (fun _ => .sort .zero) h k s q)
    (r₂ : TmExact (Core.keyOf cS₁.t) 0 ghost0 h k' sF q) :
    sF.looseBVarsBounded (k + nP) = true ∧
      ExprLvEq s (substBVarsNb (uNestPhs nP) k sF) := by
  induction r₁ generalizing k' sF with
  | @bvarLocal k₀ addr iv cell _ hi =>
    cases r₂ with
    | bvarLocal cell' _ _ =>
      have := cell_eq cell cell'
      simp only [Value.construct.injEq, List.cons.injEq, Value.field.injEq, and_true, true_and] at this
      subst this
      have hnot : ¬ (k₀ ≤ ZMod.val iv ∧ ZMod.val iv < k₀ + (uNestPhs (md := .anon) nP).length) := by omega
      refine ⟨by simp [Expr.looseBVarsBounded]; omega, ?_⟩
      simp only [substBVarsNb, hnot, ↓reduceIte]
      exact .bvar
    | bvarFree _ _ _ hd => omega
    | sort cell' _ | const cell' _ _ | app cell' _ _ | lam cell' _ _ _ | forallE cell' _ _ _
    | letE cell' _ _ _ | litNat cell' _ _ | litStr cell' _ _ | proj cell' _ _ =>
      have := cell_eq cell cell'; simp at this
  | @bvarFree k₀ addr iv cell _ hk hd =>
    cases r₂ with
    | bvarLocal cell' _ _ =>
      have := cell_eq cell cell'
      simp only [Value.construct.injEq, List.cons.injEq, Value.field.injEq, and_true, true_and] at this
      subst this
      have hin : k₀ ≤ ZMod.val iv ∧ ZMod.val iv < k₀ + (uNestPhs (md := .anon) nP).length := by
        simp [uNestPhs]; omega
      refine ⟨by simp [Expr.looseBVarsBounded]; omega, ?_⟩
      simp only [substBVarsNb, hin.1, hin.2, and_self, ↓reduceIte]
      have hlt : k₀ + (uNestPhs (md := .anon) nP).length - 1 - ZMod.val iv < (uNestPhs (md := .anon) nP).length := by
        simp [uNestPhs]; omega
      rw [List.getD, List.getElem?_eq_getElem hlt]
      simp only [Option.getD_some, uNestPhs, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range]
      have hidx : fvIdx nP k₀ (ZMod.val iv) = k₀ + nP - 1 - ZMod.val iv := by unfold fvIdx; omega
      rw [hidx]; exact ExprLvEq.refl _
    | bvarFree _ _ _ hd' => omega
    | sort cell' _ | const cell' _ _ | app cell' _ _ | lam cell' _ _ _ | forallE cell' _ _ _
    | letE cell' _ _ _ | litNat cell' _ _ | litStr cell' _ _ | proj cell' _ _ =>
      have := cell_eq cell cell'; simp at this
  | sort cell rl hu =>
    cases r₂ with
    | sort cell' rl' =>
      have := cell_eq cell cell'
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at this; subst this
      have := rl.det rl'; subst this
      exact ⟨rfl, .sort hu⟩
    | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | const cell' _ _ | app cell' _ _
    | lam cell' _ _ _ | forallE cell' _ _ _ | letE cell' _ _ _ | litNat cell' _ _
    | litStr cell' _ _ | proj cell' _ _ =>
      have := cell_eq cell cell'; simp at this
  | @const k₀ addr ap lsp a ls us res cell ra rls hus =>
    cases r₂ with
    | const cell' ra' rls' =>
      have := cell_eq cell cell'
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at this
      obtain ⟨rfl, rfl⟩ := this
      have := addr_det ra ra'; subst this
      have := rls.det rls'; subst this
      rw [cS₁.key_eq res.ne]
      exact ⟨rfl, .const hus⟩
    | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | sort cell' _ | app cell' _ _
    | lam cell' _ _ _ | forallE cell' _ _ _ | letE cell' _ _ _ | litNat cell' _ _
    | litStr cell' _ _ | proj cell' _ _ =>
      have := cell_eq cell cell'; simp at this
  | app cell _ _ ihf iha =>
    cases r₂ with
    | app cell' rf' ra' =>
      have := cell_eq cell cell'
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at this
      obtain ⟨rfl, rfl⟩ := this
      obtain ⟨hlf, hef⟩ := ihf rf'
      obtain ⟨hla, hea⟩ := iha ra'
      exact ⟨by simp [Expr.looseBVarsBounded, hlf, hla], .app hef hea⟩
    | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | sort cell' _ | const cell' _ _
    | lam cell' _ _ _ | forallE cell' _ _ _ | letE cell' _ _ _ | litNat cell' _ _
    | litStr cell' _ _ | proj cell' _ _ =>
      have := cell_eq cell cell'; simp at this
  | @lam k₀ _ _ _ _ _ _ _ cell _ _ rl iht ihb =>
    cases r₂ with
    | lam cell' rt' rb' rl' =>
      have := cell_eq cell cell'
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      have := rl.det rl'; subst this
      obtain ⟨hlt, het⟩ := iht rt'
      obtain ⟨hlb, heb⟩ := ihb rb'
      rw [show k₀ + 1 + nP = k₀ + nP + 1 by omega] at hlb
      exact ⟨by simp [Expr.looseBVarsBounded, hlt, hlb], .lam het heb⟩
    | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | sort cell' _ | const cell' _ _ | app cell' _ _
    | forallE cell' _ _ _ | letE cell' _ _ _ | litNat cell' _ _ | litStr cell' _ _ | proj cell' _ _ =>
      have := cell_eq cell cell'; simp at this
  | @forallE k₀ _ _ _ _ _ _ _ cell _ _ rl iht ihb =>
    cases r₂ with
    | forallE cell' rt' rb' rl' =>
      have := cell_eq cell cell'
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      have := rl.det rl'; subst this
      obtain ⟨hlt, het⟩ := iht rt'
      obtain ⟨hlb, heb⟩ := ihb rb'
      rw [show k₀ + 1 + nP = k₀ + nP + 1 by omega] at hlb
      exact ⟨by simp [Expr.looseBVarsBounded, hlt, hlb], .forallE het heb⟩
    | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | sort cell' _ | const cell' _ _ | app cell' _ _
    | lam cell' _ _ _ | letE cell' _ _ _ | litNat cell' _ _ | litStr cell' _ _ | proj cell' _ _ =>
      have := cell_eq cell cell'; simp at this
  | @letE k₀ addr tp vp bp T₁ V₁ B₁ cell _ _ _ _ ihv ihb =>
    cases r₂ with
    | @letE _ _ _ _ _ T₂ V₂ B₂ cell' _ rv' rb' =>
      have := cell_eq cell cell'
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      obtain ⟨hlv, hev⟩ := ihv rv'
      obtain ⟨hlb, heb⟩ := ihb rb'
      have hphs_lbb : ∀ (v : KExpr), v ∈ (uNestPhs nP : List KExpr) → v.looseBVarsBounded 0 = true := by
        intro v hv
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
        rfl
      have hsub_eq : substBVarsNb (uNestPhs nP) k₀ (instShift V₂ 0 B₂) =
          instShift (substBVarsNb (uNestPhs nP) k₀ V₂) 0 (substBVarsNb (uNestPhs nP) (k₀ + 1) B₂) := by
        have h1 := substBVarsNb_instantiate1Lift hphs_lbb V₂ B₂ k₀ 0
        simpa [instShift] using h1
      refine ⟨?_, ?_⟩
      · have hlb' : B₂.looseBVarsBounded ((k₀ + nP) + 0 + 1) = true := by
          simpa [Nat.add_assoc, Nat.add_comm 1 nP] using hlb
        simpa [instShift] using looseBVarsBounded_instantiate1Lift_nb hlv 0 hlb'
      · rw [hsub_eq]
        exact hev.shift heb 0
    | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | sort cell' _ | const cell' _ _ | app cell' _ _
    | lam cell' _ _ _ | forallE cell' _ _ _ | litNat cell' _ _ | litStr cell' _ _ | proj cell' _ _ =>
      have := cell_eq cell cell'; simp at this
  | litNat cell rl _ =>
    cases r₂ with
    | litNat cell' rl' _ =>
      have := cell_eq cell cell'
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at this; subst this
      have := limbsVal_det rl rl'; subst this
      exact ⟨rfl, .lit⟩
    | litStr cell' _ _ => have := cell_eq cell cell'; simp at this
    | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | sort cell' _ | const cell' _ _ | app cell' _ _
    | lam cell' _ _ _ | forallE cell' _ _ _ | letE cell' _ _ _ | proj cell' _ _ =>
      have := cell_eq cell cell'; simp at this
  | litStr cell rb hs =>
    cases r₂ with
    | litStr cell' rb' hs' =>
      have := cell_eq cell cell'
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at this; subst this
      have := bytes_det rb rb'; subst this
      rw [StrBytes] at hs hs'; rw [hs] at hs'; injection hs' with hs'; subst hs'
      exact ⟨rfl, .lit⟩
    | litNat cell' _ _ => have := cell_eq cell cell'; simp at this
    | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | sort cell' _ | const cell' _ _ | app cell' _ _
    | lam cell' _ _ _ | forallE cell' _ _ _ | letE cell' _ _ _ | proj cell' _ _ =>
      have := cell_eq cell cell'; simp at this
  | @proj k₀ addr ap ep a iv E₁ res _ cell ra _ ihe =>
    cases r₂ with
    | proj cell' ra' re' =>
      have := cell_eq cell cell'
      simp only [Value.construct.injEq, List.cons.injEq, Value.field.injEq, and_true, true_and] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      have := addr_det ra ra'; subst this
      rw [cS₁.key_eq res.ne]
      obtain ⟨hle, hee⟩ := ihe re'
      exact ⟨hle, .proj hee⟩
    | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | sort cell' _ | const cell' _ _ | app cell' _ _
    | lam cell' _ _ _ | forallE cell' _ _ _ | letE cell' _ _ _ | litNat cell' _ _ | litStr cell' _ _ =>
      have := cell_eq cell cell'; simp at this

theorem tm_align_tmOExact {cS₁ : ScopedCtx} {nP : Nat} {h : Heap F}
    {s sF : KExpr} {q : SourceValue F}
    (r₁ : Tm cS₁.κ nP (fun _ => .sort .zero) h 0 s q)
    (r₂ : TmOExact (Core.keyOf cS₁.t) h sF q) :
    sF.looseBVarsBounded nP = true ∧
      ExprLvEq s (substBVarsNb (uNestPhs nP) 0 sF) := by
  obtain ⟨k', r₂'⟩ := r₂
  simpa using tm_align_tmExact r₁ r₂'

private theorem repList_align_nb {α β : Type*} {enumName : String}
    {R₁ : Heap F → α → SourceValue F → Prop} {R₂ : Heap F → β → SourceValue F → Prop}
    {h : Heap F} {xs : List α} {ys : List β} {p : SourceValue F}
    (h₁ : RepList enumName R₁ h xs p) (h₂ : RepList enumName R₂ h ys p) :
    List.Forall₂ (fun a b => ∃ v, R₁ h a v ∧ R₂ h b v) xs ys := by
  induction h₁ generalizing ys with
  | nil cell₁ =>
    cases h₂ with
    | nil _ => exact .nil
    | cons cell₂ _ _ => have := cell_eq cell₁ cell₂; simp at this
  | cons cell₁ ha _ ih =>
    cases h₂ with
    | nil cell₂ => have := cell_eq cell₁ cell₂; simp at this
    | cons cell₂ hb ht =>
      have := cell_eq cell₁ cell₂
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at this
      obtain ⟨rfl, rfl⟩ := this
      exact .cons ⟨_, ha, hb⟩ (ih ht)

/-- **Position-by-position alignment of `AuxBridgeRep` (`derived`) with `FlatEntryRepExact`
(`derivedF`)** on the same heap pointer `x_derived`: equal lengths, identical addresses, identical
auxiliary flags, syntactically identical universe levels (`eA.us = eF.levels`), and for every
auxiliary entry, `ExprLvEq` alignment between `eA.sp` and `eF.params` opened with `uNestPhs nP`. -/
theorem auxEntries_align_flatEntries {cS₁ : ScopedCtx} {nP : Nat} {h : Heap F}
    {derived : List AuxDerivedEntry} {derivedF : List FlatEntry} {x_derived : SourceValue F}
    (hA : RepList nwDerivedEnum (AuxBridgeRep cS₁.κ nP) h derived x_derived)
    (hF : RepList flatListEnum (FlatEntryRepExact (Core.keyOf cS₁.t)) h derivedF x_derived) :
    derived.length = derivedF.length ∧
    ∀ (i : Nat) (eA : AuxDerivedEntry) (eF : FlatEntry),
      derived[i]? = some eA → derivedF[i]? = some eF →
      ixAddr eA.addr = eF.addr ∧
      eA.isAux = eF.aux ∧
      eA.us = eF.levels ∧
      (eA.isAux = true →
        eA.sp.length = eF.params.length ∧
        ∀ (p : Nat) (s sF : KExpr),
          eA.sp[p]? = some s → eF.params[p]? = some sF →
          sF.looseBVarsBounded nP = true ∧
          ExprLvEq s (substBVarsNb (uNestPhs nP) 0 sF)) := by
  have henum : flatListEnum = nwDerivedEnum := rfl
  rw [henum] at hF
  have hall := repList_align_nb hA hF
  have hlen : derived.length = derivedF.length := hall.length_eq
  refine ⟨hlen, fun i eA eF hA_get hF_get => ?_⟩
  have hi : i < derived.length := (List.getElem?_eq_some_iff.mp hA_get).1
  have hiF : i < derivedF.length := by omega
  obtain ⟨v, hA_i, hF_i⟩ := (List.forall₂_iff_get.mp hall).2 i hi hiF
  have heA : derived.get ⟨i, hi⟩ = eA := by
    rw [List.getElem?_eq_getElem hi] at hA_get; injection hA_get
  have heF : derivedF.get ⟨i, hiF⟩ = eF := by
    rw [List.getElem?_eq_getElem hiF] at hF_get; injection hF_get
  rw [heA] at hA_i; rw [heF] at hF_i
  obtain ⟨xa, xf, xs, xu, hv1, rba1, hfl1, hus1, hsp1⟩ := hA_i
  obtain ⟨xa', xs', xu', ba2, hv2, rba2, ha2, hsp2, hus2⟩ := hF_i
  rw [hv1] at hv2
  injection hv2 with hl; injection hl with h1 hl; injection hl with h2 hl
  injection hl with h3 hl; injection hl with h4
  subst h1 h2 h3 h4
  have hba_eq : eA.addr = ba2 := addr_det rba1 rba2
  have haddr_eq : ixAddr eA.addr = eF.addr := by rw [hba_eq, ha2]
  have haux_eq : eA.isAux = eF.aux := by
    cases hf : eF.aux with
    | false =>
      have h0 : auxVal false = .field 0 := rfl
      rw [hf] at hfl1
      exact hfl1.mpr h0
    | true =>
      by_contra hne
      have hfA : eA.isAux = false := by cases h : eA.isAux <;> simp_all
      rw [hf] at hfl1
      have h10 := hfl1.mp hfA
      simp [auxVal] at h10
  have hus_eq : eA.us = eF.levels := hus1.det hus2
  refine ⟨haddr_eq, haux_eq, hus_eq, fun haux_t => ?_⟩
  have hsp_all := repList_align_nb (hsp1 haux_t) hsp2
  refine ⟨hsp_all.length_eq, fun p s sF hs_get hsF_get => ?_⟩
  have hp : p < eA.sp.length := (List.getElem?_eq_some_iff.mp hs_get).1
  have hpF : p < eF.params.length := (List.getElem?_eq_some_iff.mp hsF_get).1
  obtain ⟨q, htm1, htm2⟩ := (List.forall₂_iff_get.mp hsp_all).2 p hp hpF
  have hs_eq : eA.sp.get ⟨p, hp⟩ = s := by
    rw [List.getElem?_eq_getElem hp] at hs_get; injection hs_get
  have hsF_eq : eF.params.get ⟨p, hpF⟩ = sF := by
    rw [List.getElem?_eq_getElem hpF] at hsF_get; injection hsF_get
  rw [hs_eq] at htm1; rw [hsF_eq] at htm2
  exact tm_align_tmOExact htm1 htm2

end LevelShiftAndAlign

end IxVM.Refinement.Decl
