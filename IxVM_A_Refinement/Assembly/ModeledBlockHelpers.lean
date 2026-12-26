import IxVM_A_Refinement.Assembly.ModeledBlockStage
import IxVM_A_Refinement.Assembly.ModeledPosBridge
import IxVM_A_Refinement.Assembly.InstalledContBridge
import IxVM_A_Refinement.Assembly.ModeledStoreFacts
import IxVM_A_Refinement.Assembly.ModeledUnitFree
import IxVM_A_Refinement.Assembly.FamilyArm
import IxVM_A_Refinement.Assembly.TypingBasisProj
import IxVM_A_Refinement.Assembly.PlainTypingUse
import IxVM_A_Refinement.Binding.FamilyReconStore
import IxVM_A_Refinement.Binding.FamilyReconSites
import IxVM_A_Refinement.Binding.FamilyReconCanon
import IxVM_A_Refinement.Binding.FamilyFlatLocal
import IxVM_A_Refinement.Binding.FamilyFlatObs
import IxVM_A_Refinement.Binding.PlainClosure
import IxVM_A_Refinement.StatementRel.StoreInhabit

/-! # Checked-route modeled inductive block preparation (`ModeledBlockHelpers`)

Model-independent preparation and store-transport layer for checked modeled inductive blocks
(shared by both the binding closure fold and the typing fold):

1. **Agreement-based store transport**:
   - `blockRoute_of_agree`, `reconOfStore_leOn_agree`, `reconOfStore_closedOn_agree`,
     `flatView_ofStore_leOn_agree`, `flatView_ofStore_closedOn_agree`.
   - `certWsGoal_drop_agree`, `certWsGoal_lift`, `derivedFlatAt_drop_agree`, `derivedFlatAt_lift`,
     and `ModeledBlockCertData.transportStore`.
   - `unionBasis R₁`: merges `StoreInhabit.basisEntries` into `R₁.consts` (preserving `R₁.blobs`)
     with provenance (`unionBasis_held_of_prov`), closure (`unionBasis_usedClosed`), level/param
     coherence (`unionBasis_storeLevelsOk`), and target-store embedding (`unionBasis_le_of_recordsFor`).
2. **Projection-table & constructor-binder helpers**:
   - `ctorTelePw_of_infer`: derives `∀ bm ∈ bs, bm.2.pw = Level.zeronessOf resSort` from
     `ConstantValCheckJ` on a 0-index constructor whose member ends in `.sort s` with `LvEq s resSort`.
   - `modeled_proj_eligible_one_facts`: standalone inversion of `KernelModeled::modeled_proj_eligible = 1`
     on any target store `E` holding the block, returning `nIdx = 0 ∧ nCtors = 1 ∧ 0 < nF ∧ resSort.isNeverZero = true`.
3. **Hygiene, route, and `FvarAtHasType` helpers**:
   - `blockRoute_true_of_modeledRouteAt`, `modeledAt_of_blockRoute_true`,
     `modeledBlock_unitFree_of_route`, `constsResolve_drop_members`, `stripPis_uInstPisWith_sort`,
     `fvarAtHasType_uNestCrest`, `openPisAtFvars_fvarAtHasType`.
4. **Full block preparation (`ModeledBlockPrepared` & `modeledBlock_prepare`)**:
   - Runs `modeledBlockCall_of_member`, `modeledBlockStage_of_call`, `installedContFacts_of_foldClause`,
     `Decl.modeled_block_info_obs`, `Decl.modeled_block_pos_full_of_info_obs`,
     `build_flat_originals_muts_spec`, `nested_walk_spec`, and `auxEntries_align_flatEntries`.
   - Constructs `spec : UniformBlockSpec .anon` (`recs := []`, `tables :=` eligible members via
     `Decl.modeled_proj_table_ok`), `w : UniformBlockWitness .anon`, `new := (blockInfos spec).reverse`,
     all declarative proof fields (with `SharedStructDomsJ` for parameter agreement), `StoreInv`,
     `StrongEnvProps`, `LvClauses`, `ModeledBlockCertData t R_use`, `Reads t E₀`, and builders
     `ModeledBlockPrepared.indBlockFacts` and `ModeledBlockPrepared.loadCtx` for any target store `E`
     holding `R_use`'s records and blobs.
-/

universe u

set_option maxHeartbeats 1600000
set_option maxRecDepth 200000
set_option linter.unusedVariables false

namespace IxVM.Refinement.Typing

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open IxVM.Consistency
open Ix.Kernel (Mode Env EnvExt Expr Key Level LevelParam BinderMeta ConstantInfo ConstantVal
  IndCaps ProjTable ProjEntry openPisAtFvars)
open Ix.Kernel.Rules (Red Infer)
open Ix.Kernel.Semantics (NativeFam ConstantValRunJ ConstantValCheckJ BlockFieldSortsJ
  SharedStructDomsJ)
open Ix.Kernel.Model (rulesJ StoreArR ConstArR ArRes)
open Ix.Kernel.Model.Uniform (JudgementsW rulesJW judgementsWWeaken_rulesJW PosCtx PosTeleD
  UniformCtorSpec UniformMemberSpec UniformBlockSpec UniformBlockWitness blockInfos
  consInfos envAfterFormers envAfterCtors envAfterRecs envAfterTables exprMemberFree ExprEqPW)
open IxVM.Refinement.Binding
open IxVM.Refinement.Binding.FamilyFlat (FlatEntry FlatView Held derivedFlatAt)
open IxVM.Refinement.Binding.FamilyRecon (ReconView whnfTele StoreLevelsOk)

/-! ## Section 1: Agreement-based store transport & `unionBasis` -/

theorem held_of_agree {E₀ R : Ixon.Env}
    (hagree : ∀ y c₁ c₂, recordOf R y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    {y : _root_.Address} {c : Ixon.Constant} (hy : Held R y) (h : recordOf E₀ y = some c) :
    recordOf R y = some c := by
  obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp hy
  rw [hagree y c₁ c hc₁ h] at hc₁
  exact hc₁

theorem blockRoute_of_agree {E₀ R : Ixon.Env}
    (hagree : ∀ y c₁ c₂, recordOf R y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hcl : UsedClosed R) {B : _root_.Address} (hB : Held R B) :
    ∀ x, Route.blockRoute E₀ B = some x → Route.blockRoute R B = some x := by
  intro x hx
  obtain ⟨cb, hcbR⟩ := Option.isSome_iff_exists.mp hB
  cases hcb₀ : recordOf E₀ B with
  | none => unfold Route.blockRoute at hx; rw [hcb₀] at hx; simp at hx
  | some cb₀ =>
    have heq : cb = cb₀ := hagree B cb cb₀ hcbR hcb₀
    subst heq
    refine FamilyRecon.blockRoute_mono_on hcb₀ hcbR (fun a ha b hb => ?_) x hx
    have hRa : Held R a := by
      rcases ha with ⟨i, hi, hx'⟩ | ⟨ms', i, m, hms', hm, hx'⟩
      · exact (hcl.1 B cb hcbR).2 i hi a hx'
      · rw [hx']
        exact Option.isSome_iff_exists.mpr ⟨_, (hcl.2 B cb ms' hcbR hms' i m hm).1⟩
    unfold Route.isIndAt at hb ⊢
    cases ha₀ : recordOf E₀ a with
    | none => rw [ha₀] at hb; simp at hb
    | some ca =>
      rw [ha₀] at hb
      rw [held_of_agree hagree hRa ha₀]
      exact hb

theorem reconOfStore_leOn_agree {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    (hagree : ∀ y c₁ c₂, recordOf R y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hcl : UsedClosed R)
    (hblob : ∀ y b, E₀.blobs.get? y = some b → R.blobs.get? y = some b) :
    (ReconView.ofStore t E₀).LeOn (Held R) (ReconView.ofStore t R) where
  ind a x ha h := FamilyRecon.indDataAt_mono (Ok := Held R)
    (fun y c hy h => held_of_agree hagree hy h)
    (fun y c hy h => (hcl.1 y c (held_of_agree hagree hy h)).1) hblob ha h
  ctor b i c x hb h := FamilyRecon.ctorAt_mono (Ok := Held R)
    (fun y c hy h => held_of_agree hagree hy h) hblob hb h
  ctorAddr := rfl
  key := rfl
  addr := rfl
  unfold k us x hk h := FamilyRecon.unfoldAt_mono (Ok := Held R)
    (fun y c hy h => held_of_agree hagree hy h)
    (fun y c hy h => (hcl.1 y c (held_of_agree hagree hy h)).1) hblob hk h
  ctorOf a x ha h := FamilyRecon.ctorOfAt_mono (Ok := Held R)
    (fun y c hy h => held_of_agree hagree hy h)
    (fun y c hy h => (hcl.1 y c (held_of_agree hagree hy h)).1) ha h
  modeled b x hb h := blockRoute_of_agree hagree hcl hb x h

theorem reconOfStore_closedOn_agree {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    (checked : t.check = .ok ()) (hwf : t.wf = true)
    (hagree : ∀ y c₁ c₂, recordOf R y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hcl : UsedClosed R) :
    (ReconView.ofStore t E₀).ClosedOn (Held R) where
  indBlk a i ha h := by
    obtain ⟨c, p, cb, ms, ind, hc, hci, hcb, hcbi, hm, hr, hblk⟩ :=
      FamilyRecon.indDataAt_inv (h : FamilyRecon.indDataAt t E₀ a = some (some i))
    have h1 := (hcl.1 a c (held_of_agree hagree ha hc)).1
    simp only [Ix.Cert.ownerOf, hci] at h1
    rw [hblk]; exact h1
  indTy a i ha h := by
    obtain ⟨c, p, cb, ms, ind, hc, hci, hcb, hcbi, hm, hr, hblk⟩ :=
      FamilyRecon.indDataAt_inv (h : FamilyRecon.indDataAt t E₀ a = some (some i))
    have hpb : Held R p.block := by
      have h1 := (hcl.1 a c (held_of_agree hagree ha hc)).1
      simp only [Ix.Cert.ownerOf, hci] at h1
      exact h1
    have hcbR := held_of_agree hagree hpb hcb
    exact FamilyRecon.keys_held_of_loaded checked hwf hcl hcbR (FamilyRecon.blockSelf_held hcl hcbR hcbi)
      (fun j hj => FamilyRecon.mem_used_of_member hcbi hm j (List.mem_append_left _ hj)) hr
  ctorTy b i c ty np hb h := by
    obtain ⟨cb, ms, ind, ctor, hcb, hcbi, hm, hct, hr⟩ :=
      FamilyRecon.ctorAt_inv (h : FamilyRecon.ctorAt t E₀ b i c = some (ty, np))
    have hcbR := held_of_agree hagree hb hcb
    have hcmem : ctor ∈ ind.ctors.toList :=
      List.mem_of_getElem? (show ind.ctors.toList[c]? = some ctor by
        rw [Array.getElem?_toList]; exact hct)
    exact FamilyRecon.keys_held_of_loaded checked hwf hcl hcbR (FamilyRecon.blockSelf_held hcl hcbR hcbi)
      (fun j hj => FamilyRecon.mem_used_of_member hcbi hm j
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ctor, hcmem, hj⟩))) hr
  unfold k us v hk h := by
    obtain ⟨a, n, w, hka, hd, rfl⟩ :=
      FamilyRecon.unfoldAt_inv (h : FamilyRecon.unfoldAt t E₀ k us = some (some v))
    have ha : Held R a := hk a hka
    obtain ⟨c, hc, hdef⟩ := FamilyRecon.defnAt_inv hd
    have hcR := held_of_agree hagree ha hc
    intro k' hk' a' ha'
    have hk'' := FamilyFlat.keyIn_exprInstLevels w hk'
    rcases hdef with ⟨d, hci, hr⟩ | ⟨p, cb, ms, d, hci, hcb, hcbi, hm, hr⟩
    · refine FamilyRecon.keys_held_of_loaded checked hwf hcl hcR ?_ (fun j hj => ?_) hr k' hk'' a' ha'
      · intro j k hs
        unfold soloSelf at hs
        split at hs
        · cases Except.ok.inj (Option.some.inj hs)
          exact ⟨a, ha, rfl⟩
        · cases hs
      · simp only [usedRefIdxs, hci]
        exact List.mem_append_right _ (List.mem_append_right _ hj)
    · have hpb : Held R p.block := by
        have h1 := (hcl.1 a c hcR).1
        simp only [Ix.Cert.ownerOf, hci] at h1
        exact h1
      have hcbR := held_of_agree hagree hpb hcb
      exact FamilyRecon.keys_held_of_loaded checked hwf hcl hcbR (FamilyRecon.blockSelf_held hcl hcbR hcbi)
        (fun j hj => FamilyRecon.mem_used_of_member hcbi hm j (List.mem_append_right _ hj)) hr k' hk'' a' ha'

theorem flatView_ofStore_leOn_agree {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    (hagree : ∀ y c₁ c₂, recordOf R y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hcl : UsedClosed R)
    (hblob : ∀ y b, E₀.blobs.get? y = some b → R.blobs.get? y = some b) :
    (FlatView.ofStore t E₀).LeOn (Held R) (FlatView.ofStore t R) where
  ci a x ha h := by
    show FamilyFlat.indInfoAt R a = some x
    have h' : FamilyFlat.indInfoAt E₀ a = some x := h
    cases x with
    | none =>
      obtain ⟨c, hc, hn⟩ := FamilyFlat.indInfoAt_none_inv h'
      exact FamilyFlat.indInfoAt_of_not_iPrj (held_of_agree hagree ha hc) hn
    | some i =>
      obtain ⟨c, p, cb, ms, ind, hc, hci, hcb, hcbi, hm, rfl⟩ := FamilyFlat.indInfoAt_inv h'
      have hcR : recordOf R a = some c := held_of_agree hagree ha hc
      have hown : Ix.Cert.ownerOf a c = p.block := by simp only [Ix.Cert.ownerOf, hci]
      have hheld : Held R p.block := by
        have h1 := (hcl.1 a c hcR).1; rw [hown] at h1; exact h1
      exact FamilyFlat.indInfoAt_of_iPrj hcR hci (held_of_agree hagree hheld hcb) hcbi hm
  ctorType b i c x hb h := by
    show FamilyFlat.ctorTypeAt t R b i c = some x
    obtain ⟨cb, ms, ind, ctor, hcb, hci, hm, hct, hr⟩ :=
      FamilyFlat.ctorTypeAt_inv (h : FamilyFlat.ctorTypeAt t E₀ b i c = some x)
    exact FamilyFlat.ctorTypeAt_of (held_of_agree hagree hb hcb) hci hm hct
      (FamilyFlat.loadedAt_mono hblob hr)
  members b x hb h := by
    show FamilyFlat.membersAt R b = some x
    obtain ⟨cb, arr, hcb, hci, rfl⟩ := FamilyFlat.membersAt_inv (h : FamilyFlat.membersAt E₀ b = some x)
    exact FamilyFlat.membersAt_of (held_of_agree hagree hb hcb) hci
  addr k x h := h

theorem flatView_ofStore_closedOn_agree {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    (checked : t.check = .ok ()) (hwf : t.wf = true)
    (hagree : ∀ y c₁ c₂, recordOf R y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hcl : UsedClosed R) :
    (FlatView.ofStore t E₀).ClosedOn (Held R) where
  ciBlk a i ha h := by
    obtain ⟨c, p, cb, ms, ind, hc, hci, hcb, hcbi, hm, rfl⟩ :=
      FamilyFlat.indInfoAt_inv (h : FamilyFlat.indInfoAt E₀ a = some (some i))
    have hcR : recordOf R a = some c := held_of_agree hagree ha hc
    have h1 := (hcl.1 a c hcR).1
    simpa only [Ix.Cert.ownerOf, hci] using h1
  members b ms hb h := by
    obtain ⟨cb, arr, hcb, hci, rfl⟩ := FamilyFlat.membersAt_inv (h : FamilyFlat.membersAt E₀ b = some ms)
    have hcbR : recordOf R b = some cb := held_of_agree hagree hb hcb
    intro a ha
    obtain ⟨i, m, hm, rfl⟩ := FamilyFlat.mem_indcAddrs arr.toList 0 ha
    have hm' : arr[i]? = some m := by simpa only [Array.getElem?_toList] using hm
    rw [Nat.zero_add]
    exact Option.isSome_iff_exists.mpr ⟨_, (hcl.2 b cb arr hcbR hci i m hm').1⟩
  ctorType b i c ty hb h := by
    obtain ⟨cb, ms, ind, ctor, hcb, hci, hm, hct, hr⟩ :=
      FamilyFlat.ctorTypeAt_inv (h : FamilyFlat.ctorTypeAt t E₀ b i c = some ty)
    have hcbR : recordOf R b = some cb := held_of_agree hagree hb hcb
    have hself := FamilyRecon.blockSelf_held (t := t) hcl hcbR hci
    have hcmem : ctor ∈ ind.ctors.toList :=
      List.mem_of_getElem? (show ind.ctors.toList[c]? = some ctor by
        rw [Array.getElem?_toList]; exact hct)
    have he : ∀ j ∈ exprRefIdxs ctor.typ, j ∈ usedRefIdxs cb :=
      fun j hj => FamilyRecon.mem_used_of_member hci hm j
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ctor, hcmem, hj⟩))
    exact FamilyRecon.keys_held_of_loaded (E₀ := E₀) checked hwf hcl hcbR hself he hr

private theorem keyIn_liftLooseBVars_mh {k' : Core.KKey} :
    ∀ {n c : Nat} {e : Core.KExpr},
      KeyIn k' (e.liftLooseBVars n c) → KeyIn k' e
  | _, _, .bvar _, h => by simp only [Expr.liftLooseBVars] at h; split at h <;> cases h
  | _, _, .fvar _ _, h => by cases h with | fvarTy h' => exact .fvarTy h'
  | _, _, .sort _, h | _, _, .lit _, h => by cases h
  | _, _, .const _ _, h => h
  | _, _, .app f a, h => by
    cases h with
    | appFn h' => exact .appFn (keyIn_liftLooseBVars_mh h')
    | appArg h' => exact .appArg (keyIn_liftLooseBVars_mh h')
  | _, _, .lam t b _, h => by
    cases h with
    | lamTy h' => exact .lamTy (keyIn_liftLooseBVars_mh h')
    | lamBody h' => exact .lamBody (keyIn_liftLooseBVars_mh h')
  | _, _, .forallE t b _, h => by
    cases h with
    | allTy h' => exact .allTy (keyIn_liftLooseBVars_mh h')
    | allBody h' => exact .allBody (keyIn_liftLooseBVars_mh h')
  | _, _, .letE t v b _, h => by
    cases h with
    | letTy h' => exact .letTy (keyIn_liftLooseBVars_mh h')
    | letVal h' => exact .letVal (keyIn_liftLooseBVars_mh h')
    | letBody h' => exact .letBody (keyIn_liftLooseBVars_mh h')
  | _, _, .proj _ _ e, h => by
    cases h with
    | proj => exact .proj _ _
    | projBody h' => exact .projBody (keyIn_liftLooseBVars_mh h')

private theorem keyIn_instantiate1Lift_mh {k' : Core.KKey} {v : Core.KExpr} :
    ∀ {c : Nat} {e : Core.KExpr},
      KeyIn k' (e.instantiate1Lift v c) → KeyIn k' e ∨ KeyIn k' v
  | c, .bvar j, h => by
    simp only [Expr.instantiate1Lift] at h
    split at h
    · exact Or.inr (keyIn_liftLooseBVars_mh h)
    · split at h <;> cases h
  | _, .fvar _ _, h => by
    cases h with | fvarTy h' => exact Or.inl (.fvarTy h')
  | _, .sort _, h | _, .lit _, h => by cases h
  | _, .const _ _, h => Or.inl h
  | _, .app f a, h => by
    cases h with
    | appFn h' => exact (keyIn_instantiate1Lift_mh h').elim (fun x => Or.inl (.appFn x)) Or.inr
    | appArg h' => exact (keyIn_instantiate1Lift_mh h').elim (fun x => Or.inl (.appArg x)) Or.inr
  | _, .lam t b _, h => by
    cases h with
    | lamTy h' => exact (keyIn_instantiate1Lift_mh h').elim (fun x => Or.inl (.lamTy x)) Or.inr
    | lamBody h' => exact (keyIn_instantiate1Lift_mh h').elim (fun x => Or.inl (.lamBody x)) Or.inr
  | _, .forallE t b _, h => by
    cases h with
    | allTy h' => exact (keyIn_instantiate1Lift_mh h').elim (fun x => Or.inl (.allTy x)) Or.inr
    | allBody h' => exact (keyIn_instantiate1Lift_mh h').elim (fun x => Or.inl (.allBody x)) Or.inr
  | _, .letE t val b _, h => by
    cases h with
    | letTy h' => exact (keyIn_instantiate1Lift_mh h').elim (fun x => Or.inl (.letTy x)) Or.inr
    | letVal h' => exact (keyIn_instantiate1Lift_mh h').elim (fun x => Or.inl (.letVal x)) Or.inr
    | letBody h' => exact (keyIn_instantiate1Lift_mh h').elim (fun x => Or.inl (.letBody x)) Or.inr
  | _, .proj _ _ e, h => by
    cases h with
    | proj => exact Or.inl (.proj _ _)
    | projBody h' => exact (keyIn_instantiate1Lift_mh h').elim (fun x => Or.inl (.projBody x)) Or.inr

private theorem keysInRange_of_tmExact_zero {κ : _root_.Address → Core.KKey}
    {Γ : Nat → Core.KExpr} {h : Heap F} {k : Nat} {E : Core.KExpr} {p : SourceValue F}
    (r : Decl.TmExact κ 0 Γ h k E p) :
    ∀ k', KeyIn k' E → ∃ a, k' = κ a := by
  induction r with
  | bvarLocal _ _ _ | sort _ _ | litNat _ _ _ | litStr _ _ _ => intro _ hk; cases hk
  | bvarFree _ _ _ hd => omega
  | const _ ra _ =>
    intro k' hk; cases hk; exact ⟨Core.ixAddr _, rfl⟩
  | app _ _ _ ihf iha =>
    intro k' hk; cases hk with | appFn h' => exact ihf k' h' | appArg h' => exact iha k' h'
  | lam _ _ _ _ iht ihb =>
    intro k' hk; cases hk with | lamTy h' => exact iht k' h' | lamBody h' => exact ihb k' h'
  | forallE _ _ _ _ iht ihb =>
    intro k' hk; cases hk with | allTy h' => exact iht k' h' | allBody h' => exact ihb k' h'
  | letE _ _ _ _ _ ihv ihb =>
    intro k' hk
    rcases keyIn_instantiate1Lift_mh hk with hb | hv
    · exact ihb k' hb
    · exact ihv k' hv
  | proj _ ra _ ihe =>
    intro k' hk
    cases hk with
    | proj => exact ⟨Core.ixAddr _, rfl⟩
    | projBody h' => exact ihe k' h'

private theorem keyIn_addrIn_mh {S : _root_.Address → Prop} {κ : _root_.Address → Core.KKey} :
    ∀ {e : Core.KExpr} {k : Core.KKey},
      FamilyRecon.AddrIn S κ e → KeyIn k e → FamilyRecon.KeyIn S κ k
  | .const _ _, _, hin, .const _ => hin
  | .fvar _ t, _, hin, .fvarTy h => keyIn_addrIn_mh (e := t) hin h
  | .app _ _, _, hin, .appFn h => keyIn_addrIn_mh hin.1 h
  | .app _ _, _, hin, .appArg h => keyIn_addrIn_mh hin.2 h
  | .lam _ _ _, _, hin, .lamTy h => keyIn_addrIn_mh hin.1 h
  | .lam _ _ _, _, hin, .lamBody h => keyIn_addrIn_mh hin.2 h
  | .forallE _ _ _, _, hin, .allTy h => keyIn_addrIn_mh hin.1 h
  | .forallE _ _ _, _, hin, .allBody h => keyIn_addrIn_mh hin.2 h
  | .letE _ _ _ _, _, hin, .letTy h => keyIn_addrIn_mh hin.1 h
  | .letE _ _ _ _, _, hin, .letVal h => keyIn_addrIn_mh hin.2.1 h
  | .letE _ _ _ _, _, hin, .letBody h => keyIn_addrIn_mh hin.2.2 h
  | .proj _ _ _, _, hin, .proj _ _ => hin.1
  | .proj _ _ _, _, hin, .projBody h => keyIn_addrIn_mh hin.2 h

private theorem rkeysAt_of_addrIn_range {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    {S : _root_.Address → Prop} (hwf : t.wf = true) {e : Core.KExpr}
    (hrange : ∀ k', KeyIn k' e → ∃ a, k' = Core.keyOf t a)
    (hin : FamilyRecon.AddrIn S (Core.keyOf t) e) :
    FamilyRecon.RKeysAt (ReconView.ofStore t E₀) S e := by
  intro k' hk' z hz
  obtain ⟨a, rfl⟩ := hrange k' hk'
  have hka := FamilyFlat.keyAddr_keyOf hwf a
  have haz : a = z := Option.some.inj (hka.symm.trans hz)
  rw [← haz]
  exact keyIn_addrIn_mh hin hk' a rfl

theorem certWsGoal_drop_agree {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    (checked : t.check = .ok ()) (hwf : t.wf = true)
    (hagree : ∀ y c₁ c₂, recordOf R y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hcl : UsedClosed R)
    (hblob : ∀ y b, E₀.blobs.get? y = some b → R.blobs.get? y = some b)
    {dom ws : Core.KExpr}
    (hrange : ∀ k', KeyIn k' dom → ∃ a, k' = Core.keyOf t a)
    (hdom : FamilyRecon.AddrIn (Held R) (Core.keyOf t) dom)
    (h : CertWsGoal t E₀ dom ws) : CertWsGoal t R dom ws := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun f n hf hn => ?_⟩
  exact FamilyRecon.whnfTele_leOn (reconOfStore_leOn_agree hagree hcl hblob)
    (reconOfStore_closedOn_agree checked hwf hagree hcl) (Nat.le_refl f) n n dom ws
    (Nat.le_refl n) (rkeysAt_of_addrIn_range hwf hrange hdom) (ha f n hf hn)

theorem certWsGoal_lift {t : Ix.Kernel.RoleTable} {R E : Ixon.Env}
    (hle : ∀ y c, recordOf R y = some c → recordOf E y = some c)
    (hblob : ∀ y b, R.blobs.get? y = some b → E.blobs.get? y = some b)
    {dom ws : Core.KExpr} (h : CertWsGoal t R dom ws) : CertWsGoal t E dom ws := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun f n hf hn => ?_⟩
  exact FamilyRecon.whnfTele_leOn (FamilyRecon.reconOfStore_le hle hblob)
    (FamilyRecon.ReconView.closedOn_true _) (Nat.le_refl f) n n dom ws
    (Nat.le_refl n) (fun _ _ _ _ => trivial) (ha f n hf hn)

theorem derivedFlatAt_drop_agree {t : Ix.Kernel.RoleTable} {E₀ R : Ixon.Env}
    (checked : t.check = .ok ()) (hwf : t.wf = true)
    (hagree : ∀ y c₁ c₂, recordOf R y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hcl : UsedClosed R)
    (hblob : ∀ y b, E₀.blobs.get? y = some b → R.blobs.get? y = some b)
    {B : _root_.Address} (hB : Held R B) {off n : Nat} {es : List FlatEntry}
    (h : derivedFlatAt (FlatView.ofStore t E₀) B off n = some es) :
    derivedFlatAt (FlatView.ofStore t R) B off n = some es :=
  FamilyFlat.derivedFlatAt_leOn (flatView_ofStore_leOn_agree hagree hcl hblob)
    (flatView_ofStore_closedOn_agree checked hwf hagree hcl) hB h

theorem derivedFlatAt_lift {t : Ix.Kernel.RoleTable} {R E : Ixon.Env}
    (hle : ∀ y c, recordOf R y = some c → recordOf E y = some c)
    (hblob : ∀ y b, R.blobs.get? y = some b → E.blobs.get? y = some b)
    {B : _root_.Address} {off n : Nat} {es : List FlatEntry}
    (h : derivedFlatAt (FlatView.ofStore t R) B off n = some es) :
    derivedFlatAt (FlatView.ofStore t E) B off n = some es :=
  FamilyFlat.derivedFlatAt_le (FamilyFlat.ofStore_le hle hblob) h

/-- Transport `ModeledBlockCertData` from a use-store `R` to any store `E` holding `R`'s records
and blobs. -/
def ModeledBlockCertData.transportStore {t : Ix.Kernel.RoleTable} {R E : Ixon.Env}
    {env : Env .anon} {B : _root_.Address} {ms : Array Ixon.MutConst}
    (d : ModeledBlockCertData t R env B ms)
    (hle : ∀ y c, recordOf R y = some c → recordOf E y = some c)
    (hblob : ∀ y b, R.blobs.get? y = some b → E.blobs.get? y = some b) :
    ModeledBlockCertData t E env B ms where
  nP := d.nP
  bnl := d.bnl
  resSort := d.resSort
  nIdxs := d.nIdxs
  fvsP := d.fvsP
  holes0 := d.holes0
  derivedF := d.derivedF
  ms_pos := d.ms_pos
  nIdxs_len := d.nIdxs_len
  ms_indc := d.ms_indc
  fvsP_len := d.fvsP_len
  fvsP_open := d.fvsP_open
  holes0_len := d.holes0_len
  member_syn := d.member_syn
  derived_eq := let ⟨n, hn⟩ := d.derived_eq; ⟨n, derivedFlatAt_lift hle hblob hn⟩
  root_pos := fun m hm ind hind j hj => by
    obtain ⟨cvC, nFj, openedCur, tyC, sC, ords, domNfs, resArgs, hfc, hcr, hinf, hsort, hpt⟩ :=
      d.root_pos m hm ind hind j hj
    exact ⟨cvC, nFj, openedCur, tyC, sC, ords, domNfs, resArgs, hfc, hcr, hinf, hsort,
      hpt.mapWs (fun _ _ hw => certWsGoal_lift hle hblob hw)⟩
  aux_pos := fun eF heF haux => by
    obtain ⟨eSp, bCblk, aidx, cvC, capsC, nPc, hl, halign, hfc, hnq, haddr, ⟨cmC, hcmR, hcmI, hu64⟩,
      hne, hlvl, hspl, hhead⟩ := d.aux_pos eF heF haux
    refine ⟨eSp, bCblk, aidx, cvC, capsC, nPc, hl, halign, hfc, hnq, haddr,
      ⟨cmC, hle _ _ hcmR, hcmI, hu64⟩, hne, hlvl, hspl,
      fun ha0 => ?_⟩
    obtain ⟨ak, cIdxs, instTys, hak, hnd, hall, hnp, hcl, htl, hg0, hpa, hinf, hcm⟩ := hhead ha0
    exact ⟨ak, cIdxs, instTys, hak, hnd, hall, hnp, hcl, htl, hg0, hpa, hinf,
      fun c hc => (hcm c hc).mapWs (fun _ _ hw => certWsGoal_lift hle hblob hw)⟩
  before_set := d.before_set
  before_disjoint := d.before_disjoint
  before_unfold := fun E' hle' hblob' =>
    d.before_unfold E' (fun y c hy => hle' y c (hle y c hy)) (fun y b hb => hblob' y b (hblob y b hb))
  before_root_ctors := fun E' hle' =>
    d.before_root_ctors E' (fun y c hy => hle' y c (hle y c hy))
  before_aux_params := d.before_aux_params
  before_aux_ctors := fun E' hle' hblob' =>
    d.before_aux_ctors E' (fun y c hy => hle' y c (hle y c hy)) (fun y b hb => hblob' y b (hblob y b hb))

/-! ### `unionBasis R₁` (binding-side use-closed store covering `R₁` and the 24 committed basis rows) -/

/-- Merge an arbitrary entry list on top of `R₁.consts`, preserving `R₁.blobs`. -/
def unionBasisMap (entries : List (_root_.Address × Ixon.LazyConstant)) (R₁ : Ixon.Env) :
    Ixon.Env :=
  { R₁ with consts := entries.foldl (fun m e => m.insert e.1 e.2) R₁.consts }

/-- Merge the 24 committed basis constant entries on top of `R₁.consts`, preserving `R₁.blobs`. -/
def unionBasis (R₁ : Ixon.Env) : Ixon.Env :=
  unionBasisMap StoreInhabit.basisEntries R₁

private theorem unionBasisMap_blobs (entries : List (_root_.Address × Ixon.LazyConstant))
    (R₁ : Ixon.Env) : (unionBasisMap entries R₁).blobs = R₁.blobs := rfl

private theorem unionBasisMap_consts (entries : List (_root_.Address × Ixon.LazyConstant))
    (R₁ : Ixon.Env) :
    (unionBasisMap entries R₁).consts = entries.foldl (fun m e => m.insert e.1 e.2) R₁.consts := rfl

private theorem foldl_insert_get?_of_not_mem {α β : Type} [BEq α] [Hashable α] [EquivBEq α]
    [LawfulHashable α] :
    ∀ (l : List (α × β)) (m : Std.HashMap α β) (a : α),
      (∀ e ∈ l, (e.1 == a) = false) →
      (l.foldl (fun acc e => acc.insert e.1 e.2) m)[a]? = m[a]?
  | [], m, _, _ => rfl
  | e :: rest, m, a, h => by
    simp only [List.foldl_cons]
    rw [foldl_insert_get?_of_not_mem rest _ a (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rw [Std.HashMap.getElem?_insert, h e List.mem_cons_self]
    rfl

private theorem foldl_insert_get?_of_mem {α β : Type} [BEq α] [Hashable α] [EquivBEq α]
    [LawfulHashable α] :
    ∀ (l : List (α × β)) (m : Std.HashMap α β) (a : α) (v : β),
      l.Pairwise (fun x y => (x.1 == y.1) = false) →
      (a, v) ∈ l →
      (l.foldl (fun acc e => acc.insert e.1 e.2) m)[a]? = some v
  | [], _, _, _, _, hm => nomatch hm
  | e :: rest, m, a, v, hpw, hm => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hrest
    · rw [foldl_insert_get?_of_not_mem rest _ a (fun x hx => by
        have hne := hhead x hx
        cases h : (x.1 == a) with
        | false => rfl
        | true =>
          have h2 : (a == x.1) = true := BEq.symm h
          rw [h2] at hne; cases hne)]
      rw [Std.HashMap.getElem?_insert, beq_self_eq_true]
      rfl
    · exact foldl_insert_get?_of_mem rest _ a v htail hrest

theorem unionBasis_blobs (R₁ : Ixon.Env) : (unionBasis R₁).blobs = R₁.blobs :=
  unionBasisMap_blobs StoreInhabit.basisEntries R₁

theorem unionBasis_get?_of_basis (R₁ : Ixon.Env) {a : _root_.Address} {c : Ixon.Constant}
    (h : recordOf StoreInhabit.basisStore a = some c) :
    (unionBasis R₁).consts.get? a = some (Claim.mkLazy (Ixon.serConstant c) c) := by
  have hrow := StoreInhabit.store_record_inv h
  have hmem : (a, Claim.mkLazy (Ixon.serConstant c) c) ∈ StoreInhabit.basisEntries :=
    List.mem_map.mpr ⟨(a, c), hrow, rfl⟩
  rw [unionBasis, unionBasisMap_consts, Std.HashMap.get?_eq_getElem?]
  exact foldl_insert_get?_of_mem StoreInhabit.basisEntries R₁.consts a _
    StoreInhabit.basisEntries_distinct hmem

theorem recordOf_unionBasis_of_basis (R₁ : Ixon.Env) {a : _root_.Address} {c : Ixon.Constant}
    (h : recordOf StoreInhabit.basisStore a = some c) :
    recordOf (unionBasis R₁) a = some c := by
  have hrow := StoreInhabit.store_record_inv h
  have hdec : IxVM.V05.Ixon.deConstantExact (Ixon.serConstant c) = .ok c :=
    (ClosedFacts.committedPrelude_rows (a, c) (StoreInhabit.basisRows_sub (a, c) hrow)).2
  unfold recordOf
  rw [unionBasis_get?_of_basis R₁ h, Option.bind_some, Claim.mkLazy_rawBytes, hdec]
  rfl

theorem unionBasis_get?_of_not_basis (R₁ : Ixon.Env) {a : _root_.Address}
    (hnb : ¬ Held StoreInhabit.basisStore a) :
    (unionBasis R₁).consts.get? a = R₁.consts.get? a := by
  have hnot : ∀ e ∈ StoreInhabit.basisEntries, (e.1 == a) = false := by
    intro e he
    cases h : (e.1 == a) with
    | false => rfl
    | true =>
      have heq : e.1 = a := eq_of_beq h
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      have hrec : recordOf StoreInhabit.basisStore a = some p.2 := by
        rw [← heq]; exact StoreInhabit.store_record_of_mem hp
      exact (hnb (Option.isSome_iff_exists.mpr ⟨p.2, hrec⟩)).elim
  rw [unionBasis, unionBasisMap_consts, Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?]
  exact foldl_insert_get?_of_not_mem StoreInhabit.basisEntries R₁.consts a hnot

theorem recordOf_unionBasis_of_not_basis (R₁ : Ixon.Env) {a : _root_.Address}
    (hnb : ¬ Held StoreInhabit.basisStore a) :
    recordOf (unionBasis R₁) a = recordOf R₁ a := by
  unfold recordOf
  rw [unionBasis_get?_of_not_basis R₁ hnb]

theorem recordOf_unionBasis_cases {R₁ : Ixon.Env} {a : _root_.Address} {c : Ixon.Constant}
    (h : recordOf (unionBasis R₁) a = some c) :
    recordOf StoreInhabit.basisStore a = some c ∨ recordOf R₁ a = some c := by
  by_cases hb : Held StoreInhabit.basisStore a
  · obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.mp hb
    have hu := recordOf_unionBasis_of_basis R₁ hcb
    rw [h] at hu
    exact Or.inl (by rw [Option.some.inj hu]; exact hcb)
  · rw [recordOf_unionBasis_of_not_basis R₁ hb] at h
    exact Or.inr h

theorem recordOf_unionBasis_of_R {R₁ : Ixon.Env}
    (hR_bas : ∀ a c₁ c₂, recordOf R₁ a = some c₁ → recordOf StoreInhabit.basisStore a = some c₂ →
      c₁ = c₂)
    {a : _root_.Address} {c : Ixon.Constant} (h : recordOf R₁ a = some c) :
    recordOf (unionBasis R₁) a = some c := by
  by_cases hb : Held StoreInhabit.basisStore a
  · obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.mp hb
    have heq := hR_bas a c cb h hcb
    subst heq
    exact recordOf_unionBasis_of_basis R₁ hcb
  · rw [recordOf_unionBasis_of_not_basis R₁ hb]; exact h

theorem held_unionBasis_iff {R₁ : Ixon.Env}
    (hR_bas : ∀ a c₁ c₂, recordOf R₁ a = some c₁ → recordOf StoreInhabit.basisStore a = some c₂ →
      c₁ = c₂)
    (a : _root_.Address) :
    Held (unionBasis R₁) a ↔ Held R₁ a ∨ Held StoreInhabit.basisStore a := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    rcases recordOf_unionBasis_cases hc with hb | hr
    · exact Or.inr (Option.isSome_iff_exists.mpr ⟨c, hb⟩)
    · exact Or.inl (Option.isSome_iff_exists.mpr ⟨c, hr⟩)
  · intro h
    rcases h with hr | hb
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hr
      exact Option.isSome_iff_exists.mpr ⟨c, recordOf_unionBasis_of_R hR_bas hc⟩
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hb
      exact Option.isSome_iff_exists.mpr ⟨c, recordOf_unionBasis_of_basis R₁ hc⟩

theorem unionBasis_usedClosed {R₁ : Ixon.Env}
    (hR_bas : ∀ a c₁ c₂, recordOf R₁ a = some c₁ → recordOf StoreInhabit.basisStore a = some c₂ →
      c₁ = c₂)
    (hcl : UsedClosed R₁) : UsedClosed (unionBasis R₁) := by
  constructor
  · intro a c hc
    rcases recordOf_unionBasis_cases hc with hb | hr
    · obtain ⟨ho, hr⟩ := StoreInhabit.store_usedClosed.1 a c hb
      exact ⟨(held_unionBasis_iff hR_bas _).mpr (Or.inr ho),
        fun i hi x hx => (held_unionBasis_iff hR_bas _).mpr (Or.inr (hr i hi x hx))⟩
    · obtain ⟨ho, hr⟩ := hcl.1 a c hr
      exact ⟨(held_unionBasis_iff hR_bas _).mpr (Or.inl ho),
        fun i hi x hx => (held_unionBasis_iff hR_bas _).mpr (Or.inl (hr i hi x hx))⟩
  · intro B c ms hc hinfo i m hm
    rcases recordOf_unionBasis_cases hc with hb | hr
    · obtain ⟨h1, h2⟩ := StoreInhabit.store_usedClosed.2 B c ms hb hinfo i m hm
      exact ⟨recordOf_unionBasis_of_basis R₁ h1,
        fun ind hind j hj => recordOf_unionBasis_of_basis R₁ (h2 ind hind j hj)⟩
    · obtain ⟨h1, h2⟩ := hcl.2 B c ms hr hinfo i m hm
      exact ⟨recordOf_unionBasis_of_R hR_bas h1,
        fun ind hind j hj => recordOf_unionBasis_of_R hR_bas (h2 ind hind j hj)⟩

theorem unionBasis_agree {R₁ E₀ Ec : Ixon.Env}
    (hRc : RecordsFor R₁ Ec)
    (hE₀_Ec : ∀ a c, recordOf E₀ a = some c → Ix.Cert.recordAt Ec a = some c) :
    (∀ a c₁ c₂, recordOf R₁ a = some c₁ → recordOf StoreInhabit.basisStore a = some c₂ → c₁ = c₂) ∧
    (∀ a c₁ c₂, recordOf (unionBasis R₁) a = some c₁ → recordOf E₀ a = some c₂ → c₁ = c₂) := by
  have hR_bas : ∀ a c₁ c₂, recordOf R₁ a = some c₁ → recordOf StoreInhabit.basisStore a = some c₂ →
      c₁ = c₂ := fun a c₁ c₂ h1 h2 =>
    Option.some.inj ((hRc.2.1 a c₁ h1).symm.trans (recordAt_E_of_basisStore hRc h2))
  refine ⟨hR_bas, fun a c₁ c₂ h1 h2 => ?_⟩
  rcases recordOf_unionBasis_cases h1 with hb | hr
  · exact Option.some.inj ((recordAt_E_of_basisStore hRc hb).symm.trans (hE₀_Ec a c₂ h2))
  · exact Option.some.inj ((hRc.2.1 a c₁ hr).symm.trans (hE₀_Ec a c₂ h2))

theorem unionBasis_le_of_recordsFor {R₁ E : Ixon.Env} (hE : RecordsFor R₁ E) :
    (∀ y c, recordOf (unionBasis R₁) y = some c → recordOf E y = some c) ∧
    (∀ y b, (unionBasis R₁).blobs.get? y = some b → E.blobs.get? y = some b) := by
  refine ⟨fun y c hy => ?_, fun y b hb => hE.2.2.1 y b (by rw [unionBasis_blobs] at hb; exact hb)⟩
  rw [recordOf_eq_recordAt_of_decoded hE.1 y]
  rcases recordOf_unionBasis_cases hy with hb | hr
  · exact recordAt_E_of_basisStore hE hb
  · exact hE.2.1 y c hr

theorem unionBasis_storeLevelsOk {t : Ix.Kernel.RoleTable} {R₁ E₀ Ec : Ixon.Env}
    (hRc : RecordsFor R₁ Ec)
    (hE₀_Ec : ∀ y c, recordOf E₀ y = some c → recordOf Ec y = some c)
    (hE₀_Ec_blob : ∀ x b, E₀.blobs.get? x = some b → Ec.blobs.get? x = some b)
    (hLP : StoreLevelsParams t R₁) :
    StoreLevelsOk t E₀ (Held (unionBasis R₁)) := by
  have hR_Ec : ∀ y c, recordOf R₁ y = some c → recordOf Ec y = some c :=
    fun y c hy => (recordOf_eq_recordAt_of_decoded hRc.1 y).trans (hRc.2.1 y c hy)
  have hBas_Ec : ∀ y c, recordOf StoreInhabit.basisStore y = some c → recordOf Ec y = some c :=
    fun y c hy => (recordOf_eq_recordAt_of_decoded hRc.1 y).trans (recordAt_E_of_basisStore hRc hy)
  have hagree : ∀ y c₁ c₂, recordOf (unionBasis R₁) y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂ := by
    intro y c₁ c₂ h1 h2
    have hE₀_at : Ix.Cert.recordAt Ec y = some c₂ := by
      rw [← recordOf_eq_recordAt_of_decoded hRc.1 y]; exact hE₀_Ec y c₂ h2
    exact (unionBasis_agree hRc (fun a c ha => by
      rw [← recordOf_eq_recordAt_of_decoded hRc.1 a]; exact hE₀_Ec a c ha)).2 y c₁ c₂ h1 h2
  have hlvR : StoreLevelsOk t Ec (Held R₁) := (hLP Ec hR_Ec).1
  have hcases : ∀ a c, Held (unionBasis R₁) a → recordOf E₀ a = some c →
      recordOf StoreInhabit.basisStore a = some c ∨ recordOf R₁ a = some c := by
    intro a c ha hc₀
    obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp ha
    have heq : c₁ = c := hagree a c₁ c hc₁ hc₀
    subst heq
    exact recordOf_unionBasis_cases hc₁
  have hbas_owner : ∀ a c p cb, recordOf StoreInhabit.basisStore a = some c →
      Ix.Cert.ownerOf a c = p → recordOf E₀ p = some cb →
      recordOf StoreInhabit.basisStore p = some cb := by
    intro a c p cb hb hown hcb₀
    have ho : Held StoreInhabit.basisStore p := hown ▸ (StoreInhabit.store_usedClosed.1 a c hb).1
    obtain ⟨cb', hcb'⟩ := Option.isSome_iff_exists.mp ho
    have heq : cb' = cb := Option.some.inj ((hBas_Ec p cb' hcb').symm.trans (hE₀_Ec p cb hcb₀))
    exact heq ▸ hcb'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a c d ha hc₀ hci hdk
    rcases hcases a c ha hc₀ with hb | hr
    · exact (FamilyRecon.unitLevelsAndParamsOk_of_basis hb).defnVal d hci hdk
    · obtain ⟨hnl, hdef⟩ := hlvR.defnVal a c d (Option.isSome_iff_exists.mpr ⟨c, hr⟩) (hE₀_Ec a c hc₀) hci hdk
      exact ⟨hnl, fun E_rd h => hdef E_rd (ReaderReads.exprReader_mono hE₀_Ec_blob h)⟩
  · intro a c p cb ms d ha hc₀ hci hcb₀ hms hi hdk
    rcases hcases a c ha hc₀ with hb | hr
    · have hcbB := hbas_owner a c p.block cb hb (by simp [Ix.Cert.ownerOf, hci]) hcb₀
      exact (FamilyRecon.unitLevelsAndParamsOk_of_basis hcbB).mutDefn ms p.idx.toNat d hms hi hdk
    · obtain ⟨hnl, hdef⟩ := hlvR.dPrjVal a c p cb ms d (Option.isSome_iff_exists.mpr ⟨c, hr⟩) (hE₀_Ec a c hc₀) hci
        (hE₀_Ec p.block cb hcb₀) hms hi hdk
      exact ⟨hnl, fun E_rd h => hdef E_rd (ReaderReads.exprReader_mono hE₀_Ec_blob h)⟩
  · intro a c p cb ms ind ha hc₀ hci hcb₀ hms hi
    rcases hcases a c ha hc₀ with hb | hr
    · have hcbB := hbas_owner a c p.block cb hb (by simp [Ix.Cert.ownerOf, hci]) hcb₀
      exact ((FamilyRecon.unitLevelsAndParamsOk_of_basis hcbB).mutInd ms p.idx.toNat ind hms hi).1
    · obtain ⟨hnl, hdef⟩ := hlvR.indTy a c p cb ms ind (Option.isSome_iff_exists.mpr ⟨c, hr⟩) (hE₀_Ec a c hc₀) hci
        (hE₀_Ec p.block cb hcb₀) hms hi
      exact ⟨hnl, fun E_rd h => hdef E_rd (ReaderReads.exprReader_mono hE₀_Ec_blob h)⟩
  · intro b cb ms i ind j ct hb hcb₀ hms hi hj
    rcases hcases b cb hb hcb₀ with hbas | hr
    · have hct := ((FamilyRecon.unitLevelsAndParamsOk_of_basis (t := t) (E₀ := E₀) hbas).mutInd ms i ind hms hi).2.1 j ct hj
      exact ⟨hct.1, hct.2.1⟩
    · obtain ⟨hnl, hdef⟩ := hlvR.ctorTy b cb ms i ind j ct (Option.isSome_iff_exists.mpr ⟨cb, hr⟩) (hE₀_Ec b cb hcb₀) hms hi hj
      exact ⟨hnl, fun E_rd h => hdef E_rd (ReaderReads.exprReader_mono hE₀_Ec_blob h)⟩
  · intro rb crb rs k r hrb hcrb₀ hrs hk
    rcases hcases rb crb hrb hcrb₀ with hbas | hr
    · exact (FamilyRecon.unitLevelsAndParamsOk_of_basis hbas).mutRecr rs k r hrs hk
    · obtain ⟨hnl, hdefT, hdefR⟩ := hlvR.recr rb crb rs k r (Option.isSome_iff_exists.mpr ⟨crb, hr⟩) (hE₀_Ec rb crb hcrb₀) hrs hk
      exact ⟨hnl,
        fun E_rd h => hdefT E_rd (ReaderReads.exprReader_mono hE₀_Ec_blob h),
        fun j ru E_rd hj h => hdefR j ru E_rd hj (ReaderReads.exprReader_mono hE₀_Ec_blob h)⟩
  · intro a c d w ha hc₀ hci hdk hw
    rcases hcases a c ha hc₀ with hb | hr
    · exact (FamilyRecon.unitLevelsAndParamsOk_of_basis hb).defnValLoaded d hci hdk w hw
    · exact hlvR.defnValLoaded a c d w (Option.isSome_iff_exists.mpr ⟨c, hr⟩) (hE₀_Ec a c hc₀) hci hdk
        (FamilyFlat.loadedAt_mono hE₀_Ec_blob hw)
  · intro a c p cb ms d w ha hc₀ hci hcb₀ hms hi hdk hw
    rcases hcases a c ha hc₀ with hb | hr
    · have hcbB := hbas_owner a c p.block cb hb (by simp [Ix.Cert.ownerOf, hci]) hcb₀
      exact (FamilyRecon.unitLevelsAndParamsOk_of_basis hcbB).mutDefnLoaded ms p.idx.toNat d hms hi hdk w hw
    · exact hlvR.dPrjValLoaded a c p cb ms d w (Option.isSome_iff_exists.mpr ⟨c, hr⟩) (hE₀_Ec a c hc₀) hci
        (hE₀_Ec p.block cb hcb₀) hms hi hdk (FamilyFlat.loadedAt_mono hE₀_Ec_blob hw)

theorem unionBasis_held_of_prov {t : Ix.Kernel.RoleTable} {R₁ : Ixon.Env} {envT : Env .anon}
    (ht : t.check = .ok ()) (htwf : t.wf = true) (hpre : PreludePinned t)
    (hR_bas : ∀ a c₁ c₂, recordOf R₁ a = some c₁ → recordOf StoreInhabit.basisStore a = some c₂ →
      c₁ = c₂)
    (hprov : ∀ ci ∈ (claimedEnv envT).consts, (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R₁) (fun y => R₁.blobs.get? y) a ci) :
    ∀ x : _root_.Address, (envT.find? (keyOf t x)).isSome = true → Held (unionBasis R₁) x := by
  intro x hx
  have hroles : (t.bound.toList.map (·.1)).Nodup := (Ix.Kernel.RoleTable.check_nodup ht).1
  obtain ⟨ci, hfind⟩ := Option.isSome_iff_exists.mp hx
  have hname : ci.name = keyOf t x := Ix.Kernel.Semantics.Env.find?_name hfind
  obtain ⟨hclaimed, hna⟩ := seed_claimed hfind
  rw [held_unionBasis_iff hR_bas]
  rcases hprov ci hclaimed with ⟨tbl, htbl⟩ | hpin | ⟨a', hkept⟩
  · rw [htbl] at hna
    exact (hna tbl.structName .projTable rfl).elim
  · exact Or.inr (held_basisStore_of_pinned htwf hpre hname hpin)
  · have haa : a' = x := keyOf_inj hroles ((keptIn_name hkept).symm.trans hname)
    subst haa
    obtain ⟨_, _, ⟨c, hcR, _⟩, _⟩ := hkept
    exact Or.inl (Option.isSome_iff_exists.mpr ⟨c, hcR⟩)

/-! ## Section 2: Constructor-binder `pw` and standalone `modeled_proj_eligible = 1` inversion -/

private theorem infer_forallE_inv_mh {env : Env .anon} {d : Nat}
    {dom body ty : Core.KExpr} {bm : BinderMeta}
    (h : Infer env .full d (.forallE dom body bm) ty) :
    ∃ (s : Core.KExpr) (u : Level) (bs : Core.KExpr) (v : Level),
      Infer env .full d dom s ∧ Red env d s (.sort u) ∧
      Infer env .full (d + 1) (body.instantiate1 (.fvar d dom)) bs ∧
      Red env (d + 1) bs (.sort v) ∧
      Level.zeronessOf v = bm.pw ∧ ty = .sort (.imax u v) := by
  cases h with
  | forallE h1 h2 h3 h4 h5 => exact ⟨_, _, _, _, h1, h2, h3, h4, h5, rfl⟩

private theorem stripPis_instantiate1_sort_mh :
    ∀ {n k : Nat} {e a : Core.KExpr} {bs : List (Core.KExpr × BinderMeta)} {s : Level},
      e.stripPis n = some (bs, .sort s) →
      ∃ bs', (e.instantiate1 a k).stripPis n = some (bs', .sort s)
  | 0, _, .sort s, _, _, s', h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rcases Expr.sort.inj h.2 with rfl
    exact ⟨[], rfl⟩
  | 0, _, .bvar _, _, _, _, h | 0, _, .fvar _ _, _, _, _, h | 0, _, .const _ _, _, _, _, h
  | 0, _, .app _ _, _, _, _, h | 0, _, .lam _ _ _, _, _, _, h | 0, _, .forallE _ _ _, _, _, _, h
  | 0, _, .letE _ _ _ _, _, _, _, h | 0, _, .lit _, _, _, _, h | 0, _, .proj _ _ _, _, _, _, h => by
    simp [Expr.stripPis] at h
  | n + 1, k, .forallE dom body bm, a, _, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₁, body₁⟩, hst₁, hpair⟩ := h
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    obtain ⟨bs', hst'⟩ := stripPis_instantiate1_sort_mh (k := k + 1) (a := a) hst₁
    exact ⟨(dom.instantiate1 a k, bm) :: bs', by simp [Expr.instantiate1, Expr.stripPis, hst']⟩
  | n + 1, _, .bvar _, _, _, _, h | n + 1, _, .fvar _ _, _, _, _, h | n + 1, _, .sort _, _, _, _, h
  | n + 1, _, .const _ _, _, _, _, h | n + 1, _, .app _ _, _, _, _, h | n + 1, _, .lam _ _ _, _, _, _, h
  | n + 1, _, .letE _ _ _ _, _, _, _, h | n + 1, _, .lit _, _, _, _, h | n + 1, _, .proj _ _ _, _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem infer_mkAppN_stripPis_sort_mh {env : Env .anon} {d : Nat}
    {f : Core.KExpr} {args : List Core.KExpr} {tf ty : Core.KExpr}
    {bs : List (Core.KExpr × BinderMeta)} {s : Level}
    (hf : ∀ {t}, Infer env .full d f t → t = tf)
    (hst : tf.stripPis args.length = some (bs, .sort s))
    (hinf : Infer env .full d (Expr.mkAppN f args) ty) :
    ty = .sort s := by
  induction args generalizing f tf bs ty with
  | nil =>
    simp only [List.length_nil, Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact hf hinf
  | cons a rest ih =>
    cases tf with
    | forallE dom body bm =>
      simp only [List.length_cons, Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs', body'⟩, hst', hpair⟩ := hst
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨bs'', hst''⟩ := stripPis_instantiate1_sort_mh (a := a) hst'
      refine ih (f := .app f a) (tf := body.instantiate1 a) (bs := bs'') ?_ hst'' hinf
      intro t ht
      cases ht with
      | app hfn hred _ _ =>
        rw [hf hfn] at hred
        have heq := Red.rigid hred rfl
        cases heq; rfl
    | _ => simp [Expr.stripPis] at hst

private theorem infer_const_mkAppN_sort {env : Env .anon} {T : Key .anon}
    {cvT : ConstantVal .anon} {caps : IndCaps .anon} {lps : List LevelParam}
    {bsT : List (Core.KExpr × BinderMeta)} {sT : Level} {d : Nat} {args : List Core.KExpr}
    {ty : Core.KExpr}
    (hfindT : env.find? T = some (.indInfo cvT caps))
    (hlpsT : cvT.levelParams = lps)
    (hstripT : cvT.type.stripPis args.length = some (bsT, .sort sT))
    (hinf : Infer env .full d (Expr.mkAppN (.const T (lps.map .param)) args) ty) :
    ty = .sort sT := by
  refine infer_mkAppN_stripPis_sort_mh (tf := cvT.type) (bs := bsT) ?_ hstripT hinf
  intro t ht
  cases ht with
  | const hfound _ =>
    rw [hfindT] at hfound
    obtain rfl := Option.some.inj hfound
    simp only [ConstantInfo.toConstantVal, hlpsT, instantiateLevelParams_self]

private theorem stripPis_instantiate1_mkAppN_const :
    ∀ {n k : Nat} {e a : Core.KExpr} {T : Key .anon} {us : List Level}
      {bs : List (Core.KExpr × BinderMeta)} {args : List Core.KExpr},
      e.stripPis n = some (bs, Expr.mkAppN (.const T us) args) →
      ∃ bs' args', args'.length = args.length ∧
        (e.instantiate1 a k).stripPis n = some (bs', Expr.mkAppN (.const T us) args')
  | 0, k, e, a, T, us, _, args, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    have hmk : (Expr.mkAppN (.const T us) args).instantiate1 a k =
        Expr.mkAppN (.const T us) (args.map (fun x => x.instantiate1 a k)) := by
      have go : ∀ (f : Core.KExpr) (xs : List Core.KExpr),
          (Expr.mkAppN f xs).instantiate1 a k =
            Expr.mkAppN (f.instantiate1 a k) (xs.map (fun x => x.instantiate1 a k)) := by
        intro f xs
        induction xs generalizing f with
        | nil => rfl
        | cons x xs ih => simp [Expr.mkAppN, ih (.app f x), Expr.instantiate1]
      exact go (.const T us) args
    exact ⟨[], args.map (fun x => x.instantiate1 a k), List.length_map .., by simp [Expr.stripPis, hmk]⟩
  | n + 1, k, .forallE dom body bm, a, T, us, _, args, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₁, body₁⟩, hst₁, hpair⟩ := h
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    obtain ⟨bs', args', hlen', hst'⟩ := stripPis_instantiate1_mkAppN_const (k := k + 1) (a := a) hst₁
    exact ⟨(dom.instantiate1 a k, bm) :: bs', args', hlen', by simp [Expr.instantiate1, Expr.stripPis, hst']⟩
  | n + 1, _, .bvar _, _, _, _, _, _, h | n + 1, _, .fvar _ _, _, _, _, _, _, h
  | n + 1, _, .sort _, _, _, _, _, _, h | n + 1, _, .const _ _, _, _, _, _, _, h
  | n + 1, _, .app _ _, _, _, _, _, _, h | n + 1, _, .lam _ _ _, _, _, _, _, _, h
  | n + 1, _, .letE _ _ _ _, _, _, _, _, _, h | n + 1, _, .lit _, _, _, _, _, _, h
  | n + 1, _, .proj _ _ _, _, _, _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem ctorTelePw_go {env : Env .anon} {T : Key .anon}
    {cvT : ConstantVal .anon} {caps : IndCaps .anon} {lps : List LevelParam}
    {bsT : List (Core.KExpr × BinderMeta)} {sT : Level} {nArgs : Nat}
    (hfindT : env.find? T = some (.indInfo cvT caps))
    (hlpsT : cvT.levelParams = lps)
    (hstripT : cvT.type.stripPis nArgs = some (bsT, .sort sT)) :
    ∀ (k d : Nat) {e ty : Core.KExpr} {bs : List (Core.KExpr × BinderMeta)}
      {args : List Core.KExpr} {u : Level},
      args.length = nArgs →
      e.stripPis k = some (bs, Expr.mkAppN (.const T (lps.map .param)) args) →
      Infer env .full d e ty →
      Red env d ty (.sort u) →
      Level.zeronessOf u = Level.zeronessOf sT ∧
        ∀ bm ∈ bs, bm.2.pw = Level.zeronessOf sT
  | 0, d, e, ty, bs, args, u, hlen, hst, hinf, hred => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    have hty := infer_const_mkAppN_sort hfindT hlpsT (hlen ▸ hstripT) hinf
    subst hty
    have hu : u = sT := Expr.sort.inj (Red.rigid hred rfl)
    subst hu
    exact ⟨rfl, fun _ hm => nomatch hm⟩
  | k + 1, d, e, ty, bs, args, u, hlen, hst, hinf, hred => by
    cases e with
    | forallE dom body bm =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
      obtain ⟨⟨bs₁, body₁⟩, hst₁, hpair⟩ := hst
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      obtain ⟨s0, u0, bty, v, _, _, hinf_b, hred_b, hpw, rfl⟩ := infer_forallE_inv_mh hinf
      have hu : u = .imax u0 v := Expr.sort.inj (Red.rigid hred rfl)
      subst hu
      obtain ⟨bs', args', hlen', hst'⟩ :=
        stripPis_instantiate1_mkAppN_const (a := .fvar d dom) (k := 0) hst₁
      obtain ⟨hzv, htail⟩ := ctorTelePw_go hfindT hlpsT hstripT k (d + 1) (hlen'.trans hlen)
        hst' hinf_b hred_b
      have hbm : bm.pw = Level.zeronessOf sT := hpw.symm.trans hzv
      -- Note `bs₁` and `bs'` have the exact same `BinderMeta`s!
      have hsameBm : ∀ (m c : Nat) (e₀ : Core.KExpr) (l₁ l₂ : List (Core.KExpr × BinderMeta))
          (r₁ r₂ : Core.KExpr),
          e₀.stripPis m = some (l₁, r₁) →
          (e₀.instantiate1 (.fvar d dom) c).stripPis m = some (l₂, r₂) →
          l₁.map Prod.snd = l₂.map Prod.snd := by
        intro m
        induction m with
        | zero =>
          intro c e₀ l₁ l₂ r₁ r₂ h1 h2
          simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h1 h2
          rw [← h1.1, ← h2.1]
        | succ m ih =>
          intro c e₀ l₁ l₂ r₁ r₂ h1 h2
          cases e₀ with
          | forallE t₀ b₀ m₀ =>
            simp only [Expr.stripPis, Expr.instantiate1, Option.map_eq_some_iff] at h1 h2
            obtain ⟨⟨l₁', r₁'⟩, h1', hp1⟩ := h1
            obtain ⟨⟨l₂', r₂'⟩, h2', hp2⟩ := h2
            simp only [Prod.mk.injEq] at hp1 hp2
            obtain ⟨rfl, rfl⟩ := hp1; obtain ⟨rfl, rfl⟩ := hp2
            simp only [List.map_cons, ih (c + 1) b₀ l₁' l₂' r₁' r₂' h1' h2']
          | _ => simp [Expr.stripPis] at h1
      have hbm_eq := hsameBm k 0 body bs₁ bs' _ _ hst₁ hst'
      refine ⟨hzv, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx₁
      · exact hbm
      · have hmem2 : x.2 ∈ bs'.map Prod.snd := hbm_eq ▸ List.mem_map_of_mem hx₁
        obtain ⟨y, hy, hy2⟩ := List.mem_map.mp hmem2
        rw [← hy2]
        exact htail y hy
    | _ => simp [Expr.stripPis] at hst

/-- Every binder in a checked constructor telescope of a 0-index inductive ending at `.sort sT`
(`LvEq sT resSort`) carries `bm.pw = Level.zeronessOf resSort`. -/
theorem ctorTelePw_of_cvCheck {env : Env .anon} {T : Key .anon}
    {cvT : ConstantVal .anon} {caps : IndCaps .anon} {lps : List LevelParam}
    {bsT cbs : List (Core.KExpr × BinderMeta)} {sT resSort : Level}
    {c cA : ConstantVal .anon} {nP nF : Nat} {args : List Core.KExpr}
    (hfindT : env.find? T = some (.indInfo cvT caps))
    (hlpsT : cvT.levelParams = lps)
    (hstripT : cvT.type.stripPis nP = some (bsT, .sort sT))
    (hlvEq : Core.LvEq sT resSort)
    (hck : ConstantValCheckJ rulesJ env c cA)
    (hlen : args.length = nP)
    (hstripC : cA.type.stripPis (nP + nF) = some (cbs, Expr.mkAppN (.const T (lps.map .param)) args)) :
    ∀ bm ∈ cbs, bm.2.pw = Level.zeronessOf resSort := by
  obtain ⟨ty', hrun, hca⟩ := hck
  obtain ⟨-, -, -, -, -, -, -, -, -, stype, u, hinf, hsort⟩ := hrun
  have hty_eq : cA.type = ty' := by rw [hca]
  rw [hty_eq] at hstripC
  have hpw := (ctorTelePw_go hfindT hlpsT hstripT (nP + nF) 0 hlen hstripC hinf hsort).2
  intro bm hbm
  exact (hpw bm hbm).trans (Core.zeronessOf_congr hlvEq)

/-- Standalone inversion of `KernelModeled::modeled_proj_eligible = 1` on any target store `E`
holding the block `B` (`ms`), returning `nIdx = 0 ∧ nCtors = 1 ∧ 0 < nF ∧ resSort.isNeverZero = true`. -/
theorem modeled_proj_eligible_one_facts {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {pos bnl nP : Nat} {ind : Ixon.Inductive} {ty₀ ty' : Core.KExpr}
    {bs : List (Core.KExpr × BinderMeta)} {s resSort : Level}
    {b₂ : Bytes.Address} {bp₂ : SourceValue F} {h₂ h₂' : Heap F} {cs₂ : List (Call F)}
    (ht : t.check = .ok ())
    (hrec : recordOf E B = some cb) (hmuts : cb.info = .muts ms)
    (hpos_lt : pos < ms.size) (hpos_56 : pos < 72057594037927936)
    (hget : ms[pos]? = some (.indc ind))
    (hbnl_eq : ind.lvls.toNat = bnl) (hbnl_lt : bnl < 4294967296)
    (hnP_eq : ind.params.toNat = nP) (hnP_lt : nP < 72057594037927936)
    (hnIdx_lt : ind.indices.toNat < 72057594037927936)
    (hnCtors_lt : ind.ctors.size < 72057594037927936)
    (hct0_lt : ∀ ct, ind.ctors[0]? = some ct → ct.fields.toNat < 72057594037927936)
    (hread : (exprReader t (fun x => E.blobs.get? x) cb id (blockSelf t B ms)).read ind.typ = .ok ty₀)
    (hlbb : ty₀.looseBVarsBounded 0 = true)
    (hdef : ty₀.allLevelParamsDefined (List.range bnl) = true)
    (hcan : LoadedReads.canonAnn cb (List.range bnl)
      ((Ingress.mutsRootOffset ms.toList pos : Nat) : F) ind.typ ty₀ = some ty')
    (hstrip : ty'.stripPis (nP + ind.indices.toNat) = some (bs, .sort s))
    (hlvEq : Core.LvEq s resSort)
    (hnc : ¬ View.HashedCollision { env := E } [] cs₂) (hbd : Bounded cs₂)
    (hb₂ : Bytes.RepAddressRef Core.addrTy h₂ b₂ bp₂) (hb₂_eq : Core.ixAddr b₂ = B)
    (ev : ObsFn Core.W "KernelModeled::modeled_proj_eligible"
      [bp₂, .field (pos : F)] h₂ (.field 1) h₂' cs₂) :
    ind.indices.toNat = 0 ∧ ind.ctors.size = 1 ∧
      (∃ ct, ind.ctors[0]? = some ct ∧ 0 < ct.fields.toNat) ∧
      resSort.isNeverZero = true := by
  have hpos_val : ZMod.val (pos : F) = pos :=
    ZMod.val_natCast_of_lt (Nat.lt_trans hpos_56 (by decide))
  -- Build `hiprj` giving `TmExact (Core.keyOf t) 0 (fun _ => default) h₁ 0 ty' xty`
  have hiprj : ∀ (ptr : SourceValue F) (h₁ : Heap F) (cs₁ : List (Call F)),
      (∀ cl ∈ cs₁, cl ∈ cs₂) →
      ObsFn Core.W "Ingress::get_ci_iprj" [bp₂, .field (pos : F)] h₂ ptr h₁ cs₁ →
      ∃ (xty xu xmb xi : SourceValue F),
        loadValue h₁ ptr = .ok (.construct Core.kciEnum "Induct"
          [.field (bnl : F), xty, .field (nP : F), .field (ind.indices.toNat : F),
            .field (ind.ctors.size : F), xu, xmb, xi]) ∧
        Decl.TmExact (Core.keyOf t) 0 (fun _ => default) h₁ 0 ty' xty := by
    intro ptr h₁ cs₁ hsub₁ ev₁
    have hnc₁ : ¬ View.HashedCollision { env := E } [] cs₁ := fun h => hnc (Core.collision_mono hsub₁ h)
    have hbd₁ : Bounded cs₁ := RomBound.bounded_mono hbd hsub₁
    obtain ⟨-, -, blkBytes, cb', ms', ind', blobs, v, hhB, haB, hexB, -, hcb', hms', hhp, hld,
      hraw, tree, plan, built, planned, hlev⟩ :=
      Ingress.get_ci_iprj_origin_spec hbd₁ hb₂ ev₁
    obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrec
    rw [← hb₂_eq] at hgetB
    have hbB := Core.load_escape hgetB hnc₁ blkBytes hhB haB
    have hcb_eq : cb' = cb := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
    subst cb'
    have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmuts)
    subst ms'
    rw [hpos_val, Array.getElem?_toList] at hms'
    have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans hget))
    subst ind'
    obtain ⟨-, -, -, -, -, tyPtr, blkPtr, _, -, -, rfl, rty⟩ := hraw
    have hagree := LoadedReads.blobReadAgreement_of_noCollision hnc₁ hhp t
    have hselfk : ∀ i x m k, (Ingress.blockRecurAddrs B ms.toList)[i]? = some x →
        blockSelf t B ms i = some m → m = .ok k → k = Core.keyOf t x := by
      intro i x m k hx hs hmk
      unfold blockSelf at hs
      cases hm : ms[i]? with
      | none => rw [hm] at hs; cases hs
      | some mi =>
        rw [hm] at hs; injection hs with hm'; subst hm'; injection hmk with hk'; subst hk'
        have hx' := LoadedReads.blockRecurAddrs_get hx
        obtain ⟨m', hm', hxm⟩ := hx'
        have heq := Option.some.inj (hm.symm.trans hm')
        subst heq; rw [hxm]; rfl
    have hread' : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t (fun x => E.blobs.get? x))
        cb (Ix.Kernel.Reader.recParam (List.range bnl)) (blockSelf t B ms)).read ind.typ = .ok ty₀ := by
      change (exprReader t (fun x => E.blobs.get? x) cb (Ix.Kernel.Reader.recParam (List.range bnl))
        (blockSelf t B ms)).read ind.typ = .ok ty₀
      rw [Assembly.recParam_range]
      exact hread
    rw [hb₂_eq] at rty
    rw [hpos_val] at planned
    obtain ⟨ty'', _, htmEx, htrace⟩ :=
      rty.toTmCExactTrace_of_blobAgreement (κ := Core.keyOf t) (ps := List.range bnl)
        (by simp) (by simpa using hbnl_lt) (LoadedReads.readCtx_keyAt_inv ht _)
        hselfk hagree hread' hlbb hdef
    obtain ⟨_, tyPtr_lev, _, hlev_eq, hlev_bl⟩ := hlev
    simp only [Core.kciEnum, Value.construct.injEq, List.cons.injEq] at hlev_eq
    have hty_lev_eq : tyPtr_lev = tyPtr := hlev_eq.2.2.2.1.symm
    subst tyPtr_lev
    have hap := htrace plan hlev_bl []
    rw [List.append_nil] at hap
    have hcan'' : LoadedReads.canonAnn cb (List.range bnl)
        ((Ingress.mutsRootOffset ms.toList pos : Nat) : F) ind.typ ty₀ = some ty'' := by
      unfold LoadedReads.canonAnn
      rw [LoadedReads.canonTree_eq built, planned]
      show (Ingress.applyBinderTrace (fun level => Core.bmeta (Ingress.invPosLevel (List.range bnl) level))
        ty₀ plan).map Prod.fst = some ty''
      rw [hap]; rfl
    have hty_eq : ty'' = ty' := Option.some.inj (hcan''.symm.trans hcan)
    rw [hty_eq] at htmEx
    rw [FamilyRecon.posOf_range_eq bnl ty'] at htmEx
    rw [hbnl_eq, hnP_eq, hpos_val] at hld
    exact ⟨tyPtr, Ingress.repBoolField ind.isUnsafe, blkPtr, .field (pos : F), hld, htmEx 0 (fun _ => default)⟩
  -- For `hcprj`, branch on whether `ind.ctors[0]?` exists; if `none`, `modeled_proj_eligible = 1`
  -- would require `ind.ctors.size = 1`, contradiction!
  cases hct0 : ind.ctors[0]? with
  | none =>
    have hsz0 : ind.ctors.size = 0 := by
      by_contra hne
      have hlt : 0 < ind.ctors.size := by omega
      rw [Array.getElem?_eq_getElem hlt] at hct0; cases hct0
    have hcprj_vac : ∀ (ptr : SourceValue F) (h₀ h₁ : Heap F) (cs₁ : List (Call F)),
        Heap.Extends h₂ h₀ → (∀ cl ∈ cs₁, cl ∈ cs₂) →
        ObsFn Core.W "Ingress::get_ci_cprj" [bp₂, .field (pos : F), .field 0] h₀ ptr h₁ cs₁ →
        ∃ (xcty xcb xci xcc xu : SourceValue F),
          loadValue h₁ ptr = .ok (.construct Core.kciEnum "Ctor"
            [.field (0 : F), xcty, xcb, xci, xcc, .field (0 : F), .field (0 : F), xu]) := by
      intro ptr h₀ h₁ cs₁ hext hsub₁ ev₁
      have hnc₁ : ¬ View.HashedCollision { env := E } [] cs₁ := fun h => hnc (Core.collision_mono hsub₁ h)
      have hbd₁ : Bounded cs₁ := RomBound.bounded_mono hbd hsub₁
      obtain ⟨-, -, -, blkBytes, cb', ms', ind', ct', _, _, hhB, haB, hexB, -, hcb', hms', hct', -⟩ :=
        Ingress.get_ci_cprj_spec hbd₁ (Bytes.repAddressRef_heapMono₂ Core.addrTy hext hb₂) ev₁
      obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrec
      rw [← hb₂_eq] at hgetB
      have hbB := Core.load_escape hgetB hnc₁ blkBytes hhB haB
      have hcb_eq : cb' = cb := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
      subst hcb_eq
      have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmuts)
      subst hms_eq
      rw [hpos_val, Array.getElem?_toList] at hms'
      have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans hget))
      subst hind_eq
      rw [ZMod.val_zero, Array.getElem?_toList, hct0] at hct'
      cases hct'
    obtain ⟨_, hnc1, -⟩ := Decl.modeled_proj_eligible_one_spec hbnl_lt hnP_lt hnIdx_lt hnCtors_lt
      (by decide : (0 : Nat) < 72057594037927936) hbd hb₂ hiprj hcprj_vac ev
    omega
  | some ct =>
    have hct_lt := hct0_lt ct hct0
    have hcprj : ∀ (ptr : SourceValue F) (h₀ h₁ : Heap F) (cs₁ : List (Call F)),
        Heap.Extends h₂ h₀ → (∀ cl ∈ cs₁, cl ∈ cs₂) →
        ObsFn Core.W "Ingress::get_ci_cprj" [bp₂, .field (pos : F), .field 0] h₀ ptr h₁ cs₁ →
        ∃ (xcty xcb xci xcc xu : SourceValue F),
          loadValue h₁ ptr = .ok (.construct Core.kciEnum "Ctor"
            [.field (ct.lvls.toNat : F), xcty, xcb, xci, xcc,
              .field (ct.params.toNat : F), .field (ct.fields.toNat : F), xu]) := by
      intro ptr h₀ h₁ cs₁ hext hsub₁ ev₁
      have hnc₁ : ¬ View.HashedCollision { env := E } [] cs₁ := fun h => hnc (Core.collision_mono hsub₁ h)
      have hbd₁ : Bounded cs₁ := RomBound.bounded_mono hbd hsub₁
      obtain ⟨-, -, -, blkBytes, cb', ms', ind', ct', _, v, hhB, haB, hexB, -, hcb', hms', hct',
        -, hld, hraw⟩ :=
        Ingress.get_ci_cprj_spec hbd₁ (Bytes.repAddressRef_heapMono₂ Core.addrTy hext hb₂) ev₁
      obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrec
      rw [← hb₂_eq] at hgetB
      have hbB := Core.load_escape hgetB hnc₁ blkBytes hhB haB
      have hcb_eq : cb' = cb := by rw [hbB, hdecB] at hexB; exact (Except.ok.inj hexB).symm
      subst cb'
      have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'.symm.trans hmuts)
      subst ms'
      rw [hpos_val, Array.getElem?_toList] at hms'
      have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms'.symm.trans hget))
      subst ind'
      rw [ZMod.val_zero, Array.getElem?_toList] at hct'
      have hct_eq : ct' = ct := Option.some.inj (hct'.symm.trans hct0)
      subst ct'
      obtain ⟨-, -, -, -, -, ctyPtr, cblkPtr, _, -, -, rfl, -⟩ := hraw
      rw [hpos_val] at hld
      exact ⟨ctyPtr, cblkPtr, .field (pos : F), .field (ct.cidx.toNat : F),
        Ingress.repBoolField ct.isUnsafe, hld⟩
    obtain ⟨hnIdx0, hnc1, hnfPos, ⟨bs', s', hst', hnz'⟩, -⟩ :=
      Decl.modeled_proj_eligible_one_spec hbnl_lt hnP_lt hnIdx_lt hnCtors_lt hct_lt
        hbd hb₂ hiprj hcprj ev
    rw [hnIdx0, Nat.add_zero] at hstrip
    rw [hstrip] at hst'
    injection hst' with hp
    injection hp with _ hs_eq
    have hsEq : s = s' := Expr.sort.inj hs_eq
    subst hsEq
    have hres_nz : resSort.isNeverZero = true :=
      (Decl.isNeverZero_iff_eval_ne_zero resSort).mpr fun φ => by
        rw [← hlvEq φ]; exact hnz' φ
    exact ⟨hnIdx0, hnc1, ⟨ct, rfl, hnfPos⟩, hres_nz⟩

/-! ## Section 3: Hygiene, route, `constsResolve`, and `FvarAtHasType` helpers -/

/-- A key whose address has no role binding is not `.role r` for any role `r`. -/
theorem keyOf_ne_role_of_no_role {t : Ix.Kernel.RoleTable} (htwf : t.wf = true)
    {a : _root_.Address} (hnr : ∀ ro : Ix.Kernel.Role, t.addressOf? ro ≠ some a)
    (r : Ix.Kernel.Role) : Core.keyOf t a ≠ .role r := by
  intro h
  exact hnr r (Core.addressOf_of_keyOf htwf h)

/-- `ModeledRouteAt calls B` + a checked first member of the inductive block implies
`Route.blockRoute Ec B = some true` under `StepStore`. -/
theorem blockRoute_true_of_modeledRouteAt {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E₀ Ec : Ixon.Env} {bAddr B : _root_.Address} {ms : Array Ixon.MutConst} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hst : StepStore calls t E₀ Ec)
    (hcov : Ingress.CanonicalHashCoverage Ec calls)
    (hinds : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    (hchk : Claim.MemberCheckedLimAt calls bAddr t B ms 0 lim)
    (hmod : ModeledRouteAt calls B) :
    Route.blockRoute Ec B = some true := by
  obtain ⟨bp, r, h, h', cs, b, ev, hsub, hb, hB⟩ := Claim.MemberCheckedLimAt.dispatch hS hinds hchk
  have g₁ := (hst.good Ix.Kernel.Env.empty lim).sub hsub
  have ha := Route.block_is_modeled_agrees (E := Ec) g₁.1 g₁.2 hb ev
  obtain ⟨v, hv⟩ := ha.known (canonicalHashCoverage_sub hsub hcov)
  have hr := ha.value v hv
  rw [hB] at hv
  cases v with
  | true => exact hv
  | false =>
    rw [Route.bit_false] at hr
    subst hr
    exact (hmod bp (.field 0) h h' cs b ev hsub hb hB rfl).elim

/-- `Route.blockRoute E B = some true` immediately implies `ModeledAt E B` (`¬ NativeAt E B`). -/
theorem modeledAt_of_blockRoute_true {E : Ixon.Env} {B : _root_.Address}
    (hroute : Route.blockRoute E B = some true) : ModeledAt E B := by
  intro hnat
  obtain ⟨bp, h, h', cs, b, ev, hnc, hbd, hb, hB⟩ := hnat
  have ha := Route.block_is_modeled_agrees (E := E) hnc hbd hb ev
  have hr := ha.value true (by rw [hB]; exact hroute)
  rw [Route.bit_true] at hr
  exact one_ne_zero (Value.field.inj hr).symm

/-- A 1-member modeled block (`Route.blockRoute E B = some true`, checked member 0) cannot have a
sole 0-field constructor when `nIdx = 0`. -/
theorem modeledBlock_unitFree_of_route {calls : List (Call F)} {t : Ix.Kernel.RoleTable}
    {E : Ixon.Env} {lim : Option Nat} {bAddr B : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst}
    (hgood : Core.Good ⟨E, Ix.Kernel.Env.empty, t, lim⟩ calls)
    (hrec : recordOf E B = some cb) (hmuts : cb.info = .muts ms)
    (hmem0 : ∀ ind, ms = #[.indc ind] →
      recordOf E (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind)))
    (hroute : Route.blockRoute E B = some true)
    (hchk : ∀ k < ms.size, Claim.MemberCheckedLimAt calls bAddr t B ms k lim) :
    ∀ ind, ms = #[.indc ind] → ind.indices.toNat = 0 → ind.ctors.size = 1 →
      ∀ ct, ind.ctors[0]? = some ct → ct.fields.toNat ≠ 0 := by
  intro ind hms hni hnc1 ct hct hnf0
  have hmod : ModeledAt E B := modeledAt_of_blockRoute_true hroute
  have hchk0 : Claim.MemberCheckedLimAt calls bAddr t B #[.indc ind] 0 lim := by
    have h0 := hchk 0 (by rw [hms]; simp)
    rwa [hms] at h0
  obtain ⟨ct', T, Bd, hct', hnp_eq, htree, hpeel, hhd, hargs_len, hatoms⟩ :=
    modeledCtor_trees hgood hrec (hms ▸ hmuts) (hmem0 ind hms) hmod hchk0 0 (by omega)
  have hct_eq : ct' = ct := Option.some.inj (hct'.symm.trans hct)
  subst ct'
  rw [hnf0, Nat.add_zero] at hpeel
  rw [hni, Nat.add_zero] at hargs_len
  have hall_atoms : ∀ X ∈ Bd.args, X = .atom := by
    intro X hX
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hX
    have hk' : k < ct.params.toNat := by omega
    have ha := hatoms k hk'
    rw [List.getElem?_eq_getElem hk] at ha
    exact Option.some.inj (hget ▸ ha)
  have hca := ctorAnswer_spine_atoms (isInd := Route.isIndAt E) htree hpeel hhd hall_atoms
  have hct_list : ind.ctors.toList = [ct] := by
    cases hl : ind.ctors.toList with
    | nil =>
      have : ind.ctors.size = 0 := by rw [← Array.length_toList, hl]; rfl
      omega
    | cons c0 rest =>
      cases rest with
      | nil =>
        have h0 : ind.ctors[0]? = some c0 := by rw [← Array.getElem?_toList, hl]; rfl
        rw [Option.some.inj (h0.symm.trans hct)]
      | cons _ _ =>
        have : ind.ctors.size ≥ 2 := by rw [← Array.length_toList, hl]; simp
        omega
  have hbr := blockRoute_one hrec (hms ▸ hmuts) hct_list
  rw [hca] at hbr
  have hfalse : Route.blockRoute E B = some false := hbr
  rw [hroute] at hfalse
  cases hfalse

/-- Stripping `nI` binders from `uInstPisWith vs e` when `e.stripPis (vs.length + nI) = some (bs, .sort s)`
lands at `.sort s`. -/
theorem stripPis_uInstPisWith_sort :
    ∀ {vs : List Core.KExpr} {nI : Nat} {e inst : Core.KExpr}
      {bs : List (Core.KExpr × BinderMeta)} {s : Level},
      e.stripPis (vs.length + nI) = some (bs, .sort s) →
      Ix.Kernel.Model.Uniform.uInstPisWith vs e = some inst →
      ∃ ibs, inst.stripPis nI = some (ibs, .sort s)
  | [], nI, e, inst, bs, s, hst, hu => by
    simp only [Ix.Kernel.Model.Uniform.uInstPisWith, Option.some.injEq] at hu
    subst hu
    exact ⟨bs, by simpa using hst⟩
  | v :: vs, nI, .forallE dom body bm, inst, bs, s, hst, hu => by
    simp only [List.length_cons, Nat.succ_add, Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs₁, body₁⟩, hst₁, hpair⟩ := hst
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    obtain ⟨bs', hst'⟩ := stripPis_instantiate1_sort_mh (a := v) (k := 0) hst₁
    exact stripPis_uInstPisWith_sort hst' hu
  | _ :: _, _, .bvar _, _, _, _, hst, _ | _ :: _, _, .fvar _ _, _, _, _, hst, _
  | _ :: _, _, .sort _, _, _, _, hst, _ | _ :: _, _, .const _ _, _, _, _, hst, _
  | _ :: _, _, .app _ _, _, _, _, hst, _ | _ :: _, _, .lam _ _ _, _, _, _, hst, _
  | _ :: _, _, .letE _ _ _ _, _, _, _, hst, _ | _ :: _, _, .lit _, _, _, _, hst, _
  | _ :: _, _, .proj _ _ _, _, _, _, hst, _ => by
    simp only [List.length_cons, Nat.succ_add, Expr.stripPis] at hst
    cases hst

/-- Every occurrence of `.fvar idx ty` in `e` (outside leaf type annotations) carries `ty = ty₀`. -/
def FvarAtHasType (idx : Nat) (ty₀ : Core.KExpr) : Core.KExpr → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar i ty => i = idx → ty = ty₀
  | .app f a => FvarAtHasType idx ty₀ f ∧ FvarAtHasType idx ty₀ a
  | .lam t b _ | .forallE t b _ => FvarAtHasType idx ty₀ t ∧ FvarAtHasType idx ty₀ b
  | .letE t v b _ => FvarAtHasType idx ty₀ t ∧ FvarAtHasType idx ty₀ v ∧ FvarAtHasType idx ty₀ b
  | .proj _ _ e => FvarAtHasType idx ty₀ e

private theorem fvarAtHasType_of_fvarsBelow {idx n : Nat} {ty₀ : Core.KExpr} (hlt : n ≤ idx) :
    ∀ {e : Core.KExpr}, e.fvarsBelow n → FvarAtHasType idx ty₀ e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar i _, hi => fun h => by simp [Expr.fvarsBelow] at hi; omega
  | .app f a, ⟨hf, ha⟩ => ⟨fvarAtHasType_of_fvarsBelow hlt hf, fvarAtHasType_of_fvarsBelow hlt ha⟩
  | .lam t b _, ⟨ht, hb⟩ | .forallE t b _, ⟨ht, hb⟩ =>
    ⟨fvarAtHasType_of_fvarsBelow hlt ht, fvarAtHasType_of_fvarsBelow hlt hb⟩
  | .letE t v b _, ⟨ht, hv, hb⟩ =>
    ⟨fvarAtHasType_of_fvarsBelow hlt ht, fvarAtHasType_of_fvarsBelow hlt hv,
      fvarAtHasType_of_fvarsBelow hlt hb⟩
  | .proj _ _ e, he => fvarAtHasType_of_fvarsBelow hlt (e := e) he

private theorem fvarAtHasType_instantiate1 {idx : Nat} {ty₀ v : Core.KExpr}
    (hv : FvarAtHasType idx ty₀ v) :
    ∀ {e : Core.KExpr} (k : Nat), FvarAtHasType idx ty₀ e →
      FvarAtHasType idx ty₀ (e.instantiate1 v k)
  | .bvar i, k, _ => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> trivial
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, k, ⟨hf, ha⟩ =>
    ⟨fvarAtHasType_instantiate1 hv k hf, fvarAtHasType_instantiate1 hv k ha⟩
  | .lam t b _, k, ⟨ht, hb⟩ | .forallE t b _, k, ⟨ht, hb⟩ =>
    ⟨fvarAtHasType_instantiate1 hv k ht, fvarAtHasType_instantiate1 hv (k + 1) hb⟩
  | .letE t val b _, k, ⟨ht, hval, hb⟩ =>
    ⟨fvarAtHasType_instantiate1 hv k ht, fvarAtHasType_instantiate1 hv k hval,
      fvarAtHasType_instantiate1 hv (k + 1) hb⟩
  | .proj _ _ e, k, he => fvarAtHasType_instantiate1 hv (e := e) k he

private theorem fvarAtHasType_uReplaceFVars_go {idx hi : Nat} {ty₀ : Core.KExpr}
    {f : Nat → Option Core.KExpr}
    (hf : ∀ i v, f i = some v → FvarAtHasType idx ty₀ v)
    (htot : ∀ i < hi, (f i).isSome = true) :
    ∀ {e : Core.KExpr}, e.fvarsBelow hi →
      FvarAtHasType idx ty₀ (Ix.Kernel.Model.Uniform.uReplaceFVars f e)
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar i _, hi_i => by
    simp only [Ix.Kernel.Model.Uniform.uReplaceFVars]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (htot i hi_i)
    rw [hv]
    exact hf i v hv
  | .app a b, ⟨ha, hb⟩ =>
    ⟨fvarAtHasType_uReplaceFVars_go hf htot ha, fvarAtHasType_uReplaceFVars_go hf htot hb⟩
  | .lam t b _, ⟨ht, hb⟩ | .forallE t b _, ⟨ht, hb⟩ =>
    ⟨fvarAtHasType_uReplaceFVars_go hf htot ht, fvarAtHasType_uReplaceFVars_go hf htot hb⟩
  | .letE t v b _, ⟨ht, hv, hb⟩ =>
    ⟨fvarAtHasType_uReplaceFVars_go hf htot ht, fvarAtHasType_uReplaceFVars_go hf htot hv,
      fvarAtHasType_uReplaceFVars_go hf htot hb⟩
  | .proj _ _ e, he => fvarAtHasType_uReplaceFVars_go hf htot (e := e) he

private theorem fvarsBelow_instantiate1_mh {n : Nat} {v : Core.KExpr} (hv : v.fvarsBelow n) :
    ∀ {e : Core.KExpr} (k : Nat), e.fvarsBelow n → (e.instantiate1 v k).fvarsBelow n
  | .bvar i, k, _ => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> trivial
  | .fvar _ _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => h
  | .app f a, k, ⟨hf, ha⟩ => ⟨fvarsBelow_instantiate1_mh hv k hf, fvarsBelow_instantiate1_mh hv k ha⟩
  | .lam t b _, k, ⟨ht, hb⟩ | .forallE t b _, k, ⟨ht, hb⟩ =>
    ⟨fvarsBelow_instantiate1_mh hv k ht, fvarsBelow_instantiate1_mh hv (k + 1) hb⟩
  | .letE t val b _, k, ⟨ht, hval, hb⟩ =>
    ⟨fvarsBelow_instantiate1_mh hv k ht, fvarsBelow_instantiate1_mh hv k hval,
      fvarsBelow_instantiate1_mh hv (k + 1) hb⟩
  | .proj _ _ e, k, he => fvarsBelow_instantiate1_mh hv (e := e) k he

private theorem fvarsBelow_uInstPisWith_mh {n : Nat} :
    ∀ {vs : List Core.KExpr} {e r : Core.KExpr},
      (∀ v ∈ vs, v.fvarsBelow n) → e.fvarsBelow n →
      Ix.Kernel.Model.Uniform.uInstPisWith vs e = some r → r.fvarsBelow n
  | [], _, _, _, he, hu => by
    simp only [Ix.Kernel.Model.Uniform.uInstPisWith, Option.some.injEq] at hu; subst hu; exact he
  | v :: vs, .forallE _ body _, _, hvs, he, hu =>
    fvarsBelow_uInstPisWith_mh (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
      (fvarsBelow_instantiate1_mh (hvs v List.mem_cons_self) 0 he.2) hu
  | _ :: _, .bvar _, _, _, _, hu | _ :: _, .fvar _ _, _, _, _, hu | _ :: _, .sort _, _, _, _, hu
  | _ :: _, .const _ _, _, _, _, hu | _ :: _, .app _ _, _, _, _, hu | _ :: _, .lam _ _ _, _, _, _, hu
  | _ :: _, .letE _ _ _ _, _, _, _, hu | _ :: _, .lit _, _, _, _, hu | _ :: _, .proj _ _ _, _, _, _, hu => by
    simp [Ix.Kernel.Model.Uniform.uInstPisWith] at hu

private theorem fvarsBelow_uReplaceApps_mh {f : Key .anon → List Level → Option Core.KExpr}
    {b n hi : Nat} (hf : ∀ c us r, f c us = some r → r.fvarsBelow hi) :
    ∀ {e : Core.KExpr}, e.fvarsBelow hi →
      (Ix.Kernel.Model.Uniform.uReplaceApps f b n e).fvarsBelow hi
  | .bvar _, _ | .sort _, _ | .lit _, _ => trivial
  | .fvar _ _, h => h
  | .const c us, _ => by
    simp only [Ix.Kernel.Model.Uniform.uReplaceApps]
    cases hu : Ix.Kernel.Model.Uniform.uAppHole? f b n (.const c us) with
    | none => trivial
    | some r =>
      simp only [Ix.Kernel.Model.Uniform.uAppHole?] at hu
      cases hp : Ix.Kernel.Model.Uniform.uPhApp? b (.const c us) n with
      | none => rw [hp] at hu; cases hu
      | some p => rw [hp] at hu; exact hf p.1 p.2 r hu
  | .app a x, ⟨ha, hx⟩ => by
    simp only [Ix.Kernel.Model.Uniform.uReplaceApps]
    cases hu : Ix.Kernel.Model.Uniform.uAppHole? f b n (.app a x) with
    | none => exact ⟨fvarsBelow_uReplaceApps_mh hf ha, fvarsBelow_uReplaceApps_mh hf hx⟩
    | some r =>
      simp only [Ix.Kernel.Model.Uniform.uAppHole?] at hu
      cases hp : Ix.Kernel.Model.Uniform.uPhApp? b (.app a x) n with
      | none => rw [hp] at hu; cases hu
      | some p => rw [hp] at hu; exact hf p.1 p.2 r hu
  | .lam t body _, ⟨ht, hb⟩ | .forallE t body _, ⟨ht, hb⟩ =>
    ⟨fvarsBelow_uReplaceApps_mh hf ht, fvarsBelow_uReplaceApps_mh hf hb⟩
  | .letE t v body _, ⟨ht, hv, hb⟩ =>
    ⟨fvarsBelow_uReplaceApps_mh hf ht, fvarsBelow_uReplaceApps_mh hf hv,
      fvarsBelow_uReplaceApps_mh hf hb⟩
  | .proj _ _ e, he => fvarsBelow_uReplaceApps_mh hf (e := e) he

private theorem fvarsBelow_openPisAtFvars_mh :
    ∀ {n d : Nat} {e : Core.KExpr} {fvs : List Core.KExpr} {rest : Core.KExpr},
      e.fvarsBelow d → openPisAtFvars n e d = some (fvs, rest) →
      (∀ fv ∈ fvs, fv.fvarsBelow (d + n)) ∧ rest.fvarsBelow (d + n)
  | 0, _, _, _, _, he, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    exact ⟨(fun _ h => nomatch h), by simpa using he⟩
  | n + 1, d, .forallE dom body _, _, _, he, hop => by
    simp only [openPisAtFvars] at hop
    cases hop' : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hop'] at hop; cases hop
    | some p =>
      rw [hop'] at hop
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨rfl, rfl⟩ := hop
      have hbody_le : (body.instantiate1 (.fvar d dom)).fvarsBelow (d + 1) :=
        fvarsBelow_instantiate1_mh (v := .fvar d dom) (show d < d + 1 by omega) 0
          (Expr.fvarsBelow_mono (by omega) he.2)
      obtain ⟨hfvs, hrest⟩ := fvarsBelow_openPisAtFvars_mh hbody_le hop'
      have heq : d + 1 + n = d + (n + 1) := by omega
      refine ⟨fun fv hfv => ?_, heq ▸ hrest⟩
      rcases List.mem_cons.mp hfv with rfl | hm
      · show d < d + (n + 1); omega
      · exact heq ▸ hfvs fv hm
  | _ + 1, _, .bvar _, _, _, _, hop | _ + 1, _, .fvar _ _, _, _, _, hop
  | _ + 1, _, .sort _, _, _, _, hop | _ + 1, _, .const _ _, _, _, _, hop
  | _ + 1, _, .app _ _, _, _, _, hop | _ + 1, _, .lam _ _ _, _, _, _, hop
  | _ + 1, _, .letE _ _ _ _, _, _, _, hop | _ + 1, _, .lit _, _, _, _, hop
  | _ + 1, _, .proj _ _ _, _, _, _, hop => by
    simp [openPisAtFvars] at hop

private theorem fvarAtHasType_openPisAtFvars {idx : Nat} {ty₀ : Core.KExpr} :
    ∀ {n d : Nat} {e : Core.KExpr} {fvs : List Core.KExpr} {rest : Core.KExpr},
      idx < d → FvarAtHasType idx ty₀ e →
      openPisAtFvars n e d = some (fvs, rest) →
      FvarAtHasType idx ty₀ rest
  | 0, _, _, _, _, _, he, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    rw [← hop.2]; exact he
  | n + 1, d, .forallE dom body _, _, _, hlt, ⟨_, hbody⟩, hop => by
    simp only [openPisAtFvars] at hop
    cases hop' : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hop'] at hop; cases hop
    | some p =>
      rw [hop'] at hop
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      rw [← hop.2]
      exact fvarAtHasType_openPisAtFvars (by omega)
        (fvarAtHasType_instantiate1 (v := .fvar d dom) (fun h => by omega) 0 hbody) hop'
  | _ + 1, _, .bvar _, _, _, _, _, hop | _ + 1, _, .fvar _ _, _, _, _, _, hop
  | _ + 1, _, .sort _, _, _, _, _, hop | _ + 1, _, .const _ _, _, _, _, _, hop
  | _ + 1, _, .app _ _, _, _, _, _, hop | _ + 1, _, .lam _ _ _, _, _, _, _, hop
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, hop | _ + 1, _, .lit _, _, _, _, _, hop
  | _ + 1, _, .proj _ _ _, _, _, _, _, hop => by
    simp [openPisAtFvars] at hop

private theorem fvarAtHasType_mkAppN_head {idx : Nat} {ty₀ hty : Core.KExpr} :
    ∀ {args : List Core.KExpr},
      FvarAtHasType idx ty₀ (Expr.mkAppN (.fvar idx hty) args) → hty = ty₀
  | [], h => h rfl
  | a :: rest, h => by
    have hfn : ∀ {f : Core.KExpr} {xs : List Core.KExpr},
        FvarAtHasType idx ty₀ (Expr.mkAppN f xs) → FvarAtHasType idx ty₀ f := by
      intro f xs
      induction xs generalizing f with
      | nil => exact id
      | cons x xs ih => intro h'; exact (ih h').1
    exact (hfn h) rfl

/-- In `openedCur` produced by `uNestCrest memberNames us fvsP holes0 cty` (for closed `cty`,
`fvsP` with `fvarsBelow nP`, `holes0` with `holes0[m] = .fvar (nP + m) instM` and
`instM.fvarsBelow nP`), after `openPisAtFvars nF openedCur (nP + k) = some (fvsAbs, restAbs)`,
if `restAbs = mkAppN (.fvar (nP + mIdx) hty) resArgs`, then `hty = instM`. -/
theorem restAbs_hty_eq_instM {memberNames : List (Key .anon)} {us : List Level}
    {nP nF mIdx : Nat} {fvsP holes0 : List Core.KExpr} {cty openedCur instM : Core.KExpr}
    {fvsAbs resArgs : List Core.KExpr} {restAbs hty : Core.KExpr}
    (hm_lt : mIdx < memberNames.length)
    (hfvsP_len : fvsP.length = nP)
    (hfvsP_fb : ∀ fv ∈ fvsP, fv.fvarsBelow nP)
    (hholes_len : holes0.length = memberNames.length)
    (hholes_sh : ∀ m < memberNames.length, ∃ inst,
      holes0[m]? = some (.fvar (nP + m) inst) ∧ inst.fvarsBelow nP)
    (hhole_m : holes0[mIdx]? = some (.fvar (nP + mIdx) instM))
    (hcty_fv : cty.hasFvar = false)
    (hcrest : Ix.Kernel.Model.Uniform.uNestCrest memberNames us fvsP holes0 cty = some openedCur)
    (hop : openPisAtFvars nF openedCur (nP + memberNames.length) = some (fvsAbs, restAbs))
    (hrest : restAbs = Expr.mkAppN (.fvar (nP + mIdx) hty) resArgs) :
    hty = instM := by
  simp only [Ix.Kernel.Model.Uniform.uNestCrest, Ix.Kernel.Model.Uniform.uNestCanonCrest,
    hfvsP_len, Option.map_eq_some_iff] at hcrest
  obtain ⟨canon, ⟨peeled, hpeeled, rfl⟩, rfl⟩ := hcrest
  have hpeeled_fb : peeled.fvarsBelow (nP + memberNames.length) :=
    fvarsBelow_uInstPisWith_mh
      (fun v hv => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
        have hi' := List.mem_range.mp hi
        show i < nP + memberNames.length; omega)
      (Expr.fvarsBelow_mono (by omega) (Ix.Kernel.Expr.WScoped.of_not_hasFvar (d := 0) hcty_fv).fvarsBelow) hpeeled
  have hcanon_fb : (Ix.Kernel.Model.Uniform.uReplaceApps
      (Ix.Kernel.Model.Uniform.uNestCanonSub memberNames us nP) 0 nP peeled).fvarsBelow
      (nP + memberNames.length) := by
    refine fvarsBelow_uReplaceApps_mh (fun c vs r hr => ?_) hpeeled_fb
    simp only [Ix.Kernel.Model.Uniform.uNestCanonSub] at hr
    split at hr
    · cases hidx : memberNames.findIdx? (fun x => x == c) with
      | none => rw [hidx] at hr; cases hr
      | some idx =>
        rw [hidx] at hr
        simp only [Option.map_some, Option.some.injEq] at hr
        subst hr
        have hlt : idx < memberNames.length := (List.findIdx?_eq_some_iff_getElem.mp hidx).1
        show nP + idx < nP + memberNames.length; omega
    · cases hr
  have hmap_ht : ∀ i v, Ix.Kernel.Model.Uniform.uNestKeyMap fvsP holes0 i = some v →
      FvarAtHasType (nP + mIdx) instM v := by
    intro i v hv
    simp only [Ix.Kernel.Model.Uniform.uNestKeyMap, hfvsP_len] at hv
    split at hv
    · exact fvarAtHasType_of_fvarsBelow (by omega) (hfvsP_fb v (List.mem_of_getElem? hv))
    · rename_i hge
      have hi_lt : i - nP < memberNames.length := by
        have := (List.getElem?_eq_some_iff.mp hv).1; omega
      obtain ⟨inst, hhi, _⟩ := hholes_sh (i - nP) hi_lt
      rw [hhi] at hv; injection hv with hv'; subst hv'
      intro heq
      have hmi : i - nP = mIdx := by omega
      rw [hmi] at hhi
      have hpair := Option.some.inj (hhi.symm.trans hhole_m)
      exact (Expr.fvar.inj hpair).2
  have hmap_tot : ∀ i < nP + memberNames.length,
      (Ix.Kernel.Model.Uniform.uNestKeyMap fvsP holes0 i).isSome = true := by
    intro i hi
    simp only [Ix.Kernel.Model.Uniform.uNestKeyMap, hfvsP_len]
    split
    · next hlt => rw [List.getElem?_eq_getElem (by omega)]; rfl
    · next hge => rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hcur_ht := fvarAtHasType_uReplaceFVars_go hmap_ht hmap_tot hcanon_fb
  have hrest_ht := fvarAtHasType_openPisAtFvars (by omega) hcur_ht hop
  rw [hrest] at hrest_ht
  exact fvarAtHasType_mkAppN_head hrest_ht

/-! ## Section 4: Projection-table list construction & full block preparation -/

private theorem repList_mem_mh {en : String} {α : Type _} {R : Heap F → α → SourceValue F → Prop}
    {h : Heap F} {l : List α} {p : SourceValue F}
    (hr : Aiur.Library.List.RepList en R h l p) {a : α} (ha : a ∈ l) :
    ∃ v, R h a v := by
  induction hr with
  | nil _ => cases ha
  | cons _ hhd _ ih =>
    rcases List.mem_cons.mp ha with rfl | htl
    · exact ⟨_, hhd⟩
    · exact ih htl

/-- Build the projection tables for all eligible single-constructor, 0-index members of a modeled
inductive block (when `resSort.isNeverZero = true`). -/
def buildModeledTables (lps : List LevelParam) (nP : Nat) (resSort : Level)
    (members : List Decl.ModeledMemberData) (sortsss : List (List (List Level))) :
    List (ProjTable .anon) :=
  if resSort.isNeverZero then
    (List.range members.length).filterMap fun m =>
      match members[m]?, sortsss[m]? with
      | some M, some [sorts0] =>
        if M.nIdx == 0 then
          match M.ctorsA with
          | [cA0] =>
            if 0 < cA0.2 then
              match Ix.Kernel.structProjBodies M.cvA.name nP cA0.2 cA0.1.type with
              | some bodies =>
                some ⟨M.cvA.name, lps, nP, cA0.1.name, cA0.2, resSort, bodies,
                  Ix.Kernel.structProjGuards cA0.1.type nP cA0.2 sorts0, 1⟩
              | none => none
            else none
          | _ => none
        else none
      | _, _ => none
  else []

private theorem buildModeledTable_at_structName {lps : List LevelParam} {nP : Nat}
    {resSort : Level} {members : List Decl.ModeledMemberData}
    {sortsss : List (List (List Level))} {m : Nat} {M : Decl.ModeledMemberData}
    {t : ProjTable .anon}
    (hM : members[m]? = some M)
    (h : (match members[m]?, sortsss[m]? with
      | some M, some [sorts0] =>
        if M.nIdx == 0 then
          match M.ctorsA with
          | [cA0] =>
            if 0 < cA0.2 then
              match Ix.Kernel.structProjBodies M.cvA.name nP cA0.2 cA0.1.type with
              | some bodies =>
                some ⟨M.cvA.name, lps, nP, cA0.1.name, cA0.2, resSort, bodies,
                  Ix.Kernel.structProjGuards cA0.1.type nP cA0.2 sorts0, 1⟩
              | none => none
            else none
          | _ => none
        else none
      | _, _ => none) = some t) :
    t.structName = M.cvA.name := by
  rw [hM] at h
  cases hss : sortsss[m]? with
  | none => rw [hss] at h; cases h
  | some ss =>
    rw [hss] at h
    cases ss with
    | nil => cases h
    | cons s0 rest =>
      cases rest with
      | cons _ _ => cases h
      | nil =>
        dsimp only at h
        cases hni : (M.nIdx == 0) with
        | false => rw [hni] at h; simp at h
        | true =>
          rw [hni] at h; simp only [↓reduceIte] at h
          cases hca : M.ctorsA with
          | nil => rw [hca] at h; cases h
          | cons c0 rc =>
            rw [hca] at h
            cases rc with
            | cons _ _ => cases h
            | nil =>
              dsimp only at h
              by_cases hpos : 0 < c0.2
              · simp only [hpos, ↓reduceIte] at h
                cases hb : Ix.Kernel.structProjBodies M.cvA.name nP c0.2 c0.1.type with
                | none => rw [hb] at h; cases h
                | some bodies => rw [hb] at h; cases h; rfl
              · simp only [hpos, ↓reduceIte] at h; cases h

/-- Complete model-independent preparation of a checked modeled inductive block `(B, cb, ms)`
at `(env, Ec, R_use)`, carrying:
- the exact `UniformBlockSpec .anon`, `UniformBlockWitness .anon`, and `new = (blockInfos spec).reverse`;
- every `UniformBlockProof` obligation (carrying `SharedStructDomsJ rulesJ` for the 2 parameter-agreement
  obligations);
- `StoreInv`, `StrongEnvProps`, `LvClauses`, `EnvExt`, `Reads t E₀`, `ModeledBlockCertData t R_use`;
- target-store builders `indBlockFacts` and `loadCtx` for any `E` holding `R_use`'s records and blobs. -/
structure ModeledBlockPrepared (t : Ix.Kernel.RoleTable) (E₀ R_use : Ixon.Env)
    (env : Env .anon) (B : _root_.Address) (cb : Ixon.Constant)
    (ms : Array Ixon.MutConst) : Type where
  spec : UniformBlockSpec .anon
  w : UniformBlockWitness .anon
  new : List (ConstantInfo .anon)
  new_eq : new = (blockInfos spec).reverse
  env_eq : envAfterTables spec env = ⟨new ++ env.consts⟩
  -- All UniformBlockProof fields (with `SharedStructDomsJ` for parameter agreement):
  k_pos : 0 < spec.members.length
  names_nodup : ((blockInfos spec).map ConstantInfo.name).Nodup
  names_fresh : ∀ c ∈ blockInfos spec, env.find? c.name = none
  names_notReserved : ∀ c ∈ blockInfos spec, Ix.Kernel.reservedBasisNames.contains c.name = false
  names_noOldTables : ∀ c ∈ blockInfos spec,
    ∀ {T : Key .anon} {cv : ConstantVal .anon} {caps : IndCaps .anon},
      env.find? T = some (.indInfo cv caps) → c.name ≠ Ix.Kernel.projTableName T
  no_bool_true : Ix.Kernel.boolTrueName ∉ spec.memberNames
  no_bool_false : Ix.Kernel.boolFalseName ∉ spec.memberNames
  no_str_lit_members : Ix.Kernel.strLitSupported (envAfterFormers spec env) = true →
    Ix.Kernel.stringOfListName ∉ spec.memberNames ∧
    Ix.Kernel.listNilName ∉ spec.memberNames ∧
    Ix.Kernel.listConsName ∉ spec.memberNames ∧
    Ix.Kernel.charOfNatName ∉ spec.memberNames
  member_lps : ∀ mem ∈ spec.members, mem.cv.levelParams = spec.lps
  ctor_lps : ∀ e ∈ spec.flatCtors, e.2.2.cv.levelParams = spec.lps
  isProp_ok : spec.isProp = (Level.isEquiv spec.resSort .zero == some true)
  members_capsWF : ∀ mem ∈ spec.members, Ix.Kernel.IndCapsWF (.indInfo mem.cv mem.caps)
  members_caps_ok : ∀ mem ∈ spec.members,
    mem.caps.all = spec.memberNames ∧
    mem.caps.nparams = spec.nP ∧
    mem.caps.ctors = mem.ctors.map (·.cv.name) ∧
    (mem.caps.unitlike = true →
      mem.nIdx = 0 ∧ mem.caps.unitParams = spec.nP ∧
      (mem.ctors = [] ∨ ∃ c0, mem.ctors = [c0] ∧ c0.nF = 0)) ∧
    (mem.caps.eta = true →
      mem.nIdx = 0 ∧ spec.isProp = false ∧
      (∀ j, j < mem.caps.etaFields → env.find? (Ix.Kernel.projFnName mem.cv.name j) = none) ∧
      ∃ c0, mem.ctors = [c0] ∧ mem.caps.etaCtor = some c0.cv.name ∧
        mem.caps.etaParams = spec.nP ∧ mem.caps.etaFields = c0.nF)
  memberSynTys_len : w.memberSynTys.length = spec.members.length
  memberIdxSorts_len : w.memberIdxSorts.length = spec.members.length
  params_len : w.params.length = spec.nP
  params_open : ∀ syn0, w.memberSynTys[0]? = some syn0 →
    ∃ rest, openPisAtFvars spec.nP syn0 0 = some (w.params, rest)
  holes_len : w.holes.length = spec.members.length
  holes_ok : ∀ m, m < spec.members.length → ∃ synM instM,
    w.memberSynTys[m]? = some synM ∧
    Ix.Kernel.Model.Uniform.uInstPisWith w.params synM = some instM ∧
    w.holes[m]? = some (.fvar (spec.nP + m) instM)
  formers_ok : ∀ m, m < spec.members.length → ∃ mem synTy isorts bs s tq,
    spec.members[m]? = some mem ∧
    w.memberSynTys[m]? = some synTy ∧
    w.memberIdxSorts[m]? = some isorts ∧
    ConstantValRunJ rulesJ env ⟨mem.cv.name, mem.cv.levelParams, mem.rawType⟩ mem.cv.type ∧
    mem.cv.type = synTy ∧
    synTy.stripPis (spec.nP + mem.nIdx) = some (bs, .sort s) ∧
    (∀ φ : LevelParam → Nat, Level.eval φ s = Level.eval φ spec.resSort) ∧
    openPisAtFvars (spec.nP + mem.nIdx) synTy 0 = some tq ∧
    BlockFieldSortsJ rulesJ (envAfterFormers spec env) true spec.resSort
      spec.nP (tq.1.drop spec.nP) [] mem.nIdx isorts false ∧
    (∀ u ∈ isorts, ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ mem.idxSort)
  formers_agree_shared : ∀ m, 0 < m → m < spec.members.length → ∃ syn0 synM tq0 tqM,
    w.memberSynTys[0]? = some syn0 ∧ w.memberSynTys[m]? = some synM ∧
    openPisAtFvars spec.nP syn0 0 = some tq0 ∧
    openPisAtFvars spec.nP synM 0 = some tqM ∧
    tqM.1.length = tq0.1.length ∧
    SharedStructDomsJ rulesJ env tqM.1 tq0.1 spec.nP
  ctorFieldSorts_len : w.ctorFieldSorts.length = spec.members.length
  ctors_ok_shared :
    let env₁ := envAfterFormers spec env
    let ctx := spec.posCtx
    ∀ m, m < spec.members.length → ∃ mem synM ss,
      spec.members[m]? = some mem ∧
      w.memberSynTys[m]? = some synM ∧
      w.ctorFieldSorts[m]? = some ss ∧
      ss.length = mem.ctors.length ∧
      ∀ j, j < mem.ctors.length → ∃ c sorts cbs cbody cq tq xq tyC sC,
        mem.ctors[j]? = some c ∧ ss[j]? = some sorts ∧
        ConstantValRunJ rulesJ env₁
          ⟨c.cv.name, c.cv.levelParams, c.rawType⟩ c.cv.type ∧
        c.cv.type.stripPis (spec.nP + c.nF) = some (cbs, cbody) ∧
        Ix.Kernel.structCtorResidOk mem.cv.name spec.lps spec.nP c.nF mem.nIdx cbody = true ∧
        openPisAtFvars spec.nP c.cv.type 0 = some cq ∧
        openPisAtFvars spec.nP synM 0 = some tq ∧
        SharedStructDomsJ rulesJ env₁ cq.1 tq.1 spec.nP ∧
        openPisAtFvars c.nF cq.2 spec.nP = some xq ∧
        xq.2.getAppFn = .const mem.cv.name (spec.lps.map .param) ∧
        xq.2.getAppArgs.take spec.nP = cq.1 ∧
        xq.2.getAppArgs.length = spec.nP + mem.nIdx ∧
        (∀ x ∈ xq.1, x.fvarTypeD.constsResolve env₁ = true) ∧
        (∀ e ∈ xq.2.getAppArgs.drop spec.nP,
          e.constsResolve env₁ = true ∧ exprMemberFree spec.memberNames e = true) ∧
        BlockFieldSortsJ rulesJ env₁ spec.isProp spec.resSort
          spec.nP xq.1 (xq.2.getAppArgs.drop spec.nP) c.nF sorts false ∧
        Ix.Kernel.Model.Uniform.uNestCrest spec.memberNames (spec.lps.map .param) w.params w.holes c.cv.type =
          some c.openedCur ∧
        (∃ canon, Ix.Kernel.Model.Uniform.uNestCanonCrest spec.memberNames (spec.lps.map .param) spec.nP c.cv.type =
          some canon ∧ Ix.Kernel.Model.Uniform.uNestOcc spec.memberNames 0 0 canon = false) ∧
        rulesJW.infer env₁ ctx.hi c.openedCur tyC ∧
        rulesJW.sort env₁ ctx.hi tyC sC ∧
        PosTeleD rulesJW env₁ ctx ctx.hi c.nF 0 c.openedCur c.ords c.domNfs m c.resArgs ∧
        (c.domNfs.all (exprMemberFree spec.memberNames) &&
         c.resArgs.all (exprMemberFree spec.memberNames)) = true ∧
        (spec.isProp = false → ∀ φ : LevelParam → Nat, Level.eval φ sC ≤ Level.eval φ spec.resSort)
  recs_nil : spec.recs = [] ∧ w.recW = none
  tables_ok : ∀ tbl ∈ spec.tables,
    (∃ (m : Nat) (mem : UniformMemberSpec .anon) (c0 : UniformCtorSpec .anon) (sorts : List Level),
      spec.members[m]? = some mem ∧
      mem.cv.name = tbl.structName ∧
      mem.nIdx = 0 ∧ mem.ctors = [c0] ∧
      tbl.levelParams = spec.lps ∧ tbl.numParams = spec.nP ∧
      tbl.ctor = c0.cv.name ∧ tbl.numFields = c0.nF ∧
      tbl.structSort = spec.resSort ∧ tbl.off = 1 ∧
      w.ctorFieldSorts[m]? = some [sorts] ∧
      Ix.Kernel.structProjBodies mem.cv.name spec.nP c0.nF c0.cv.type = some tbl.bodies ∧
      tbl.guards = Ix.Kernel.structProjGuards c0.cv.type spec.nP c0.nF sorts) ∧
    tbl.bodies.size = tbl.numFields ∧
    (∀ (i : Nat) (b : Expr .anon), tbl.bodies[i]? = some b →
      b.hasFvar = false ∧
      b.allLevelParamsDefined tbl.levelParams = true ∧
      b.constsResolve (envAfterRecs spec env) = true ∧
      b.looseBVarsBounded (tbl.numParams + 1) = true) ∧
    (∀ j, j < tbl.numFields → env.find? (Ix.Kernel.projFnName tbl.structName j) = none) ∧
    (∀ i, i < tbl.numFields →
      Ix.Kernel.TowerHead (envAfterRecs spec env) (tbl.entry i) ∧
      Ix.Kernel.Model.TowerO5 (tbl.entry i))
  -- Fold-step companions & store invariants:
  hext : EnvExt env ⟨new ++ env.consts⟩
  hnd : (new.map ConstantInfo.name).Nodup
  hfr : ∀ ci ∈ new, env.find? ci.name = none
  hstore : Ix.Kernel.Open.StoreInv ⟨new ++ env.consts⟩
  hstrong : Decl.StrongEnvProps ⟨new ++ env.consts⟩
  hlv : LvClauses ⟨new ++ env.consts⟩
  hnewKind : ∀ cn ∈ new,
    ((∃ cv caps, cn = .indInfo cv caps ∧ caps.eta = false) ∧
      ∃ x, ConstAddrOf B cb x ∧ cn.name = Core.keyOf t x) ∨
    ((∃ cv nP nF, cn = .ctorInfo cv nP nF) ∧
      ∃ x, ConstAddrOf B cb x ∧ cn.name = Core.keyOf t x) ∨
    (∃ tbl, cn = .projInfo tbl ∧ ∃ pos < ms.size,
      tbl.structName = Core.keyOf t (Core.iprjAddr B pos) ∧
      ∃ ciT, (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.iprjAddr B pos)) =
        some ciT)
  hnewName : ∀ cn ∈ new,
    (∃ x, ConstAddrOf B cb x ∧ cn.name = Core.keyOf t x) ∨
    (∃ tbl, cn = .projInfo tbl ∧ ∃ pos < ms.size,
      tbl.structName = Core.keyOf t (Core.iprjAddr B pos) ∧
      tbl.structSort.isNeverZero = true)
  hnotOp : ∀ ci ∈ new, ci.name ∉ RoleOps.opNames
  hreads : ∀ x, ConstAddrOf B cb x →
    ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀
  hnames : ∀ ci ∈ new, (∃ x, ConstAddrOf B cb x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s
  -- Certificate and block metadata for building `IndBlockFacts` and `ModeledBlockLoadCtx` at any target `E`:
  hms_pos : 0 < ms.size
  hms_lt : ms.size < 72057594037927936
  hcert : ModeledBlockCertData t R_use ⟨new ++ env.consts⟩ B ms
  hindStored : ∀ i < ms.size, ∀ ind, ms[i]? = some (.indc ind) →
    (∃ cvM capsM,
      (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.iprjAddr B i)) =
        some (.indInfo cvM capsM) ∧
      capsM.all = ((List.range ms.size).map fun m => Core.keyOf t (Core.iprjAddr B m)) ∧
      capsM.nparams = ind.params.toNat ∧
      capsM.ctors = ((List.range ind.ctors.size).map fun j => Core.keyOf t (Core.cprjAddr B i j))) ∧
    (∀ j < ind.ctors.size,
      ∃ cvC nPc nFj,
        (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.cprjAddr B i j)) =
          some (.ctorInfo cvC nPc nFj) ∧
        ∀ pbs body, cvC.type.stripPis nPc = some (pbs, body) →
          Decl.ConstsAtLevels ((List.range ms.size).map fun m => Core.keyOf t (Core.iprjAddr B m))
            (cvC.levelParams.map .param) body)
  hnewInd : ∀ ci ∈ new, ∀ cv caps, ci = .indInfo cv caps →
    cv.levelParams = List.range cv.levelParams.length ∧
    ∃ i < ms.size, cv.name = Core.keyOf t (Core.iprjAddr B i)
  hnewCtor : ∀ ci ∈ new, ∀ cv nP nF, ci = .ctorInfo cv nP nF →
    cv.levelParams = List.range cv.levelParams.length
  hfound : ∀ x, ConstAddrOf B cb x →
    ∃ ci, (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t x) = some ci
  hunitFree : ∀ ind, ms = #[.indc ind] → ind.indices.toNat = 0 → ind.ctors.size = 1 →
    ∀ ct, ind.ctors[0]? = some ct → ct.fields.toNat ≠ 0
  hctorCounts : ∀ ind ct, ms = #[.indc ind] → ind.ctors[0]? = some ct → ∀ ci,
    (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.cprjAddr B 0 0)) = some ci →
    ∃ cv, ci = .ctorInfo cv ct.params.toNat ct.fields.toNat
  hctorTrees : ∀ ind, ms = #[.indc ind] → ∀ j < ind.ctors.size,
    ∃ (ct : Ixon.Constructor) (T Bd : Route.ScanTree),
      ind.ctors[j]? = some ct ∧ ct.params.toNat = ind.params.toNat ∧
      Route.ExprTree cb.refs.toList
        (Ingress.blockRecurAddrs B (#[.indc ind] : Array Ixon.MutConst).toList)
        cb.sharing.toList 4294967295 ct.typ T ∧
      T.peel (ct.params.toNat + ct.fields.toNat) = some Bd ∧ (∃ a, Bd.head = .const a) ∧
      Bd.args.length = ct.params.toNat + ind.indices.toNat ∧
      ∀ k < ct.params.toNat, Bd.args[k]? = some .atom
  hindForm₀ : ∀ i ind, i < UInt64.size → ms[i]? = some (.indc ind) →
    ∃ (ty₀ ty' : Core.KExpr) (caps : IndCaps .anon) (bs : List (Core.KExpr × BinderMeta)) (s : Level),
      (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t B ms)).read ind.typ = .ok ty₀ ∧
      ty₀.looseBVarsBounded 0 = true ∧
      ty₀.allLevelParamsDefined (List.range ind.lvls.toNat) = true ∧
      LoadedReads.canonAnn cb (List.range ind.lvls.toNat)
        ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ ty₀ = some ty' ∧
      (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.iprjAddr B i)) =
        some (.indInfo ⟨Core.keyOf t (Core.iprjAddr B i), List.range ind.lvls.toNat, ty'⟩ caps) ∧
      ind.lvls.toNat < 4294967296 ∧ ind.params.toNat < 72057594037927936 ∧
      ind.indices.toNat < 72057594037927936 ∧ ind.ctors.size < 72057594037927936 ∧
      ty'.stripPis (ind.params.toNat + ind.indices.toNat) = some (bs, .sort s) ∧
      Core.LvEq s spec.resSort
  hctorForm₀ : ∀ i ind j ct, i < UInt64.size → j < UInt64.size → ms[i]? = some (.indc ind) →
    ind.ctors[j]? = some ct → ct.cidx.toNat = j ∧
    ∃ (ty₀ ty' : Core.KExpr),
      (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t B ms)).read ct.typ = .ok ty₀ ∧
      ty₀.looseBVarsBounded 0 = true ∧
      ty₀.allLevelParamsDefined (List.range ct.lvls.toNat) = true ∧
      LoadedReads.canonAnn cb (List.range ct.lvls.toNat)
        (((Ingress.mutsRootOffset ms.toList i : Nat) : F) + 1 + ((j : Nat) : F)) ct.typ ty₀ =
        some ty' ∧
      (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.cprjAddr B i j)) =
        some (.ctorInfo ⟨Core.keyOf t (Core.cprjAddr B i j), List.range ct.lvls.toNat, ty'⟩
          ct.params.toNat ct.fields.toNat) ∧
      ct.fields.toNat < 72057594037927936
  hprojEligible_of_facts : ∀ pos < ms.size, ∀ ind ct,
    ms[pos]? = some (.indc ind) → ind.ctors[0]? = some ct →
    ind.indices.toNat = 0 → ind.ctors.size = 1 → 0 < ct.fields.toNat →
    spec.resSort.isNeverZero = true →
    ModeledBlockProjEntry t ⟨new ++ env.consts⟩ B ms pos
  hroute_R : Route.blockRoute R_use B = some true

/-- Build `IndBlockFacts t E ⟨P.new ++ env.consts⟩` at any target store `E` holding `R_use`'s
records and blobs. -/
theorem ModeledBlockPrepared.indBlockFacts {t : Ix.Kernel.RoleTable} {E₀ R_use E : Ixon.Env}
    {env : Env .anon} {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (P : ModeledBlockPrepared t E₀ R_use env B cb ms)
    (htwf : t.wf = true) (hdec : Ingress.EnvDecoded E)
    (hR_E : ∀ y c, recordOf R_use y = some c → recordOf E y = some c)
    (hR_E_blob : ∀ y b, R_use.blobs.get? y = some b → E.blobs.get? y = some b)
    (hInd : IndBlockFacts t E env)
    (hcb : recordOf E B = some cb) (hmuts : cb.info = .muts ms)
    (hinds : ∀ m ∈ ms, ∃ ind, m = .indc ind)
    (hmemRec : ∀ i < ms.size, ∀ ind, ms[i]? = some (.indc ind) →
      recordOf E (Core.iprjAddr B i) = some (memberProjection B i (.indc ind))) :
    IndBlockFacts t E ⟨P.new ++ env.consts⟩ :=
  IndBlockFacts.install_modeled hInd htwf P.hext
    (recordAt_of_recordOf hdec hcb) hmuts P.hms_pos P.hms_lt hinds
    (fun i hi ind hind => recordAt_of_recordOf hdec (hmemRec i hi ind hind))
    P.hnewInd P.hnewCtor P.hindStored
    ⟨P.hcert.transportStore hR_E hR_E_blob⟩

/-- Build `ModeledBlockLoadCtx ⟨E, env, t, lim⟩ P.new B cb ms` (hence `NewLoads`) at any target
store `E` holding `R_use`'s records and `E₀`'s blobs. -/
theorem ModeledBlockPrepared.loadCtx {t : Ix.Kernel.RoleTable} {E₀ R_use E : Ixon.Env}
    {env : Env .anon} {lim : Option Nat} {B : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst}
    (P : ModeledBlockPrepared t E₀ R_use env B cb ms)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hdec : Ingress.EnvDecoded E)
    (hR_E : ∀ y c, recordOf R_use y = some c → recordOf E y = some c)
    (hE₀_E_blob : ∀ y b, E₀.blobs.get? y = some b → E.blobs.get? y = some b)
    (hrec : recordOf E B = some cb) (hmuts : cb.info = .muts ms)
    (hinds : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    (hmems : ∀ i m, ms[i]? = some m →
      recordOf E (IxVM.V05.memberAddr B i m) = some (memberProjection B i m))
    (hctors : ∀ i ind j, ms[i]? = some (.indc ind) → j < ind.ctors.size →
      recordOf E (IxVM.V05.ctorAddr B i j) = some (constructorProjection B i j))
    (hcore : Core.ScopedCoreFacts (Core.Ctx.stored ⟨E, env, t, lim⟩))
    (hloads : Core.ScopedLoadFacts (Core.Ctx.stored ⟨E, env, t, lim⟩))
    (hunres : env.find? Core.unresolvedKey = none)
    (hfresh_mems : ∀ i < ms.size, env.find? (Core.keyOf t (Core.iprjAddr B i)) = none)
    (hused₀ : Decl.UsedRefsStored t env cb) :
    ModeledBlockLoadCtx ⟨E, env, t, lim⟩ P.new B cb ms where
  wf := htwf
  check := ht
  decoded := hdec
  held := hashedBlockProjectionsHeld_of_decoded hdec
  muts := hmuts
  ms_u64 := Nat.lt_trans P.hms_lt (by decide)
  indcs := hinds
  members := hmems
  ctors := hctors
  record := hrec
  route := modeledAt_of_blockRoute_true (FamilyRecon.blockRoute_grow hR_E true P.hroute_R)
  routeTrue := FamilyRecon.blockRoute_grow hR_E true P.hroute_R
  newName := P.hnewName
  found := P.hfound
  ctorAt := by
    intro i ind hget hbh j cv nP nF hf
    rcases find?_append_cases P.new hf with hm | ho
    · exact hm
    · exfalso
      have hi_lt : i < ms.size := (Array.getElem?_eq_some_iff.mp hget).1
      have hne_u : (appCtx ⟨E, env, t, lim⟩ P.new).stored.κ (Core.cprjAddr B i j) ≠ Core.unresolvedKey := by
        intro hbad; rw [hbad, hunres] at ho; cases ho
      have hκ_eq : (appCtx ⟨E, env, t, lim⟩ P.new).stored.κ (Core.cprjAddr B i j) =
          Core.keyOf t (Core.cprjAddr B i j) :=
        (appCtx ⟨E, env, t, lim⟩ P.new).stored.key_eq hne_u
      rw [hκ_eq] at ho
      have hκ₀ : (Core.Ctx.stored ⟨E, env, t, lim⟩).κ (Core.cprjAddr B i j) =
          Core.keyOf t (Core.cprjAddr B i j) :=
        Core.Ctx.stored_key_of_find (c := ⟨E, env, t, lim⟩) ho
      have hres_iprj := hloads.ctorIndRes B i j cv nP nF hbh (by rw [hκ₀]; exact ho)
      obtain ⟨ci_iprj, hci_iprj⟩ := Core.Ctx.stored_key_ne (c := ⟨E, env, t, lim⟩) hres_iprj
        (Core.not_isProjMarker_of_size (by
          unfold Core.iprjAddr Core.projAddr
          cases hba : Ixon.serConstant ⟨Ixon.ConstantInfo.iPrj ⟨i.toUInt64, B⟩, #[], #[], #[], #[]⟩ with
          | mk arr =>
            have h := Ingress.blake3Pure_eq arr.toList
            simp only [Array.toArray_toList] at h
            rw [h]
            exact (Blake3.Pure.digest arr.toList).size_toArray))
      dsimp only at hci_iprj
      rw [hfresh_mems i hi_lt] at hci_iprj
      cases hci_iprj
  projEligible := by
    intro pos b₂ bp₂ h₂ h₂' cs₂ hpos_lt hb₂ hb₂_eq hnc₂ hbd₂ ev₂
    obtain ⟨ind, hget⟩ := hinds (ms[pos]'hpos_lt) (by simp)
    have hget' : ms[pos]? = some (.indc ind) := by rw [Array.getElem?_eq_getElem hpos_lt, hget]
    obtain ⟨ty₀, ty', caps, bs, s, hread₀, hlbb, hdef, hcan, _, hbnl_lt, hnP_lt, hnIdx_lt,
      hnCtors_lt, hstrip, hlvEq⟩ :=
      P.hindForm₀ pos ind (Nat.lt_trans (Nat.lt_trans hpos_lt P.hms_lt) (by decide)) hget'
    have hct0_lt : ∀ ct, ind.ctors[0]? = some ct → ct.fields.toNat < 72057594037927936 := by
      intro ct hct
      exact (P.hctorForm₀ pos ind 0 ct (Nat.lt_trans (Nat.lt_trans hpos_lt P.hms_lt) (by decide))
        (by decide) hget' hct).2.choose_spec.choose_spec.2.2.2.2.2
    obtain ⟨hnIdx0, hnc1, ⟨ct, hct0, hnfPos⟩, hnz⟩ :=
      modeled_proj_eligible_one_facts ht hrec hmuts hpos_lt (Nat.lt_trans hpos_lt P.hms_lt)
        hget' rfl hbnl_lt rfl hnP_lt hnIdx_lt hnCtors_lt hct0_lt
        (ReaderReads.exprReader_mono hE₀_E_blob hread₀) hlbb hdef hcan hstrip hlvEq
        hnc₂ hbd₂ hb₂ hb₂_eq ev₂
    exact P.hprojEligible_of_facts pos hpos_lt ind ct hget' hct0 hnIdx0 hnc1 hnfPos hnz
  unitFree := P.hunitFree
  ctorCounts := P.hctorCounts
  ctorTrees := P.hctorTrees
  core := hcore
  used := fun i hi x hx => let ⟨ci, hci⟩ := hused₀ i hi x hx; ⟨ci, P.hext.find hci⟩
  indForm := fun i ind hi hget => by
    obtain ⟨ty₀, ty', caps, _, _, hread₀, hlbb, hdef, hcan, hfind, -⟩ := P.hindForm₀ i ind hi hget
    exact ⟨ty₀, ty', caps, ReaderReads.exprReader_mono hE₀_E_blob hread₀, hlbb, hdef, hcan, hfind⟩
  ctorForm := fun i ind j ct hi hj hget hct => by
    obtain ⟨hcidx, ty₀, ty', hread₀, hlbb, hdef, hcan, hfind, -⟩ := P.hctorForm₀ i ind j ct hi hj hget hct
    exact ⟨hcidx, ty₀, ty', ReaderReads.exprReader_mono hE₀_E_blob hread₀, hlbb, hdef, hcan, hfind⟩

/-! ## Section 5: Private helpers & `modeledBlock_prepare` -/

private theorem constsAtLevels_of_uPhApp_mh {names : List Core.KKey} {us : List Level}
    {g : Core.KKey} {vs : List Level} :
    ∀ {k n : Nat} {e : Core.KExpr},
      Decl.uPhApp? k e n = some (g, vs) → (g ∈ names → vs = us) →
      Decl.ConstsAtLevels names us e
  | _, 0, .const _ _, h, hg => by
    simp only [Decl.uPhApp?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hg
  | k, n + 1, .app f (.fvar j _), h, hg => by
    simp only [Decl.uPhApp?] at h
    split at h
    · exact ⟨constsAtLevels_of_uPhApp_mh h hg, trivial⟩
    · cases h
  | _, 0, .bvar _, h, _ | _, 0, .fvar _ _, h, _ | _, 0, .sort _, h, _
  | _, 0, .app _ _, h, _ | _, 0, .lam _ _ _, h, _ | _, 0, .forallE _ _ _, h, _
  | _, 0, .letE _ _ _ _, h, _ | _, 0, .lit _, h, _ | _, 0, .proj _ _ _, h, _
  | _, _ + 1, .bvar _, h, _ | _, _ + 1, .fvar _ _, h, _ | _, _ + 1, .sort _, h, _
  | _, _ + 1, .const _ _, h, _ | _, _ + 1, .lam _ _ _, h, _ | _, _ + 1, .forallE _ _ _, h, _
  | _, _ + 1, .letE _ _ _ _, h, _ | _, _ + 1, .lit _, h, _ | _, _ + 1, .proj _ _ _, h, _
  | _, _ + 1, .app _ (.bvar _), h, _ | _, _ + 1, .app _ (.sort _), h, _
  | _, _ + 1, .app _ (.const _ _), h, _ | _, _ + 1, .app _ (.app _ _), h, _
  | _, _ + 1, .app _ (.lam _ _ _), h, _ | _, _ + 1, .app _ (.forallE _ _ _), h, _
  | _, _ + 1, .app _ (.letE _ _ _ _), h, _ | _, _ + 1, .app _ (.lit _), h, _
  | _, _ + 1, .app _ (.proj _ _ _), h, _ => by
    simp [Decl.uPhApp?] at h

private theorem constsAtLevels_of_uNestOcc_false_mh {names : List Core.KKey} {us : List Level} {n : Nat} :
    ∀ {k : Nat} {e : Core.KExpr},
      Decl.uNestOcc names 0 0 (Decl.uReplaceApps (Decl.uNestCanonSub names us n) k n e) = false →
      Decl.ConstsAtLevels names us e
  | _, .bvar _ | _, .fvar _ _ | _, .sort _ | _, .lit _ => fun _ => trivial
  | k, .const g ls => fun h => by
    simp only [Decl.uReplaceApps, Decl.uAppHole?] at h
    cases hn : n with
    | zero =>
      simp only [hn, Decl.uPhApp?, Option.bind_some] at h
      cases hsub : Decl.uNestCanonSub names us 0 g ls with
      | some res =>
        unfold Decl.uNestCanonSub at hsub
        split at hsub
        · next hls => exact fun _ => beq_iff_eq.mp hls
        · simp at hsub
      | none =>
        rw [hsub] at h
        simp only [Option.getD_none, Decl.uNestOcc] at h
        intro hmem; exact absurd ((List.contains_iff_mem.mpr hmem).symm.trans h) (by decide)
    | succ n' =>
      simp only [hn, Decl.uPhApp?, Option.bind_none, Option.getD_none, Decl.uNestOcc] at h
      intro hmem; exact absurd ((List.contains_iff_mem.mpr hmem).symm.trans h) (by decide)
  | k, .app f a => fun h => by
    simp only [Decl.uReplaceApps, Decl.uAppHole?] at h
    cases hph : Decl.uPhApp? k (.app f a) n with
    | some gv =>
      rcases gv with ⟨g, vs⟩
      rw [hph] at h
      cases hsub : Decl.uNestCanonSub names us n g vs with
      | some res =>
        unfold Decl.uNestCanonSub at hsub
        split at hsub
        · next hvs => exact constsAtLevels_of_uPhApp_mh hph (fun _ => beq_iff_eq.mp hvs)
        · simp at hsub
      | none =>
        simp only [hsub, Option.bind_some, Option.getD_none, Decl.uNestOcc, Bool.or_eq_false_iff] at h
        exact ⟨constsAtLevels_of_uNestOcc_false_mh h.1, constsAtLevels_of_uNestOcc_false_mh h.2⟩
    | none =>
      simp only [hph, Option.bind_none, Option.getD_none, Decl.uNestOcc, Bool.or_eq_false_iff] at h
      exact ⟨constsAtLevels_of_uNestOcc_false_mh h.1, constsAtLevels_of_uNestOcc_false_mh h.2⟩
  | _, .lam _ _ _ => fun h => by
    simp only [Decl.uReplaceApps, Decl.uNestOcc, Bool.or_eq_false_iff] at h
    exact ⟨constsAtLevels_of_uNestOcc_false_mh h.1, constsAtLevels_of_uNestOcc_false_mh h.2⟩
  | _, .forallE _ _ _ => fun h => by
    simp only [Decl.uReplaceApps, Decl.uNestOcc, Bool.or_eq_false_iff] at h
    exact ⟨constsAtLevels_of_uNestOcc_false_mh h.1, constsAtLevels_of_uNestOcc_false_mh h.2⟩
  | _, .letE _ _ _ _ => fun h => by
    simp only [Decl.uReplaceApps, Decl.uNestOcc, Bool.or_eq_false_iff] at h
    exact ⟨constsAtLevels_of_uNestOcc_false_mh h.1.1, constsAtLevels_of_uNestOcc_false_mh h.1.2,
      constsAtLevels_of_uNestOcc_false_mh h.2⟩
  | _, .proj _ _ e => fun h => by
    simp only [Decl.uReplaceApps, Decl.uNestOcc, Bool.or_eq_false_iff] at h
    exact constsAtLevels_of_uNestOcc_false_mh (e := e) h.2

private theorem constsAtLevels_instantiate1_fvar_mh {names : List Core.KKey} {us : List Level}
    {i : Nat} {ty : Core.KExpr} :
    ∀ {e : Core.KExpr} (k : Nat),
      Decl.ConstsAtLevels names us (e.instantiate1 (.fvar i ty) k) →
      Decl.ConstsAtLevels names us e
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => trivial
  | .const _ _, _, h => h
  | .app f a, k, h => ⟨constsAtLevels_instantiate1_fvar_mh k h.1, constsAtLevels_instantiate1_fvar_mh k h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h =>
    ⟨constsAtLevels_instantiate1_fvar_mh k h.1, constsAtLevels_instantiate1_fvar_mh (k + 1) h.2⟩
  | .letE t v b _, k, h =>
    ⟨constsAtLevels_instantiate1_fvar_mh k h.1, constsAtLevels_instantiate1_fvar_mh k h.2.1,
      constsAtLevels_instantiate1_fvar_mh (k + 1) h.2.2⟩
  | .proj _ _ e, k, h => constsAtLevels_instantiate1_fvar_mh (e := e) k h

private theorem constsAtLevels_stripPis_of_uInstPisWith {names : List Core.KKey} {us : List Level} :
    ∀ {vs : List Core.KExpr} {e peeled : Core.KExpr} {pbs : List (Core.KExpr × BinderMeta)} {body : Core.KExpr},
      (∀ v ∈ vs, ∃ i ty, v = .fvar i ty) →
      Decl.uInstPisWith vs e = some peeled →
      e.stripPis vs.length = some (pbs, body) →
      Decl.ConstsAtLevels names us peeled →
      Decl.ConstsAtLevels names us body
  | [], _, _, _, _, _, hu, hst, hcal => by
    simp only [Decl.uInstPisWith, Option.some.injEq] at hu
    simp only [List.length_nil, Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    rw [← hst.2, hu]; exact hcal
  | v :: vs, .forallE dom body₀ _, _, _, _, hvs, hu, hst, hcal => by
    obtain ⟨i, ty, rfl⟩ := hvs v List.mem_cons_self
    simp only [List.length_cons, Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨pbs', body'⟩, hst', hpair⟩ := hst
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hst_inst : ∀ (m c : Nat) (e₀ : Core.KExpr) (bs₀ : List (Core.KExpr × BinderMeta)) (r₀ : Core.KExpr),
        e₀.stripPis m = some (bs₀, r₀) →
        ∃ bs₁, (e₀.instantiate1 (.fvar i ty) c).stripPis m =
          some (bs₁, r₀.instantiate1 (.fvar i ty) (c + m)) := by
      intro m
      induction m with
      | zero =>
        intro c e₀ bs₀ r₀ h
        simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
        rw [h.2]; exact ⟨[], by simp [Expr.stripPis]⟩
      | succ m ih =>
        intro c e₀ bs₀ r₀ h
        cases e₀ <;> simp only [Expr.stripPis, Option.map_eq_some_iff, reduceCtorEq] at h
        rename_i t₀ b₀ m₀
        obtain ⟨⟨bs', r'⟩, hr', hp'⟩ := h
        injection hp' with _ hr_eq; subst hr_eq
        obtain ⟨bs₁, h1⟩ := ih (c + 1) b₀ bs' r' hr'
        refine ⟨(t₀.instantiate1 (.fvar i ty) c, m₀) :: bs₁, ?_⟩
        simp only [Expr.instantiate1, Expr.stripPis, Option.map_eq_some_iff]
        exact ⟨(bs₁, r'.instantiate1 (.fvar i ty) (c + 1 + m)), h1, by simp [Nat.add_assoc, Nat.add_comm 1 m]⟩
    obtain ⟨bs₁, hst₁⟩ := hst_inst vs.length 0 body₀ pbs' body' hst'
    have hcal_inst := constsAtLevels_stripPis_of_uInstPisWith
      (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) hu hst₁ hcal
    exact constsAtLevels_instantiate1_fvar_mh (0 + vs.length) hcal_inst
  | _ :: _, .bvar _, _, _, _, _, hu, _, _ | _ :: _, .fvar _ _, _, _, _, _, hu, _, _
  | _ :: _, .sort _, _, _, _, _, hu, _, _ | _ :: _, .const _ _, _, _, _, _, hu, _, _
  | _ :: _, .app _ _, _, _, _, _, hu, _, _ | _ :: _, .lam _ _ _, _, _, _, _, hu, _, _
  | _ :: _, .letE _ _ _ _, _, _, _, _, hu, _, _ | _ :: _, .lit _, _, _, _, _, hu, _, _
  | _ :: _, .proj _ _ _, _, _, _, _, hu, _, _ => by
    simp [Decl.uInstPisWith] at hu

private theorem constsAtLevels_of_uNestCanonCrest {names : List Core.KKey} {us : List Level}
    {nP : Nat} {cty canon : Core.KExpr} {pbs : List (Core.KExpr × BinderMeta)} {body : Core.KExpr}
    (hcan : Decl.uNestCanonCrest names us nP cty = some canon)
    (hocc : Decl.uNestOcc names 0 0 canon = false)
    (hst : cty.stripPis nP = some (pbs, body)) :
    Decl.ConstsAtLevels names us body := by
  simp only [Decl.uNestCanonCrest, Option.map_eq_some_iff] at hcan
  obtain ⟨peeled, hpeeled, rfl⟩ := hcan
  have hcal_peeled := constsAtLevels_of_uNestOcc_false_mh hocc
  have hlen : (Decl.uNestPhs (md := .anon) nP).length = nP := by simp [Decl.uNestPhs]
  refine constsAtLevels_stripPis_of_uInstPisWith (vs := Decl.uNestPhs nP) ?_ hpeeled (hlen.symm ▸ hst) hcal_peeled
  intro v hv
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  exact ⟨i, .sort .zero, rfl⟩

private theorem exprMemberFree_instantiate1_fvar {names : List (Key .anon)} {i : Nat} {ty : Core.KExpr} :
    ∀ {e : Core.KExpr} (k : Nat),
      exprMemberFree names e = true →
      exprMemberFree names (e.instantiate1 (.fvar i ty) k) = true
  | .bvar j, k, _ => by
    simp only [Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .lit _, _, _ => rfl
  | .const _ _, _, h => h
  | .app f a, k, h => by
    simp only [Expr.instantiate1, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_instantiate1_fvar k h.1, exprMemberFree_instantiate1_fvar k h.2⟩
  | .lam t b _, k, h | .forallE t b _, k, h => by
    simp only [Expr.instantiate1, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨exprMemberFree_instantiate1_fvar k h.1, exprMemberFree_instantiate1_fvar (k + 1) h.2⟩
  | .letE t v b _, k, h => by
    simp only [Expr.instantiate1, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprMemberFree_instantiate1_fvar k h.1.1, exprMemberFree_instantiate1_fvar k h.1.2⟩,
      exprMemberFree_instantiate1_fvar (k + 1) h.2⟩
  | .proj _ _ e, k, h => by
    simp only [Expr.instantiate1, exprMemberFree, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, exprMemberFree_instantiate1_fvar k h.2⟩

private theorem openPisAtFvars_mkAppN_drop_memberFree {names : List (Key .anon)} {T : Key .anon}
    {us : List Level} {kDrop : Nat} :
    ∀ {n d : Nat} {e : Core.KExpr} {bs : List (Core.KExpr × BinderMeta)}
      {args : List Core.KExpr} {fvs : List Core.KExpr} {rest : Core.KExpr},
      e.stripPis n = some (bs, Expr.mkAppN (.const T us) args) →
      openPisAtFvars n e d = some (fvs, rest) →
      (∀ a ∈ args.drop kDrop, exprMemberFree names a = true) →
      ∃ args', rest = Expr.mkAppN (.const T us) args' ∧
        args'.length = args.length ∧
        ∀ a ∈ args'.drop kDrop, exprMemberFree names a = true
  | 0, _, e, _, args, _, rest, hst, hop, hmf => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hst
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    rw [← hop.2, hst.2]
    exact ⟨args, rfl, rfl, hmf⟩
  | n + 1, d, .forallE dom body _, _, args, _, rest, hst, hop, hmf => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs₁, body₁⟩, hst₁, hpair⟩ := hst
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    simp only [openPisAtFvars] at hop
    cases hop' : openPisAtFvars n (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hop'] at hop; cases hop
    | some p =>
      rw [hop'] at hop
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      rw [← hop.2]
      have hst_inst : ∀ (m c : Nat) (e₀ : Core.KExpr) (bs₀ : List (Core.KExpr × BinderMeta))
          (as₀ : List Core.KExpr),
          e₀.stripPis m = some (bs₀, Expr.mkAppN (.const T us) as₀) →
          ∃ bs₁, (e₀.instantiate1 (.fvar d dom) c).stripPis m =
            some (bs₁, Expr.mkAppN (.const T us) (as₀.map fun a => a.instantiate1 (.fvar d dom) (c + m))) := by
        intro m
        induction m with
        | zero =>
          intro c e₀ bs₀ as₀ h
          simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
          rw [h.2]
          have hmk : ∀ (f : Core.KExpr) (xs : List Core.KExpr),
              (Expr.mkAppN f xs).instantiate1 (.fvar d dom) c =
                Expr.mkAppN (f.instantiate1 (.fvar d dom) c)
                  (xs.map fun a => a.instantiate1 (.fvar d dom) c) := by
            intro f xs
            induction xs generalizing f with
            | nil => rfl
            | cons x xs ih => simp [Expr.mkAppN, ih (.app f x), Expr.instantiate1]
          exact ⟨[], by rw [hmk]; simp [Expr.stripPis, Expr.instantiate1]⟩
        | succ m ih =>
          intro c e₀ bs₀ as₀ h
          cases e₀ <;> simp only [Expr.stripPis, Option.map_eq_some_iff, reduceCtorEq] at h
          rename_i t₀ b₀ m₀
          obtain ⟨⟨bs', r'⟩, hr', hp'⟩ := h
          injection hp' with _ hr_eq; subst hr_eq
          obtain ⟨bs₁, h1⟩ := ih (c + 1) b₀ bs' as₀ hr'
          refine ⟨(t₀.instantiate1 (.fvar d dom) c, m₀) :: bs₁, ?_⟩
          simp only [Expr.instantiate1, Expr.stripPis, Option.map_eq_some_iff]
          exact ⟨(bs₁, Expr.mkAppN (.const T us) (as₀.map fun a => a.instantiate1 (.fvar d dom) (c + 1 + m))),
            h1, by simp [Nat.add_assoc, Nat.add_comm 1 m]⟩
      obtain ⟨bs', hst'⟩ := hst_inst n 0 body bs₁ args hst₁
      have hmf' : ∀ a ∈ (args.map fun x => x.instantiate1 (.fvar d dom) (0 + n)).drop kDrop,
          exprMemberFree names a = true := by
        intro a ha
        rw [← List.map_drop] at ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        exact exprMemberFree_instantiate1_fvar _ (hmf x hx)
      obtain ⟨args', hrest, hlen', hmf''⟩ := openPisAtFvars_mkAppN_drop_memberFree hst' hop' hmf'
      exact ⟨args', hrest, by simpa using hlen', hmf''⟩
  | _ + 1, _, .bvar _, _, _, _, _, hst, _, _ | _ + 1, _, .fvar _ _, _, _, _, _, hst, _, _
  | _ + 1, _, .sort _, _, _, _, _, hst, _, _ | _ + 1, _, .const _ _, _, _, _, _, hst, _, _
  | _ + 1, _, .app _ _, _, _, _, _, hst, _, _ | _ + 1, _, .lam _ _ _, _, _, _, _, hst, _, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, hst, _, _ | _ + 1, _, .lit _, _, _, _, _, hst, _, _
  | _ + 1, _, .proj _ _ _, _, _, _, _, hst, _, _ => by
    simp [Expr.stripPis] at hst

private theorem openPisAtFvars_add_mh :
    ∀ {n₁ n₂ d : Nat} {e : Core.KExpr} {fvs₁ fvs₂ : List Core.KExpr} {mid rest : Core.KExpr},
      openPisAtFvars n₁ e d = some (fvs₁, mid) →
      openPisAtFvars n₂ mid (d + n₁) = some (fvs₂, rest) →
      openPisAtFvars (n₁ + n₂) e d = some (fvs₁ ++ fvs₂, rest)
  | 0, _, _, _, _, _, _, _, h1, h2 => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa using h2
  | n₁ + 1, n₂, d, .forallE dom body _, _, _, _, _, h1, h2 => by
    simp only [openPisAtFvars] at h1
    cases hop : openPisAtFvars n₁ (body.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [hop] at h1; cases h1
    | some p =>
      rw [hop] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have hrec := openPisAtFvars_add_mh hop (by simpa [Nat.add_assoc, Nat.add_comm 1 n₁] using h2)
      simp only [Nat.succ_add, openPisAtFvars, hrec, List.cons_append]
  | _ + 1, _, _, .bvar _, _, _, _, _, h1, _ | _ + 1, _, _, .fvar _ _, _, _, _, _, h1, _
  | _ + 1, _, _, .sort _, _, _, _, _, h1, _ | _ + 1, _, _, .const _ _, _, _, _, _, h1, _
  | _ + 1, _, _, .app _ _, _, _, _, _, h1, _ | _ + 1, _, _, .lam _ _ _, _, _, _, _, h1, _
  | _ + 1, _, _, .letE _ _ _ _, _, _, _, _, h1, _ | _ + 1, _, _, .lit _, _, _, _, _, h1, _
  | _ + 1, _, _, .proj _ _ _, _, _, _, _, h1, _ => by
    simp [openPisAtFvars] at h1

private theorem tmExact_zero_hasFvar_false {κ : _root_.Address → Core.KKey} {Γ : Nat → Core.KExpr}
    {h : Heap F} {k : Nat} {E : Core.KExpr} {p : SourceValue F}
    (r : Decl.TmExact κ 0 Γ h k E p) : E.hasFvar = false := by
  induction r with
  | bvarLocal _ _ _ => rfl
  | bvarFree _ _ _ hd => omega
  | sort _ _ => rfl
  | const _ _ _ => rfl
  | app _ _ _ ihf iha => simp [Expr.hasFvar, ihf, iha]
  | lam _ _ _ _ iht ihb => simp [Expr.hasFvar, iht, ihb]
  | forallE _ _ _ _ iht ihb => simp [Expr.hasFvar, iht, ihb]
  | letE _ _ _ _ _ ihv ihb =>
    -- `instShift V 0 B` has no fvars when neither `V` nor `B` has fvars
    have goLift : ∀ (n c : Nat) (x : Core.KExpr), x.hasFvar = false → (x.liftLooseBVars n c).hasFvar = false := by
      intro n c x
      induction x generalizing c with
      | bvar _ => intro _; simp [Expr.liftLooseBVars]; split <;> rfl
      | fvar _ _ => intro h'; simp [Expr.hasFvar] at h'
      | sort _ | const _ _ | lit _ => exact id
      | app f a ihf iha =>
        intro h'; simp only [Expr.liftLooseBVars, Expr.hasFvar, Bool.or_eq_false_iff] at h' ⊢
        exact ⟨ihf c h'.1, iha c h'.2⟩
      | lam t b _ iht ihb | forallE t b _ iht ihb =>
        intro h'; simp only [Expr.liftLooseBVars, Expr.hasFvar, Bool.or_eq_false_iff] at h' ⊢
        exact ⟨iht c h'.1, ihb (c + 1) h'.2⟩
      | letE t v b _ iht ihv ihb =>
        intro h'; simp only [Expr.liftLooseBVars, Expr.hasFvar, Bool.or_eq_false_iff] at h' ⊢
        exact ⟨⟨iht c h'.1.1, ihv c h'.1.2⟩, ihb (c + 1) h'.2⟩
      | proj _ _ x ihx =>
        intro h'; simp only [Expr.liftLooseBVars, Expr.hasFvar] at h' ⊢; exact ihx c h'
    have goInst : ∀ (x v : Core.KExpr) (c : Nat), x.hasFvar = false → v.hasFvar = false →
        (x.instantiate1Lift v c).hasFvar = false := by
      intro x v
      induction x with
      | bvar j =>
        intro c _ hv; simp only [Expr.instantiate1Lift]
        split
        · exact goLift c 0 v hv
        · split <;> rfl
      | fvar _ _ => intro _ h' _; simp [Expr.hasFvar] at h'
      | sort _ | const _ _ | lit _ => intro _ _ _; rfl
      | app f a ihf iha =>
        intro c h' hv; simp only [Expr.instantiate1Lift, Expr.hasFvar, Bool.or_eq_false_iff] at h' ⊢
        exact ⟨ihf c h'.1 hv, iha c h'.2 hv⟩
      | lam t b _ iht ihb | forallE t b _ iht ihb =>
        intro c h' hv; simp only [Expr.instantiate1Lift, Expr.hasFvar, Bool.or_eq_false_iff] at h' ⊢
        exact ⟨iht c h'.1 hv, ihb (c + 1) h'.2 hv⟩
      | letE t val b _ iht ihv' ihb' =>
        intro c h' hv; simp only [Expr.instantiate1Lift, Expr.hasFvar, Bool.or_eq_false_iff] at h' ⊢
        exact ⟨⟨iht c h'.1.1 hv, ihv' c h'.1.2 hv⟩, ihb' (c + 1) h'.2 hv⟩
      | proj _ _ x ihx =>
        intro c h' hv; simp only [Expr.instantiate1Lift, Expr.hasFvar] at h' ⊢; exact ihx c h' hv
    exact goInst _ _ 0 ihb ihv
  | litNat _ _ _ => rfl
  | litStr _ _ _ => rfl
  | proj _ _ _ ihe => exact ihe

private theorem foldl_max_ge (u : Level) :
    ∀ (l : List Level) (acc : Level),
      ((∀ φ, Level.eval φ u ≤ Level.eval φ acc) ∨ u ∈ l) →
      ∀ φ, Level.eval φ u ≤ Level.eval φ (l.foldl Level.max acc)
  | [], acc, h, φ => by
    rcases h with h1 | h2
    · exact h1 φ
    · cases h2
  | x :: xs, acc, h, φ => by
    simp only [List.foldl_cons]
    refine foldl_max_ge u xs (Level.max acc x) ?_ φ
    rcases h with h1 | h2
    · exact Or.inl fun ψ => Nat.le_trans (h1 ψ) (Nat.le_max_left _ _)
    · rcases List.mem_cons.mp h2 with rfl | hrest
      · exact Or.inl fun ψ => Nat.le_max_right _ _
      · exact Or.inr hrest

private theorem getElem?_map_attach_range_mh {α : Type*} (n : Nat)
    (f : {i : Nat // i ∈ List.range n} → α) {j : Nat} (hj : j < n) :
    ((List.range n).attach.map f)[j]? = some (f ⟨j, List.mem_range.mpr hj⟩) := by
  have hlen : ((List.range n).attach.map f).length = n := by simp
  rw [List.getElem?_eq_getElem (by omega)]
  simp

private theorem block_addrs_inj_iprj {E : Ixon.Env} {B : _root_.Address} {ms : Array Ixon.MutConst}
    (hms_u64 : ms.size < UInt64.size)
    (hmem : ∀ i m, ms[i]? = some m → recordOf E (IxVM.V05.memberAddr B i m) = some (memberProjection B i m))
    (hinds : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    {i j : Nat} (hi : i < ms.size) (hj : j < ms.size)
    (heq : Core.iprjAddr B i = Core.iprjAddr B j) : i = j := by
  obtain ⟨ind_i, hmi⟩ := hinds (ms[i]'hi) (by simp)
  obtain ⟨ind_j, hmj⟩ := hinds (ms[j]'hj) (by simp)
  have hri := hmem i (.indc ind_i) (by rw [Array.getElem?_eq_getElem hi, hmi])
  have hrj := hmem j (.indc ind_j) (by rw [Array.getElem?_eq_getElem hj, hmj])
  rw [LoadedReads.memberAddr_indc, heq, ← LoadedReads.memberAddr_indc] at hri
  have hproj := Option.some.inj (hri.symm.trans hrj)
  have hinfo : (memberProjection B i (.indc ind_i)).info = (memberProjection B j (.indc ind_j)).info :=
    congrArg Ixon.Constant.info hproj
  have hp := Ixon.ConstantInfo.iPrj.inj hinfo
  have hu : i.toUInt64 = j.toUInt64 := congrArg Ixon.InductiveProj.idx hp
  have h1 : i.toUInt64.toNat = i := by
    change (UInt64.ofNat i).toNat = i; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hi hms_u64)
  have h2 : j.toUInt64.toNat = j := by
    change (UInt64.ofNat j).toNat = j; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hj hms_u64)
  rw [← h1, ← h2, hu]

private theorem block_addrs_inj_cprj {E : Ixon.Env} {B : _root_.Address} {ms : Array Ixon.MutConst}
    (hms_u64 : ms.size < UInt64.size)
    (hctors : ∀ i ind j, ms[i]? = some (.indc ind) → j < ind.ctors.size →
      recordOf E (IxVM.V05.ctorAddr B i j) = some (constructorProjection B i j))
    {i₁ i₂ j₁ j₂ : Nat} {ind₁ ind₂ : Ixon.Inductive}
    (hi₁ : ms[i₁]? = some (.indc ind₁)) (hi₂ : ms[i₂]? = some (.indc ind₂))
    (hj₁ : j₁ < ind₁.ctors.size) (hj₂ : j₂ < ind₂.ctors.size)
    (hj₁_u64 : j₁ < UInt64.size) (hj₂_u64 : j₂ < UInt64.size)
    (heq : Core.cprjAddr B i₁ j₁ = Core.cprjAddr B i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi₁_lt : i₁ < ms.size := (Array.getElem?_eq_some_iff.mp hi₁).1
  have hi₂_lt : i₂ < ms.size := (Array.getElem?_eq_some_iff.mp hi₂).1
  have hr₁ := hctors i₁ ind₁ j₁ hi₁ hj₁
  have hr₂ := hctors i₂ ind₂ j₂ hi₂ hj₂
  have hca₁ : IxVM.V05.ctorAddr B i₁ j₁ = Core.cprjAddr B i₁ j₁ := rfl
  have hca₂ : IxVM.V05.ctorAddr B i₂ j₂ = Core.cprjAddr B i₂ j₂ := rfl
  rw [hca₁, heq, ← hca₂] at hr₁
  have hproj := Option.some.inj (hr₁.symm.trans hr₂)
  have hinfo : (constructorProjection B i₁ j₁).info = (constructorProjection B i₂ j₂).info :=
    congrArg Ixon.Constant.info hproj
  have hp := Ixon.ConstantInfo.cPrj.inj hinfo
  have hui : i₁.toUInt64 = i₂.toUInt64 := congrArg Ixon.ConstructorProj.idx hp
  have huj : j₁.toUInt64 = j₂.toUInt64 := congrArg Ixon.ConstructorProj.cidx hp
  have hn : ∀ a : Nat, a < UInt64.size → a.toUInt64.toNat = a := fun a ha => by
    change (UInt64.ofNat a).toNat = a; rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt ha
  exact ⟨by rw [← hn i₁ (by omega), ← hn i₂ (by omega), hui],
    by rw [← hn j₁ hj₁_u64, ← hn j₂ hj₂_u64, huj]⟩

private theorem block_addrs_iprj_ne_cprj {E : Ixon.Env} {B : _root_.Address} {ms : Array Ixon.MutConst}
    (hmem : ∀ i m, ms[i]? = some m → recordOf E (IxVM.V05.memberAddr B i m) = some (memberProjection B i m))
    (hctors : ∀ i ind j, ms[i]? = some (.indc ind) → j < ind.ctors.size →
      recordOf E (IxVM.V05.ctorAddr B i j) = some (constructorProjection B i j))
    {i₁ i₂ j₂ : Nat} {ind₁ ind₂ : Ixon.Inductive}
    (hi₁ : ms[i₁]? = some (.indc ind₁)) (hi₂ : ms[i₂]? = some (.indc ind₂))
    (hj₂ : j₂ < ind₂.ctors.size) :
    Core.iprjAddr B i₁ ≠ Core.cprjAddr B i₂ j₂ := by
  intro heq
  have hr₁ := hmem i₁ (.indc ind₁) hi₁
  have hr₂ := hctors i₂ ind₂ j₂ hi₂ hj₂
  rw [LoadedReads.memberAddr_indc, heq] at hr₁
  have hproj := Option.some.inj (hr₁.symm.trans hr₂)
  have hinfo := congrArg Ixon.Constant.info hproj
  cases hinfo

private theorem stripPis_instantiate1_mh {a : Core.KExpr} :
    ∀ {n k : Nat} {e : Core.KExpr} {bs : List (Core.KExpr × BinderMeta)} {body : Core.KExpr},
      e.stripPis n = some (bs, body) →
      ∃ bs', (e.instantiate1 a k).stripPis n = some (bs', body.instantiate1 a (k + n))
  | 0, k, e, _, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]; exact ⟨[], by simp [Expr.stripPis]⟩
  | n + 1, k, .forallE dom body₀ bm, _, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₁, r₁⟩, hr₁, hp₁⟩ := h
    simp only [Prod.mk.injEq] at hp₁
    obtain ⟨rfl, rfl⟩ := hp₁
    obtain ⟨bs', h'⟩ := stripPis_instantiate1_mh (a := a) (k := k + 1) hr₁
    refine ⟨(dom.instantiate1 a k, bm) :: bs', ?_⟩
    simp only [Expr.instantiate1, Expr.stripPis, Option.map_eq_some_iff]
    exact ⟨(bs', r₁.instantiate1 a (k + 1 + n)), h', by simp [Nat.add_assoc, Nat.add_comm 1 n]⟩
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem openPisAtFvars_of_stripPis_mh :
    ∀ {n d : Nat} {e : Core.KExpr} {bs : List (Core.KExpr × BinderMeta)} {body : Core.KExpr},
      e.stripPis n = some (bs, body) →
      ∃ fvs rest, openPisAtFvars n e d = some (fvs, rest)
  | 0, _, e, _, _, _ => ⟨[], e, rfl⟩
  | n + 1, d, .forallE dom body₀ _, _, _, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs₁, r₁⟩, hr₁, _⟩ := h
    obtain ⟨bs', h'⟩ := stripPis_instantiate1_mh (a := .fvar d dom) (k := 0) hr₁
    obtain ⟨fvs, rest, hop⟩ := openPisAtFvars_of_stripPis_mh (d := d + 1) h'
    exact ⟨.fvar d dom :: fvs, rest, by simp [openPisAtFvars, hop]⟩
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem hasFvar_false_of_wscoped_zero :
    ∀ {e : Core.KExpr}, Ix.Kernel.Expr.WScoped 0 e → e.hasFvar = false := by
  intro e
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | fvar _ _ => intro h; simp [Ix.Kernel.Expr.WScoped] at h
  | app _ _ ihf iha =>
    intro h; simp only [Ix.Kernel.Expr.WScoped] at h
    simp [Expr.hasFvar, ihf h.1, iha h.2]
  | lam _ _ _ iht ihb | forallE _ _ _ iht ihb =>
    intro h; simp only [Ix.Kernel.Expr.WScoped] at h
    simp [Expr.hasFvar, iht h.1, ihb h.2]
  | letE _ _ _ _ iht ihv ihb =>
    intro h; simp only [Ix.Kernel.Expr.WScoped] at h
    simp [Expr.hasFvar, iht h.1, ihv h.2.1, ihb h.2.2]
  | proj _ _ _ ihe =>
    intro h; simp only [Ix.Kernel.Expr.WScoped] at h
    exact ihe h

private theorem hasFvar_of_annot_mh {e₁ e₂ : Core.KExpr}
    (h : Ix.Kernel.Rules.Annot 0 e₁ e₂) (hfv : e₁.hasFvar = false) : e₂.hasFvar = false :=
  hasFvar_false_of_wscoped_zero (Ix.Kernel.Model.annot_wscoped h (Ix.Kernel.Expr.WScoped.of_not_hasFvar hfv))

private theorem cvCheck_wf_mh {env : Env .anon} {cv cvA : ConstantVal .anon}
    (h : ConstantValCheckJ rulesJ env cv cvA) :
    cvA.type.hasFvar = false ∧
    cvA.type.allLevelParamsDefined cvA.levelParams = true ∧
    cvA.type.constsResolve env = true ∧
    cvA.type.looseBVarsBounded 0 = true := by
  obtain ⟨ty', ⟨_, _, _, _, hlb0, hfv0, hann, hlpd, hcr, -⟩, hcv_eq⟩ := h
  have hty : cvA.type = ty' := congrArg ConstantVal.type hcv_eq
  have hlps : cvA.levelParams = cv.levelParams := by simpa using congrArg ConstantVal.levelParams hcv_eq
  rw [hty, hlps]
  exact ⟨hasFvar_of_annot_mh hann hfv0, hlpd, hcr, Ix.Kernel.Model.annot_bounded hann hlb0⟩

private theorem mem_flatCtors_iff_mh (spec : UniformBlockSpec .anon)
    (e : Nat × Nat × UniformCtorSpec .anon) :
    e ∈ spec.flatCtors ↔ ∃ mem, spec.members[e.1]? = some mem ∧ mem.ctors[e.2.1]? = some e.2.2 := by
  unfold UniformBlockSpec.flatCtors
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, he⟩
    rw [List.mem_mapIdx] at hl
    obtain ⟨m, hm, rfl⟩ := hl
    rw [List.mem_mapIdx] at he
    obtain ⟨j, hj, heq⟩ := he
    rw [← heq]
    exact ⟨spec.members[m], by simp [hm], by simp [hj]⟩
  · rintro ⟨mem, hm, hj⟩
    obtain ⟨hm_lt, rfl⟩ := List.getElem?_eq_some_iff.mp hm
    obtain ⟨hj_lt, hcj⟩ := List.getElem?_eq_some_iff.mp hj
    refine ⟨spec.members[e.1].ctors.mapIdx fun j c => (e.1, j, c), ?_, ?_⟩
    · rw [List.mem_mapIdx]; exact ⟨e.1, hm_lt, rfl⟩
    · rw [List.mem_mapIdx]
      refine ⟨e.2.1, hj_lt, ?_⟩
      cases e with | mk e1 e2 => cases e2 with | mk e21 e22 => dsimp only at hcj ⊢; rw [hcj]

private theorem flatCtors_idx_nodup_mh (spec : UniformBlockSpec .anon) :
    (spec.flatCtors.map fun e => (e.1, e.2.1)).Nodup := by
  unfold UniformBlockSpec.flatCtors
  have go : ∀ (k : Nat) (ms : List (UniformMemberSpec .anon)),
      ((ms.mapIdx (fun m mem => mem.ctors.mapIdx fun j c => (k + m, j, c))).flatten.map
        fun e => (e.1, e.2.1)).Nodup := by
    intro k ms
    induction ms generalizing k with
    | nil => simp
    | cons mem rest ih =>
      simp only [List.mapIdx_cons, Nat.add_zero, List.flatten_cons, List.map_append, List.nodup_append]
      have hhd : ((mem.ctors.mapIdx fun j c => (k, j, c)).map fun e => (e.1, e.2.1)).Nodup := by
        have heq : ((mem.ctors.mapIdx fun j c => (k, j, c)).map fun e => (e.1, e.2.1)) =
            (List.range mem.ctors.length).map fun j => (k, j) := by
          apply List.ext_getElem (by simp)
          intro i hi₁ hi₂
          simp
        rw [heq]
        exact List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2)
      have htl : ((rest.mapIdx (fun m mem' => mem'.ctors.mapIdx fun j c => (k + (m + 1), j, c))).flatten.map
          fun e => (e.1, e.2.1)).Nodup := by
        have hrew : (rest.mapIdx fun m mem' => mem'.ctors.mapIdx fun j c => (k + (m + 1), j, c)) =
            (rest.mapIdx fun m mem' => mem'.ctors.mapIdx fun j c => ((k + 1) + m, j, c)) := by
          apply List.ext_getElem (by simp)
          intro i hi₁ hi₂
          simp only [List.getElem_mapIdx]
          congr 1; funext j c; congr 1; omega
        rw [hrew]
        exact ih (k + 1)
      refine ⟨hhd, htl, fun x hx y hy heq => ?_⟩
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j₁, _, rfl⟩ := List.mem_mapIdx.mp he₁
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hy
      obtain ⟨l, hl, he₂'⟩ := List.mem_flatten.mp he₂
      obtain ⟨m₂, _, rfl⟩ := List.mem_mapIdx.mp hl
      obtain ⟨j₂, _, rfl⟩ := List.mem_mapIdx.mp he₂'
      have hk := (Prod.mk.inj heq).1
      dsimp only at hk
      omega
  simpa using go 0 spec.members

private theorem flatCtors_names_nodup_mh (spec : UniformBlockSpec .anon)
    (hinj : ∀ e₁ ∈ spec.flatCtors, ∀ e₂ ∈ spec.flatCtors,
      e₁.2.2.cv.name = e₂.2.2.cv.name → e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1) :
    (spec.flatCtors.map fun e => e.2.2.cv.name).Nodup := by
  have hidx := flatCtors_idx_nodup_mh spec
  have hnd : spec.flatCtors.Nodup := List.Nodup.of_map _ hidx
  refine List.nodup_map_iff_inj_on hnd |>.mpr fun e₁ he₁ e₂ he₂ heq => ?_
  have ⟨h1, h2⟩ := hinj e₁ he₁ e₂ he₂ heq
  obtain ⟨mem₁, hm₁, hj₁⟩ := (mem_flatCtors_iff_mh spec e₁).mp he₁
  obtain ⟨mem₂, hm₂, hj₂⟩ := (mem_flatCtors_iff_mh spec e₂).mp he₂
  rcases e₁ with ⟨m₁, j₁, c₁⟩
  rcases e₂ with ⟨m₂, j₂, c₂⟩
  dsimp only at h1 h2 hm₁ hm₂ hj₁ hj₂
  subst h1 h2
  rw [hm₁] at hm₂; cases hm₂
  rw [hj₁] at hj₂; cases hj₂
  rfl

private theorem buildModeledTables_mem_iff (lps : List LevelParam) (nP : Nat) (resSort : Level)
    (members : List Decl.ModeledMemberData) (sortsss : List (List (List Level)))
    (tbl : ProjTable .anon) :
    tbl ∈ buildModeledTables lps nP resSort members sortsss ↔
      resSort.isNeverZero = true ∧
      ∃ m < members.length, ∃ M cA0 sorts0 bodies,
        members[m]? = some M ∧
        sortsss[m]? = some [sorts0] ∧
        M.nIdx = 0 ∧
        M.ctorsA = [cA0] ∧
        0 < cA0.2 ∧
        Ix.Kernel.structProjBodies M.cvA.name nP cA0.2 cA0.1.type = some bodies ∧
        tbl = ⟨M.cvA.name, lps, nP, cA0.1.name, cA0.2, resSort, bodies,
          Ix.Kernel.structProjGuards cA0.1.type nP cA0.2 sorts0, 1⟩ := by
  unfold buildModeledTables
  cases hnz : resSort.isNeverZero with
  | false => simp
  | true =>
    simp only [↓reduceIte, true_and, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨m, hm, hmatch⟩
      cases hM : members[m]? with
      | none => simp [hM] at hmatch
      | some M =>
        cases hss : sortsss[m]? with
        | none => simp [hM, hss] at hmatch
        | some ss =>
          cases ss with
          | nil => simp [hM, hss] at hmatch
          | cons sorts0 rest =>
            cases rest with
            | cons _ _ => simp [hM, hss] at hmatch
            | nil =>
              simp only [hM, hss] at hmatch
              by_cases hni : M.nIdx = 0
              · simp only [hni, beq_self_eq_true, ↓reduceIte] at hmatch
                cases hca : M.ctorsA with
                | nil => simp [hca] at hmatch
                | cons cA0 restC =>
                  cases restC with
                  | cons _ _ => simp [hca] at hmatch
                  | nil =>
                    simp only [hca] at hmatch
                    by_cases hnf : 0 < cA0.2
                    · simp only [hnf, ↓reduceIte] at hmatch
                      cases hb : Ix.Kernel.structProjBodies M.cvA.name nP cA0.2 cA0.1.type with
                      | none => simp [hb] at hmatch
                      | some bodies =>
                        simp only [hb, Option.some.injEq] at hmatch
                        exact ⟨m, hm, M, cA0, sorts0, bodies, hM, hss, hni, hca, hnf, hb, hmatch.symm⟩
                    · simp [hnf] at hmatch
              · have hbf : (M.nIdx == 0) = false := beq_false_of_ne hni
                simp [hbf] at hmatch
    · rintro ⟨m, hm, M, cA0, sorts0, bodies, hM, hss, hni, hca, hnf, hb, rfl⟩
      exact ⟨m, hm, by simp [hM, hss, hni, hca, hnf, hb]⟩

private theorem filterMap_nodup_of_inj_mh {α β γ : Type*} (l : List α) (f : α → Option β)
    (g : β → γ) (hl : l.Nodup)
    (hinj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, ∀ b₁ b₂, f a₁ = some b₁ → f a₂ = some b₂ → g b₁ = g b₂ → a₁ = a₂) :
    ((l.filterMap f).map g).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hl
    have ih' := ih hrest (fun x hx y hy b₁ b₂ h1 h2 hg =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) b₁ b₂ h1 h2 hg)
    simp only [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih'
    | some b =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih'⟩
      obtain ⟨b', hb', hgb⟩ := List.mem_map.mp hmem
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb'
      have heq := hinj a List.mem_cons_self a' (List.mem_cons_of_mem _ ha') b b' hfa hfa' hgb.symm
      exact hnot (heq ▸ ha')

private theorem find?_append_left_of_nodup_mh {env : Env .anon} {xs : List (ConstantInfo .anon)}
    (hnd : (xs.map ConstantInfo.name).Nodup) {c : ConstantInfo .anon} (hc : c ∈ xs) :
    (⟨xs ++ env.consts⟩ : Env .anon).find? c.name = some c := by
  have h1 := Ix.Kernel.Model.Uniform.consInfos_find?_mem env xs.reverse
    (by simpa [List.map_reverse] using hnd) c (List.mem_reverse.mpr hc)
  rwa [Ix.Kernel.Model.Uniform.consInfos_eq_append, List.reverse_reverse] at h1

private theorem find?_envExt_eq_mh {env₁ env₂ : Env .anon} {k : Core.KKey} {ci₁ ci₂ : ConstantInfo .anon}
    (hext : EnvExt env₁ env₂) (h1 : env₁.find? k = some ci₁) (h2 : env₂.find? k = some ci₂) :
    ci₁ = ci₂ := by
  have h1' := hext.find h1
  rw [h2] at h1'
  exact (Option.some.inj h1').symm

private theorem keyIn_of_annotates_pair_mh {k : Core.KKey} :
    ∀ {e₁ e₂ e : Core.KExpr}, Annotates e₁ e → Annotates e₂ e → KeyIn k e₁ → KeyIn k e₂
  | _, _, _, .bvar, .bvar, h => h
  | _, _, _, .fvar h1, .fvar h2, .fvarTy hk => .fvarTy (keyIn_of_annotates_pair_mh h1 h2 hk)
  | _, _, _, .sort, .sort, h => h
  | _, _, _, .const, .const, h => h
  | _, _, _, .lit, .lit, h => h
  | _, _, _, .app hf1 _, .app hf2 _, .appFn hk => .appFn (keyIn_of_annotates_pair_mh hf1 hf2 hk)
  | _, _, _, .app _ ha1, .app _ ha2, .appArg hk => .appArg (keyIn_of_annotates_pair_mh ha1 ha2 hk)
  | _, _, _, .lam ht1 _, .lam ht2 _, .lamTy hk => .lamTy (keyIn_of_annotates_pair_mh ht1 ht2 hk)
  | _, _, _, .lam _ hb1, .lam _ hb2, .lamBody hk => .lamBody (keyIn_of_annotates_pair_mh hb1 hb2 hk)
  | _, _, _, .forallE ht1 _, .forallE ht2 _, .allTy hk => .allTy (keyIn_of_annotates_pair_mh ht1 ht2 hk)
  | _, _, _, .forallE _ hb1, .forallE _ hb2, .allBody hk => .allBody (keyIn_of_annotates_pair_mh hb1 hb2 hk)
  | _, _, _, .proj _, .proj _, .proj i _ => .proj i _
  | _, _, _, .proj he1, .proj he2, .projBody hk => .projBody (keyIn_of_annotates_pair_mh he1 he2 hk)
  | _, _, _, .letE h1, .letE h2, hk => keyIn_of_annotates_pair_mh h1 h2 hk

private theorem loadedAt_read_annotates_mh {t : Ix.Kernel.RoleTable}
    {blob : _root_.Address → Option ByteArray} {src : Ixon.Constant}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Key .anon))} {nl : Nat} {root : F}
    {e : Ixon.Expr} {w : Core.KExpr}
    (h : FamilyFlat.loadedAt t blob src self nl root e = some w) :
    ∃ e₀, (exprReader t blob src id self).read e = .ok e₀ ∧ Annotates w e₀ := by
  unfold FamilyFlat.loadedAt at h
  cases hr : (exprReader t blob src id self).read e with
  | error _ => rw [hr] at h; cases h
  | ok e₀ =>
    rw [hr] at h
    exact ⟨e₀, rfl, canonAnn_annotates h⟩

private theorem find_isSome_of_constsResolve_keyIn_mh {env : Env .anon} {k : Core.KKey} :
    ∀ {e : Core.KExpr}, e.hasFvar = false → e.constsResolve env = true → KeyIn k e →
      (env.find? k).isSome = true
  | .bvar _, _, _, h | .sort _, _, _, h | .lit _, _, _, h => nomatch h
  | .fvar _ _, hfv, _, _ => by simp [Expr.hasFvar] at hfv
  | .const _ _, _, hr, .const _ => by simpa [Expr.constsResolve] using hr
  | .app f a, hfv, hr, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    cases h with
    | appFn h1 => exact find_isSome_of_constsResolve_keyIn_mh hfv.1 hr.1 h1
    | appArg h2 => exact find_isSome_of_constsResolve_keyIn_mh hfv.2 hr.2 h2
  | .lam t b _, hfv, hr, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    cases h with
    | lamTy h1 => exact find_isSome_of_constsResolve_keyIn_mh hfv.1 hr.1 h1
    | lamBody h2 => exact find_isSome_of_constsResolve_keyIn_mh hfv.2 hr.2 h2
  | .forallE t b _, hfv, hr, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    cases h with
    | allTy h1 => exact find_isSome_of_constsResolve_keyIn_mh hfv.1 hr.1 h1
    | allBody h2 => exact find_isSome_of_constsResolve_keyIn_mh hfv.2 hr.2 h2
  | .letE t v b _, hfv, hr, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    cases h with
    | letTy h1 => exact find_isSome_of_constsResolve_keyIn_mh hfv.1.1 hr.1.1 h1
    | letVal h2 => exact find_isSome_of_constsResolve_keyIn_mh hfv.1.2 hr.1.2 h2
    | letBody h3 => exact find_isSome_of_constsResolve_keyIn_mh hfv.2 hr.2 h3
  | .proj _ _ x, hfv, hr, h => by
    simp only [Expr.hasFvar] at hfv
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    cases h with
    | proj => exact hr.1
    | projBody h1 => exact find_isSome_of_constsResolve_keyIn_mh hfv hr.2 h1

private theorem exprMemberFree_singleton_false_of_keyIn_mh {k : Core.KKey} :
    ∀ {e : Core.KExpr}, e.hasFvar = false → KeyIn k e → exprMemberFree [k] e = false
  | .bvar _, _, h | .sort _, _, h | .lit _, _, h => nomatch h
  | .fvar _ _, hfv, _ => by simp [Expr.hasFvar] at hfv
  | .const _ _, _, .const _ => by simp [exprMemberFree]
  | .app f a, hfv, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    cases h with
    | appFn h1 => exact Or.inl (exprMemberFree_singleton_false_of_keyIn_mh hfv.1 h1)
    | appArg h2 => exact Or.inr (exprMemberFree_singleton_false_of_keyIn_mh hfv.2 h2)
  | .lam t b _, hfv, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    cases h with
    | lamTy h1 => exact Or.inl (exprMemberFree_singleton_false_of_keyIn_mh hfv.1 h1)
    | lamBody h2 => exact Or.inr (exprMemberFree_singleton_false_of_keyIn_mh hfv.2 h2)
  | .forallE t b _, hfv, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    cases h with
    | allTy h1 => exact Or.inl (exprMemberFree_singleton_false_of_keyIn_mh hfv.1 h1)
    | allBody h2 => exact Or.inr (exprMemberFree_singleton_false_of_keyIn_mh hfv.2 h2)
  | .letE t v b _, hfv, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    cases h with
    | letTy h1 => exact Or.inl (Or.inl (exprMemberFree_singleton_false_of_keyIn_mh hfv.1.1 h1))
    | letVal h2 => exact Or.inl (Or.inr (exprMemberFree_singleton_false_of_keyIn_mh hfv.1.2 h2))
    | letBody h3 => exact Or.inr (exprMemberFree_singleton_false_of_keyIn_mh hfv.2 h3)
  | .proj _ _ x, hfv, h => by
    simp only [exprMemberFree, Bool.and_eq_false_iff]
    cases h with
    | proj => exact Or.inl (by simp)
    | projBody h1 => exact Or.inr (exprMemberFree_singleton_false_of_keyIn_mh hfv h1)

private theorem exprMemberFree_substBVarsPh_mh {names : List Core.KKey} {nP : Nat} :
    ∀ {c : Nat} (e : Core.KExpr),
      exprMemberFree names (substBVarsPh nP c e) = exprMemberFree names e
  | c, .bvar i => by
    simp only [substBVarsPh]
    split <;> rfl
  | _, .fvar _ _ | _, .sort _ | _, .const _ _ | _, .lit _ => rfl
  | c, .app f a => by
    simp only [substBVarsPh, exprMemberFree, exprMemberFree_substBVarsPh_mh f,
      exprMemberFree_substBVarsPh_mh a]
  | c, .lam t b _ => by
    simp only [substBVarsPh, exprMemberFree, exprMemberFree_substBVarsPh_mh t,
      exprMemberFree_substBVarsPh_mh (c := c + 1) b]
  | c, .forallE t b _ => by
    simp only [substBVarsPh, exprMemberFree, exprMemberFree_substBVarsPh_mh t,
      exprMemberFree_substBVarsPh_mh (c := c + 1) b]
  | c, .letE t v b _ => by
    simp only [substBVarsPh, exprMemberFree, exprMemberFree_substBVarsPh_mh t,
      exprMemberFree_substBVarsPh_mh v, exprMemberFree_substBVarsPh_mh (c := c + 1) b]
  | c, .proj _ _ x => by
    simp only [substBVarsPh, exprMemberFree, exprMemberFree_substBVarsPh_mh x]

private theorem exprMemberFree_of_exprEqPW_mh {names : List Core.KKey} :
    ∀ {e₁ e₂ : Core.KExpr}, ExprEqPW e₁ e₂ →
      exprMemberFree names e₁ = exprMemberFree names e₂
  | .bvar _, .bvar _, _ | .fvar _ _, .fvar _ _, _ | .sort _, .sort _, _ | .lit _, .lit _, _ => rfl
  | .const _ _, .const _ _, ⟨hk, _, _⟩ => by simp [exprMemberFree, hk]
  | .app _ _, .app _ _, ⟨hf, ha⟩ => by
    simp [exprMemberFree, exprMemberFree_of_exprEqPW_mh hf, exprMemberFree_of_exprEqPW_mh ha]
  | .lam _ _ _, .lam _ _ _, ⟨ht, hb, _⟩ => by
    simp [exprMemberFree, exprMemberFree_of_exprEqPW_mh ht, exprMemberFree_of_exprEqPW_mh hb]
  | .forallE _ _ _, .forallE _ _ _, ⟨ht, hb, _⟩ => by
    simp [exprMemberFree, exprMemberFree_of_exprEqPW_mh ht, exprMemberFree_of_exprEqPW_mh hb]
  | .letE _ _ _ _, .letE _ _ _ _, ⟨ht, hv, hb⟩ => by
    simp [exprMemberFree, exprMemberFree_of_exprEqPW_mh ht, exprMemberFree_of_exprEqPW_mh hv,
      exprMemberFree_of_exprEqPW_mh hb]
  | .proj _ _ _, .proj _ _ _, ⟨hs, _, hx⟩ => by
    simp [exprMemberFree, hs, exprMemberFree_of_exprEqPW_mh hx]
  | .bvar _, .fvar _ _, h | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h
  | .bvar _, .lam _ _ _, h | .bvar _, .forallE _ _ _, h | .bvar _, .letE _ _ _ _, h | .bvar _, .lit _, h | .bvar _, .proj _ _ _, h
  | .fvar _ _, .bvar _, h | .fvar _ _, .sort _, h | .fvar _ _, .const _ _, h | .fvar _ _, .app _ _, h
  | .fvar _ _, .lam _ _ _, h | .fvar _ _, .forallE _ _ _, h | .fvar _ _, .letE _ _ _ _, h | .fvar _ _, .lit _, h | .fvar _ _, .proj _ _ _, h
  | .sort _, .bvar _, h | .sort _, .fvar _ _, h | .sort _, .const _ _, h | .sort _, .app _ _, h
  | .sort _, .lam _ _ _, h | .sort _, .forallE _ _ _, h | .sort _, .letE _ _ _ _, h | .sort _, .lit _, h | .sort _, .proj _ _ _, h
  | .const _ _, .bvar _, h | .const _ _, .fvar _ _, h | .const _ _, .sort _, h | .const _ _, .app _ _, h
  | .const _ _, .lam _ _ _, h | .const _ _, .forallE _ _ _, h | .const _ _, .letE _ _ _ _, h | .const _ _, .lit _, h | .const _ _, .proj _ _ _, h
  | .app _ _, .bvar _, h | .app _ _, .fvar _ _, h | .app _ _, .sort _, h | .app _ _, .const _ _, h
  | .app _ _, .lam _ _ _, h | .app _ _, .forallE _ _ _, h | .app _ _, .letE _ _ _ _, h | .app _ _, .lit _, h | .app _ _, .proj _ _ _, h
  | .lam _ _ _, .bvar _, h | .lam _ _ _, .fvar _ _, h | .lam _ _ _, .sort _, h | .lam _ _ _, .const _ _, h
  | .lam _ _ _, .app _ _, h | .lam _ _ _, .forallE _ _ _, h | .lam _ _ _, .letE _ _ _ _, h | .lam _ _ _, .lit _, h | .lam _ _ _, .proj _ _ _, h
  | .forallE _ _ _, .bvar _, h | .forallE _ _ _, .fvar _ _, h | .forallE _ _ _, .sort _, h | .forallE _ _ _, .const _ _, h
  | .forallE _ _ _, .app _ _, h | .forallE _ _ _, .lam _ _ _, h | .forallE _ _ _, .letE _ _ _ _, h | .forallE _ _ _, .lit _, h | .forallE _ _ _, .proj _ _ _, h
  | .letE _ _ _ _, .bvar _, h | .letE _ _ _ _, .fvar _ _, h | .letE _ _ _ _, .sort _, h | .letE _ _ _ _, .const _ _, h
  | .letE _ _ _ _, .app _ _, h | .letE _ _ _ _, .lam _ _ _, h | .letE _ _ _ _, .forallE _ _ _, h | .letE _ _ _ _, .lit _, h | .letE _ _ _ _, .proj _ _ _, h
  | .lit _, .bvar _, h | .lit _, .fvar _ _, h | .lit _, .sort _, h | .lit _, .const _ _, h
  | .lit _, .app _ _, h | .lit _, .lam _ _ _, h | .lit _, .forallE _ _ _, h | .lit _, .letE _ _ _ _, h | .lit _, .proj _ _ _, h
  | .proj _ _ _, .bvar _, h | .proj _ _ _, .fvar _ _, h | .proj _ _ _, .sort _, h | .proj _ _ _, .const _ _, h
  | .proj _ _ _, .app _ _, h | .proj _ _ _, .lam _ _ _, h | .proj _ _ _, .forallE _ _ _, h | .proj _ _ _, .letE _ _ _ _, h | .proj _ _ _, .lit _, h =>
    False.elim h

private theorem basisRows_no_defn_mh :
    StoreInhabit.basisRows.all (fun e =>
      match e.2.info with | .defn _ | .dPrj _ => false | _ => true) = true := by
  decide +kernel

private theorem basisRows_muts_no_refs_mh :
    StoreInhabit.basisRows.all (fun e =>
      match e.2.info with | .muts _ => e.2.refs.isEmpty | _ => true) = true := by
  decide +kernel

private theorem basisKind_declsA_role_mh :
    ([Ix.Kernel.BasisKind.eqK, .natK, .punitK, .emptyK, .falseK, .quotK]).all (fun kind =>
      (kind.declsA : List (ConstantInfo .anon)).all fun ci =>
        match ci.name with
        | .role r => TableInhabit.basisRoleOrder.contains r
        | _ => false) = true := by
  decide +kernel

private theorem basisRoleOrder_prelude_inStore_mh :
    TableInhabit.basisRoleOrder.all (fun r =>
      preludeRoles.contains r &&
      (RoleVal.committedDefaultRoleTable.addressOf? r).any StoreInhabit.hasKey) = true := by
  decide +kernel

private theorem reservedBasisNames_role_mh :
    Ix.Kernel.reservedBasisNames.all (fun (k : Core.KKey) =>
      match k with
      | .role r => TableInhabit.basisRoleOrder.contains r
      | _ => false) = true := by
  decide +kernel

private theorem pinnedBasis_role_mh {ci : ConstantInfo .anon} (h : PinnedBasis ci) :
    ∃ r ∈ TableInhabit.basisRoleOrder, ci.name = .role r := by
  obtain ⟨kind, hmem⟩ := h
  have hk_in : kind ∈ ([Ix.Kernel.BasisKind.eqK, .natK, .punitK, .emptyK, .falseK, .quotK]) := by
    cases kind <;> simp
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp basisKind_declsA_role_mh kind hk_in) ci hmem
  cases hn : ci.name with
  | role r =>
    rw [hn] at h1
    exact ⟨r, List.mem_of_elem_eq_true h1, rfl⟩
  | id _ => rw [hn] at h1; cases h1
  | aux _ _ => rw [hn] at h1; cases h1

private theorem committedDefaultRoleTable_wf_mh : RoleVal.committedDefaultRoleTable.wf = true := by
  obtain ⟨b₀, t₀, hdef, hadm⟩ := IxVM.Refinement.Assembly.defaultAdmits
  have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
    RoleVal.admitBinding_committedDefault hdef hadm
  have hchk : t₀.check = .ok () :=
    ((IxVM.V05.admitBinding_ok_iff _ t₀).mp hadm).wellFormed
  rw [← ht₀]; unfold Ix.Kernel.RoleTable.wf; rw [hchk]; rfl

private theorem basisRole_in_basisStore_mh {t : Ix.Kernel.RoleTable} (htwf : t.wf = true)
    (hpin : PreludePinned t) {r : Ix.Kernel.Role} (hr : r ∈ TableInhabit.basisRoleOrder) :
    ∃ a c, t.addressOf? r = some a ∧ Core.keyOf t a = .role r ∧
      recordOf StoreInhabit.basisStore a = some c ∧ (a, c) ∈ StoreInhabit.basisRows := by
  obtain ⟨b₀, t₀, hdef, hadm, hpre⟩ := hpin
  have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
    RoleVal.admitBinding_committedDefault hdef hadm
  have hrb := List.all_eq_true.mp basisRoleOrder_prelude_inStore_mh r hr
  simp only [Bool.and_eq_true] at hrb
  have hpre_r : r ∈ preludeRoles := List.mem_of_elem_eq_true hrb.1
  have had_eq : t.addressOf? r = RoleVal.committedDefaultRoleTable.addressOf? r := by
    rw [hpre r hpre_r, ht₀]
  cases ha : RoleVal.committedDefaultRoleTable.addressOf? r with
  | none => rw [ha] at hrb; cases hrb.2
  | some a =>
    rw [ha] at hrb had_eq
    have hhk : StoreInhabit.hasKey a = true := hrb.2
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (StoreInhabit.isSome_of_hasKey hhk)
    exact ⟨a, c, had_eq, Core.keyOf_of_addressOf htwf had_eq, hc, StoreInhabit.store_record_inv hc⟩

private theorem keyOf_of_keyAddr_find_mh {t : Ix.Kernel.RoleTable} {R_use : Ixon.Env}
    {env : Env .anon} (htwf : t.wf = true)
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci)
    {k : Core.KKey} {a : _root_.Address}
    (hf : (env.find? k).isSome = true) (ha : FamilyFlat.keyAddr t k = some a) :
    Core.keyOf t a = k := by
  cases hk : k with
  | role r =>
    simp only [hk, FamilyFlat.keyAddr] at ha
    exact Core.keyOf_of_addressOf htwf ha
  | aux _ _ => simp only [hk, FamilyFlat.keyAddr] at ha; cases ha
  | id a0 =>
    simp only [hk, FamilyFlat.keyAddr, Option.some.injEq] at ha
    subst ha
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hk ▸ hf)
    have hname : ci.name = .id a0 := Core.WhnfAux.name_of_find hci
    have hmem : ci ∈ env.consts := Ix.Kernel.Semantics.Env.find?_mem hci
    have hnot_aux : isModelAux ci = false := by simp [isModelAux, hname]
    have hcl : ci ∈ (claimedEnv env).consts := by
      simp [claimedEnv, List.mem_filter, hmem, hnot_aux]
    rcases hprov ci hcl with ⟨tbl, rfl⟩ | hpb | ⟨a', hkept⟩
    · simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName, Ix.Kernel.auxKey] at hname
    · obtain ⟨r, -, hr⟩ := pinnedBasis_role_mh hpb
      rw [hname] at hr; cases hr
    · have heq : Core.keyOf t a' = .id a0 := (keptIn_name hkept).symm.trans hname
      have hka := FamilyFlat.keyAddr_keyOf htwf a'
      rw [← LoadedReads.keyOf_eq, heq, FamilyFlat.keyAddr, Option.some.injEq] at hka
      exact hka ▸ heq

private theorem before_unfold_of_prov_mh {t : Ix.Kernel.RoleTable} {R_use : Ixon.Env}
    {env : Env .anon} (htwf : t.wf = true) (hpin : PreludePinned t)
    (hwf : Ix.Kernel.EnvWF env)
    (hR_env : ∀ x : _root_.Address, (env.find? (Core.keyOf t x)).isSome = true → Held R_use x)
    (hR_bas : ∀ a c, recordOf StoreInhabit.basisStore a = some c → recordOf R_use a = some c)
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    ∀ (E' : Ixon.Env),
      (∀ y c, recordOf R_use y = some c → recordOf E' y = some c) →
      (∀ y b, R_use.blobs.get? y = some b → E'.blobs.get? y = some b) →
      ∀ k us v,
        (∀ a, (FamilyRecon.ReconView.ofStore t E').addr k = some a →
          (env.find? (Core.keyOf t a)).isSome = true) →
        (FamilyRecon.ReconView.ofStore t E').unfold k us = some (some v) →
        FamilyRecon.RKeysAt (FamilyRecon.ReconView.ofStore t E')
          (fun a => (env.find? (Core.keyOf t a)).isSome = true) v := by
  intro E' hle' hblob' k us v hka hunf
  obtain ⟨a, n, w, ha_k, hdef, rfl⟩ := FamilyRecon.unfoldAt_inv hunf
  have ha_set : (env.find? (Core.keyOf t a)).isSome = true := hka a ha_k
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp ha_set
  have hname_ci : ci.name = Core.keyOf t a := Core.WhnfAux.name_of_find hci
  obtain ⟨hcl_ci, -⟩ := seed_claimed hci
  obtain ⟨c, hcE', hdef_cases⟩ := FamilyRecon.defnAt_inv hdef
  have ha_R : Held R_use a := hR_env a ha_set
  obtain ⟨cR, hcR⟩ := Option.isSome_iff_exists.mp ha_R
  have hc_eq : c = cR := Option.some.inj (hcE'.symm.trans (hle' a cR hcR))
  subst c
  rcases hprov ci hcl_ci with ⟨tbl, rfl⟩ | hpb | ⟨a', hkept⟩
  · exfalso
    have hb := Decl.isBaseKey_keyOf t a
    rw [← hname_ci] at hb
    simp [ConstantInfo.name, ConstantInfo.toConstantVal, Ix.Kernel.projTableName,
      Ix.Kernel.auxKey, Decl.isBaseKey] at hb
  · obtain ⟨r, hr_ord, hr_name⟩ := pinnedBasis_role_mh hpb
    obtain ⟨a_b, c_b, _, hkb, hcb_st, hcb_row⟩ := basisRole_in_basisStore_mh htwf hpin hr_ord
    have ha_eq : a = a_b := Core.keyOf_inj htwf (hname_ci.symm.trans (hr_name.trans hkb.symm))
    subst a_b
    have hcb_R : recordOf R_use a = some c_b := hR_bas a c_b hcb_st
    have hceq : cR = c_b := Option.some.inj (hcR.symm.trans hcb_R)
    subst c_b
    have hno := List.all_eq_true.mp basisRows_no_defn_mh (a, cR) hcb_row
    rcases hdef_cases with ⟨d, hinfo, -⟩ | ⟨p, _, _, _, hinfo, -⟩ <;> rw [hinfo] at hno <;> cases hno
  · have ha_eq : a' = a := Core.keyOf_inj htwf ((keptIn_name hkept).symm.trans hname_ci)
    subst a'
    obtain ⟨-, ci₀, ⟨c₀, hc₀, hrr⟩, hst⟩ := hkept
    have hc₀_eq : c₀ = cR := Option.some.inj (hc₀.symm.trans hcR)
    subst c₀
    have hval_res : ∀ (src : Ixon.Constant)
        (self : Nat → Option (Ix.Kernel.Reader.ReadM (Key .anon))) (d : Ixon.Definition)
        (nl : Nat) (root : F),
        d.kind = .defn →
        DefnReads (exprReader t (fun y => R_use.blobs.get? y) src id self) (Core.keyOf t a) d ci₀ →
        FamilyFlat.loadedAt t (fun y => E'.blobs.get? y) src self nl root d.value = some w →
        FamilyRecon.RKeysAt (FamilyRecon.ReconView.ofStore t E')
          (fun x => (env.find? (Core.keyOf t x)).isSome = true)
          (FamilyFlat.exprInstLevels us w) := by
      intro src self d nl root hkind hdr hld
      obtain ⟨ty₀, val₀, _, hrv₀, hsh⟩ := hdr
      obtain ⟨w₀, hrw₀, hann_w⟩ := loadedAt_read_annotates_mh hld
      have hrv' := ReaderReads.exprReader_mono hblob' hrv₀
      have hw₀_eq : w₀ = val₀ := Except.ok.inj (hrw₀.symm.trans hrv')
      subst w₀
      have hci_defn : ∃ cv val hint, ci = .defnInfo cv val hint ∧ Annotates val val₀ := by
        rw [hkind] at hsh
        obtain ⟨hint₀, rfl⟩ := hsh
        cases ci with
        | defnInfo cv val hint => exact ⟨cv, val, hint, rfl, hst.2.1⟩
        | _ => exact False.elim hst.2
      obtain ⟨cv, val, hint, rfl, hann_val⟩ := hci_defn
      have hwf_val := (hwf _ (Ix.Kernel.Semantics.Env.find?_mem hci)).2.2.2.2.1 cv val hint rfl
      intro k' hk' a' ha'
      have hk_w : KeyIn k' w := FamilyFlat.keyIn_exprInstLevels w hk'
      have hk_val : KeyIn k' val := keyIn_of_annotates_pair_mh hann_w hann_val hk_w
      have hk_find : (env.find? k').isSome = true :=
        find_isSome_of_constsResolve_keyIn_mh hwf_val.1 hwf_val.2.2.1 hk_val
      rwa [keyOf_of_keyAddr_find_mh htwf hprov hk_find ha']
    rcases hdef_cases with ⟨d, hinfo, hld⟩ | ⟨p, cb', ms', d, hinfo, hcbE', hcb_i, hms_i, hld⟩
    · have hkind : d.kind = .defn := by
        unfold FamilyRecon.defnAt at hdef
        simp only [hcE', hinfo] at hdef
        cases hk_d : d.kind <;> simp [hk_d] at hdef
        rfl
      rw [hinfo] at hrr
      exact hval_res cR (soloSelf t a) d d.lvls.toNat 1 hkind hrr.2 hld
    · have hkind : d.kind = .defn := by
        unfold FamilyRecon.defnAt at hdef
        simp only [hcE', hinfo, hcbE', hcb_i, hms_i] at hdef
        cases hk_d : d.kind <;> simp [hk_d] at hdef
        rfl
      rw [hinfo] at hrr
      obtain ⟨cb₀, ms₀, d₀, hmat, hdr⟩ := hrr
      have hcb₀_eq : cb₀ = cb' := Option.some.inj ((hle' p.block cb₀ hmat.1).symm.trans hcbE')
      subst cb₀
      have hms₀_eq : ms₀ = ms' := Ixon.ConstantInfo.muts.inj (hmat.2.1.symm.trans hcb_i)
      subst ms₀
      have hd₀_eq : d₀ = d := Ixon.MutConst.defn.inj (Option.some.inj (hmat.2.2.1.symm.trans hms_i))
      subst d₀
      exact hval_res cb' (blockSelf t p.block ms') d d.lvls.toNat
        (FamilyFlat.mutsRoot ms' p.idx.toNat + 1) hkind hdr hld

private theorem before_root_ctors_mh {t : Ix.Kernel.RoleTable} {R_use : Ixon.Env}
    {env : Env .anon} {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hcb_R : recordOf R_use B = some cb) (hmuts : cb.info = .muts ms)
    (hinds : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind)
    (hstored : Decl.UsedRefsStored t env cb)
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    ∀ (E' : Ixon.Env),
      (∀ y c, recordOf R_use y = some c → recordOf E' y = some c) →
      ∀ m < ms.size, ∀ ind, ms[m]? = some (.indc ind) → ∀ j < ind.ctors.size, ∀ cty np,
      (FamilyRecon.ReconView.ofStore t E').ctor B m j = some (cty, np) →
      ∀ k, KeyIn k cty →
        k ∉ ((List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i)) →
        ∀ a, (FamilyRecon.ReconView.ofStore t E').addr k = some a →
          (env.find? (Core.keyOf t a)).isSome = true := by
  intro E' hle' m _ ind hind j _ cty np hct k hk hnm a ha
  obtain ⟨cb', ms', ind', ct', hcb', hcb'_i, hms'_m, hct'_j, hld⟩ := FamilyRecon.ctorAt_inv hct
  have hcb_eq : cb' = cb := Option.some.inj (hcb'.symm.trans (hle' B cb hcb_R))
  subst cb'
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb'_i.symm.trans hmuts)
  subst ms'
  have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms'_m.symm.trans hind))
  subst ind'
  obtain ⟨e₀, hre₀, hke₀⟩ := FamilyFlat.keyIn_of_loadedAt hld hk
  have hcmem : ct' ∈ ind.ctors.toList :=
    List.mem_of_getElem? (show ind.ctors.toList[j]? = some ct' by rw [Array.getElem?_toList]; exact hct'_j)
  have hP : (env.find? k).isSome = true ∨
      k ∈ ((List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i)) := by
    refine read_keys ht (P := fun k' => (env.find? k').isSome = true ∨
        k' ∈ ((List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i))) ?_ ?_ ?_ hre₀ k hke₀
    · intro idx hidx x hx
      rw [← Array.getElem?_toList] at hx
      obtain ⟨ci, hci⟩ := hstored idx hidx x hx
      exact Or.inl (by rw [← LoadedReads.keyOf_eq, hci]; rfl)
    · intro idx k' hself
      simp only [blockSelf, Option.map_eq_some_iff] at hself
      obtain ⟨mc, hmc, hpure⟩ := hself
      have hidx_lt : idx < ms.size := (Array.getElem?_eq_some_iff.mp hmc).1
      obtain ⟨ind_i, hind_i⟩ := hinds mc (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hmc))
      subst mc
      have hk'_eq : Core.keyOf t (Core.iprjAddr B idx) = k' := by
        rw [LoadedReads.keyOf_eq]
        exact Except.ok.inj hpure
      exact Or.inr (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_lt, hk'_eq⟩)
    · intro idx hidx
      exact FamilyRecon.mem_used_of_member hmuts hind idx
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ct', hcmem, hidx⟩))
  rcases hP with hfind | hmem
  · rwa [keyOf_of_keyAddr_find_mh htwf hprov hfind ha]
  · exact absurd hmem hnm

private theorem before_aux_ctor_one_mh {t : Ix.Kernel.RoleTable} {Ec R_use : Ixon.Env}
    {env : Env .anon} (ht : t.check = .ok ()) (htwf : t.wf = true) (hpin : PreludePinned t)
    (hdec : Ingress.EnvDecoded Ec) (hwf : Ix.Kernel.EnvWF env)
    (hnd_env : (env.consts.map (·.name)).Nodup)
    (hpins : ∀ (kind : Ix.Kernel.BasisKind),
      ∀ ci ∈ (kind.declsA : List (ConstantInfo .anon)), ci ∈ env.consts)
    (hInd : IndBlockFacts t Ec env)
    (hR_le_Ec : ∀ y c, recordOf R_use y = some c → recordOf Ec y = some c)
    (hR_cl : UsedClosed R_use)
    (hR_env : ∀ x : _root_.Address, (env.find? (Core.keyOf t x)).isSome = true → Held R_use x)
    (hR_bas : ∀ a c, recordOf StoreInhabit.basisStore a = some c → recordOf R_use a = some c)
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci)
    {E' : Ixon.Env}
    (hle' : ∀ y c, recordOf R_use y = some c → recordOf E' y = some c)
    (hblob' : ∀ y b, R_use.blobs.get? y = some b → E'.blobs.get? y = some b)
    {eAddr : _root_.Address} {cvC : ConstantVal .anon} {capsC : IndCaps .anon}
    (hfind_c : env.find? (Core.keyOf t eAddr) = some (.indInfo cvC capsC))
    {indD : FamilyRecon.IndData}
    (hindD : (FamilyRecon.ReconView.ofStore t E').ind eAddr = some (some indD))
    {j : Nat} {cty : Core.KExpr} {np : Nat} (hj_u64 : j < UInt64.size)
    (hct : (FamilyRecon.ReconView.ofStore t E').ctor indD.blk indD.idx j = some (cty, np))
    {k : Core.KKey} (hk : KeyIn k cty)
    {a : _root_.Address} (ha : (FamilyRecon.ReconView.ofStore t E').addr k = some a) :
    (env.find? (Core.keyOf t a)).isSome = true := by
  have hR_agree_Ec : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf Ec y = some c₂ → c₁ = c₂ :=
    fun y c₁ c₂ h1 h2 => Option.some.inj ((hR_le_Ec y c₁ h1).symm.trans h2)
  obtain ⟨cmE', ipE', cbE', msE', indE', hcmE', hcmE'_i, hcbE', hcbE'_i, hmsE'_i, _, hblkE'⟩ :=
    FamilyRecon.indDataAt_inv hindD
  obtain ⟨cbC', msC', indC', ctC', hcbC', hcbC'_i, hmsC'_i, hctC'_j, hldC⟩ :=
    FamilyRecon.ctorAt_inv hct
  have ha_R : Held R_use eAddr := hR_env eAddr (by rw [hfind_c]; rfl)
  obtain ⟨cmR, hcmR⟩ := Option.isSome_iff_exists.mp ha_R
  have hcm_eq : cmE' = cmR := Option.some.inj (hcmE'.symm.trans (hle' eAddr cmR hcmR))
  subst cmE'
  have hblk_R : Held R_use ipE'.block := by
    have h1 := (hR_cl.1 eAddr cmR hcmR).1; simp only [Ix.Cert.ownerOf, hcmE'_i] at h1; exact h1
  obtain ⟨cbR, hcbR⟩ := Option.isSome_iff_exists.mp hblk_R
  have hcb_eq1 : cbE' = cbR := Option.some.inj (hcbE'.symm.trans (hle' ipE'.block cbR hcbR))
  subst cbE'
  have hcb_eq2 : cbC' = cbR := Option.some.inj (hcbC'.symm.trans (hblkE' ▸ hcbE'))
  subst cbC'
  have hms_eq : msC' = msE' := Ixon.ConstantInfo.muts.inj (hcbC'_i.symm.trans hcbE'_i)
  subst msC'
  have hidx_eq : indD.idx = ipE'.idx.toNat := by
    change FamilyRecon.indDataAt t E' eAddr = some (some indD) at hindD
    unfold FamilyRecon.indDataAt at hindD
    simp only [hcmE', hcmE'_i, hcbE', hcbE'_i, hmsE'_i] at hindD
    cases hl : FamilyFlat.loadedAt t (fun y => E'.blobs.get? y) cbR (blockSelf t ipE'.block msE')
        indE'.lvls.toNat (FamilyFlat.mutsRoot msE' ipE'.idx.toNat) indE'.typ with
    | none => rw [hl] at hindD; simp at hindD
    | some ty =>
      rw [hl] at hindD; simp only [Option.some.injEq] at hindD; rw [← hindD]
  have hind_eq : indC' = indE' :=
    Ixon.MutConst.indc.inj (Option.some.inj ((hidx_eq ▸ hmsC'_i).symm.trans hmsE'_i))
  subst indC'
  rw [hblkE', hidx_eq] at hldC
  have hbasis_blk_keys : recordOf StoreInhabit.basisStore ipE'.block = some cbR →
      (env.find? (Core.keyOf t a)).isSome = true := by
    intro hcb_b
    have hno_refs : cbR.refs.isEmpty = true := by
      have h1 := List.all_eq_true.mp basisRows_muts_no_refs_mh (ipE'.block, cbR)
        (StoreInhabit.store_record_inv hcb_b)
      simpa [hcbE'_i] using h1
    obtain ⟨e₀, hre₀, hke₀⟩ := FamilyFlat.keyIn_of_loadedAt hldC hk
    have hcmem : ctC' ∈ indE'.ctors.toList :=
      List.mem_of_getElem? (show indE'.ctors.toList[j]? = some ctC' by rw [Array.getElem?_toList]; exact hctC'_j)
    have hk_in_env : (env.find? k).isSome = true := by
      refine read_keys ht (P := fun k' => (env.find? k').isSome = true) ?_ ?_ ?_ hre₀ k hke₀
      · intro i_r _ x hx
        have hi_lt : i_r < cbR.refs.size := (Array.getElem?_eq_some_iff.mp hx).1
        have hzero : cbR.refs.size = 0 := Array.size_eq_zero_iff.mpr (Array.isEmpty_iff.mp hno_refs)
        omega
      · intro m_i k' hself
        simp only [blockSelf, Option.map_eq_some_iff] at hself
        obtain ⟨mc, hmc, hpure⟩ := hself
        have hk'_eq : keyOf t (IxVM.V05.memberAddr ipE'.block m_i mc) = k' := Except.ok.inj hpure
        have hm_st := (StoreInhabit.store_usedClosed.2 ipE'.block cbR msE' hcb_b hcbE'_i m_i mc hmc).1
        have hm_row := StoreInhabit.store_record_inv hm_st
        have hkp := List.all_eq_true.mp StoreInhabit.keys_pinned _ hm_row
        have hnot_muts : StoreInhabit.isMutsInfo (memberProjection ipE'.block m_i mc).info = false := by
          cases mc <;> rfl
        simp only [hnot_muts, Bool.false_or] at hkp
        obtain ⟨r', hr'_ord, hr'_eq⟩ := StoreInhabit.isBasisKey_role hkp
        obtain ⟨a_r', _, _, hk_r', _, _⟩ := basisRole_in_basisStore_mh htwf hpin hr'_ord
        have ha_r'_eq : IxVM.V05.memberAddr ipE'.block m_i mc = a_r' := by
          obtain ⟨b₀, t₀, hdef, hadm, hpre⟩ := hpin
          have ht₀ := RoleVal.admitBinding_committedDefault hdef hadm
          have hpre_r' : r' ∈ preludeRoles :=
            List.mem_of_elem_eq_true (Bool.and_eq_true _ _ |>.mp
              (List.all_eq_true.mp basisRoleOrder_prelude_inStore_mh r' hr'_ord)).1
          have had_r' : t.addressOf? r' = RoleVal.committedDefaultRoleTable.addressOf? r' := by
            rw [hpre r' hpre_r', ht₀]
          have had_m := Core.addressOf_of_keyOf committedDefaultRoleTable_wf_mh
            (by rw [LoadedReads.keyOf_eq]; exact hr'_eq)
          rw [← had_r'] at had_m
          exact Core.keyOf_inj htwf ((Core.keyOf_of_addressOf htwf had_m).trans hk_r'.symm)
        obtain ⟨ci_b, hf_b, hpb_b⟩ := StoreInhabit.basisEnv_find hr'_ord
        obtain ⟨kind_b, hmem_b⟩ := hpb_b
        have hmem_e : ci_b ∈ env.consts := hpins kind_b ci_b hmem_b
        have hname_b : ci_b.name = .role r' := Core.WhnfAux.name_of_find hf_b
        have hf_e := Ix.Cert.AcceptedKeys.find?_name_of_nodup hnd_env ci_b hmem_e
        rw [hname_b, ← hk_r', ← ha_r'_eq, LoadedReads.keyOf_eq, hk'_eq] at hf_e
        change env.find? k' = some ci_b at hf_e
        rw [hf_e]; rfl
      · intro i_r hi_r
        exact FamilyRecon.mem_used_of_member hcbE'_i hmsE'_i i_r
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ctC', hcmem, hi_r⟩))
    rwa [keyOf_of_keyAddr_find_mh htwf hprov hk_in_env ha]
  cases hres : Ix.Kernel.reservedBasisNames.contains (Core.keyOf t eAddr) with
  | true =>
    have hmem_res : Core.keyOf t eAddr ∈ Ix.Kernel.reservedBasisNames :=
      List.mem_of_elem_eq_true hres
    have hrole_b := List.all_eq_true.mp reservedBasisNames_role_mh _ hmem_res
    obtain ⟨r, hr_ord, hkey_r⟩ : ∃ r ∈ TableInhabit.basisRoleOrder, Core.keyOf t eAddr = .role r := by
      cases hk0 : Core.keyOf t eAddr with
      | role r => rw [hk0] at hrole_b; exact ⟨r, List.mem_of_elem_eq_true hrole_b, rfl⟩
      | id _ => rw [hk0] at hrole_b; cases hrole_b
      | aux _ _ => rw [hk0] at hrole_b; cases hrole_b
    obtain ⟨a_b, c_b, _, hkb, hcb_st, _⟩ := basisRole_in_basisStore_mh htwf hpin hr_ord
    have ha_eq : eAddr = a_b := Core.keyOf_inj htwf (hkey_r.trans hkb.symm)
    have hcm_b : recordOf StoreInhabit.basisStore eAddr = some cmR := by
      rw [ha_eq] at hcmR ⊢
      have heq := Option.some.inj (hcmR.symm.trans (hR_bas a_b c_b hcb_st))
      rwa [heq]
    have hblk_b : Held StoreInhabit.basisStore ipE'.block := by
      have h1 := (StoreInhabit.store_usedClosed.1 eAddr cmR hcm_b).1
      simp only [Ix.Cert.ownerOf, hcmE'_i] at h1; exact h1
    obtain ⟨cb_b, hcb_b⟩ := Option.isSome_iff_exists.mp hblk_b
    have hcb_beq : cbR = cb_b := Option.some.inj (hcbR.symm.trans (hR_bas ipE'.block cb_b hcb_b))
    exact hbasis_blk_keys (hcb_beq ▸ hcb_b)
  | false =>
    have hcmEc : Ix.Cert.recordAt Ec eAddr = some cmR :=
      (recordOf_eq_recordAt_of_decoded hdec eAddr).symm.trans (hR_le_Ec eAddr cmR hcmR)
    obtain ⟨cb_nb, ms_nb, ak_nb, hcb_nb, hcb_nb_i, _, _, _, hpref_nb, hmem_nb, _⟩ :=
      hInd.nonBasisBlocks hfind_c hres hcmEc hcmE'_i
    have hcb_nb_eq : cb_nb = cbR := by
      rw [← recordOf_eq_recordAt_of_decoded hdec] at hcb_nb
      exact (hR_agree_Ec ipE'.block cbR cb_nb hcbR hcb_nb).symm
    subst cb_nb
    have hms_nb_eq : ms_nb = msE' := Ixon.ConstantInfo.muts.inj (hcb_nb_i.symm.trans hcbE'_i)
    subst ms_nb
    have hip_lt : ipE'.idx.toNat < ak_nb :=
      (hpref_nb ipE'.idx.toNat (Array.getElem?_eq_some_iff.mp hmsE'_i).1).mp ⟨indE', hmsE'_i⟩
    obtain ⟨_, hctors_nb⟩ := hmem_nb ipE'.idx.toNat hip_lt indE' hmsE'_i
    have hj_lt : j < indE'.ctors.size := (Array.getElem?_eq_some_iff.mp hctC'_j).1
    obtain ⟨cvCj, nPc_j, nFj_j, hfind_cj, _⟩ := hctors_nb j hj_lt
    have hname_cj : cvCj.name = Core.keyOf t (Core.cprjAddr ipE'.block ipE'.idx.toNat j) :=
      Core.WhnfAux.name_of_find hfind_cj
    obtain ⟨hcl_cj, -⟩ := seed_claimed hfind_cj
    rcases hprov _ hcl_cj with ⟨tbl, hbad⟩ | hpb | ⟨a_c, hkept_c⟩
    · cases hbad
    · obtain ⟨r, hr_ord, hr_name⟩ := pinnedBasis_role_mh hpb
      obtain ⟨a_b, c_b, _, hkb, hcb_st, _⟩ := basisRole_in_basisStore_mh htwf hpin hr_ord
      have ha_ceq : Core.cprjAddr ipE'.block ipE'.idx.toNat j = a_b :=
        Core.keyOf_inj htwf (hname_cj.symm.trans (hr_name.trans hkb.symm))
      have hrec_cj := (hR_cl.2 ipE'.block cbR msE' hcbR hcbE'_i ipE'.idx.toNat (.indc indE') hmsE'_i).2
        indE' rfl j hj_lt
      have hrec_cb : recordOf R_use a_b = some c_b := hR_bas a_b c_b hcb_st
      rw [LoadedReads.ctorAddr_eq_cprjAddr, ha_ceq] at hrec_cj
      have hcb_eq_c : c_b = constructorProjection ipE'.block ipE'.idx.toNat j :=
        Option.some.inj (hrec_cb.symm.trans hrec_cj)
      have hblk_b : Held StoreInhabit.basisStore ipE'.block := by
        have h1 := (StoreInhabit.store_usedClosed.1 a_b c_b hcb_st).1
        simp only [Ix.Cert.ownerOf, hcb_eq_c, constructorProjection] at h1; exact h1
      obtain ⟨cb_b, hcb_b⟩ := Option.isSome_iff_exists.mp hblk_b
      have hcb_beq : cbR = cb_b := Option.some.inj (hcbR.symm.trans (hR_bas ipE'.block cb_b hcb_b))
      exact hbasis_blk_keys (hcb_beq ▸ hcb_b)
    · have ha_ceq : a_c = Core.cprjAddr ipE'.block ipE'.idx.toNat j :=
        Core.keyOf_inj htwf ((keptIn_name hkept_c).symm.trans hname_cj)
      subst a_c
      obtain ⟨-, ci₀, ⟨c_c, hc_c, hrr_c⟩, hst_c⟩ := hkept_c
      have hrec_cj := (hR_cl.2 ipE'.block cbR msE' hcbR hcbE'_i ipE'.idx.toNat (.indc indE') hmsE'_i).2
        indE' rfl j hj_lt
      have hc_c_eq : c_c = constructorProjection ipE'.block ipE'.idx.toNat j :=
        Option.some.inj (hc_c.symm.trans hrec_cj)
      subst c_c
      simp only [ReadsRecord, constructorProjection] at hrr_c
      obtain ⟨cb₀, ms₀, ind₀, ct₀, hcb₀, hcb₀_i, hms₀_i, hct₀_j, _, _, _, _, hcr₀⟩ := hrr_c
      have hcb₀_eq : cb₀ = cbR := Option.some.inj (hcb₀.symm.trans hcbR)
      subst cb₀
      have hms₀_eq : ms₀ = msE' := Ixon.ConstantInfo.muts.inj (hcb₀_i.symm.trans hcbE'_i)
      subst ms₀
      have hind₀_eq : ind₀ = indE' := Ixon.MutConst.indc.inj (Option.some.inj (hms₀_i.symm.trans (by
        have h1 : (ipE'.idx.toNat.toUInt64).toNat = ipE'.idx.toNat := by
          change (UInt64.ofNat ipE'.idx.toNat).toNat = _
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt ipE'.idx.toNat_lt
        rw [h1]; exact hmsE'_i)))
      subst ind₀
      have hct₀_eq : ct₀ = ctC' := Option.some.inj (hct₀_j.symm.trans (by
        have h1 : (j.toUInt64).toNat = j := by
          change (UInt64.ofNat j).toNat = _
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hj_u64
        rw [h1]; exact hctC'_j))
      subst ct₀
      obtain ⟨ty₀, hty₀, rfl⟩ := hcr₀
      obtain ⟨w₀, hrw₀, hann_w⟩ := loadedAt_read_annotates_mh hldC
      have hty₀' := ReaderReads.exprReader_mono hblob' hty₀
      have hw₀_eq : w₀ = ty₀ := Except.ok.inj (hrw₀.symm.trans hty₀')
      subst w₀
      have hk_cv : KeyIn k cvCj.type := keyIn_of_annotates_pair_mh hann_w hst_c.1.2.2 hk
      have hwf_cj := hwf _ (Ix.Kernel.Semantics.Env.find?_mem hfind_cj)
      have hk_find : (env.find? k).isSome = true :=
        find_isSome_of_constsResolve_keyIn_mh hwf_cj.1 hwf_cj.2.2.1 hk_cv
      rwa [keyOf_of_keyAddr_find_mh htwf hprov hk_find ha]

/-- **Full model-independent preparation of a checked modeled inductive block**:
runs all 4 passes of `KernelModeled::check_modeled_block_info`, builds `UniformBlockSpec`,
`UniformBlockWitness`, `StoreInv`, `StrongEnvProps`, `LvClauses`, `ModeledBlockCertData`,
and all target-store builders. -/
theorem modeledBlock_prepare {L : Env .anon → NativeFam .anon → Prop}
    {t : Ix.Kernel.RoleTable} {E₀ Ec R_rec R_use : Ixon.Env} {lim : Option Nat}
    {env : Env .anon} {Reg : NativeFam .anon → Prop}
    {bAddr B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {calls : List (Call F)}
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hC : FoldClauseWith.{u} L t Ec lim env Reg)
    (hpin : PreludePinned t) (hRc : RecordsFor R_rec Ec)
    (hpins : ∀ (kind : Ix.Kernel.BasisKind), ∀ ci ∈ (kind.declsA : List (ConstantInfo .anon)),
      ci ∈ env.consts)
    (hnd_env : (env.consts.map (·.name)).Nodup)
    (hS : LoadedReads.RunStore calls E₀)
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hst : StepStore calls t E₀ Ec)
    (hcov : Ingress.CanonicalHashCoverage Ec calls)
    (hrec₀ : FamBlockRecord E₀ B cb ms) (hms_pos : 0 < ms.size)
    (hmod : ModeledRouteAt calls B)
    (hchk : ∀ k < ms.size, Claim.MemberCheckedLimAt calls bAddr t B ms k lim)
    (hstored : Decl.UsedRefsStored t env cb)
    (hfresh : ∀ x, ConstAddrOf B cb x → env.find? (keyOf t x) = none)
    (hR_agree : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf E₀ y = some c₂ → c₁ = c₂)
    (hR_le_Ec : ∀ y c, recordOf R_use y = some c → recordOf Ec y = some c)
    (hR_cl : UsedClosed R_use)
    (hR_blob : ∀ y b, E₀.blobs.get? y = some b → R_use.blobs.get? y = some b)
    (hR_lv : StoreLevelsOk t E₀ (Held R_use))
    (hR_B : Held R_use B)
    (hR_env : ∀ x : _root_.Address, (env.find? (keyOf t x)).isSome = true → Held R_use x)
    (hR_bas : ∀ a c, recordOf StoreInhabit.basisStore a = some c → recordOf R_use a = some c)
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R_use) (fun y => R_use.blobs.get? y) a ci) :
    Nonempty (ModeledBlockPrepared t E₀ R_use env B cb ms) := by
  have hR_agree_Ec : ∀ y c₁ c₂, recordOf R_use y = some c₁ → recordOf Ec y = some c₂ → c₁ = c₂ :=
    fun y c₁ c₂ h1 h2 => Option.some.inj ((hR_le_Ec y c₁ h1).symm.trans h2)
  have hgood_Ec := hst.good Ix.Kernel.Env.empty lim
  have hnc_Ec : ¬ View.HashedCollision { env := Ec } [] calls := hgood_Ec.1
  have hbd : Bounded calls := hgood_Ec.2
  have hrecEc : FamBlockRecord Ec B cb ms :=
    { record := hst.held hrec₀.record
      muts := hrec₀.muts
      indcs := hrec₀.indcs
      logic := hrec₀.logic
      members := fun i m hm => hst.held (hrec₀.members i m hm)
      ctors := fun i ind j hm hj => hst.held (hrec₀.ctors i ind j hm hj) }
  have hroute_Ec : Route.blockRoute Ec B = some true :=
    blockRoute_true_of_modeledRouteAt hS hst hcov hrec₀.indcs (hchk 0 hms_pos) hmod
  have hroute_R : Route.blockRoute R_use B = some true :=
    blockRoute_of_agree hR_agree_Ec hR_cl hR_B true hroute_Ec
  have hunitFree : ∀ ind, ms = #[.indc ind] → ind.indices.toNat = 0 → ind.ctors.size = 1 →
      ∀ ct, ind.ctors[0]? = some ct → ct.fields.toNat ≠ 0 :=
    modeledBlock_unitFree_of_route hgood_Ec hrecEc.record hrecEc.muts
      (fun ind hms => by
        have h0 : ms[0]? = some (.indc ind) := by rw [hms]; rfl
        simpa [LoadedReads.memberAddr_indc] using hrecEc.members 0 (.indc ind) h0)
      hroute_Ec hchk
  have hfresh_mems : ∀ i < ms.size, env.find? (Core.keyOf t (Core.iprjAddr B i)) = none := by
    intro i hi
    obtain ⟨ind, hind⟩ := hrec₀.indcs (ms[i]'hi) (by simp)
    have hget : ms[i]? = some (.indc ind) := by rw [Array.getElem?_eq_getElem hi, hind]
    exact hfresh (Core.iprjAddr B i) (Or.inr ⟨ms, i, .indc ind, hrec₀.muts, hget, Or.inl rfl⟩)
  have hfresh_ctors : ∀ i ind, ms[i]? = some (.indc ind) → ∀ j < ind.ctors.size,
      env.find? (Core.keyOf t (Core.cprjAddr B i j)) = none := by
    intro i ind hget j hj
    exact hfresh (Core.cprjAddr B i j)
      (Or.inr ⟨ms, i, .indc ind, hrec₀.muts, hget, Or.inr ⟨ind, j, rfl, hj, rfl⟩⟩)
  -- 1. Extract `ModeledBlockCallAtLim` from member 0
  obtain ⟨ind₀_pre, hms0_pre⟩ : ∃ ind₀, ms[0]? = some (.indc ind₀) := by
    obtain ⟨ind, hind⟩ := hrec₀.indcs (ms[0]'hms_pos) (by simp)
    exact ⟨ind, by rw [Array.getElem?_eq_getElem hms_pos, hind]⟩
  obtain ⟨cs_mb, hcall⟩ :=
    modeledBlockCall_of_member hbd hS hrec₀.record hrec₀.muts hrec₀.logic hms0_pre
      (hrec₀.members 0 (.indc ind₀_pre) hms0_pre) (hchk 0 hms_pos) hmod
  -- 2. Stage multi-former environment via `modeledBlockStage_of_call`
  obtain ⟨S⟩ := modeledBlockStage_of_call ht hC hS hst.runBlob hnc_Ec hbd hst.decoded
    (hashedBlockProjectionsHeld_of_decoded hst.decoded) hcov hrecEc hms_pos
    hstored hfresh_mems hfresh_ctors hunitFree hcall
  let cS₀ : Core.ScopedCtx := Core.Ctx.stored ⟨Ec, env, t, lim⟩
  let env₁ : Env .anon := ⟨stageFormerInfos S.members S.nP ++ env.consts⟩
  let cS₁ : Core.ScopedCtx := (Core.Ctx.mk Ec env₁ t lim).stagedOver env
  let cR : Core.ScopedCtx := Ingress.traceRecordCtx ⟨Ec, env, t, lim⟩ cs_mb
  let lps : List LevelParam := List.range S.bnl
  have hlps_eq : lps = List.range lps.length := by simp [lps]
  have hlps_lt : lps.length < 4294967296 := by simpa [lps] using S.hbnl_lt
  have hmem_len_mn : S.members.length = S.memberNames.length := by
    rw [S.hmem_len, S.hmn_eq]; simp
  have hgood_mb : Core.Good cS₀.toCtx S.calls_mb :=
    (hst.good env lim).sub S.hcalls_sub
  have hgood_cR : Core.Good cR.toCtx S.calls_mb := hgood_mb
  have hmem_pre : ∀ M ∈ S.members, ∃ i < ms.size, S.members[i]? = some M := by
    intro M hM
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hM
    exact ⟨i, S.hmem_len ▸ hi, by rw [List.getElem?_eq_getElem hi, hget]⟩
  have hproj₀ : ∀ sn i entry, cS₀.env.findProj? sn i = some entry →
      S.memberNames.contains sn = false := by
    intro sn i entry hfp
    by_contra htrue
    have hcont : S.memberNames.contains sn = true := by
      cases h : S.memberNames.contains sn with
      | true => rfl
      | false => exact absurd h htrue
    have hmem_sn : sn ∈ S.memberNames := List.mem_of_elem_eq_true hcont
    rw [S.hmn_eq] at hmem_sn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hmem_sn
    have hm_lt : m < ms.size := List.mem_range.mp hm
    have hfind_tbl : (env.find? (Ix.Kernel.projTableName (Core.keyOf t (Core.iprjAddr B m)))).isSome = true := by
      unfold Ix.Kernel.Env.findProj? at hfp
      dsimp only [cS₀, Core.Ctx.stored, Core.Ctx.stagedOver] at hfp
      cases hft : env.find? (Ix.Kernel.projTableName (Core.keyOf t (Core.iprjAddr B m))) with
      | none => rw [hft] at hfp; cases hfp
      | some ci => rfl
    have hroot := hC.auxRoot (Ix.Kernel.projTableName (Core.keyOf t (Core.iprjAddr B m))) hfind_tbl
    have hbase : (Ix.Kernel.projTableName (Core.keyOf t (Core.iprjAddr B m))).base =
        Core.keyOf t (Core.iprjAddr B m) :=
      Decl.base_of_isBaseKey (Decl.isBaseKey_keyOf t _)
    rw [hbase, hfresh_mems m hm_lt] at hroot
    cases hroot
  have hproj₁ : ∀ sn i entry, cS₁.env.findProj? sn i = some entry →
      S.memberNames.contains sn = false := by
    intro sn i entry hfp
    have hfp₀ : cS₀.env.findProj? sn i = some entry := by
      unfold Ix.Kernel.Env.findProj? at hfp ⊢
      dsimp only [cS₀, cS₁, Core.Ctx.stored, Core.Ctx.stagedOver] at hfp ⊢
      cases hft : env₁.find? (Ix.Kernel.projTableName sn) with
      | none => rw [hft] at hfp; cases hfp
      | some ci =>
        rw [hft] at hfp
        rcases find?_append_cases (stageFormerInfos S.members S.nP) hft with hm | ho
        · obtain ⟨M, _, hM⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
          rw [← hM] at hfp; cases hfp
        · rw [ho]; exact hfp
    exact hproj₀ sn i entry hfp₀
  have hef₀ : Core.CoreEnvFacts cS₀.toCtx :=
    Decl.FoldStoreInv.toCoreEnvFacts (c := ⟨Ec, env, t, lim⟩) hC.foldStore hC.tableWf hC.companions
  -- 3. Pass 1 + Gate G2 (`Decl.modeled_block_info_obs`)
  obtain ⟨h_mb, h'_mb, xrc_mb, xb_mb, cb_info, msB, ind₀_info, as_t, resSort, off,
      isortss, sortsss, hinfo⟩ :=
    Decl.modeled_block_info_obs (cS₀ := cS₀) (cS₁ := cS₁) (cR := cR)
      (fun _ => trivial) (fun _ => trivial) rfl rfl rfl rfl rfl S.hext₁ S.hb₀ hmem_len_mn
      hlps_eq hlps_lt S.hnP_lt
      (fun M hM => by obtain ⟨i, hi, hget⟩ := hmem_pre M hM; obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'; exact rest.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun M hM => by obtain ⟨i, hi, hget⟩ := hmem_pre M hM; obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'; exact rest.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun M hM c hc => by
        obtain ⟨i, hi, hget⟩ := hmem_pre M hM
        obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'
        obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨_, c', _, _, hc', _, _, _, _, _, _, hlt, -⟩ := hct j (hclen ▸ hj)
        rw [List.getElem?_eq_getElem hj, hcj] at hc'; cases hc'; exact hlt)
      S.hmload
      (fun M hM => by obtain ⟨i, hi, hget⟩ := hmem_pre M hM; obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'; exact rest.2.2.2.1)
      (fun M hM => by obtain ⟨i, hi, hget⟩ := hmem_pre M hM; obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'; exact rest.2.2.2.2.2.1)
      (fun M hM => by obtain ⟨i, hi, hget⟩ := hmem_pre M hM; obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'; exact rest.2.2.2.2.2.2.1)
      (fun M hM => by
        obtain ⟨i, hi, hget⟩ := hmem_pre M hM
        obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'
        rw [rest.2.1]; exact hfresh_mems i hi)
      (fun M hM => by obtain ⟨i, hi, hget⟩ := hmem_pre M hM; obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'; exact rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun M hM => by obtain ⟨i, hi, hget⟩ := hmem_pre M hM; obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'; exact rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun M hM c hc => by
        obtain ⟨i, hi, hget⟩ := hmem_pre M hM
        obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'
        obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨_, c', _, _, hc', _, _, _, _, _, _, _, _, _, hlpsC, -⟩ := hct j (hclen ▸ hj)
        rw [List.getElem?_eq_getElem hj, hcj] at hc'; cases hc'; exact hlpsC)
      (fun M hM c hc => by
        obtain ⟨i, hi, hget⟩ := hmem_pre M hM
        obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'
        obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨_, c', _, _, hc', _, _, _, _, _, _, _, _, _, _, _, hlbbC, -⟩ := hct j (hclen ▸ hj)
        rw [List.getElem?_eq_getElem hj, hcj] at hc'; cases hc'; exact hlbbC)
      (fun M hM c hc => by
        obtain ⟨i, hi, hget⟩ := hmem_pre M hM
        obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'
        obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨_, c', _, _, hc', _, _, _, _, _, _, _, _, _, _, _, _, hfvC, -⟩ := hct j (hclen ▸ hj)
        rw [List.getElem?_eq_getElem hj, hcj] at hc'; cases hc'; exact hfvC)
      (fun M hM c hc => by
        obtain ⟨i, hi, hget⟩ := hmem_pre M hM
        obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'
        obtain ⟨ind, hms_i, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨_, c', _, _, hc', _, _, _, _, _, _, _, hnameC, -⟩ := hct j (hclen ▸ hj)
        rw [List.getElem?_eq_getElem hj, hcj] at hc'; cases hc'
        rw [hnameC]
        have hne_stage : ∀ ci ∈ stageFormerInfos S.members S.nP,
            ci.name ≠ Core.keyOf t (Core.cprjAddr B i j) := by
          intro ci hci heq
          obtain ⟨M₂, hM₂, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hci)
          obtain ⟨i₂, hi₂, hget₂⟩ := hmem_pre M₂ hM₂
          obtain ⟨M₂', hM₂', rest₂⟩ := S.hpre i₂ hi₂; rw [hget₂] at hM₂'; cases hM₂'
          obtain ⟨ind₂, hms_i₂, -⟩ := rest₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hnameM₂ : M₂.cvA.name = Core.keyOf t (Core.iprjAddr B i₂) := rest₂.2.2.1
          have haddr_eq := Core.keyOf_inj htwf (hnameM₂.symm.trans heq)
          exact block_addrs_iprj_ne_cprj hrecEc.members hrecEc.ctors hms_i₂ hms_i (hclen ▸ hj) haddr_eq
        dsimp only [cS₁, env₁, Core.Ctx.stagedOver]
        rw [Ix.Kernel.EnvExt.find?_append_of_fresh hne_stage]
        exact hfresh_ctors i ind hms_i j (hclen ▸ hj))
      (fun M hM c hc => by
        obtain ⟨i, hi, hget⟩ := hmem_pre M hM
        obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'
        obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨_, c', _, _, hc', _, _, _, _, _, _, _, _, _, _, _, _, _, hresC, -⟩ := hct j (hclen ▸ hj)
        rw [List.getElem?_eq_getElem hj, hcj] at hc'; cases hc'; exact hresC)
      (fun M hM c hc => by
        obtain ⟨i, hi, hget⟩ := hmem_pre M hM
        obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'
        obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨_, c', _, _, hc', _, _, _, _, _, _, _, _, _, _, _, _, _, _, hshC, -⟩ := hct j (hclen ▸ hj)
        rw [List.getElem?_eq_getElem hj, hcj] at hc'; cases hc'; exact hshC)
      hproj₀ hproj₁ hef₀ hC.loads S.hef₁ S.hlf₁ S.hraw (by simpa [lps] using S.hpeer) hgood_mb S.hscope S.hcall_mb
      (fun bytes cb' ms' hh ha hex hmuts' => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsub_cs⟩ := S.hcall_mb
        obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrecEc.record
        have hbytes := Core.load_escape hgetB (fun hcol => hnc_Ec (Core.collision_mono (fun cl hcl => S.hcalls_sub cl (hsub_cs cl hcl)) hcol)) bytes hh ha
        have hcb_eq : cb' = cb := by rw [hbytes, hdecB] at hex; exact (Except.ok.inj hex).symm
        subst hcb_eq
        have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hmuts'.symm.trans hrecEc.muts)
        subst hms_eq; exact S.hmem_len.symm)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsub_cs_mb⟩ := S.hcall_mb
  have hsub_mb_calls : ∀ cl ∈ cs_mb, cl ∈ calls := fun cl hcl => S.hcalls_sub cl (hsub_cs_mb cl hcl)
  have hgood_cs_mb : Core.Good cS₀.toCtx cs_mb := (hst.good env lim).sub hsub_mb_calls
  have hgood_cR_cs : Core.Good cR.toCtx cs_mb := hgood_cs_mb
  have hscope_cs : Core.RawRecordCoverage cR cs_mb := S.hscope.sub hsub_cs_mb
  have hmload_cs : Decl.ModeledMemberLoadAt cS₀.κ cS₁.κ t S.b₀ S.nP cs_mb S.members := by
    intro mIdx hm
    obtain ⟨M, hM, hv, hcl, hgm⟩ := S.hmload mIdx hm
    exact ⟨M, hM, hv, ⟨hcl.1, fun j hj => by
      obtain ⟨c, cA, h1, h2, h3, hgc⟩ := hcl.2 j hj
      exact ⟨c, cA, h1, h2, h3, fun cp ptr h h' cs hsub' => hgc cp ptr h h' cs fun x hx => hsub_cs_mb x (hsub' x hx)⟩⟩,
      fun tp ptr am h h' cs hsub' => hgm tp ptr am h h' cs fun x hx => hsub_cs_mb x (hsub' x hx)⟩
  -- Rebuild `ModeledBlockInfoOut` over `(cb, ms, ind₀_pre)` directly from `hinfo` + `S.hpre` + `hrec₀.logic`
  have hall_logic : ∀ m ∈ ms.toList, IxVM.Consistency.InLogicMut m := by
    simpa only [IxVM.Consistency.InLogic, hrec₀.muts] using hrec₀.logic
  have hms_sz_eq : ms.size = S.members.length := S.hmem_len.symm
  have hinfo_cb : Decl.ModeledBlockInfoOut env env₁ t B S.memberNames lps S.nP S.members
      cS₀.κ lim xrc_mb xb_mb h_mb h'_mb cs_mb cb ms ind₀_pre as_t resSort off isortss sortsss :=
    { all_indc_safe := by
        intro m hm
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
        have hi' : i < ms.size := by simpa using hi
        obtain ⟨_, _, rest⟩ := S.hpre i hi'
        obtain ⟨ind, hget, hnp, -⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hmi : ms.toList[i] = .indc ind := by
          rw [Array.getElem?_eq_getElem hi'] at hget
          exact Option.some.inj hget
        have hsafe : ind.isUnsafe = false := by
          have hli := hall_logic (.indc ind) (hmi ▸ List.getElem_mem hi)
          exact (by simpa [IxVM.Consistency.InLogicMut] using hli : ind.isUnsafe = false ∧ _).1
        exact ⟨ind, hmi, hsafe, hnp⟩
      ms_nonempty := hms0_pre
      ms_size := hms_sz_eq
      as_t_len := by rw [hinfo.as_t_len, hinfo.ms_size, S.hmem_len]
      as_t_iprj := hinfo.as_t_iprj
      members_no_role := fun i hi ro => hinfo.members_no_role i (by rw [hinfo.ms_size, S.hmem_len]; exact hi) ro
      off_le := hinfo.off_le
      off_iff := hinfo.off_iff
      isortss_len := hinfo.isortss_len
      sortsss_len := hinfo.sortsss_len
      members_out := hinfo.members_out
      sub_obs := hinfo.sub_obs }
  -- 4. Pass 2 + Pass 3 + Pass 4 positivity & aux-seed inversion (`modeled_block_pos_full_of_info_obs`)
  have hmem_keyOf : ∀ i < S.memberNames.length,
      S.memberNames[i]? = some (Core.keyOf t (Core.iprjAddr B i)) := by
    intro i hi
    rw [S.hmn_eq] at hi ⊢
    simp only [List.length_map, List.length_range] at hi
    rw [List.getElem?_map, List.getElem?_range hi]; rfl
  have hmem_nodup : S.memberNames.Nodup := by
    rw [S.hmn_eq]
    refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj heq => ?_
    exact block_addrs_inj_iprj (Nat.lt_trans S.hms_lt (by decide)) hrecEc.members hrecEc.indcs
      (List.mem_range.mp hi) (List.mem_range.mp hj) (Core.keyOf_inj htwf heq)
  have hnh_lt : S.memberNames.length < 72057594037927936 := by
    rw [S.hmn_eq]; simp [S.hms_lt]
  have hcb_R : recordOf R_use B = some cb := by
    obtain ⟨cbR, hcbR⟩ := Option.isSome_iff_exists.mp hR_B
    have heq := hR_agree_Ec B cbR cb hcbR hrecEc.record
    exact heq ▸ hcbR
  have hmem_held_R : ∀ i < ms.size, Held R_use (Core.iprjAddr B i) := by
    intro i hi
    obtain ⟨ind, hind⟩ := hrec₀.indcs (ms[i]'hi) (by simp)
    have hget : ms[i]? = some (.indc ind) := by rw [Array.getElem?_eq_getElem hi, hind]
    have hm := (hR_cl.2 B cb ms hcb_R hrec₀.muts i (.indc ind) hget).1
    rw [LoadedReads.memberAddr_indc] at hm
    rw [Held, hm]; rfl
  have hR_mems_keyIn : ∀ T ∈ S.memberNames,
      Binding.FamilyRecon.KeyIn (Held R_use) (Core.keyOf t) T := by
    intro T hT z hz
    rw [S.hmn_eq] at hT
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hT
    rw [Core.keyOf_inj htwf hz]
    exact hmem_held_R i (List.mem_range.mp hi)
  have hfresh_mems_list : ∀ T ∈ S.memberNames, env.find? T = none := by
    intro T hT
    rw [S.hmn_eq] at hT
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hT
    exact hfresh_mems i (List.mem_range.mp hi)
  have hfresh_κ₀ : ∀ a : Bytes.Address, cS₀.κ (Core.ixAddr a) ≠ Core.unresolvedKey →
      S.memberNames.contains (cS₀.κ (Core.ixAddr a)) = false := by
    intro a hne
    obtain ⟨ci, hci⟩ := Core.Ctx.stored_key_ne (c := ⟨Ec, env, t, lim⟩) hne (Core.ixAddr_not_marker a)
    have hκ : cS₀.κ (Core.ixAddr a) = Core.keyOf t (Core.ixAddr a) :=
      Core.Ctx.stored_key_of_find (c := ⟨Ec, env, t, lim⟩) hci
    rw [hκ]
    cases h : S.memberNames.contains (Core.keyOf t (Core.ixAddr a)) with
    | false => rfl
    | true =>
      have hmem : Core.keyOf t (Core.ixAddr a) ∈ S.memberNames := List.mem_of_elem_eq_true h
      rw [hfresh_mems_list _ hmem] at hci; cases hci
  have haddrOk_κ₀ : ∀ a : Bytes.Address, cS₀.κ (Core.ixAddr a) ≠ Core.unresolvedKey →
      Binding.FamilyRecon.KeyIn (Held R_use) (Core.keyOf t) (Core.keyOf t (Core.ixAddr a)) := by
    intro a hne z hz
    obtain ⟨ci, hci⟩ := Core.Ctx.stored_key_ne (c := ⟨Ec, env, t, lim⟩) hne (Core.ixAddr_not_marker a)
    dsimp only at hci
    rw [Core.keyOf_inj htwf hz]
    exact hR_env (Core.ixAddr a) (by
      change (env.find? (Core.keyOf t (Core.ixAddr a))).isSome = true
      rw [hci]; rfl)
  have hA_recon : FamilyRecon.AddrOf (Core.keyOf t) (FamilyRecon.ReconView.ofStore t E₀) :=
    FamilyRecon.addrOf_ofStore htwf (E₀ := E₀)
  have hD_recon : FamilyRecon.DefnAnswers calls (Held R_use) (Core.keyOf t) (FamilyRecon.ReconView.ofStore t E₀) :=
    FamilyRecon.defnAnswers_ofStore ht htwf hS hH hbd hR_agree hR_cl hR_lv
  have hI_recon : FamilyRecon.IndAnswers calls (Held R_use) (Core.keyOf t) (FamilyRecon.ReconView.ofStore t E₀) :=
    FamilyRecon.indAnswers_ofStore ht htwf hS hH hbd hR_agree hR_cl hR_lv
  have hC_recon : FamilyRecon.CtorOfAnswers calls (Held R_use) (FamilyRecon.ReconView.ofStore t E₀) :=
    FamilyRecon.ctorOfAnswers_ofStore (t := t) hS hH hbd hR_agree hR_cl
  have hM_recon : FamilyRecon.ModeledAnswers calls (Held R_use) (FamilyRecon.ReconView.ofStore t E₀) :=
    FamilyRecon.modeledAnswers_mono (fun _ _ => trivial) (FamilyRecon.modeledAnswers_stepStore hS hH hst)
  have hwt_cert : ∀ {xty xtys r : SourceValue F} {h_w h_w' : Heap F} {cs_w : List (Call F)} {E : Core.KExpr},
      Core.RCRep t lim h_w xrc_mb →
      (∀ cl ∈ cs_w, cl ∈ cs_mb) →
      Binding.FamilyRecon.TmOExact (Core.keyOf t) h_w E xty →
      Binding.FamilyRecon.AddrIn (Held R_use) (Core.keyOf t) E →
      ObsFn Core.W "KernelCheck::whnf_tele" [xrc_mb, xty, xtys] h_w r h_w' cs_w →
      ∃ ws : Core.KExpr, CertWsGoal t R_use E ws ∧ Binding.FamilyRecon.TmOExact (Core.keyOf t) h_w' ws r := by
    intro xty xtys r h_w h_w' cs_w E _ hsub_w hE hEin ev_w
    have hsub_all : ∀ cl ∈ cs_w, cl ∈ calls := fun cl hcl => hsub_mb_calls cl (hsub_w cl hcl)
    obtain ⟨_, ws, ⟨a, ha⟩, hws_tm, _⟩ :=
      FamilyRecon.whnf_tele_spec hA_recon hD_recon hI_recon hC_recon hM_recon
        (cs_w.length + 1) (Nat.lt_succ_self _) ev_w (RomBound.bounded_mono hbd hsub_all)
        hsub_all hE hEin
    obtain ⟨k_tm, hE_tm⟩ := hE
    exact ⟨ws, certWsGoal_drop_agree ht htwf hR_agree hR_cl hR_blob
      (keysInRange_of_tmExact_zero hE_tm) hEin ⟨a, ha⟩, hws_tm⟩
  have hstage_names_nd : ((stageFormerInfos S.members S.nP).map ConstantInfo.name).Nodup := by
    unfold stageFormerInfos
    rw [List.map_reverse, List.nodup_reverse, List.map_map]
    have hfun : (ConstantInfo.name ∘ fun M => ConstantInfo.indInfo M.cvA
        (modeledStageCaps (S.members.map (·.cvA.name)) S.nP M)) = (·.cvA.name) := rfl
    rw [hfun, S.hmn_map]
    exact hmem_nodup
  have hfind_stage_mem : ∀ i < ms.size, ∃ M, S.members[i]? = some M ∧
      env₁.find? (Core.keyOf t (Core.iprjAddr B i)) =
        some (.indInfo M.cvA (modeledStageCaps S.memberNames S.nP M)) := by
    intro i hi
    obtain ⟨M, hM, rest⟩ := S.hpre i hi
    have hname : M.cvA.name = Core.keyOf t (Core.iprjAddr B i) := rest.2.2.1
    have hmem_sf : ConstantInfo.indInfo M.cvA (modeledStageCaps S.memberNames S.nP M) ∈
        stageFormerInfos S.members S.nP := by
      unfold stageFormerInfos
      rw [S.hmn_map, List.mem_reverse]
      exact List.mem_map.mpr ⟨M, List.mem_of_getElem? hM, rfl⟩
    have hf := find?_append_left_of_nodup_mh (env := env) hstage_names_nd hmem_sf
    exact ⟨M, hM, by simpa [env₁, ConstantInfo.name, ConstantInfo.toConstantVal, hname] using hf⟩
  have hκ₁_mems : ∀ i < S.memberNames.length,
      S.memberNames[i]? = some (cS₁.κ (Core.iprjAddr B i)) := by
    intro i hi
    have hi_ms : i < ms.size := by rw [S.hmn_eq] at hi; simpa using hi
    obtain ⟨M, _, hf⟩ := hfind_stage_mem i hi_ms
    rw [hmem_keyOf i hi]
    congr 1
    exact (Core.Ctx.stagedOver_key_of_find (c := ⟨Ec, env₁, t, lim⟩) (pre := env) hf).symm
  have hκ_off_mems : ∀ a : _root_.Address, ¬ Core.IsProjMarker a → cS₁.κ a ≠ Core.unresolvedKey →
      S.memberNames.contains (cS₁.κ a) = false → cS₀.κ a = cS₁.κ a := by
    intro a hnm hne hnc
    obtain ⟨ci, hci⟩ := Core.Ctx.stagedOver_key_ne (c := ⟨Ec, env₁, t, lim⟩) (pre := env) hne hnm
    have hκ₁ : cS₁.κ a = Core.keyOf t a :=
      Core.Ctx.stagedOver_key_of_find (c := ⟨Ec, env₁, t, lim⟩) (pre := env) hci
    rw [hκ₁] at hnc ⊢
    rcases find?_append_cases (stageFormerInfos S.members S.nP) hci with hm | ho
    · exfalso
      obtain ⟨M, hM, hMeq⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
      have hname_eq : M.cvA.name = Core.keyOf t a := by
        have := Ix.Kernel.Semantics.Env.find?_name hci
        rw [← hMeq] at this; exact this
      have hmem : Core.keyOf t a ∈ S.memberNames := by
        rw [← hname_eq, ← S.hmn_map]; exact List.mem_map.mpr ⟨M, hM, rfl⟩
      exact absurd (List.contains_iff_mem.mpr hmem) (by rw [hnc]; decide)
    · exact Core.Ctx.stored_key_of_find (c := ⟨Ec, env, t, lim⟩) ho
  have hκ_keep : ∀ a : _root_.Address, cS₀.κ a ≠ Core.unresolvedKey → cS₁.κ a = cS₀.κ a := by
    intro a hne
    have hres₀ := Core.res_of_resKey_ne (t := t) (res := (Core.Ctx.mk Ec env t lim).resolvesOver env) hne
    have hres₁ : (Core.Ctx.mk Ec env₁ t lim).resolvesOver env a := by
      rcases hres₀ with ⟨ci, hci⟩ | ⟨y, hy, ci, hci⟩
      · exact Or.inl ⟨ci, S.hext₁.find hci⟩
      · exact Or.inr ⟨y, hy, ci, hci⟩
    rw [Core.Ctx.stagedOver_κ, Core.Ctx.stored_κ, Core.resKey_of_res hres₁, Core.resKey_of_res hres₀]
  have hproj_transfer : ∀ a : _root_.Address, cS₁.κ a ≠ Core.unresolvedKey →
      Core.ProjPermitted cS₁.κ a → cS₀.κ a = cS₁.κ a ∧ Core.ProjPermitted cS₀.κ a := by
    intro a _ hp
    rcases (Core.Ctx.stagedOver_projPermitted_iff (c := ⟨Ec, env₁, t, lim⟩) (pre := env)).mp hp with
      ⟨ci, hci⟩ | ⟨ci, hci⟩
    · refine ⟨?_, Core.Ctx.stored_projPermitted_of_find (c := ⟨Ec, env, t, lim⟩) hci⟩
      rw [Core.Ctx.stored_key_of_find (c := ⟨Ec, env, t, lim⟩) hci,
        Core.Ctx.stagedOver_key_of_find (c := ⟨Ec, env₁, t, lim⟩) (pre := env) (S.hext₁.find hci)]
    · exfalso
      have hne_sf : ∀ c' ∈ stageFormerInfos S.members S.nP,
          c'.name ≠ Core.keyOf t (Core.projMarker a) := by
        intro c' hc' heq
        obtain ⟨M, hM, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc')
        obtain ⟨i, hi, hget⟩ := hmem_pre M hM
        obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'
        have haddr := Core.keyOf_inj htwf (rest.2.2.1.symm.trans heq)
        exact Core.iprjAddr_not_marker B i ⟨a, haddr⟩
      rw [Ix.Kernel.EnvExt.find?_append_of_fresh hne_sf, Decl.find?_projMarker_none hC.hashKeyed a] at hci
      cases hci
  have hcont₀ : Decl.InstalledContFacts cS₀ :=
    installedContFacts_of_foldClause hC hpin hRc hpins hnd_env
  obtain ⟨M₀_pos, fvsP, rest₀_pos, Γ_root, holes0, entries, x_orig, x_derived, m_pa, m_bo, m_nw,
      cs_bo, cs_nw, hM0_pos, hopP_pos, hfvsP_len, hfvsP_eq, hholes0_eq, hholes_inst,
      hroot_pos_all, e_pa_bo, e_bo_nw, hsub_bo, hsub_nw, hb_pa_rep, ev_bo, ev_nw,
      hrep_entries, haux_pos_all⟩ :=
    Decl.modeled_block_pos_full_of_info_obs (cS₀ := cS₀) (cS₁ := cS₁) (cR := cR)
      (WsGoal := CertWsGoal t R_use) (addrOk := Held R_use)
      rfl rfl S.hb₀ hmem_len_mn hmem_keyOf hmem_nodup hlps_eq S.hnP_lt hnh_lt
      (by have := S.hnP_lt; omega)
      (fun M hM => by obtain ⟨i, hi, hget⟩ := hmem_pre M hM; obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'; exact rest.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun M hM => by obtain ⟨i, hi, hget⟩ := hmem_pre M hM; obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'; exact rest.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun M hM c hc => by
        obtain ⟨i, hi, hget⟩ := hmem_pre M hM
        obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'
        obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨_, c', _, _, hc', _, _, _, _, _, _, hlt, -⟩ := hct j (hclen ▸ hj)
        rw [List.getElem?_eq_getElem hj, hcj] at hc'; cases hc'; exact hlt)
      hrecEc.muts
      (fun hsub' hh ha hex => by
        obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrecEc.record
        have hbytes := Core.load_escape hgetB
          (fun hcol => hnc_Ec (Core.collision_mono (fun cl hcl => hsub_mb_calls cl (hsub' cl hcl)) hcol))
          _ hh ha
        rw [hbytes, hdecB] at hex; exact (Except.ok.inj hex).symm)
      (fun idx ind hidx hget => by
        obtain ⟨_, _, rest⟩ := S.hpre idx hidx
        obtain ⟨ind', hget', _, hlv, -⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have heq := Ixon.MutConst.indc.inj (Option.some.inj (hget.symm.trans hget'))
        rw [heq, hlv]; simp [lps])
      hfresh_mems_list hfresh_κ₀ haddrOk_κ₀ hR_mems_keyIn hwt_cert hκ₁_mems hκ_off_mems
      hκ_keep hproj_transfer hef₀ S.hef₁ hC.loads hcont₀ S.hraw (by simpa [lps] using S.hpeer)
      (Core.CoreGood.ofRaw hgood_cs_mb fun _ _ => trivial)
      hgood_cR_cs hscope_cs hmload_cs
      (fun M hM => by obtain ⟨i, hi, hget⟩ := hmem_pre M hM; obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'; exact rest.2.2.2.1)
      (fun M hM c hc => by
        obtain ⟨i, hi, hget⟩ := hmem_pre M hM
        obtain ⟨M', hM', rest⟩ := S.hpre i hi; rw [hget] at hM'; cases hM'
        obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨_, c', _, _, hc', _, _, _, _, _, _, _, _, _, hlpsC, -⟩ := hct j (hclen ▸ hj)
        rw [List.getElem?_eq_getElem hj, hcj] at hc'; cases hc'; exact hlpsC)
      hinfo_cb
  -- 5. Pass 2 semantic alignment (`derivedFlatAt` at `R_use` aligned with `entries`)
  have hsub_bo_all : ∀ cl ∈ cs_bo, cl ∈ calls := fun cl hcl => hsub_mb_calls cl (hsub_bo cl hcl)
  have hsub_nw_all : ∀ cl ∈ cs_nw, cl ∈ calls := fun cl hcl => hsub_mb_calls cl (hsub_nw cl hcl)
  obtain ⟨osF, hosF_eq, hosF_rep, _, hosF_inv⟩ :=
    FamilyRecon.build_flat_originals_muts_spec (t := t) (R := R_use) hS hH hbd hR_agree hR_cl
      (off := 0) (Nat.zero_le 1) hsub_bo_all (S.hb₀.symm ▸ hR_B) (S.hb₀.symm ▸ hrec₀.record)
      hrec₀.muts hb_pa_rep (by simpa using ev_bo)
  obtain ⟨n_nw, derivedF, hnw_eq, hderivedF_rep⟩ :=
    FamilyRecon.nested_walk_spec ht htwf hS hH hbd hR_agree hR_cl hR_lv
      (i := 0) (Nat.zero_le _) hsub_nw_all (Bytes.repAddressRef_heapMono₂ Core.addrTy e_pa_bo hb_pa_rep)
      hosF_rep
      (fun e he => ⟨(hosF_inv e he).2.2.1, fun p hp => by rw [(hosF_inv e he).2.1] at hp; cases hp⟩)
      (by simpa using ev_nw)
  have hderived_E₀ : FamilyFlat.derivedFlatAt (FamilyFlat.FlatView.ofStore t E₀) B 0 n_nw = some derivedF := by
    unfold FamilyFlat.derivedFlatAt
    have hm_fv : (FamilyFlat.FlatView.ofStore t E₀).members B = some (FamilyFlat.indcAddrs B 0 ms.toList) := by
      simp [FamilyFlat.FlatView.ofStore, FamilyFlat.membersAt, hrec₀.record, hrec₀.muts]
    rw [hm_fv]
    dsimp only
    rw [← S.hb₀, hosF_eq]
    exact hnw_eq
  have hderived_R : FamilyFlat.derivedFlatAt (FamilyFlat.FlatView.ofStore t R_use) B 0 n_nw = some derivedF :=
    derivedFlatAt_drop_agree ht htwf hR_agree hR_cl hR_blob hR_B hderived_E₀
  obtain ⟨hlen_ent_F, halign_ent_F⟩ :=
    Decl.auxEntries_align_flatEntries hrep_entries hderivedF_rep
  -- 6. Construct `spec : UniformBlockSpec .anon`, `w : UniformBlockWitness .anon`, `new := (blockInfos spec).reverse`
  have hkeyOf_ne_projTable : ∀ (a : _root_.Address) (T : Core.KKey), Core.keyOf t a ≠ Ix.Kernel.projTableName T :=
    fun a T h => by have h1 := Decl.isBaseKey_keyOf t a; rw [h] at h1; cases h1
  have hmkCtor_ex : ∀ (m : Nat) (hm : m < S.members.length) (j : Nat)
      (hj : j < (S.members[m]'hm).ctors.length),
      let M := S.members[m]'hm
      let c := M.ctors[j]'hj
      let cA := M.ctorsA.getD j c
      ∃ d : Core.KExpr × List Bool × List Core.KExpr × List Core.KExpr,
        ∃ (tyC : Core.KExpr) (sC : Level) (fvsAbs : List Core.KExpr) (restAbs : Core.KExpr) (absSorts : List Level),
          Decl.uNestCrest S.memberNames (lps.map .param) fvsP holes0 cA.1.type = some d.1 ∧
          rulesJW.infer env (S.nP + S.memberNames.length) d.1 tyC ∧
          rulesJW.sort env (S.nP + S.memberNames.length) tyC sC ∧
          openPisAtFvars c.2 d.1 (S.nP + S.memberNames.length) = some (fvsAbs, restAbs) ∧
          absSorts.length = c.2 ∧
          (∀ i < c.2, ∃ fv ty u,
            fvsAbs[i]? = some fv ∧ absSorts[i]? = some u ∧
            rulesJ.infer env (S.nP + S.memberNames.length + i) fv.fvarTypeD ty ∧
            rulesJ.sort env (S.nP + S.memberNames.length + i) ty u ∧
            ((∃ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0) →
              ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ resSort)) ∧
          d.2.1.length = c.2 ∧
          d.2.2.1.length = c.2 ∧
          Decl.ModeledPosTeleD Decl.rulesJWFramed (CertWsGoal t R_use) env
            (Decl.rootHoleTargets S.memberNames (lps.map .param) S.nP)
            ⟨S.memberNames, S.nP, S.members.map Decl.ModeledMemberData.nIdx, [], some resSort⟩
            (Decl.rootHoleTargets S.memberNames (lps.map .param) S.nP)
            (S.nP + S.memberNames.length) c.2 0 d.1 d.2.1 d.2.2.1 m d.2.2.2 := by
    intro m hm j hj
    dsimp only
    obtain ⟨M', hM', hct_all⟩ := hroot_pos_all m hm
    have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
    subst M'
    obtain ⟨c', cA', hc', hcA', hcp⟩ := hct_all j hj
    have hceq : c' = (S.members[m]'hm).ctors[j]'hj := Option.some.inj (hc'.symm.trans (List.getElem?_eq_getElem hj))
    subst c'
    have hcaeq : cA' = (S.members[m]'hm).ctorsA.getD j ((S.members[m]'hm).ctors[j]'hj) := by
      rw [List.getD_eq_getElem?_getD, hcA']; rfl
    subst cA'
    have hlps_cA : ((S.members[m]'hm).ctorsA.getD j ((S.members[m]'hm).ctors[j]'hj)).1.levelParams = lps := by
      obtain ⟨M₂, hM₂, rest⟩ := S.hpre m (S.hmem_len ▸ hm)
      have hM₂eq : M₂ = S.members[m]'hm := Option.some.inj (hM₂.symm.trans (List.getElem?_eq_getElem hm))
      subst M₂
      obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨_, _, cA₂, _, _, hcA₂, _, _, _, _, _, _, _, _, _, hlpsCA, -⟩ := hct j (hclen ▸ hj)
      rw [List.getD_eq_getElem?_getD, hcA₂]; exact hlpsCA
    obtain ⟨openedCur, tyC, sC, ords, domNfs, resArgs, fvsAbs, restAbs, absSorts,
      hcr, hinf, hso, hop, halen, habs, hordl, hdoml, hpt⟩ := hcp
    rw [hlps_cA, Ix.Kernel.Expr.instantiateLevelParams_self] at hcr
    exact ⟨(openedCur, ords, domNfs, resArgs),
      tyC, sC, fvsAbs, restAbs, absSorts,
      hcr, hinf, hso, hop, halen, habs, hordl, hdoml, hpt⟩
  let mkCtorSpec : (m : Nat) → (hm : m < S.members.length) → (j : Nat) →
      (hj : j < (S.members[m]'hm).ctors.length) → UniformCtorSpec .anon := fun m hm j hj =>
    let M := S.members[m]'hm
    let c := M.ctors[j]'hj
    let cA := M.ctorsA.getD j c
    let d := Classical.choose (hmkCtor_ex m hm j hj)
    { cv := cA.1
      rawType := c.1.type
      nF := c.2
      ords := d.2.1
      domNfs := d.2.2.1
      resArgs := d.2.2.2
      openedCur := d.1 }
  have hmkCtor_spec : ∀ (m : Nat) (hm : m < S.members.length) (j : Nat)
      (hj : j < (S.members[m]'hm).ctors.length),
      let M := S.members[m]'hm
      let c := M.ctors[j]'hj
      let cA := M.ctorsA.getD j c
      let cs := mkCtorSpec m hm j hj
      cs.cv = cA.1 ∧ cs.rawType = c.1.type ∧ cs.nF = c.2 ∧
      ∃ (tyC : Core.KExpr) (sC : Level) (fvsAbs : List Core.KExpr) (restAbs : Core.KExpr) (absSorts : List Level),
        Decl.uNestCrest S.memberNames (lps.map .param) fvsP holes0 cA.1.type = some cs.openedCur ∧
        rulesJW.infer env (S.nP + S.memberNames.length) cs.openedCur tyC ∧
        rulesJW.sort env (S.nP + S.memberNames.length) tyC sC ∧
        openPisAtFvars c.2 cs.openedCur (S.nP + S.memberNames.length) = some (fvsAbs, restAbs) ∧
        absSorts.length = c.2 ∧
        (∀ i < c.2, ∃ fv ty u,
          fvsAbs[i]? = some fv ∧ absSorts[i]? = some u ∧
          rulesJ.infer env (S.nP + S.memberNames.length + i) fv.fvarTypeD ty ∧
          rulesJ.sort env (S.nP + S.memberNames.length + i) ty u ∧
          ((∃ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0) →
            ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ resSort)) ∧
        cs.ords.length = c.2 ∧
        cs.domNfs.length = c.2 ∧
        Decl.ModeledPosTeleD Decl.rulesJWFramed (CertWsGoal t R_use) env
          (Decl.rootHoleTargets S.memberNames (lps.map .param) S.nP)
          ⟨S.memberNames, S.nP, S.members.map Decl.ModeledMemberData.nIdx, [], some resSort⟩
          (Decl.rootHoleTargets S.memberNames (lps.map .param) S.nP)
          (S.nP + S.memberNames.length) c.2 0 cs.openedCur cs.ords cs.domNfs m cs.resArgs := by
    intro m hm j hj
    exact ⟨rfl, rfl, rfl, Classical.choose_spec (hmkCtor_ex m hm j hj)⟩
  let specMems : List (UniformMemberSpec .anon) :=
    (List.range S.members.length).attach.map fun ⟨m, hm⟩ =>
      have hm_lt : m < S.members.length := List.mem_range.mp hm
      let M := S.members[m]'hm_lt
      { cv := M.cvA
        rawType := M.cv.type
        caps := modeledStageCaps S.memberNames S.nP M
        nIdx := M.nIdx
        idxSort := (isortss.getD m []).foldl Level.max .zero
        ctors := (List.range M.ctors.length).attach.map fun ⟨j, hj⟩ =>
          mkCtorSpec m hm_lt j (List.mem_range.mp hj) }
  let tables : List (ProjTable .anon) := buildModeledTables lps S.nP resSort S.members sortsss
  let spec : UniformBlockSpec .anon :=
    { lps := lps
      nP := S.nP
      resSort := resSort
      isProp := (Level.isEquiv resSort .zero == some true)
      largeElim := false
      members := specMems
      recs := []
      tables := tables }
  let w : UniformBlockWitness .anon :=
    { params := fvsP
      holes := holes0
      memberSynTys := S.members.map (·.cvA.type)
      memberIdxSorts := isortss
      ctorFieldSorts := sortsss
      recW := none }
  let new : List (ConstantInfo .anon) := (blockInfos spec).reverse
  have hspec_mems_len : spec.members.length = S.members.length := by simp [spec, specMems]
  have hspec_mems_get : ∀ m (hm : m < S.members.length),
      spec.members[m]? = some
        { cv := (S.members[m]'hm).cvA
          rawType := (S.members[m]'hm).cv.type
          caps := modeledStageCaps S.memberNames S.nP (S.members[m]'hm)
          nIdx := (S.members[m]'hm).nIdx
          idxSort := (isortss.getD m []).foldl Level.max .zero
          ctors := (List.range (S.members[m]'hm).ctors.length).attach.map fun ⟨j, hj⟩ =>
            mkCtorSpec m hm j (List.mem_range.mp hj) } := fun m hm =>
    getElem?_map_attach_range_mh S.members.length _ hm
  have hspec_mems_map_info :
      spec.members.map UniformBlockSpec.memberInfo =
        S.members.map fun M => ConstantInfo.indInfo M.cvA (modeledStageCaps S.memberNames S.nP M) := by
    apply List.ext_getElem (by simp [spec, specMems])
    intro m hm₁ hm₂
    have hm : m < S.members.length := by simpa [spec, specMems] using hm₁
    have h1 : (spec.members.map UniformBlockSpec.memberInfo)[m]? =
        some (ConstantInfo.indInfo (S.members[m]'hm).cvA (modeledStageCaps S.memberNames S.nP (S.members[m]'hm))) := by
      rw [List.getElem?_map, hspec_mems_get m hm]; rfl
    have h2 : (S.members.map fun M => ConstantInfo.indInfo M.cvA (modeledStageCaps S.memberNames S.nP M))[m]? =
        some (ConstantInfo.indInfo (S.members[m]'hm).cvA (modeledStageCaps S.memberNames S.nP (S.members[m]'hm))) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hm]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem hm₁).symm.trans (h1.trans (h2.symm.trans (List.getElem?_eq_getElem hm₂))))
  have hspec_memberNames : spec.memberNames = S.memberNames := by
    rw [← S.hmn_map]
    unfold UniformBlockSpec.memberNames
    apply List.ext_getElem (by simp [spec, specMems])
    intro m hm₁ hm₂
    have hm : m < S.members.length := by simpa using hm₂
    have h1 : (spec.members.map (·.cv.name))[m]? = some (S.members[m]'hm).cvA.name := by
      rw [List.getElem?_map, hspec_mems_get m hm]; rfl
    have h2 : (S.members.map (·.cvA.name))[m]? = some (S.members[m]'hm).cvA.name := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hm]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem hm₁).symm.trans (h1.trans (h2.symm.trans (List.getElem?_eq_getElem hm₂))))
  have hspec_memberNIdxs : spec.memberNIdxs = S.members.map Decl.ModeledMemberData.nIdx := by
    unfold UniformBlockSpec.memberNIdxs
    apply List.ext_getElem (by simp [spec, specMems])
    intro m hm₁ hm₂
    have hm : m < S.members.length := by simpa using hm₂
    have h1 : (spec.members.map (·.nIdx))[m]? = some (S.members[m]'hm).nIdx := by
      rw [List.getElem?_map, hspec_mems_get m hm]; rfl
    have h2 : (S.members.map Decl.ModeledMemberData.nIdx)[m]? = some (S.members[m]'hm).nIdx := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hm]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem hm₁).symm.trans (h1.trans (h2.symm.trans (List.getElem?_eq_getElem hm₂))))
  have henv1_eq : envAfterFormers spec env = env₁ := by
    unfold envAfterFormers
    rw [Ix.Kernel.Model.Uniform.consInfos_eq_append, hspec_mems_map_info]
    simp only [env₁, stageFormerInfos, S.hmn_map]
  have henvRecs_eq : envAfterRecs spec env = envAfterCtors spec env := rfl
  have henvTables_eq : envAfterTables spec env = ⟨new ++ env.consts⟩ := by
    rw [Ix.Kernel.Model.Uniform.envAfterTables_eq_consInfos, Ix.Kernel.Model.Uniform.consInfos_eq_append]
  have hspec_ctors_get : ∀ m (hm : m < S.members.length) (mem : UniformMemberSpec .anon),
      spec.members[m]? = some mem →
      mem.ctors.length = (S.members[m]'hm).ctors.length ∧
      ∀ j (hj : j < (S.members[m]'hm).ctors.length),
        mem.ctors[j]? = some (mkCtorSpec m hm j hj) := by
    intro m hm mem hmem
    rw [hspec_mems_get m hm] at hmem; cases hmem
    exact ⟨by simp, fun j hj => getElem?_map_attach_range_mh _ _ hj⟩
  have hspec_ctor_name : ∀ m (hm : m < S.members.length) j (hj : j < (S.members[m]'hm).ctors.length),
      (mkCtorSpec m hm j hj).cv.name = Core.keyOf t (Core.cprjAddr B m j) := by
    intro m hm j hj
    obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm)
    have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
    subst hMeq
    obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨_, c', cA', _, hc', hcA', _, _, _, _, _, _, _, hnameCA, -⟩ := hct j (hclen ▸ hj)
    have hceq : c' = (S.members[m]'hm).ctors[j]'hj := Option.some.inj (hc'.symm.trans (List.getElem?_eq_getElem hj))
    subst c'
    have hcaeq : (S.members[m]'hm).ctorsA.getD j ((S.members[m]'hm).ctors[j]'hj) = cA' := by
      rw [List.getD_eq_getElem?_getD, hcA']; rfl
    change ((S.members[m]'hm).ctorsA.getD j _).1.name = _
    rw [hcaeq]; exact hnameCA
  have hspec_mem_name : ∀ m (hm : m < S.members.length),
      (S.members[m]'hm).cvA.name = Core.keyOf t (Core.iprjAddr B m) := by
    intro m hm
    obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm)
    have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
    subst hMeq; exact rest.2.2.1
  have hspec_ctors_map_names : ∀ m (hm : m < S.members.length) (mem : UniformMemberSpec .anon),
      spec.members[m]? = some mem →
      mem.ctors.map (·.cv.name) = (S.members[m]'hm).ctorsA.map (·.1.name) := by
    intro m hm mem hmem
    obtain ⟨hlen, hget⟩ := hspec_ctors_get m hm mem hmem
    obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm)
    have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
    subst M'
    have hlenA : (S.members[m]'hm).ctorsA.length = (S.members[m]'hm).ctors.length := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    apply List.ext_getElem (by simp [hlen, hlenA])
    intro j hj₁ hj₂
    have hj : j < (S.members[m]'hm).ctors.length := by simpa [hlen] using hj₁
    have h1 : (mem.ctors.map (·.cv.name))[j]? = some (mkCtorSpec m hm j hj).cv.name := by
      rw [List.getElem?_map, hget j hj]; rfl
    have h2 : ((S.members[m]'hm).ctorsA.map (·.1.name))[j]? = some ((S.members[m]'hm).ctorsA.getD j ((S.members[m]'hm).ctors[j]'hj)).1.name := by
      rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem hj₁).symm.trans (h1.trans (h2.symm.trans (List.getElem?_eq_getElem hj₂))))
  -- 7. Hygiene: `names_nodup`, `names_fresh`, `names_notReserved`, `names_noOldTables`, `hnotOp`
  have hbi_eq : blockInfos spec =
      spec.members.map UniformBlockSpec.memberInfo ++
      spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) ++
      spec.tables.map ConstantInfo.projInfo := by
    simp [blockInfos, spec]
  have hmem_names_eq : (spec.members.map UniformBlockSpec.memberInfo).map ConstantInfo.name = S.memberNames := by
    rw [List.map_map]; exact hspec_memberNames
  have hctors_names_nd : ((spec.flatCtors.map fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2).map ConstantInfo.name).Nodup := by
    rw [List.map_map]
    refine flatCtors_names_nodup_mh spec fun e₁ he₁ e₂ he₂ heq => ?_
    obtain ⟨mem₁, hm₁, hj₁⟩ := (mem_flatCtors_iff_mh spec e₁).mp he₁
    obtain ⟨mem₂, hm₂, hj₂⟩ := (mem_flatCtors_iff_mh spec e₂).mp he₂
    have hm₁_lt : e₁.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm₁).1
    have hm₂_lt : e₂.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm₂).1
    obtain ⟨hlen₁, hget₁⟩ := hspec_ctors_get e₁.1 hm₁_lt mem₁ hm₁
    obtain ⟨hlen₂, hget₂⟩ := hspec_ctors_get e₂.1 hm₂_lt mem₂ hm₂
    have hj₁_lt : e₁.2.1 < (S.members[e₁.1]'hm₁_lt).ctors.length := hlen₁ ▸ (List.getElem?_eq_some_iff.mp hj₁).1
    have hj₂_lt : e₂.2.1 < (S.members[e₂.1]'hm₂_lt).ctors.length := hlen₂ ▸ (List.getElem?_eq_some_iff.mp hj₂).1
    have he₁_eq : e₁.2.2 = mkCtorSpec e₁.1 hm₁_lt e₁.2.1 hj₁_lt := Option.some.inj (hj₁.symm.trans (hget₁ e₁.2.1 hj₁_lt))
    have he₂_eq : e₂.2.2 = mkCtorSpec e₂.1 hm₂_lt e₂.2.1 hj₂_lt := Option.some.inj (hj₂.symm.trans (hget₂ e₂.2.1 hj₂_lt))
    rw [he₁_eq, he₂_eq, hspec_ctor_name, hspec_ctor_name] at heq
    have haddr := Core.keyOf_inj htwf heq
    obtain ⟨M₁', hM₁', rest₁⟩ := S.hpre e₁.1 (S.hmem_len ▸ hm₁_lt)
    have hM₁_eq : M₁' = S.members[e₁.1]'hm₁_lt := Option.some.inj (hM₁'.symm.trans (List.getElem?_eq_getElem hm₁_lt))
    subst hM₁_eq
    obtain ⟨ind₁, hms₁, _, _, _, hclen₁, -⟩ := rest₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨M₂', hM₂', rest₂⟩ := S.hpre e₂.1 (S.hmem_len ▸ hm₂_lt)
    have hM₂_eq : M₂' = S.members[e₂.1]'hm₂_lt := Option.some.inj (hM₂'.symm.trans (List.getElem?_eq_getElem hm₂_lt))
    subst hM₂_eq
    obtain ⟨ind₂, hms₂, _, _, _, hclen₂, -⟩ := rest₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hj₁_u64 : e₁.2.1 < UInt64.size := Nat.lt_trans (Nat.lt_trans hj₁_lt rest₁.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide)
    have hj₂_u64 : e₂.2.1 < UInt64.size := Nat.lt_trans (Nat.lt_trans hj₂_lt rest₂.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide)
    exact block_addrs_inj_cprj (Nat.lt_trans S.hms_lt (by decide)) hrecEc.ctors hms₁ hms₂
      (hclen₁ ▸ hj₁_lt) (hclen₂ ▸ hj₂_lt) hj₁_u64 hj₂_u64 haddr
  have htables_names_nd : ((spec.tables.map ConstantInfo.projInfo).map ConstantInfo.name).Nodup := by
    rw [List.map_map]
    change ((buildModeledTables lps S.nP resSort S.members sortsss).map fun tbl => Ix.Kernel.projTableName tbl.structName).Nodup
    unfold buildModeledTables
    cases resSort.isNeverZero with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      refine filterMap_nodup_of_inj_mh _ _ _ List.nodup_range fun m₁ hm₁ m₂ hm₂ t₁ t₂ ht₁ ht₂ hgn => ?_
      have hm₁_lt : m₁ < S.members.length := List.mem_range.mp hm₁
      have hm₂_lt : m₂ < S.members.length := List.mem_range.mp hm₂
      have ht₁_sn : t₁.structName = Core.keyOf t (Core.iprjAddr B m₁) :=
        (buildModeledTable_at_structName (List.getElem?_eq_getElem hm₁_lt) ht₁).trans (hspec_mem_name m₁ hm₁_lt)
      have ht₂_sn : t₂.structName = Core.keyOf t (Core.iprjAddr B m₂) :=
        (buildModeledTable_at_structName (List.getElem?_eq_getElem hm₂_lt) ht₂).trans (hspec_mem_name m₂ hm₂_lt)
      have hsn_eq : t₁.structName = t₂.structName := Key.aux.inj hgn |>.1
      rw [ht₁_sn, ht₂_sn] at hsn_eq
      exact block_addrs_inj_iprj (Nat.lt_trans S.hms_lt (by decide)) hrecEc.members hrecEc.indcs
        (S.hmem_len ▸ hm₁_lt) (S.hmem_len ▸ hm₂_lt) (Core.keyOf_inj htwf hsn_eq)
  have hbi_mem_cases : ∀ c ∈ blockInfos spec,
      (∃ (m : Nat) (hm : m < S.members.length) (mem : UniformMemberSpec .anon), spec.members[m]? = some mem ∧
        c = .indInfo mem.cv mem.caps ∧ c.name = Core.keyOf t (Core.iprjAddr B m)) ∨
      (∃ (m : Nat) (hm : m < S.members.length) (j : Nat) (hj : j < (S.members[m]'hm).ctors.length),
        c = .ctorInfo (mkCtorSpec m hm j hj).cv spec.nP (mkCtorSpec m hm j hj).nF ∧
        c.name = Core.keyOf t (Core.cprjAddr B m j)) ∨
      (∃ tbl ∈ spec.tables, c = .projInfo tbl ∧ c.name = Ix.Kernel.projTableName tbl.structName ∧
        ∃ (m : Nat) (hm : m < S.members.length), tbl.structName = Core.keyOf t (Core.iprjAddr B m)) := by
    intro c hc
    rw [hbi_eq] at hc
    rcases List.mem_append.mp hc with hmc | htb
    · rcases List.mem_append.mp hmc with hm | hct
      · obtain ⟨mem, hmem, rfl⟩ := List.mem_map.mp hm
        obtain ⟨m, hm_lt, hget⟩ := List.mem_iff_getElem.mp hmem
        have hm' : m < S.members.length := hspec_mems_len ▸ hm_lt
        have hget' : spec.members[m]? = some mem := by rw [List.getElem?_eq_getElem hm_lt, hget]
        have hcv : mem.cv = (S.members[m]'hm').cvA := by rw [hspec_mems_get m hm'] at hget'; cases hget'; rfl
        exact Or.inl ⟨m, hm', mem, hget', rfl, by change mem.cv.name = _; rw [hcv]; exact hspec_mem_name m hm'⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hct
        obtain ⟨mem, hm, hj⟩ := (mem_flatCtors_iff_mh spec e).mp he
        have hm_lt : e.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm).1
        obtain ⟨hlen, hget⟩ := hspec_ctors_get e.1 hm_lt mem hm
        have hj_lt : e.2.1 < (S.members[e.1]'hm_lt).ctors.length := hlen ▸ (List.getElem?_eq_some_iff.mp hj).1
        have he_eq : e.2.2 = mkCtorSpec e.1 hm_lt e.2.1 hj_lt := Option.some.inj (hj.symm.trans (hget e.2.1 hj_lt))
        exact Or.inr (Or.inl ⟨e.1, hm_lt, e.2.1, hj_lt, by rw [he_eq]; rfl,
          by change e.2.2.cv.name = _; rw [he_eq]; exact hspec_ctor_name e.1 hm_lt e.2.1 hj_lt⟩)
    · obtain ⟨tbl, htbl, rfl⟩ := List.mem_map.mp htb
      obtain ⟨_, m, hm, M, _, _, _, hM, _, _, _, _, _, rfl⟩ :=
        (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl).mp htbl
      have hMeq : M = S.members[m]'hm := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm))
      subst hMeq
      exact Or.inr (Or.inr ⟨_, htbl, rfl, rfl, m, hm, hspec_mem_name m hm⟩)
  have hnames_nodup : ((blockInfos spec).map ConstantInfo.name).Nodup := by
    rw [hbi_eq, List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨by rw [hmem_names_eq]; exact hmem_nodup, hctors_names_nd, ?_⟩, htables_names_nd, ?_⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [hmem_names_eq, S.hmn_eq] at hk₁
      obtain ⟨m₁, hm₁, rfl⟩ := List.mem_map.mp hk₁
      obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hk₂
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hc₂
      obtain ⟨mem₂, hm₂, hj₂⟩ := (mem_flatCtors_iff_mh spec e₂).mp he₂
      have hm₂_lt : e₂.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm₂).1
      obtain ⟨hlen₂, hget₂⟩ := hspec_ctors_get e₂.1 hm₂_lt mem₂ hm₂
      have hj₂_lt : e₂.2.1 < (S.members[e₂.1]'hm₂_lt).ctors.length := hlen₂ ▸ (List.getElem?_eq_some_iff.mp hj₂).1
      have he₂_eq : e₂.2.2 = mkCtorSpec e₂.1 hm₂_lt e₂.2.1 hj₂_lt := Option.some.inj (hj₂.symm.trans (hget₂ e₂.2.1 hj₂_lt))
      change Core.keyOf t (Core.iprjAddr B m₁) = e₂.2.2.cv.name at heq
      rw [he₂_eq, hspec_ctor_name] at heq
      obtain ⟨_, _, rest₁⟩ := S.hpre m₁ (List.mem_range.mp hm₁)
      obtain ⟨ind₁, hms₁, -⟩ := rest₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨M₂', hM₂', rest₂⟩ := S.hpre e₂.1 (S.hmem_len ▸ hm₂_lt)
      have hM₂_eq : M₂' = S.members[e₂.1]'hm₂_lt := Option.some.inj (hM₂'.symm.trans (List.getElem?_eq_getElem hm₂_lt))
      subst hM₂_eq
      obtain ⟨ind₂, hms₂, _, _, _, hclen₂, -⟩ := rest₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact block_addrs_iprj_ne_cprj hrecEc.members hrecEc.ctors hms₁ hms₂ (hclen₂ ▸ hj₂_lt) (Core.keyOf_inj htwf heq)
    · intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp hk₂
      obtain ⟨tbl, _, rfl⟩ := List.mem_map.mp hc₂
      rcases List.mem_append.mp hk₁ with hm | hct
      · rw [hmem_names_eq, S.hmn_eq] at hm
        obtain ⟨m₁, _, rfl⟩ := List.mem_map.mp hm
        exact hkeyOf_ne_projTable _ _ heq
      · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hct
        obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hc₁
        obtain ⟨mem₁, hm₁, hj₁⟩ := (mem_flatCtors_iff_mh spec e₁).mp he₁
        have hm₁_lt : e₁.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm₁).1
        obtain ⟨hlen₁, hget₁⟩ := hspec_ctors_get e₁.1 hm₁_lt mem₁ hm₁
        have hj₁_lt : e₁.2.1 < (S.members[e₁.1]'hm₁_lt).ctors.length := hlen₁ ▸ (List.getElem?_eq_some_iff.mp hj₁).1
        have he₁_eq : e₁.2.2 = mkCtorSpec e₁.1 hm₁_lt e₁.2.1 hj₁_lt := Option.some.inj (hj₁.symm.trans (hget₁ e₁.2.1 hj₁_lt))
        change e₁.2.2.cv.name = Ix.Kernel.projTableName tbl.structName at heq
        rw [he₁_eq, hspec_ctor_name] at heq
        exact hkeyOf_ne_projTable _ _ heq
  have hnames_fresh : ∀ c ∈ blockInfos spec, env.find? c.name = none := by
    intro c hc
    rcases hbi_mem_cases c hc with ⟨m, hm, _, _, _, hnm⟩ | ⟨m, hm, j, hj, _, hnm⟩ | ⟨tbl, _, _, hnm, m, hm, hsn⟩
    · rw [hnm]; exact hfresh_mems m (S.hmem_len ▸ hm)
    · rw [hnm]
      obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm)
      have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
      subst hMeq
      obtain ⟨ind, hms_m, _, _, _, hclen, -⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact hfresh_ctors m ind hms_m j (hclen ▸ hj)
    · rw [hnm, hsn]
      by_contra hne
      have hsome : (env.find? (Ix.Kernel.projTableName (Core.keyOf t (Core.iprjAddr B m)))).isSome = true := by
        cases hf : env.find? (Ix.Kernel.projTableName (Core.keyOf t (Core.iprjAddr B m))) with
        | none => exact absurd hf hne
        | some _ => rfl
      have hroot := hC.auxRoot _ hsome
      have hbase : (Ix.Kernel.projTableName (Core.keyOf t (Core.iprjAddr B m))).base =
          Core.keyOf t (Core.iprjAddr B m) := Decl.base_of_isBaseKey (Decl.isBaseKey_keyOf t _)
      rw [hbase, hfresh_mems m (S.hmem_len ▸ hm)] at hroot
      cases hroot
  have hnames_notReserved : ∀ c ∈ blockInfos spec, Ix.Kernel.reservedBasisNames.contains c.name = false := by
    intro c hc
    rcases hbi_mem_cases c hc with ⟨m, hm, _, _, _, hnm⟩ | ⟨m, hm, j, hj, _, hnm⟩ | ⟨tbl, _, _, hnm, -⟩
    · obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm)
      have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
      subst hMeq
      rw [hnm, ← rest.2.1]; exact rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm)
      have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
      subst hMeq
      obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨_, c', _, _, _, _, _, _, _, _, _, _, hnameC, _, _, _, _, _, hresC, -⟩ := hct j (hclen ▸ hj)
      rw [hnm, ← hnameC]; exact hresC
    · rw [hnm]; exact Ix.Kernel.reservedBasisNames_contains_auxKey tbl.structName .projTable
  have hnames_noOldTables : ∀ c ∈ blockInfos spec,
      ∀ {T : Key .anon} {cv : ConstantVal .anon} {caps : IndCaps .anon},
        env.find? T = some (.indInfo cv caps) → c.name ≠ Ix.Kernel.projTableName T := by
    intro c hc T cv caps hfindT heq
    rcases hbi_mem_cases c hc with ⟨_, _, _, _, _, hnm⟩ | ⟨_, _, _, _, _, hnm⟩ | ⟨tbl, _, _, hnm, m, hm, hsn⟩
    · rw [hnm] at heq; exact hkeyOf_ne_projTable _ _ heq
    · rw [hnm] at heq; exact hkeyOf_ne_projTable _ _ heq
    · rw [hnm, hsn] at heq
      have hTeq : Core.keyOf t (Core.iprjAddr B m) = T := (Key.aux.inj heq).1
      rw [← hTeq, hfresh_mems m (S.hmem_len ▸ hm)] at hfindT
      cases hfindT
  have hext_all : EnvExt env ⟨new ++ env.consts⟩ := by
    rw [← henvTables_eq, Ix.Kernel.Model.Uniform.envAfterTables_eq_consInfos]
    exact Ix.Kernel.Model.Uniform.consInfos_envExt env (blockInfos spec) hnames_fresh hnames_noOldTables
  have hext_ctors : EnvExt env (envAfterCtors spec env) := by
    unfold envAfterCtors envAfterFormers
    rw [← Ix.Kernel.Model.Uniform.consInfos_append]
    refine Ix.Kernel.Model.Uniform.consInfos_envExt env _ (fun c hc => hnames_fresh c ?_)
      (fun c hc => hnames_noOldTables c ?_)
    · rw [hbi_eq]; exact List.mem_append_left _ hc
    · rw [hbi_eq]; exact List.mem_append_left _ hc
  have hext_1_ctors : EnvExt env₁ (envAfterCtors spec env) := by
    rw [← henv1_eq]
    unfold envAfterCtors
    refine Ix.Kernel.Model.Uniform.consInfos_envExt _ _ (fun c hc => ?_) (fun c hc T cv caps hfind heq => ?_)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨mem, hm, hj⟩ := (mem_flatCtors_iff_mh spec e).mp he
      have hm_lt : e.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm).1
      obtain ⟨hlen, hget⟩ := hspec_ctors_get e.1 hm_lt mem hm
      have hj_lt : e.2.1 < (S.members[e.1]'hm_lt).ctors.length := hlen ▸ (List.getElem?_eq_some_iff.mp hj).1
      have he_eq : e.2.2 = mkCtorSpec e.1 hm_lt e.2.1 hj_lt := Option.some.inj (hj.symm.trans (hget e.2.1 hj_lt))
      rw [henv1_eq]
      have hname : (UniformBlockSpec.ctorInfo spec.nP e.2.2).name = Core.keyOf t (Core.cprjAddr B e.1 e.2.1) := by
        change e.2.2.cv.name = _; rw [he_eq]; exact hspec_ctor_name e.1 hm_lt e.2.1 hj_lt
      rw [hname]
      have hne_sf : ∀ c' ∈ stageFormerInfos S.members S.nP, c'.name ≠ Core.keyOf t (Core.cprjAddr B e.1 e.2.1) := by
        intro c' hc' heq
        obtain ⟨M', hM', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc')
        obtain ⟨i', hi', hget'⟩ := hmem_pre M' hM'
        obtain ⟨M₂, hM₂, rest₂⟩ := S.hpre i' hi'; rw [hget'] at hM₂; cases hM₂
        obtain ⟨ind₂, hms₂, -⟩ := rest₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨M₁, hM₁, rest₁⟩ := S.hpre e.1 (S.hmem_len ▸ hm_lt)
        have hM₁_eq : M₁ = S.members[e.1]'hm_lt := Option.some.inj (hM₁.symm.trans (List.getElem?_eq_getElem hm_lt))
        subst hM₁_eq
        obtain ⟨ind₁, hms₁, _, _, _, hclen₁, -⟩ := rest₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        exact block_addrs_iprj_ne_cprj hrecEc.members hrecEc.ctors hms₂ hms₁ (hclen₁ ▸ hj_lt)
          (Core.keyOf_inj htwf (rest₂.2.2.1.symm.trans heq))
      rw [Ix.Kernel.EnvExt.find?_append_of_fresh hne_sf, ← hname]
      exact hnames_fresh _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_right _ hc))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      obtain ⟨mem, hm, hj⟩ := (mem_flatCtors_iff_mh spec e).mp he
      have hm_lt : e.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm).1
      obtain ⟨hlen, hget⟩ := hspec_ctors_get e.1 hm_lt mem hm
      have hj_lt : e.2.1 < (S.members[e.1]'hm_lt).ctors.length := hlen ▸ (List.getElem?_eq_some_iff.mp hj).1
      have he_eq : e.2.2 = mkCtorSpec e.1 hm_lt e.2.1 hj_lt := Option.some.inj (hj.symm.trans (hget e.2.1 hj_lt))
      change e.2.2.cv.name = Ix.Kernel.projTableName T at heq
      rw [he_eq, hspec_ctor_name] at heq
      exact hkeyOf_ne_projTable _ _ heq
  have hfind_all_mem : ∀ c ∈ blockInfos spec, (⟨new ++ env.consts⟩ : Env .anon).find? c.name = some c := by
    intro c hc
    have h1 := Ix.Kernel.Model.Uniform.consInfos_find?_mem env (blockInfos spec) hnames_nodup c hc
    rwa [Ix.Kernel.Model.Uniform.consInfos_eq_append] at h1
  have hfind_ctors_mem : ∀ c ∈ spec.members.map UniformBlockSpec.memberInfo ++
      spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2),
      (envAfterCtors spec env).find? c.name = some c := by
    intro c hc
    have hnd_mc : ((spec.members.map UniformBlockSpec.memberInfo ++
        spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2)).map ConstantInfo.name).Nodup := by
      have h0 := hnames_nodup
      rw [hbi_eq, List.map_append] at h0
      exact (List.nodup_append.mp h0).1
    unfold envAfterCtors envAfterFormers
    rw [← Ix.Kernel.Model.Uniform.consInfos_append]
    exact Ix.Kernel.Model.Uniform.consInfos_find?_mem env _ hnd_mc c hc
  -- Helper: `envAfterCtors.find? k = some ci → ⟨new ++ env.consts⟩.find? k = some ci` for non-projTable keys
  have hfind_ctors_to_all : ∀ {k : Core.KKey} {ci : ConstantInfo .anon},
      (envAfterCtors spec env).find? k = some ci →
      (∀ tbl ∈ spec.tables, k ≠ Ix.Kernel.projTableName tbl.structName) →
      (⟨new ++ env.consts⟩ : Env .anon).find? k = some ci := by
    intro k ci hf hne
    rw [← henvTables_eq]
    unfold envAfterTables envAfterRecs
    simp only [spec, Ix.Kernel.Model.Uniform.consRecs, List.map_nil,
      Ix.Kernel.Model.Uniform.consInfos_eq_append]
    have hfresh_k : ∀ c' ∈ (tables.map ConstantInfo.projInfo).reverse, c'.name ≠ k := by
      intro c' hc' heq
      obtain ⟨tbl, htbl, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc')
      exact hne tbl htbl heq.symm
    rw [Ix.Kernel.EnvExt.find?_append_of_fresh hfresh_k]
    exact hf
  have hfind_ctors_mono_all : ∀ {k : Core.KKey} {ci : ConstantInfo .anon},
      (envAfterCtors spec env).find? k = some ci →
      (⟨new ++ env.consts⟩ : Env .anon).find? k = some ci := by
    intro k ci h
    exact hfind_ctors_to_all h fun tbl htbl heq => by
      obtain ⟨_, m, hm, M, _, _, _, hM, _, _, _, _, _, rfl⟩ :=
        (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl).mp htbl
      have hMeq : M = S.members[m]'hm := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm))
      subst hMeq
      have hne_pre : ∀ c' ∈ (spec.members.map UniformBlockSpec.memberInfo ++
          spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2)).reverse,
          c'.name ≠ Ix.Kernel.projTableName (S.members[m]'hm).cvA.name := by
        intro c' hc' heq'
        rcases List.mem_append.mp (List.mem_reverse.mp hc') with hm'' | hct''
        · obtain ⟨mem', hmem', rfl⟩ := List.mem_map.mp hm''
          obtain ⟨m₄, hm₄, hget₄⟩ := List.mem_iff_getElem.mp hmem'
          have hm₄_s : m₄ < S.members.length := hspec_mems_len ▸ hm₄
          have hcv₄ : mem'.cv = (S.members[m₄]'hm₄_s).cvA := by
            have := List.getElem?_eq_getElem hm₄; rw [hget₄, hspec_mems_get m₄ hm₄_s] at this; cases this; rfl
          change mem'.cv.name = _ at heq'
          rw [hcv₄, hspec_mem_name m₄ hm₄_s] at heq'
          exact absurd (heq' ▸ Decl.isBaseKey_keyOf t _) (fun h => nomatch h)
        · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hct''
          obtain ⟨mem', hm', hj'⟩ := (mem_flatCtors_iff_mh spec e').mp he'
          have hm'_s : e'.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm').1
          obtain ⟨hlen', hget'⟩ := hspec_ctors_get e'.1 hm'_s mem' hm'
          have hj'_s : e'.2.1 < (S.members[e'.1]'hm'_s).ctors.length := hlen' ▸ (List.getElem?_eq_some_iff.mp hj').1
          have he'_eq : e'.2.2 = mkCtorSpec e'.1 hm'_s e'.2.1 hj'_s := Option.some.inj (hj'.symm.trans (hget' e'.2.1 hj'_s))
          change e'.2.2.cv.name = _ at heq'
          rw [he'_eq, hspec_ctor_name] at heq'
          exact absurd (heq' ▸ Decl.isBaseKey_keyOf t _) (fun h => nomatch h)
      have hf_c : (envAfterCtors spec env).find? (Ix.Kernel.projTableName (S.members[m]'hm).cvA.name) = some _ := heq ▸ h
      unfold envAfterCtors envAfterFormers at hf_c
      rw [← Ix.Kernel.Model.Uniform.consInfos_append, Ix.Kernel.Model.Uniform.consInfos_eq_append,
        Ix.Kernel.EnvExt.find?_append_of_fresh hne_pre] at hf_c
      have hroot := hC.auxRoot _ (by rw [hf_c]; rfl)
      have hbase : (Ix.Kernel.projTableName (S.members[m]'hm).cvA.name).base =
          Core.keyOf t (Core.iprjAddr B m) := by
        rw [hspec_mem_name m hm]; exact Decl.base_of_isBaseKey (Decl.isBaseKey_keyOf t _)
      rw [hbase, hfresh_mems m (S.hmem_len ▸ hm)] at hroot
      cases hroot
  have hno_role_mems : ∀ ro : Ix.Kernel.Role, Key.role ro ∉ spec.memberNames := by
    intro ro hmem
    rw [hspec_memberNames, S.hmn_eq] at hmem
    obtain ⟨m, hm, heq⟩ := List.mem_map.mp hmem
    exact keyOf_ne_role_of_no_role htwf (hinfo_cb.members_no_role m (List.mem_range.mp hm)) ro heq
  have hnotOp : ∀ ci ∈ new, ci.name ∉ RoleOps.opNames := by
    intro ci hci hop
    rw [RoleOps.opNames_eq_map] at hop
    obtain ⟨ro, _, hro⟩ := List.mem_map.mp hop
    rcases hbi_mem_cases ci (List.mem_reverse.mp hci) with
      ⟨m, hm, _, _, _, hnm⟩ | ⟨m, hm, j, hj, _, hnm⟩ | ⟨tbl, _, _, hnm, -⟩
    · exact keyOf_ne_role_of_no_role htwf (hinfo_cb.members_no_role m (S.hmem_len ▸ hm)) ro (hnm.symm.trans hro.symm)
    · obtain ⟨_, M', _, _, _, _, hM', _, _, _, hshape⟩ := hinfo_cb.members_out m hm
      have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
      subst M'
      obtain ⟨_, _, _, _, _, _, hcs⟩ := hshape.ctors_out j hj
      exact keyOf_ne_role_of_no_role htwf hcs.no_role ro (hnm.symm.trans hro.symm)
    · rw [hnm] at hro; cases hro
  -- 8. Projection tables (`tables_ok` + `hprojEligible_of_facts`)
  have htable_data : ∀ (m : Nat) (hm : m < S.members.length) (cA0 : Decl.KConstantVal × Nat) (sorts0 : List Level),
      (S.members[m]'hm).nIdx = 0 →
      (S.members[m]'hm).ctorsA = [cA0] →
      sortsss[m]? = some [sorts0] →
      0 < cA0.2 →
      resSort.isNeverZero = true →
      ∃ (bodies : Array Core.KExpr) (tbl : ProjTable .anon) (env₂ : Env .anon),
        Ix.Kernel.structProjBodies (S.members[m]'hm).cvA.name S.nP cA0.2 cA0.1.type = some bodies ∧
        tbl = ⟨(S.members[m]'hm).cvA.name, lps, S.nP, cA0.1.name, cA0.2, resSort, bodies,
          Ix.Kernel.structProjGuards cA0.1.type S.nP cA0.2 sorts0, 1⟩ ∧
        Ix.Kernel.checkStructProjTable (m := Ix.Kernel.CheckM .anon)
          (S.members[m]'hm).cvA.name cA0.1.name lps S.nP cA0.2 resSort
          (Ix.Kernel.structProjGuards cA0.1.type S.nP cA0.2 sorts0) 1 cA0.1 (envAfterCtors spec env) =
          .ok env₂ ∧
        (∀ i < cA0.2, Ix.Kernel.TowerHead (envAfterCtors spec env) (tbl.entry i) ∧
          Ix.Kernel.Model.TowerO5 (tbl.entry i)) := by
    intro m hm cA0 sorts0 hni0 hca0 hss0 hnf0 hnz
    obtain ⟨_, M', T', _, sortss', _, hM', hT', _, hss', hshape⟩ := hinfo_cb.members_out m hm
    have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
    subst hMeq
    rw [hss0] at hss'; cases hss'
    obtain ⟨M₂, hM₂, rest⟩ := S.hpre m (S.hmem_len ▸ hm)
    have hM₂eq : M₂ = S.members[m]'hm := Option.some.inj (hM₂.symm.trans (List.getElem?_eq_getElem hm))
    subst hM₂eq
    have hlenA : (S.members[m]'hm).ctorsA.length = (S.members[m]'hm).ctors.length := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hct_len1 : (S.members[m]'hm).ctors.length = 1 := by rw [← hlenA, hca0]; rfl
    obtain ⟨c0, cA0', sorts0', hc0, hcA0', hs0', hcs0⟩ := hshape.ctors_out 0 (by omega)
    rw [hca0] at hcA0'; cases hcA0'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs0'; subst hs0'
    have hTeq : T' = (S.members[m]'hm).cvA.name := by
      rw [hspec_mem_name m hm]
      have h0 := hmem_keyOf m (hmem_len_mn ▸ hm)
      rw [hT'] at h0; exact Option.some.inj h0
    subst T'
    have hfindT_c : (envAfterCtors spec env).find? (S.members[m]'hm).cvA.name =
        some (.indInfo (S.members[m]'hm).cvA (modeledStageCaps S.memberNames S.nP (S.members[m]'hm))) := by
      have hmem : spec.members[m]? = some _ := hspec_mems_get m hm
      exact hfind_ctors_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? hmem, rfl⟩))
    have hfindC_c : (envAfterCtors spec env).find? cA0.1.name = some (.ctorInfo cA0.1 S.nP cA0.2) := by
      have hmem : spec.members[m]? = some _ := hspec_mems_get m hm
      obtain ⟨_, hgetc⟩ := hspec_ctors_get m hm _ hmem
      have hj0 : 0 < (S.members[m]'hm).ctors.length := by omega
      have hfc_mem : (m, 0, mkCtorSpec m hm 0 hj0) ∈ spec.flatCtors :=
        (mem_flatCtors_iff_mh spec _).mpr ⟨_, hmem, hgetc 0 hj0⟩
      have hc0_eq : (S.members[m]'hm).ctors[0]'hj0 = c0 := Option.some.inj ((List.getElem?_eq_getElem hj0).symm.trans hc0)
      have hca_eq : (S.members[m]'hm).ctorsA.getD 0 ((S.members[m]'hm).ctors[0]'hj0) = cA0 := by
        rw [List.getD_eq_getElem?_getD, hca0]; rfl
      have hcv_eq : (mkCtorSpec m hm 0 hj0).cv = cA0.1 := by change ((S.members[m]'hm).ctorsA.getD 0 _).1 = _; rw [hca_eq]
      have hnf_eq : (mkCtorSpec m hm 0 hj0).nF = cA0.2 := by
        change ((S.members[m]'hm).ctors[0]'hj0).2 = cA0.2; rw [hc0_eq, ← hcs0.nF_eq]
      have hf := hfind_ctors_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hfc_mem, rfl⟩))
      simpa [UniformBlockSpec.ctorInfo, ConstantInfo.name, ConstantInfo.toConstantVal, hcv_eq, hnf_eq, spec] using hf
    obtain ⟨bsT, sT, hstripT, _, hsT_eq⟩ := hshape.former_tele
    rw [hni0, Nat.add_zero] at hstripT
    obtain ⟨cbs, es, hstripC, _, hes_len, _, _⟩ := hcs0.strip_resid
    have hes_nil : es = [] := List.eq_nil_of_length_eq_zero (by rw [hes_len, hni0])
    rw [hes_nil, List.append_nil, ← hcs0.nF_eq] at hstripC
    obtain ⟨tyC_run, hrunC, hcvC_eq⟩ := hcs0.cv_check
    have hcvC_lps : cA0.1.levelParams = lps := by
      obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨_, _, cA', _, _, hcA', _, _, _, _, _, _, _, _, _, hlpsCA, -⟩ := hct 0 (by omega)
      rw [hca0] at hcA'; cases hcA'; exact hlpsCA
    have hcvC_fv : cA0.1.type.hasFvar = false := by
      obtain ⟨_, _, _, _, _, hfv0, hann0, -⟩ := hrunC
      have hteq : cA0.1.type = tyC_run := congrArg ConstantVal.type hcvC_eq
      rw [hteq]
      exact hasFvar_of_annot_mh hann0 hfv0
    have hcvC_lpd : cA0.1.type.allLevelParamsDefined lps = true := by
      obtain ⟨_, _, _, _, _, _, _, hlpd, -⟩ := hrunC
      have hteq : cA0.1.type = tyC_run := congrArg ConstantVal.type hcvC_eq
      have hleq : c0.1.levelParams = lps := (congrArg ConstantVal.levelParams hcvC_eq).symm.trans hcvC_lps
      rw [hteq, ← hleq]; exact hlpd
    have hcvC_cr : cA0.1.type.constsResolve (envAfterCtors spec env) = true := by
      obtain ⟨_, _, _, _, _, _, _, _, hcr1, -⟩ := hrunC
      have hteq : cA0.1.type = tyC_run := congrArg ConstantVal.type hcvC_eq
      rw [hteq]
      exact Ix.Kernel.Expr.constsResolve_of_find (fun k hk => by
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hk
        rw [hext_1_ctors.find hci]; rfl) hcr1
    have hcvC_lbd : cA0.1.type.looseBVarsBounded 0 = true := by
      obtain ⟨_, _, _, _, hlbd0, _, hann0, -⟩ := hrunC
      have hteq : cA0.1.type = tyC_run := congrArg ConstantVal.type hcvC_eq
      rw [hteq]
      exact Ix.Kernel.Model.annot_bounded hann0 hlbd0
    have hfn_fresh : ∀ j < cA0.2, (envAfterCtors spec env).find? (Ix.Kernel.projFnName (S.members[m]'hm).cvA.name j) = none := by
      intro j _
      have hne_pre : ∀ c' ∈ (spec.members.map UniformBlockSpec.memberInfo ++
          spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2)).reverse,
          c'.name ≠ Ix.Kernel.projFnName (S.members[m]'hm).cvA.name j := by
        intro c' hc' heq
        rcases List.mem_append.mp (List.mem_reverse.mp hc') with hm' | hct'
        · obtain ⟨mem', hmem', rfl⟩ := List.mem_map.mp hm'
          obtain ⟨m', hm', hget'⟩ := List.mem_iff_getElem.mp hmem'
          have hm'_s : m' < S.members.length := hspec_mems_len ▸ hm'
          have hcv' : mem'.cv = (S.members[m']'hm'_s).cvA := by
            have := List.getElem?_eq_getElem hm'; rw [hget', hspec_mems_get m' hm'_s] at this; cases this; rfl
          change mem'.cv.name = _ at heq
          rw [hcv', hspec_mem_name m' hm'_s] at heq
          exact absurd (heq ▸ Decl.isBaseKey_keyOf t _) (fun h => nomatch h)
        · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hct'
          obtain ⟨mem', hm', hj'⟩ := (mem_flatCtors_iff_mh spec e').mp he'
          have hm'_s : e'.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm').1
          obtain ⟨hlen', hget'⟩ := hspec_ctors_get e'.1 hm'_s mem' hm'
          have hj'_s : e'.2.1 < (S.members[e'.1]'hm'_s).ctors.length := hlen' ▸ (List.getElem?_eq_some_iff.mp hj').1
          have he'_eq : e'.2.2 = mkCtorSpec e'.1 hm'_s e'.2.1 hj'_s := Option.some.inj (hj'.symm.trans (hget' e'.2.1 hj'_s))
          change e'.2.2.cv.name = _ at heq
          rw [he'_eq, hspec_ctor_name] at heq
          exact absurd (heq ▸ Decl.isBaseKey_keyOf t _) (fun h => nomatch h)
      unfold envAfterCtors envAfterFormers
      rw [← Ix.Kernel.Model.Uniform.consInfos_append, Ix.Kernel.Model.Uniform.consInfos_eq_append,
        Ix.Kernel.EnvExt.find?_append_of_fresh hne_pre]
      by_contra hne
      have hsome : (env.find? (Ix.Kernel.projFnName (S.members[m]'hm).cvA.name j)).isSome = true := by
        cases hf : env.find? (Ix.Kernel.projFnName (S.members[m]'hm).cvA.name j) with
        | none => exact absurd hf hne
        | some _ => rfl
      have hroot := hC.auxRoot _ hsome
      have hbase : (Ix.Kernel.projFnName (S.members[m]'hm).cvA.name j).base =
          Core.keyOf t (Core.iprjAddr B m) := by
        rw [hspec_mem_name m hm]; exact Decl.base_of_isBaseKey (Decl.isBaseKey_keyOf t _)
      rw [hbase, hfresh_mems m (S.hmem_len ▸ hm)] at hroot
      cases hroot
    have htbl_fresh : (envAfterCtors spec env).find? (Ix.Kernel.projTableName (S.members[m]'hm).cvA.name) = none := by
      have hne_pre : ∀ c' ∈ (spec.members.map UniformBlockSpec.memberInfo ++
          spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2)).reverse,
          c'.name ≠ Ix.Kernel.projTableName (S.members[m]'hm).cvA.name := by
        intro c' hc' heq
        rcases List.mem_append.mp (List.mem_reverse.mp hc') with hm' | hct'
        · obtain ⟨mem', hmem', rfl⟩ := List.mem_map.mp hm'
          obtain ⟨m', hm', hget'⟩ := List.mem_iff_getElem.mp hmem'
          have hm'_s : m' < S.members.length := hspec_mems_len ▸ hm'
          have hcv' : mem'.cv = (S.members[m']'hm'_s).cvA := by
            have := List.getElem?_eq_getElem hm'; rw [hget', hspec_mems_get m' hm'_s] at this; cases this; rfl
          change mem'.cv.name = _ at heq
          rw [hcv', hspec_mem_name m' hm'_s] at heq
          exact absurd (heq ▸ Decl.isBaseKey_keyOf t _) (fun h => nomatch h)
        · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hct'
          obtain ⟨mem', hm', hj'⟩ := (mem_flatCtors_iff_mh spec e').mp he'
          have hm'_s : e'.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm').1
          obtain ⟨hlen', hget'⟩ := hspec_ctors_get e'.1 hm'_s mem' hm'
          have hj'_s : e'.2.1 < (S.members[e'.1]'hm'_s).ctors.length := hlen' ▸ (List.getElem?_eq_some_iff.mp hj').1
          have he'_eq : e'.2.2 = mkCtorSpec e'.1 hm'_s e'.2.1 hj'_s := Option.some.inj (hj'.symm.trans (hget' e'.2.1 hj'_s))
          change e'.2.2.cv.name = _ at heq
          rw [he'_eq, hspec_ctor_name] at heq
          exact absurd (heq ▸ Decl.isBaseKey_keyOf t _) (fun h => nomatch h)
      unfold envAfterCtors envAfterFormers
      rw [← Ix.Kernel.Model.Uniform.consInfos_append, Ix.Kernel.Model.Uniform.consInfos_eq_append,
        Ix.Kernel.EnvExt.find?_append_of_fresh hne_pre]
      by_contra hne
      have hsome : (env.find? (Ix.Kernel.projTableName (S.members[m]'hm).cvA.name)).isSome = true := by
        cases hf : env.find? (Ix.Kernel.projTableName (S.members[m]'hm).cvA.name) with
        | none => exact absurd hf hne
        | some _ => rfl
      have hroot := hC.auxRoot _ hsome
      have hbase : (Ix.Kernel.projTableName (S.members[m]'hm).cvA.name).base =
          Core.keyOf t (Core.iprjAddr B m) := by
        rw [hspec_mem_name m hm]; exact Decl.base_of_isBaseKey (Decl.isBaseKey_keyOf t _)
      rw [hbase, hfresh_mems m (S.hmem_len ▸ hm)] at hroot
      cases hroot
    have hresT : Ix.Kernel.reservedBasisNames.contains (S.members[m]'hm).cvA.name = false := by
      rw [hspec_mem_name m hm, ← rest.2.1]; exact rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hresC : Ix.Kernel.reservedBasisNames.contains cA0.1.name = false := by
      obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨_, c', cA', _, _, hcA', _, _, _, _, _, _, hnameC, hnameCA, _, _, _, _, hresC', -⟩ := hct 0 (by omega)
      rw [hca0] at hcA'; cases hcA'; rw [hnameCA, ← hnameC]; exact hresC'
    obtain ⟨bodies, tbl, env₂, hbod, htbl, hchk, _, htow⟩ :=
      Decl.modeled_proj_table_ok hresT hresC hfindT_c rest.2.2.2.2.1 hstripT hsT_eq
        ((Decl.isNeverZero_iff_eval_ne_zero resSort).mp hnz) hfindC_c hcvC_lps hstripC
        hcvC_fv hcvC_lpd hcvC_cr hcvC_lbd hfn_fresh htbl_fresh
    exact ⟨bodies, tbl, env₂, hbod, htbl, hchk, htow⟩
  -- 9. Package `ModeledBlockPrepared`
  refine ⟨{
    spec := spec
    w := w
    new := new
    new_eq := rfl
    env_eq := henvTables_eq
    k_pos := by rw [hspec_mems_len, S.hmem_len]; exact hms_pos
    names_nodup := hnames_nodup
    names_fresh := hnames_fresh
    names_notReserved := hnames_notReserved
    names_noOldTables := hnames_noOldTables
    no_bool_true := hno_role_mems .boolTrue
    no_bool_false := hno_role_mems .boolFalse
    no_str_lit_members := fun _ =>
      ⟨hno_role_mems .stringOfList, hno_role_mems .listNil,
       hno_role_mems .listCons, hno_role_mems .charOfNat⟩
    member_lps := by
      intro mem hmem
      obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hmem
      have hm' : m < S.members.length := hspec_mems_len ▸ hm
      have hg : spec.members[m]? = some mem := by rw [List.getElem?_eq_getElem hm, hget]
      rw [hspec_mems_get m hm'] at hg; cases hg
      obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm')
      have hMeq : M' = S.members[m]'hm' := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm'))
      subst hMeq; exact rest.2.2.2.2.1
    ctor_lps := by
      intro e he
      obtain ⟨mem, hm, hj⟩ := (mem_flatCtors_iff_mh spec e).mp he
      have hm_lt : e.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm).1
      obtain ⟨hlen, hget⟩ := hspec_ctors_get e.1 hm_lt mem hm
      have hj_lt : e.2.1 < (S.members[e.1]'hm_lt).ctors.length := hlen ▸ (List.getElem?_eq_some_iff.mp hj).1
      have he_eq : e.2.2 = mkCtorSpec e.1 hm_lt e.2.1 hj_lt := Option.some.inj (hj.symm.trans (hget e.2.1 hj_lt))
      obtain ⟨M', hM', rest⟩ := S.hpre e.1 (S.hmem_len ▸ hm_lt)
      have hMeq : M' = S.members[e.1]'hm_lt := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm_lt))
      subst M'
      obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨_, c', cA', _, hc', hcA', _, _, _, _, _, _, _, _, _, hlpsCA, -⟩ := hct e.2.1 (hclen ▸ hj_lt)
      have hceq : c' = (S.members[e.1]'hm_lt).ctors[e.2.1]'hj_lt := Option.some.inj (hc'.symm.trans (List.getElem?_eq_getElem hj_lt))
      subst c'
      have hcaeq : (S.members[e.1]'hm_lt).ctorsA.getD e.2.1 ((S.members[e.1]'hm_lt).ctors[e.2.1]'hj_lt) = cA' := by
        rw [List.getD_eq_getElem?_getD, hcA']; rfl
      rw [he_eq]; change ((S.members[e.1]'hm_lt).ctorsA.getD e.2.1 _).1.levelParams = lps
      rw [hcaeq]; exact hlpsCA
    isProp_ok := rfl
    members_capsWF := by
      intro mem hmem
      obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hmem
      have hm' : m < S.members.length := hspec_mems_len ▸ hm
      have hg : spec.members[m]? = some mem := by rw [List.getElem?_eq_getElem hm, hget]
      rw [hspec_mems_get m hm'] at hg; cases hg
      exact Ix.Kernel.IndCapsWF.of_caps (fun h => by simp [modeledStageCaps] at h)
        (fun h => by simp [modeledStageCaps] at h)
    members_caps_ok := by
      intro mem hmem
      obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hmem
      have hm' : m < S.members.length := hspec_mems_len ▸ hm
      have hg : spec.members[m]? = some mem := by rw [List.getElem?_eq_getElem hm, hget]
      have hct_names := hspec_ctors_map_names m hm' mem hg
      rw [hspec_mems_get m hm'] at hg; cases hg
      exact ⟨by simp [modeledStageCaps, hspec_memberNames], rfl,
        by simp [modeledStageCaps, hct_names],
        fun h => by simp [modeledStageCaps] at h,
        fun h => by simp [modeledStageCaps] at h⟩
    memberSynTys_len := by simp [w, spec, specMems]
    memberIdxSorts_len := by simp [w, spec, specMems, hinfo_cb.isortss_len]
    params_len := hfvsP_len
    params_open := by
      intro syn0 hsyn0
      have h0 : w.memberSynTys[0]? = some M₀_pos.cvA.type := by
        simp only [w, List.getElem?_map, hM0_pos, Option.map_some]
      rw [h0] at hsyn0; cases hsyn0
      exact ⟨rest₀_pos, hopP_pos⟩
    holes_len := by simp only [w]; rw [hholes0_eq, List.length_map, List.length_range, hspec_mems_len, ← hmem_len_mn]
    holes_ok := by
      intro m hm
      have hm_s : m < S.members.length := hspec_mems_len ▸ hm
      obtain ⟨M, hM, hinst⟩ := hholes_inst m hm_s
      refine ⟨M.cvA.type, Γ_root (S.nP + m), ?_, ?_, ?_⟩
      · simp only [w, List.getElem?_map, hM, Option.map_some]
      · rwa [← uInstPisWith_eq]
      · simp only [w]; rw [hholes0_eq, List.getElem?_map, List.getElem?_range (hmem_len_mn ▸ hm_s)]; rfl
    formers_ok := by
      intro m hm
      have hm_s : m < S.members.length := hspec_mems_len ▸ hm
      obtain ⟨_, M, _, isorts, _, _, hM, _, his, _, hshape⟩ := hinfo_cb.members_out m hm_s
      have hMeq : M = S.members[m]'hm_s := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm_s))
      subst M
      let M := S.members[m]'hm_s
      have hspec_m := hspec_mems_get m hm_s
      obtain ⟨ty', hrun, hcv_eq⟩ := hshape.cv_check
      have hcv_ty : M.cvA.type = ty' := congrArg ConstantVal.type hcv_eq
      have hcv_lps : M.cvA.levelParams = M.cv.levelParams := by simpa [M] using congrArg ConstantVal.levelParams hcv_eq
      have hcv_nm : M.cvA.name = M.cv.name := by simpa [M] using congrArg ConstantVal.name hcv_eq
      have hrun_mem : ConstantValRunJ rulesJ env ⟨M.cvA.name, M.cvA.levelParams, M.cv.type⟩ M.cvA.type :=
        hcv_ty ▸ hcv_lps ▸ hcv_nm ▸ hrun
      obtain ⟨bs, s, hstrip, _, hs_eq⟩ := hshape.former_tele
      obtain ⟨tfvs, s', hop', _, hbfs'⟩ := hshape.index_sorts
      refine ⟨_, M.cvA.type, isorts, bs, s, (tfvs, .sort s'), hspec_m,
        by simp only [w, M, List.getElem?_map, hM, Option.map_some],
        his, hrun_mem, rfl, hstrip, hs_eq, hop', ?_, ?_⟩
      · rw [henv1_eq]; exact blockFieldSortsJ_toUniform hbfs'
      · intro u hu φ
        have hget_is : isortss.getD m [] = isorts := by rw [List.getD_eq_getElem?_getD, his]; rfl
        dsimp only
        rw [hget_is]
        exact foldl_max_ge u isorts .zero (Or.inr hu) φ
    formers_agree_shared := by
      intro m hm0 hm
      have hm_s : m < S.members.length := hspec_mems_len ▸ hm
      obtain ⟨M₀, M, _, _, _, hM₀, hM, _, _, _, hshape⟩ := hinfo_cb.members_out m hm_s
      obtain ⟨bs₀, body₀, hst₀, _⟩ := (hinfo_cb.members_out 0 (by omega)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.former_has_params
      have hM₀_0 : M₀ = S.members[0]'(by omega) := Option.some.inj (hM₀.symm.trans (List.getElem?_eq_getElem (by omega)))
      have hM₀_eq : (hinfo_cb.members_out 0 (by omega)).choose_spec.choose = M₀ := by
        have h1 := (hinfo_cb.members_out 0 (by omega)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
        exact Option.some.inj (h1.symm.trans hM₀)
      rw [hM₀_eq] at hst₀
      obtain ⟨bsM, bodyM, hstM, _⟩ := hshape.former_has_params
      obtain ⟨fvs₀, rest₀, hop₀⟩ := openPisAtFvars_of_stripPis_mh (d := 0) hst₀
      obtain ⟨fvsM, restM, hopM⟩ := openPisAtFvars_of_stripPis_mh (d := 0) hstM
      obtain ⟨M', hM', rest'⟩ := S.hpre m (S.hmem_len ▸ hm_s)
      have hMeq : M' = M := Option.some.inj (hM'.symm.trans hM)
      subst M'
      have hfvM : M.cvA.type.hasFvar = false := rest'.2.2.2.2.2.2.2.1
      refine ⟨M₀.cvA.type, M.cvA.type, (fvs₀, rest₀), (fvsM, restM),
        by simp only [w, List.getElem?_map, hM₀, Option.map_some],
        by simp only [w, List.getElem?_map, hM, Option.map_some],
        hop₀, hopM, by rw [Decl.openPisAtFvars_len S.nP hopM, Decl.openPisAtFvars_len S.nP hop₀],
        Decl.StructDomsShared.toSharedPins hshape.param_agree hop₀ hopM hst₀ hstM hfvM⟩
    ctorFieldSorts_len := by simp [w, spec, specMems, hinfo_cb.sortsss_len]
    ctors_ok_shared := by
      dsimp only
      intro m hm
      have hm_s : m < S.members.length := hspec_mems_len ▸ hm
      obtain ⟨_, M, T, _, sortss, _, hM, hT, _, hss, hshape⟩ := hinfo_cb.members_out m hm_s
      have hMeq : M = S.members[m]'hm_s := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm_s))
      subst M
      let M := S.members[m]'hm_s
      have hTeq : T = M.cvA.name := by
        rw [hspec_mem_name m hm_s]
        have h0 := hmem_keyOf m (hmem_len_mn ▸ hm_s)
        rw [hT] at h0; exact Option.some.inj h0
      subst T
      have hspec_m := hspec_mems_get m hm_s
      obtain ⟨hlen_ct, hget_ct⟩ := hspec_ctors_get m hm_s _ hspec_m
      refine ⟨_, M.cvA.type, sortss, hspec_m,
        by simp only [w, M, List.getElem?_map, hM, Option.map_some],
        hss, hshape.sortss_len.trans hlen_ct.symm, fun j hj => ?_⟩
      have hj_s : j < M.ctors.length := hlen_ct ▸ hj
      obtain ⟨c, cA, sorts, hc, hcA, hso, hcs⟩ := hshape.ctors_out j hj_s
      have hceq : c = M.ctors[j]'hj_s := Option.some.inj (hc.symm.trans (List.getElem?_eq_getElem hj_s))
      subst c
      let c := M.ctors[j]'hj_s
      have hcaeq : cA = M.ctorsA.getD j c := by rw [List.getD_eq_getElem?_getD, hcA]; rfl
      subst cA
      let cA := M.ctorsA.getD j c
      obtain ⟨hcv_eq, _, hnF_eq, tyC, sC, fvsAbs, restAbs, absSorts, hcrest, hinf_cur, hsort_cur,
          hop_abs, habs_len, habs_i, _, _, hpt_m⟩ := hmkCtor_spec m hm_s j hj_s
      obtain ⟨tyC_run, hrunC, hcvC_eq⟩ := hcs.cv_check
      have hcvC_ty : cA.1.type = tyC_run := congrArg ConstantVal.type hcvC_eq
      have hcvC_lps : cA.1.levelParams = c.1.levelParams := by simpa [cA, c] using congrArg ConstantVal.levelParams hcvC_eq
      have hcvC_nm : cA.1.name = c.1.name := by simpa [cA, c] using congrArg ConstantVal.name hcvC_eq
      have hrun_c : ConstantValRunJ rulesJ env₁ ⟨cA.1.name, cA.1.levelParams, c.1.type⟩ cA.1.type :=
        hcvC_ty ▸ hcvC_lps ▸ hcvC_nm ▸ hrunC
      obtain ⟨cbs, es, hstrip_c, _, hes_len, hresid_ok, hes_mf⟩ := hcs.strip_resid
      obtain ⟨fvsP_c, crest_c, xFvs_c, idxArgs_c, hopP_c, hopF_c, hidx_len_c, hbfs_c⟩ := hcs.open_resid
      obtain ⟨bsM, bodyM, hstM, _⟩ := hshape.former_has_params
      obtain ⟨fvsM, restM, hopM⟩ := openPisAtFvars_of_stripPis_mh (d := 0) hstM
      have hst_cP : ∃ bsP bP, cA.1.type.stripPis S.nP = some (bsP, bP) := by
        have h0 := Ix.Kernel.stripPis_isSome_of_le (Nat.le_add_right S.nP c.2) (by rw [hstrip_c]; rfl)
        obtain ⟨⟨bsP, bP⟩, h⟩ := Option.isSome_iff_exists.mp h0
        exact ⟨bsP, bP, h⟩
      obtain ⟨bsP_c, bP_c, hstP_c⟩ := hst_cP
      have hcvC_fv : cA.1.type.hasFvar = false := by
        obtain ⟨_, _, _, _, _, hfv0, hann0, -⟩ := hrunC
        rw [hcvC_ty]; exact hasFvar_of_annot_mh hann0 hfv0
      have hcvC_cr : cA.1.type.constsResolve env₁ = true := by
        obtain ⟨_, _, _, _, _, _, _, _, hcr1, -⟩ := hrunC
        rw [hcvC_ty]; exact hcr1
      have hopen_all := openPisAtFvars_add_mh hopP_c (by simpa only [Nat.zero_add] using hopF_c)
      have hfvsP_len_c : fvsP_c.length = S.nP := Decl.openPisAtFvars_len S.nP hopP_c
      have hres_all := openPisAtFvars_constsResolve hcvC_cr hopen_all
      have hres_xFvs : ∀ x ∈ xFvs_c, x.fvarTypeD.constsResolve env₁ = true := fun x hx =>
        hres_all.1 x (List.mem_append_right _ hx)
      have hres_idx_1 : ∀ e ∈ (Expr.mkAppN (.const M.cvA.name (lps.map .param)) (fvsP_c ++ idxArgs_c)).getAppArgs.drop S.nP,
          e.constsResolve env₁ = true := fun e he =>
        constsResolve_getAppArgs hres_all.2 e (List.mem_of_mem_drop he)
      have hmf_idx : ∀ e ∈ (Expr.mkAppN (.const M.cvA.name (lps.map .param)) (fvsP_c ++ idxArgs_c)).getAppArgs.drop S.nP,
          Ix.Kernel.Model.Uniform.exprMemberFree S.memberNames e = true := by
        obtain ⟨args', hrest', hlen', hmf'⟩ :=
          openPisAtFvars_mkAppN_drop_memberFree (names := S.memberNames) (kDrop := S.nP) hstrip_c hopen_all
            (by
              intro a ha
              have hps_len : (Ix.Kernel.structPsAt (md := .anon) (M.ctors[j]'hj_s).2 S.nP).length = S.nP := by
                simp [Ix.Kernel.structPsAt]
              have hdrop_es : List.drop S.nP (Ix.Kernel.structPsAt (md := .anon) (M.ctors[j]'hj_s).2 S.nP ++ es) = es := by
                simpa only [hps_len] using
                  List.drop_left (l₁ := Ix.Kernel.structPsAt (md := .anon) (M.ctors[j]'hj_s).2 S.nP) (l₂ := es)
              rw [hdrop_es] at ha
              exact hes_mf a ha)
        intro e he
        rw [hrest'] at he
        rw [Ix.Kernel.Expr.getAppArgs_mkAppN] at he
        exact hmf' e he
      have hres_idx_0 : ∀ e ∈ (Expr.mkAppN (.const M.cvA.name (lps.map .param)) (fvsP_c ++ idxArgs_c)).getAppArgs.drop S.nP,
          e.constsResolve env₁ = true ∧ Ix.Kernel.Model.Uniform.exprMemberFree S.memberNames e = true :=
        fun e he => ⟨hres_idx_1 e he, hmf_idx e he⟩
      obtain ⟨canon, hcan_g2, hocc_g2⟩ := hcs.canon_g2
      have hpos_u0 : PosTeleD rulesJW env ⟨S.memberNames, S.nP, S.members.map Decl.ModeledMemberData.nIdx, [], some resSort⟩
          (S.nP + S.memberNames.length) c.2 0 (mkCtorSpec m hm_s j hj_s).openedCur
          (mkCtorSpec m hm_s j hj_s).ords (mkCtorSpec m hm_s j hj_s).domNfs m (mkCtorSpec m hm_s j hj_s).resArgs :=
        (modeledPosTeleD_toUniform hpt_m).mapJ Decl.rulesJWFramed_to_rulesJW
      -- Compute `tyC', sC'` at `env` using `ctor_opened_sort_bound`, then weaken to `env₁`
      obtain ⟨bs_m, s_m, hst_m, _, hs_m_eq⟩ := hshape.former_tele
      obtain ⟨M_inst, hM_inst, hinst_m⟩ := hholes_inst m hm_s
      have hM_ieq : M_inst = M := Option.some.inj (hM_inst.symm.trans hM)
      subst M_inst
      obtain ⟨ibs_m, hinstM_strip⟩ := stripPis_uInstPisWith_sort (hfvsP_len.symm ▸ hst_m)
        (by rw [← uInstPisWith_eq]; exact hinst_m)
      have hhole_m : holes0[m]? = some (.fvar (S.nP + m) (Γ_root (S.nP + m))) := by
        rw [hholes0_eq, List.getElem?_map, List.getElem?_range (hmem_len_mn ▸ hm_s)]; rfl
      have hfvsP_fb : ∀ fv ∈ fvsP, fv.fvarsBelow S.nP := by
        obtain ⟨M₀', hM₀', rest₀'⟩ := S.hpre 0 (S.hmem_len ▸ Nat.lt_of_le_of_lt (Nat.zero_le m) hm_s)
        have hM0eq : M₀' = M₀_pos := Option.some.inj (hM₀'.symm.trans hM0_pos)
        subst M₀'
        have hfb := (fvarsBelow_openPisAtFvars_mh
          (Ix.Kernel.Expr.WScoped.of_not_hasFvar (d := 0) rest₀'.2.2.2.2.2.2.2.1).fvarsBelow hopP_pos).1
        simpa using hfb
      have hholes_sh : ∀ m' < S.memberNames.length, ∃ inst,
          holes0[m']? = some (.fvar (S.nP + m') inst) ∧ inst.fvarsBelow S.nP := by
        intro m' hm'
        have hm'_s : m' < S.members.length := hmem_len_mn.symm ▸ hm'
        obtain ⟨M', hM', hinst'⟩ := hholes_inst m' hm'_s
        obtain ⟨M₂, hM₂, rest₂⟩ := S.hpre m' (S.hmem_len ▸ hm'_s)
        have hM₂eq : M₂ = M' := Option.some.inj (hM₂.symm.trans hM')
        subst M₂
        refine ⟨Γ_root (S.nP + m'), ?_, fvarsBelow_uInstPisWith_mh hfvsP_fb
          (Expr.fvarsBelow_mono (Nat.zero_le S.nP)
            (Ix.Kernel.Expr.WScoped.of_not_hasFvar (d := 0) rest₂.2.2.2.2.2.2.2.1).fvarsBelow)
          (by rw [← uInstPisWith_eq]; exact hinst')⟩
        rw [hholes0_eq, List.getElem?_map, List.getElem?_range hm']; rfl
      have hrest_hty : ∀ hty, restAbs = Expr.mkAppN (.fvar (S.nP + m) hty) (mkCtorSpec m hm_s j hj_s).resArgs →
          hty = Γ_root (S.nP + m) := fun hty hrest =>
        restAbs_hty_eq_instM (hmem_len_mn ▸ hm_s) hfvsP_len hfvsP_fb
          (by rw [hholes0_eq, List.length_map, List.length_range]) hholes_sh hhole_m
          hcvC_fv (by rw [← uNestCrest_eq]; exact hcrest) hop_abs hrest
      have hisProp_nz : (Level.isEquiv resSort .zero == some true) = false →
          ∃ φ : LevelParam → Nat, Level.eval φ resSort ≠ 0 := by
        intro hf
        by_contra hall
        have hzero : ∀ φ, Level.eval φ resSort = 0 := fun φ => Classical.byContradiction fun hne => hall ⟨φ, hne⟩
        have heq_t : (Level.isEquiv resSort .zero == some true) = true := Decl.isEquiv_zero_of_eval_zero hzero
        rw [heq_t] at hf; cases hf
      obtain ⟨tyC', sC', hinf', hsort', hle'⟩ := ctor_opened_sort_bound (lps := lps) (fvsP := fvsP)
        (cA := cA) hinf_cur hsort_cur hop_abs
        habs_len habs_i hpos_u0 (hmem_len_mn ▸ hm_s)
        (by
          have hget_ni : (S.members.map Decl.ModeledMemberData.nIdx).getD m 0 = M.nIdx := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, hM]; rfl
          rwa [hget_ni])
        hs_m_eq hhole_m hrest_hty hisProp_nz
      have hctx_eq : spec.posCtx = ⟨S.memberNames, S.nP, S.members.map Decl.ModeledMemberData.nIdx, [], some resSort⟩ := by
        simp [UniformBlockSpec.posCtx, spec, hspec_memberNames, hspec_memberNIdxs]
      have hhi_eq : spec.posCtx.hi = S.nP + S.memberNames.length := by
        rw [hctx_eq]; simp [PosCtx.hi, PosCtx.totalHoles, PosCtx.k]
      have hpos_u1 : PosTeleD rulesJW env₁ spec.posCtx spec.posCtx.hi c.2 0
          (mkCtorSpec m hm_s j hj_s).openedCur (mkCtorSpec m hm_s j hj_s).ords
          (mkCtorSpec m hm_s j hj_s).domNfs m (mkCtorSpec m hm_s j hj_s).resArgs := by
        rw [hhi_eq, hctx_eq]
        exact PosTeleD.weaken judgementsWWeaken_rulesJW S.hext₁ hpos_u0
      have hmf_u1 := posTeleD_memberFree hpos_u1
      refine ⟨mkCtorSpec m hm_s j hj_s, sorts, cbs,
        Expr.mkAppN (.const M.cvA.name (lps.map .param)) (Ix.Kernel.structPsAt c.2 S.nP ++ es),
        (fvsP_c, crest_c), (fvsM, restM), (xFvs_c, Expr.mkAppN (.const M.cvA.name (lps.map .param)) (fvsP_c ++ idxArgs_c)),
        tyC', sC', hget_ct j hj_s, hso, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [henv1_eq]; exact hrun_c
      · exact hstrip_c
      · exact hresid_ok
      · exact hopP_c
      · exact hopM
      · rw [henv1_eq]; exact Decl.StructDomsShared.toSharedPins hcs.doms_shared hopM hopP_c hstM hstP_c hcvC_fv
      · exact hopF_c
      · simp only [Ix.Kernel.Expr.getAppFn_mkAppN, Ix.Kernel.Expr.getAppFn]; rfl
      · simp only [Ix.Kernel.Expr.getAppArgs_mkAppN, Ix.Kernel.Expr.getAppArgs, List.nil_append, spec]
        rw [← hfvsP_len_c, List.take_left]
      · simp only [Ix.Kernel.Expr.getAppArgs_mkAppN, Ix.Kernel.Expr.getAppArgs, List.nil_append, spec]
        rw [List.length_append, hfvsP_len_c, hidx_len_c]
      · rw [henv1_eq]; exact hres_xFvs
      · dsimp only; rw [henv1_eq, hspec_memberNames]; exact hres_idx_0
      · simp only [Ix.Kernel.Expr.getAppArgs_mkAppN, Ix.Kernel.Expr.getAppArgs, List.nil_append, spec]
        rw [henv1_eq, ← hfvsP_len_c, List.drop_left, hfvsP_len_c]
        exact blockFieldSortsJ_toUniform hbfs_c
      · rw [hspec_memberNames, ← uNestCrest_eq]; exact hcrest
      · rw [hspec_memberNames]
        exact ⟨canon, by rw [← uNestCanonCrest_eq]; exact hcan_g2, by rw [← uNestOcc_eq]; exact hocc_g2⟩
      · rw [henv1_eq, hhi_eq]; exact judgementsWWeaken_rulesJW.infer S.hext₁ hinf'
      · rw [henv1_eq, hhi_eq]; exact judgementsWWeaken_rulesJW.sort S.hext₁ hsort'
      · rw [henv1_eq]; exact hpos_u1
      · rw [hspec_memberNames]; rw [hctx_eq] at hmf_u1; exact hmf_u1
      · exact hle'
    recs_nil := ⟨rfl, rfl⟩
    tables_ok := by
      intro tbl htbl
      obtain ⟨hnz, m, hm, M, cA0, sorts0, bodies, hM, hss0, hni0, hca0, hnf0, hbod, rfl⟩ :=
        (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl).mp htbl
      have hMeq : M = S.members[m]'hm := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm))
      subst hMeq
      obtain ⟨bodies', tbl', env₂, hbod', htbl', hchk', htow'⟩ :=
        htable_data m hm cA0 sorts0 hni0 hca0 hss0 hnf0 hnz
      have hbeq : bodies' = bodies := Option.some.inj (hbod'.symm.trans hbod)
      subst bodies'; subst tbl'
      obtain ⟨bodies₂, hbod₂, ⟨hsz₂, hall₂⟩, hfn₂, _, _⟩ := Ix.Kernel.checkStructProjTable_inv hchk'
      have hb₂eq : bodies₂ = bodies := Option.some.inj (hbod₂.symm.trans hbod)
      subst bodies₂
      have hspec_m := hspec_mems_get m hm
      obtain ⟨M₂, hM₂, rest⟩ := S.hpre m (S.hmem_len ▸ hm)
      have hM₂eq : M₂ = S.members[m]'hm := Option.some.inj (hM₂.symm.trans (List.getElem?_eq_getElem hm))
      subst hM₂eq
      have hct_len1 : (S.members[m]'hm).ctors.length = 1 := by
        rw [← rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hca0]; rfl
      have hj0 : 0 < (S.members[m]'hm).ctors.length := by omega
      have hca_get : (S.members[m]'hm).ctorsA.getD 0 ((S.members[m]'hm).ctors[0]'hj0) = cA0 := by
        rw [List.getD_eq_getElem?_getD, hca0]; rfl
      obtain ⟨_, M_o, _, _, sortss_o, _, hM_o, _, _, hss_o, hshape_o⟩ := hinfo_cb.members_out m hm
      have hMo_eq : M_o = S.members[m]'hm := Option.some.inj (hM_o.symm.trans (List.getElem?_eq_getElem hm))
      subst hMo_eq
      obtain ⟨c0_o, cA0_o, _, hc0_o, hcA0_o, _, hcs0_o⟩ := hshape_o.ctors_out 0 hj0
      rw [hca0] at hcA0_o; cases hcA0_o
      have hc0_eq : (S.members[m]'hm).ctors[0]'hj0 = c0_o := Option.some.inj ((List.getElem?_eq_getElem hj0).symm.trans hc0_o)
      have hctors_single : ((List.range (S.members[m]'hm).ctors.length).attach.map fun ⟨j, hj⟩ =>
          mkCtorSpec m hm j (List.mem_range.mp hj)) = [mkCtorSpec m hm 0 hj0] := by
        apply List.ext_getElem (by simp [hct_len1])
        intro j hj₁ hj₂
        have hjz : j = 0 := by simp at hj₂; omega
        subst hjz; simp
      have hcv0_eq : (mkCtorSpec m hm 0 hj0).cv = cA0.1 := by
        change ((S.members[m]'hm).ctorsA.getD 0 _).1 = _; rw [hca_get]
      have hnf0_eq : (mkCtorSpec m hm 0 hj0).nF = cA0.2 := by
        change ((S.members[m]'hm).ctors[0]'hj0).2 = cA0.2; rw [hc0_eq, ← hcs0_o.nF_eq]
      refine ⟨⟨m, _, mkCtorSpec m hm 0 hj0, sorts0, hspec_m, rfl, hni0, hctors_single, rfl, rfl,
        congrArg ConstantVal.name hcv0_eq.symm, hnf0_eq.symm, rfl, rfl, hss0, by rw [hcv0_eq, hnf0_eq]; exact hbod,
        by rw [hcv0_eq, hnf0_eq]⟩, hsz₂, ?_, ?_, ?_⟩
      · intro i b hb
        have hi : i < bodies.size := (Array.getElem?_eq_some_iff.mp hb).1
        have hbi : bodies[i] = b := Option.some.inj (by simpa [hi] using hb)
        have hba := Array.all_eq_true.mp hall₂ i hi
        rw [hbi] at hba
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hba
        exact ⟨hba.1.1.1, hba.1.1.2, hba.1.2, hba.2⟩
      · intro j hj
        have hfn_j := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hfn₂ j (List.mem_range.mpr hj))
        by_contra hne
        obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hne
        have hf2 := hext_ctors.find hci
        rw [hfn_j] at hf2; cases hf2
      · exact htow'
    hext := hext_all
    hnd := by rw [List.map_reverse, List.nodup_reverse]; exact hnames_nodup
    hfr := fun ci hci => hnames_fresh ci (List.mem_reverse.mp hci)
    hstore := by
      refine storeInv_append_indCtorProj hC.store hext_all (fun c hc => ?_) (fun c hc cv mI rP rls heq => ?_) (fun tbl htbl i hi => ?_)
      · rcases hbi_mem_cases c (List.mem_reverse.mp hc) with
          ⟨m, hm, mem, hget, rfl, _⟩ | ⟨m, hm, j, hj, rfl, _⟩ | ⟨tbl, htbl, rfl, _, m, hm, _⟩
        · obtain ⟨_, M, _, _, _, _, hM, _, _, _, hshape⟩ := hinfo_cb.members_out m hm
          have hMeq : M = S.members[m]'hm := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm))
          subst M
          rw [hspec_mems_get m hm] at hget; cases hget
          obtain ⟨hfv, hlp, hcr, hlb⟩ := cvCheck_wf_mh hshape.cv_check
          have hwf0 := constWF_indInfo (caps := modeledStageCaps S.memberNames S.nP (S.members[m]'hm))
            hfv hlp hcr hlb (Ix.Kernel.IndCapsWF.of_caps (fun h => by simp [modeledStageCaps] at h)
              (fun h => by simp [modeledStageCaps] at h))
          exact constWF_of_find (fun h => hext_all.find h) hwf0
        · obtain ⟨_, M, _, _, _, _, hM, _, _, _, hshape⟩ := hinfo_cb.members_out m hm
          have hMeq : M = S.members[m]'hm := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm))
          subst M
          obtain ⟨c₀, cA₀, _, hc₀, hcA₀, _, hcs₀⟩ := hshape.ctors_out j hj
          have hceq : c₀ = (S.members[m]'hm).ctors[j]'hj := Option.some.inj (hc₀.symm.trans (List.getElem?_eq_getElem hj))
          subst c₀
          have hcaeq : cA₀ = (S.members[m]'hm).ctorsA.getD j ((S.members[m]'hm).ctors[j]'hj) := by
            rw [List.getD_eq_getElem?_getD, hcA₀]; rfl
          subst cA₀
          obtain ⟨hfv, hlp, hcr, hlb⟩ := cvCheck_wf_mh hcs₀.cv_check
          have hwf1 := constWF_ctorInfo (nP := S.nP) (nF := ((S.members[m]'hm).ctors[j]'hj).2) hfv hlp hcr hlb
          exact constWF_of_find (fun h => hfind_ctors_to_all (hext_1_ctors.find h) (fun tbl htbl heq => by
            -- `k` is in `env₁`, which has no `projTableName tbl.structName` since `tbl.structName` is fresh!
            have hf1 : env₁.find? (Ix.Kernel.projTableName tbl.structName) = some _ := heq ▸ h
            obtain ⟨_, m', hm', M', _, _, _, hM', _, _, _, _, _, rfl⟩ :=
              (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl).mp htbl
            have hM'eq : M' = S.members[m']'hm' := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm'))
            subst M'
            have hne_sf : ∀ c' ∈ stageFormerInfos S.members S.nP,
                c'.name ≠ Ix.Kernel.projTableName (S.members[m']'hm').cvA.name := by
              intro c' hc' heq'
              obtain ⟨M₂, hM₂, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc')
              obtain ⟨i₂, hi₂, hget₂⟩ := hmem_pre M₂ hM₂
              obtain ⟨M₃, hM₃, rest₃⟩ := S.hpre i₂ hi₂; rw [hget₂] at hM₃; cases hM₃
              exact hkeyOf_ne_projTable _ _ (rest₃.2.2.1.symm.trans heq')
            rw [Ix.Kernel.EnvExt.find?_append_of_fresh hne_sf] at hf1
            have hroot := hC.auxRoot _ (by rw [hf1]; rfl)
            have hbase : (Ix.Kernel.projTableName (S.members[m']'hm').cvA.name).base =
                Core.keyOf t (Core.iprjAddr B m') := by
              rw [hspec_mem_name m' hm']; exact Decl.base_of_isBaseKey (Decl.isBaseKey_keyOf t _)
            rw [hbase, hfresh_mems m' (S.hmem_len ▸ hm')] at hroot
            cases hroot)) hwf1
        · obtain ⟨hnz, m', hm', M', cA0, sorts0, bodies, hM', hss0, hni0, hca0, hnf0, hbod, rfl⟩ :=
            (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl).mp htbl
          have hMeq : M' = S.members[m']'hm' := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm'))
          subst M'
          obtain ⟨bodies', tbl', env₂, hbod', htbl', hchk', _⟩ :=
            htable_data m' hm' cA0 sorts0 hni0 hca0 hss0 hnf0 hnz
          have hbeq : bodies' = bodies := Option.some.inj (hbod'.symm.trans hbod)
          subst bodies'; subst tbl'
          obtain ⟨bodies₂, hbod₂, ⟨hsz₂, hall₂⟩, _, _, _⟩ := Ix.Kernel.checkStructProjTable_inv hchk'
          have hb₂eq : bodies₂ = bodies := Option.some.inj (hbod₂.symm.trans hbod)
          subst bodies₂
          have hwf_c := constWF_projInfo (env := envAfterCtors spec env) (tbl := ⟨(S.members[m']'hm').cvA.name, lps, S.nP, cA0.1.name, cA0.2, resSort, bodies,
              Ix.Kernel.structProjGuards cA0.1.type S.nP cA0.2 sorts0, 1⟩)
            hsz₂ (fun i b hb => by
              have hi : i < bodies.size := (Array.getElem?_eq_some_iff.mp hb).1
              have hbi : bodies[i] = b := Option.some.inj (by simpa [hi] using hb)
              have hba := Array.all_eq_true.mp hall₂ i hi
              rw [hbi] at hba
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hba
              exact ⟨hba.1.1.1, hba.1.1.2, hba.1.2, hba.2⟩)
          exact constWF_of_find (fun h => hfind_ctors_to_all h (fun tbl₂ htbl₂ heq₂ => by
            obtain ⟨_, m₂, hm₂, M₂, _, _, _, hM₂, _, _, _, _, _, rfl⟩ :=
              (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl₂).mp htbl₂
            have hM₂eq : M₂ = S.members[m₂]'hm₂ := Option.some.inj (hM₂.symm.trans (List.getElem?_eq_getElem hm₂))
            subst M₂
            have hne_pre : ∀ c' ∈ (spec.members.map UniformBlockSpec.memberInfo ++
                spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2)).reverse,
                c'.name ≠ Ix.Kernel.projTableName (S.members[m₂]'hm₂).cvA.name := by
              intro c' hc' heq'
              rcases List.mem_append.mp (List.mem_reverse.mp hc') with hm'' | hct''
              · obtain ⟨mem', hmem', rfl⟩ := List.mem_map.mp hm''
                obtain ⟨m₃, hm₃, hget₃⟩ := List.mem_iff_getElem.mp hmem'
                have hm₃_s : m₃ < S.members.length := hspec_mems_len ▸ hm₃
                have hcv₃ : mem'.cv = (S.members[m₃]'hm₃_s).cvA := by
                  have := List.getElem?_eq_getElem hm₃; rw [hget₃, hspec_mems_get m₃ hm₃_s] at this; cases this; rfl
                change mem'.cv.name = _ at heq'
                rw [hcv₃, hspec_mem_name m₃ hm₃_s] at heq'
                exact hkeyOf_ne_projTable _ _ heq'
              · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hct''
                obtain ⟨mem', hm', hj'⟩ := (mem_flatCtors_iff_mh spec e').mp he'
                have hm'_s : e'.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm').1
                obtain ⟨hlen', hget'⟩ := hspec_ctors_get e'.1 hm'_s mem' hm'
                have hj'_s : e'.2.1 < (S.members[e'.1]'hm'_s).ctors.length := hlen' ▸ (List.getElem?_eq_some_iff.mp hj').1
                have he'_eq : e'.2.2 = mkCtorSpec e'.1 hm'_s e'.2.1 hj'_s := Option.some.inj (hj'.symm.trans (hget' e'.2.1 hj'_s))
                change e'.2.2.cv.name = _ at heq'
                rw [he'_eq, hspec_ctor_name] at heq'
                exact hkeyOf_ne_projTable _ _ heq'
            have hf_c : (envAfterCtors spec env).find? (Ix.Kernel.projTableName (S.members[m₂]'hm₂).cvA.name) = some _ := heq₂ ▸ h
            unfold envAfterCtors envAfterFormers at hf_c
            rw [← Ix.Kernel.Model.Uniform.consInfos_append, Ix.Kernel.Model.Uniform.consInfos_eq_append,
              Ix.Kernel.EnvExt.find?_append_of_fresh hne_pre] at hf_c
            have hroot := hC.auxRoot _ (by rw [hf_c]; rfl)
            have hbase : (Ix.Kernel.projTableName (S.members[m₂]'hm₂).cvA.name).base =
                Core.keyOf t (Core.iprjAddr B m₂) := by
              rw [hspec_mem_name m₂ hm₂]; exact Decl.base_of_isBaseKey (Decl.isBaseKey_keyOf t _)
            rw [hbase, hfresh_mems m₂ (S.hmem_len ▸ hm₂)] at hroot
            cases hroot)) hwf_c
      · rcases hbi_mem_cases c (List.mem_reverse.mp hc) with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> cases heq
      · rcases hbi_mem_cases (.projInfo tbl) (List.mem_reverse.mp htbl) with
          ⟨_, _, _, _, hbad, _⟩ | ⟨_, _, _, _, hbad, _⟩ | ⟨tbl', htbl', hteq, -⟩
        · cases hbad
        · cases hbad
        · injection hteq with hteq'; subst tbl'
          obtain ⟨hnz, m, hm, M, cA0, sorts0, bodies, hM, hss0, hni0, hca0, hnf0, hbod, rfl⟩ :=
            (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl).mp htbl'
          have hMeq : M = S.members[m]'hm := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm))
          subst M
          obtain ⟨bodies', tbl₂, _, hbod', htbl₂, _, htow'⟩ :=
            htable_data m hm cA0 sorts0 hni0 hca0 hss0 hnf0 hnz
          have hbeq : bodies' = bodies := Option.some.inj (hbod'.symm.trans hbod)
          subst bodies'; subst tbl₂
          exact towerHead_of_find (fun {k ci} h => hfind_ctors_to_all h (fun tbl₃ htbl₃ heq₃ => by
            obtain ⟨_, m₃, hm₃, M₃, _, _, _, hM₃, _, _, _, _, _, rfl⟩ :=
              (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl₃).mp htbl₃
            have hM₃eq : M₃ = S.members[m₃]'hm₃ := Option.some.inj (hM₃.symm.trans (List.getElem?_eq_getElem hm₃))
            subst M₃
            have hne_pre : ∀ c' ∈ (spec.members.map UniformBlockSpec.memberInfo ++
                spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2)).reverse,
                c'.name ≠ Ix.Kernel.projTableName (S.members[m₃]'hm₃).cvA.name := by
              intro c' hc' heq'
              rcases List.mem_append.mp (List.mem_reverse.mp hc') with hm'' | hct''
              · obtain ⟨mem', hmem', rfl⟩ := List.mem_map.mp hm''
                obtain ⟨m₄, hm₄, hget₄⟩ := List.mem_iff_getElem.mp hmem'
                have hm₄_s : m₄ < S.members.length := hspec_mems_len ▸ hm₄
                have hcv₄ : mem'.cv = (S.members[m₄]'hm₄_s).cvA := by
                  have := List.getElem?_eq_getElem hm₄; rw [hget₄, hspec_mems_get m₄ hm₄_s] at this; cases this; rfl
                change mem'.cv.name = _ at heq'
                rw [hcv₄, hspec_mem_name m₄ hm₄_s] at heq'
                exact hkeyOf_ne_projTable _ _ heq'
              · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hct''
                obtain ⟨mem', hm', hj'⟩ := (mem_flatCtors_iff_mh spec e').mp he'
                have hm'_s : e'.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm').1
                obtain ⟨hlen', hget'⟩ := hspec_ctors_get e'.1 hm'_s mem' hm'
                have hj'_s : e'.2.1 < (S.members[e'.1]'hm'_s).ctors.length := hlen' ▸ (List.getElem?_eq_some_iff.mp hj').1
                have he'_eq : e'.2.2 = mkCtorSpec e'.1 hm'_s e'.2.1 hj'_s := Option.some.inj (hj'.symm.trans (hget' e'.2.1 hj'_s))
                change e'.2.2.cv.name = _ at heq'
                rw [he'_eq, hspec_ctor_name] at heq'
                exact hkeyOf_ne_projTable _ _ heq'
            have hf_c : (envAfterCtors spec env).find? (Ix.Kernel.projTableName (S.members[m₃]'hm₃).cvA.name) = some _ := heq₃ ▸ h
            unfold envAfterCtors envAfterFormers at hf_c
            rw [← Ix.Kernel.Model.Uniform.consInfos_append, Ix.Kernel.Model.Uniform.consInfos_eq_append,
              Ix.Kernel.EnvExt.find?_append_of_fresh hne_pre] at hf_c
            have hroot := hC.auxRoot _ (by rw [hf_c]; rfl)
            have hbase : (Ix.Kernel.projTableName (S.members[m₃]'hm₃).cvA.name).base =
                Core.keyOf t (Core.iprjAddr B m₃) := by
              rw [hspec_mem_name m₃ hm₃]; exact Decl.base_of_isBaseKey (Decl.isBaseKey_keyOf t _)
            rw [hbase, hfresh_mems m₃ (S.hmem_len ▸ hm₃)] at hroot
            cases hroot)) (htow' i hi).1
    hstrong := by
      refine strongEnvProps_append_tables hC.strong hext_all fun tbl htbl => ?_
      rcases hbi_mem_cases (.projInfo tbl) (List.mem_reverse.mp htbl) with
        ⟨_, _, _, _, hbad, _⟩ | ⟨_, _, _, _, hbad, _⟩ | ⟨tbl', htbl', hteq, -⟩
      · cases hbad
      · cases hbad
      · injection hteq with hteq'; subst tbl'
        obtain ⟨hnz, m, hm, M, cA0, sorts0, bodies, hM, hss0, hni0, hca0, hnf0, hbod, rfl⟩ :=
          (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl).mp htbl'
        have hMeq : M = S.members[m]'hm := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm))
        subst M
        obtain ⟨M₂, hM₂, rest⟩ := S.hpre m (S.hmem_len ▸ hm)
        have hM₂eq : M₂ = S.members[m]'hm := Option.some.inj (hM₂.symm.trans (List.getElem?_eq_getElem hm))
        subst M₂
        have hct_len1 : (S.members[m]'hm).ctors.length = 1 := by
          rw [← rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hca0]; rfl
        have hj0 : 0 < (S.members[m]'hm).ctors.length := by omega
        obtain ⟨_, M_o, _, _, sortss_o, _, hM_o, _, _, hss_o, hshape_o⟩ := hinfo_cb.members_out m hm
        have hMo_eq : M_o = S.members[m]'hm := Option.some.inj (hM_o.symm.trans (List.getElem?_eq_getElem hm))
        subst M_o
        rw [hss0] at hss_o; cases hss_o
        obtain ⟨c0_o, cA0_o, sorts0_o, hc0_o, hcA0_o, hs0_o, hcs0_o⟩ := hshape_o.ctors_out 0 hj0
        rw [hca0] at hcA0_o; cases hcA0_o
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs0_o; subst hs0_o
        have hspec_m := hspec_mems_get m hm
        obtain ⟨_, hgetc⟩ := hspec_ctors_get m hm _ hspec_m
        have hfc_mem : (m, 0, mkCtorSpec m hm 0 hj0) ∈ spec.flatCtors :=
          (mem_flatCtors_iff_mh spec _).mpr ⟨_, hspec_m, hgetc 0 hj0⟩
        have hca_get : (S.members[m]'hm).ctorsA.getD 0 ((S.members[m]'hm).ctors[0]'hj0) = cA0 := by
          rw [List.getD_eq_getElem?_getD, hca0]; rfl
        have hc0_eq : (S.members[m]'hm).ctors[0]'hj0 = c0_o := Option.some.inj ((List.getElem?_eq_getElem hj0).symm.trans hc0_o)
        have hcv_eq : (mkCtorSpec m hm 0 hj0).cv = cA0.1 := by change ((S.members[m]'hm).ctorsA.getD 0 _).1 = _; rw [hca_get]
        have hnf_eq : (mkCtorSpec m hm 0 hj0).nF = cA0.2 := by change ((S.members[m]'hm).ctors[0]'hj0).2 = _; rw [hc0_eq, ← hcs0_o.nF_eq]
        have hfindC := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hfc_mem, rfl⟩)))
        have hfindC' : (⟨new ++ env.consts⟩ : Env .anon).find? cA0.1.name = some (.ctorInfo cA0.1 S.nP cA0.2) := by
          simpa [UniformBlockSpec.ctorInfo, ConstantInfo.name, ConstantInfo.toConstantVal, hcv_eq, hnf_eq, spec] using hfindC
        obtain ⟨_, _, _, _, _, _, _, hbfs0⟩ := hcs0_o.open_resid
        have hs0_len : sorts0.length = cA0.2 := hbfs0.1.trans hcs0_o.nF_eq.symm
        have hnonaux : Decl.NonAuxKey cA0.1.name := by
          have hnm := hspec_ctor_name m hm 0 hj0
          rw [hcv_eq] at hnm
          rw [hnm]; exact Decl.isBaseKey_iff_nonAuxKey.mp (Decl.isBaseKey_keyOf t _)
        exact ⟨⟨cA0.1, hfindC', hbod, sorts0, hs0_len, rfl⟩, hnonaux⟩
    hlv := by
      refine lvClauses_append_noVal ⟨hC.thmLevels, hC.storeArR⟩ hext_all
        (fun c hc cv v heq => by rcases hbi_mem_cases c (List.mem_reverse.mp hc) with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> cases heq)
        (fun c hc cv v h heq => by rcases hbi_mem_cases c (List.mem_reverse.mp hc) with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> cases heq)
        (fun c hc => ?_)
      have hfind_ctors_mono : ∀ {k : Core.KKey} {ci : ConstantInfo .anon},
          (envAfterCtors spec env).find? k = some ci → (⟨new ++ env.consts⟩ : Env .anon).find? k = some ci := by
        intro k ci h
        exact hfind_ctors_to_all h fun tbl htbl heq => by
          obtain ⟨_, m, hm, M, _, _, _, hM, _, _, _, _, _, rfl⟩ :=
            (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl).mp htbl
          have hMeq : M = S.members[m]'hm := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm))
          subst M
          have hne_pre : ∀ c' ∈ (spec.members.map UniformBlockSpec.memberInfo ++
              spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2)).reverse,
              c'.name ≠ Ix.Kernel.projTableName (S.members[m]'hm).cvA.name := by
            intro c' hc' heq'
            rcases List.mem_append.mp (List.mem_reverse.mp hc') with hm'' | hct''
            · obtain ⟨mem', hmem', rfl⟩ := List.mem_map.mp hm''
              obtain ⟨m₄, hm₄, hget₄⟩ := List.mem_iff_getElem.mp hmem'
              have hm₄_s : m₄ < S.members.length := hspec_mems_len ▸ hm₄
              have hcv₄ : mem'.cv = (S.members[m₄]'hm₄_s).cvA := by
                have := List.getElem?_eq_getElem hm₄; rw [hget₄, hspec_mems_get m₄ hm₄_s] at this; cases this; rfl
              change mem'.cv.name = _ at heq'
              rw [hcv₄, hspec_mem_name m₄ hm₄_s] at heq'
              exact hkeyOf_ne_projTable _ _ heq'
            · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hct''
              obtain ⟨mem', hm', hj'⟩ := (mem_flatCtors_iff_mh spec e').mp he'
              have hm'_s : e'.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm').1
              obtain ⟨hlen', hget'⟩ := hspec_ctors_get e'.1 hm'_s mem' hm'
              have hj'_s : e'.2.1 < (S.members[e'.1]'hm'_s).ctors.length := hlen' ▸ (List.getElem?_eq_some_iff.mp hj').1
              have he'_eq : e'.2.2 = mkCtorSpec e'.1 hm'_s e'.2.1 hj'_s := Option.some.inj (hj'.symm.trans (hget' e'.2.1 hj'_s))
              change e'.2.2.cv.name = _ at heq'
              rw [he'_eq, hspec_ctor_name] at heq'
              exact hkeyOf_ne_projTable _ _ heq'
          have hf_c : (envAfterCtors spec env).find? (Ix.Kernel.projTableName (S.members[m]'hm).cvA.name) = some _ := heq ▸ h
          unfold envAfterCtors envAfterFormers at hf_c
          rw [← Ix.Kernel.Model.Uniform.consInfos_append, Ix.Kernel.Model.Uniform.consInfos_eq_append,
            Ix.Kernel.EnvExt.find?_append_of_fresh hne_pre] at hf_c
          have hroot := hC.auxRoot _ (by rw [hf_c]; rfl)
          have hbase : (Ix.Kernel.projTableName (S.members[m]'hm).cvA.name).base =
              Core.keyOf t (Core.iprjAddr B m) := by
            rw [hspec_mem_name m hm]; exact Decl.base_of_isBaseKey (Decl.isBaseKey_keyOf t _)
          rw [hbase, hfresh_mems m (S.hmem_len ▸ hm)] at hroot
          cases hroot
      rcases hbi_mem_cases c (List.mem_reverse.mp hc) with
        ⟨m, hm, mem, hget, rfl, _⟩ | ⟨m, hm, j, hj, rfl, _⟩ | ⟨tbl, htbl, rfl, _, m, hm, _⟩
      · obtain ⟨_, M, _, _, _, _, hM, _, _, _, hshape⟩ := hinfo_cb.members_out m hm
        have hMeq : M = S.members[m]'hm := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm))
        subst M
        rw [hspec_mems_get m hm] at hget; cases hget
        exact Ix.Kernel.Model.ConstArR.of_ind ((Ix.Kernel.Model.arRes_of_cvCheck hshape.cv_check).mono (fun h => hext_all.find h))
      · obtain ⟨_, M, _, _, _, _, hM, _, _, _, hshape⟩ := hinfo_cb.members_out m hm
        have hMeq : M = S.members[m]'hm := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm))
        subst M
        obtain ⟨c₀, cA₀, _, hc₀, hcA₀, _, hcs₀⟩ := hshape.ctors_out j hj
        have hceq : c₀ = (S.members[m]'hm).ctors[j]'hj := Option.some.inj (hc₀.symm.trans (List.getElem?_eq_getElem hj))
        subst c₀
        have hcaeq : cA₀ = (S.members[m]'hm).ctorsA.getD j ((S.members[m]'hm).ctors[j]'hj) := by
          rw [List.getD_eq_getElem?_getD, hcA₀]; rfl
        subst cA₀
        exact Ix.Kernel.Model.ConstArR.of_ctor ((Ix.Kernel.Model.arRes_of_cvCheck hcs₀.cv_check).mono (fun h => hfind_ctors_mono (hext_1_ctors.find h)))
      · obtain ⟨hnz, m', hm', M', cA0, sorts0, bodies, hM', hss0, hni0, hca0, hnf0, hbod, rfl⟩ :=
          (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl).mp htbl
        have hMeq : M' = S.members[m']'hm' := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm'))
        subst M'
        obtain ⟨bodies', tbl', _, hbod', htbl', hchk', _⟩ :=
          htable_data m' hm' cA0 sorts0 hni0 hca0 hss0 hnf0 hnz
        have hbeq : bodies' = bodies := Option.some.inj (hbod'.symm.trans hbod)
        subst bodies'; subst tbl'
        obtain ⟨bodies₂, hbod₂, ⟨_, hall₂⟩, _, _, _⟩ := Ix.Kernel.checkStructProjTable_inv hchk'
        have hb₂eq : bodies₂ = bodies := Option.some.inj (hbod₂.symm.trans hbod)
        subst bodies₂
        obtain ⟨_, M_o, _, _, sortss_o, _, hM_o, _, _, hss_o, hshape_o⟩ := hinfo_cb.members_out m' hm'
        have hMo_eq : M_o = S.members[m']'hm' := Option.some.inj (hM_o.symm.trans (List.getElem?_eq_getElem hm'))
        subst hMo_eq
        obtain ⟨M₂, hM₂, rest₂⟩ := S.hpre m' (S.hmem_len ▸ hm')
        have hM₂eq : M₂ = S.members[m']'hm' := Option.some.inj (hM₂.symm.trans (List.getElem?_eq_getElem hm'))
        subst hM₂eq
        have hj0 : 0 < (S.members[m']'hm').ctors.length := by rw [← rest₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hca0]; simp
        obtain ⟨_, cA0_o, _, _, hcA0_o, _, hcs0_o⟩ := hshape_o.ctors_out 0 hj0
        rw [hca0] at hcA0_o; cases hcA0_o
        refine constArR_of_projTable ((Ix.Kernel.Model.arRes_of_cvCheck hcs0_o.cv_check).mono (fun h => hfind_ctors_mono (hext_1_ctors.find h))) hbod ?_
        intro i b hb
        have hi : i < bodies.size := (Array.getElem?_eq_some_iff.mp hb).1
        have hbi : bodies[i] = b := Option.some.inj (by simpa [hi] using hb)
        have hba := Array.all_eq_true.mp hall₂ i hi
        rw [hbi] at hba
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hba
        exact Ix.Kernel.Expr.constsResolve_of_find (fun k hk => by
          obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hk
          rw [hfind_ctors_mono hci]; rfl) hba.1.2
    hnewKind := by
      intro cn hcn
      rcases hbi_mem_cases cn (List.mem_reverse.mp hcn) with
        ⟨m, hm, mem, hget, rfl, hnm⟩ | ⟨m, hm, j, hj, rfl, hnm⟩ | ⟨tbl, htbl, rfl, _, m, hm, hsn⟩
      · have hspec_m := hspec_mems_get m hm
        rw [hspec_m] at hget; cases hget
        obtain ⟨ind, hind⟩ := hrec₀.indcs (ms[m]'(S.hmem_len ▸ hm)) (by simp)
        have hms_m : ms[m]? = some (.indc ind) := by rw [Array.getElem?_eq_getElem (S.hmem_len ▸ hm), hind]
        exact Or.inl ⟨⟨_, _, rfl, rfl⟩, Core.iprjAddr B m,
          Or.inr ⟨ms, m, .indc ind, hrec₀.muts, hms_m, Or.inl rfl⟩, hnm⟩
      · obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm)
        have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
        subst hMeq
        obtain ⟨ind, hms_m, _, _, _, hclen, -⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        exact Or.inr (Or.inl ⟨⟨_, _, _, rfl⟩, Core.cprjAddr B m j,
          Or.inr ⟨ms, m, .indc ind, hrec₀.muts, hms_m, Or.inr ⟨ind, j, rfl, hclen ▸ hj, rfl⟩⟩, hnm⟩)
      · have hspec_m := hspec_mems_get m hm
        have hf := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, List.mem_of_getElem? hspec_m, rfl⟩)))
        have hnm_m : (UniformBlockSpec.memberInfo (spec.members[m]'(hspec_mems_len.symm ▸ hm))).name = Core.keyOf t (Core.iprjAddr B m) := by
          have hg : spec.members[m]'(hspec_mems_len.symm ▸ hm) = _ := Option.some.inj ((List.getElem?_eq_getElem (hspec_mems_len.symm ▸ hm)).symm.trans hspec_m)
          rw [hg]; exact hspec_mem_name m hm
        have hf' : (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.iprjAddr B m)) =
            some (.indInfo (S.members[m]'hm).cvA (modeledStageCaps S.memberNames S.nP (S.members[m]'hm))) := by
          have hnm' : (ConstantInfo.indInfo (S.members[m]'hm).cvA (modeledStageCaps S.memberNames S.nP (S.members[m]'hm))).name =
              Core.keyOf t (Core.iprjAddr B m) := hspec_mem_name m hm
          simpa only [UniformBlockSpec.memberInfo, hnm'] using hf
        exact Or.inr (Or.inr ⟨tbl, rfl, m, S.hmem_len ▸ hm, hsn, _, hf'⟩)
    hnewName := by
      intro cn hcn
      rcases hbi_mem_cases cn (List.mem_reverse.mp hcn) with
        ⟨m, hm, _, _, _, hnm⟩ | ⟨m, hm, j, hj, _, hnm⟩ | ⟨tbl, htbl, rfl, _, m, hm, hsn⟩
      · obtain ⟨ind, hind⟩ := hrec₀.indcs (ms[m]'(S.hmem_len ▸ hm)) (by simp)
        have hms_m : ms[m]? = some (.indc ind) := by rw [Array.getElem?_eq_getElem (S.hmem_len ▸ hm), hind]
        exact Or.inl ⟨Core.iprjAddr B m, Or.inr ⟨ms, m, .indc ind, hrec₀.muts, hms_m, Or.inl rfl⟩, hnm⟩
      · obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm)
        have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
        subst hMeq
        obtain ⟨ind, hms_m, _, _, _, hclen, -⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        exact Or.inl ⟨Core.cprjAddr B m j,
          Or.inr ⟨ms, m, .indc ind, hrec₀.muts, hms_m, Or.inr ⟨ind, j, rfl, hclen ▸ hj, rfl⟩⟩, hnm⟩
      · obtain ⟨hnz, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
          (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl).mp htbl
        exact Or.inr ⟨_, rfl, m, S.hmem_len ▸ hm, hsn, hnz⟩
    hnotOp := hnotOp
    hreads := by
      intro x hx
      rcases hx with ⟨rfl, hst⟩ | ⟨ms', i, m, hmuts', hget', hmem_or_ct⟩
      · simp [Standalone, hrec₀.muts] at hst
      · have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hmuts'.symm.trans hrec₀.muts)
        subst ms'
        have hi_lt : i < ms.size := (Array.getElem?_eq_some_iff.mp hget').1
        have hi_s : i < S.members.length := S.hmem_len.symm ▸ hi_lt
        obtain ⟨M', hM', rest⟩ := S.hpre i hi_lt
        have hMeq : M' = S.members[i]'hi_s := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hi_s))
        subst M'
        let M' := S.members[i]'hi_s
        obtain ⟨ind, hms_i, hnp_i, hnl_i, _, hclen, _, _, hread₀_i, _, _, hct_i⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hm_eq : m = .indc ind := Option.some.inj (hget'.symm.trans hms_i)
        subst m
        rcases hmem_or_ct with rfl | ⟨ind', j, hind_eq, hj, rfl⟩
        · have hspec_m := hspec_mems_get i hi_s
          have hmem_new : ConstantInfo.indInfo M'.cvA (modeledStageCaps S.memberNames S.nP M') ∈ new := by
            rw [List.mem_reverse, hbi_eq]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? hspec_m, rfl⟩))
          obtain ⟨_, M_o, _, _, _, _, hM_o, _, _, _, hshape_o⟩ := hinfo_cb.members_out i hi_s
          have hMo_eq : M_o = M' := Option.some.inj (hM_o.symm.trans hM')
          subst M_o
          have hreads_i : Reads t E₀ (Core.iprjAddr B i) (.indInfo M'.cv {}) := by
            have hmem_rec := hrec₀.members i (.indc ind) hms_i
            rw [LoadedReads.memberAddr_indc] at hmem_rec
            exact ReadsIn.of_ind (Nat.lt_trans (Nat.lt_trans hi_lt S.hms_lt) (by decide))
              hrec₀.record hrec₀.muts hms_i hrec₀.logic hmem_rec
              ⟨M'.cv.type, {}, hread₀_i, by
                have h1 : M'.cv.name = keyOf t (Core.iprjAddr B i) := rest.2.1
                have h2 : M'.cv.levelParams = List.range ind.lvls.toNat := by rw [hnl_i]; exact rest.2.2.2.1
                cases hcv : M'.cv; simp only [hcv] at h1 h2; subst h1 h2; rfl⟩
          exact ⟨_, hmem_new, .indInfo M'.cv {}, hspec_mem_name i hi_s, hreads_i,
            ⟨hshape_o.valStored, trivial⟩⟩
        · cases hind_eq
          have hj_s : j < M'.ctors.length := hclen ▸ hj
          obtain ⟨ct, c, cA, hct_j, hc_j, hcA_j, hcidx_j, hnl_c, hnp_c, hnf_c, _, _, hname_c, _, hlps_c, _, _, _, _, _, hread₀_c, -⟩ :=
            hct_i j hj
          have hceq : c = M'.ctors[j]'hj_s := Option.some.inj (hc_j.symm.trans (List.getElem?_eq_getElem hj_s))
          subst c
          let c := M'.ctors[j]'hj_s
          have hca_get : M'.ctorsA.getD j c = cA := by rw [List.getD_eq_getElem?_getD, hcA_j]; rfl
          have hspec_m := hspec_mems_get i hi_s
          obtain ⟨_, hgetc⟩ := hspec_ctors_get i hi_s _ hspec_m
          have hfc_mem : (i, j, mkCtorSpec i hi_s j hj_s) ∈ spec.flatCtors :=
            (mem_flatCtors_iff_mh spec _).mpr ⟨_, hspec_m, hgetc j hj_s⟩
          have hmem_new : ConstantInfo.ctorInfo cA.1 S.nP c.2 ∈ new := by
            rw [List.mem_reverse, hbi_eq]
            have h0 : UniformBlockSpec.ctorInfo spec.nP (mkCtorSpec i hi_s j hj_s) ∈
                spec.members.map UniformBlockSpec.memberInfo ++
                  spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2) ++
                  spec.tables.map ConstantInfo.projInfo :=
              List.mem_append_left (spec.tables.map ConstantInfo.projInfo)
                (List.mem_append_right (spec.members.map UniformBlockSpec.memberInfo)
                  (List.mem_map.mpr ⟨_, hfc_mem, rfl⟩))
            have hcv_mk : (mkCtorSpec i hi_s j hj_s).cv = cA.1 := by
              change (M'.ctorsA.getD j _).1 = _; rw [hca_get]
            simpa only [UniformBlockSpec.ctorInfo, spec, hcv_mk] using h0
          obtain ⟨_, M_o, _, _, _, _, hM_o, _, _, _, hshape_o⟩ := hinfo_cb.members_out i hi_s
          have hMo_eq : M_o = M' := Option.some.inj (hM_o.symm.trans hM')
          subst M_o
          obtain ⟨c_o, cA_o, _, hc_o, hcA_o, _, hcs_o⟩ := hshape_o.ctors_out j hj_s
          rw [hc_j] at hc_o; cases hc_o
          rw [hcA_j] at hcA_o; cases hcA_o
          have hreads_c : Reads t E₀ (Core.cprjAddr B i j) (.ctorInfo c.1 S.nP c.2) := by
            have hct_rec := hrec₀.ctors i ind j hms_i hj
            exact ReadsIn.of_ctor (Nat.lt_trans (Nat.lt_trans hi_lt S.hms_lt) (by decide))
              (Nat.lt_trans (Nat.lt_trans hj_s rest.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide))
              hrec₀.record hrec₀.muts hms_i hct_j hcidx_j hrec₀.logic hct_rec
              ⟨c.1.type, hread₀_c, by
                have h2 : c.1.levelParams = List.range ct.lvls.toNat := by rw [hnl_c]; exact hlps_c
                rw [hnp_c, hnf_c]
                cases hcv : c.1 with
                | mk nm lps' ty' =>
                  have hnm' : nm = keyOf t (Core.cprjAddr B i j) := by
                    have h := hname_c; dsimp only [c] at hcv; rw [hcv] at h; exact h
                  have hlps' : lps' = List.range ct.lvls.toNat := by
                    rw [hcv] at h2; exact h2
                  rw [hnm', hlps']; rfl⟩
          exact ⟨_, hmem_new, .ctorInfo c.1 S.nP c.2, by
            have := hspec_ctor_name i hi_s j hj_s
            change (M'.ctorsA.getD j c).1.name = _ at this
            rwa [hca_get] at this, hreads_c, ⟨hcs_o.valStored, rfl, rfl⟩⟩
    hnames := by
      intro ci hci
      rcases hbi_mem_cases ci (List.mem_reverse.mp hci) with
        ⟨m, hm, _, _, _, hnm⟩ | ⟨m, hm, j, hj, _, hnm⟩ | ⟨tbl, _, _, hnm, -⟩
      · obtain ⟨ind, hind⟩ := hrec₀.indcs (ms[m]'(S.hmem_len ▸ hm)) (by simp)
        have hms_m : ms[m]? = some (.indc ind) := by rw [Array.getElem?_eq_getElem (S.hmem_len ▸ hm), hind]
        exact Or.inl ⟨Core.iprjAddr B m, Or.inr ⟨ms, m, .indc ind, hrec₀.muts, hms_m, Or.inl rfl⟩, hnm⟩
      · obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm)
        have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
        subst hMeq
        obtain ⟨ind, hms_m, _, _, _, hclen, -⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        exact Or.inl ⟨Core.cprjAddr B m j,
          Or.inr ⟨ms, m, .indc ind, hrec₀.muts, hms_m, Or.inr ⟨ind, j, rfl, hclen ▸ hj, rfl⟩⟩, hnm⟩
      · exact Or.inr ⟨tbl.structName, .projTable, hnm⟩
    hms_pos := hms_pos
    hms_lt := S.hms_lt
    hcert := {
      nP := S.nP
      bnl := S.bnl
      resSort := resSort
      nIdxs := S.members.map Decl.ModeledMemberData.nIdx
      fvsP := fvsP
      holes0 := holes0
      derivedF := derivedF
      ms_pos := hms_pos
      nIdxs_len := by simp [S.hmem_len]
      ms_indc := by
        intro i hi
        obtain ⟨M, hM, rest⟩ := S.hpre i hi
        obtain ⟨ind, hms_i, hnp, hnl, hni, -⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        exact ⟨ind, hms_i, hnp, hnl, by rw [List.getElem?_map, hM, hni]; rfl⟩
      fvsP_len := hfvsP_len
      fvsP_open := by
        intro cv0 caps0 hf0
        have hi0 : 0 < S.members.length := S.hmem_len.symm ▸ hms_pos
        have hspec_0 := hspec_mems_get 0 hi0
        have hf_all := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, List.mem_of_getElem? hspec_0, rfl⟩)))
        have hnm0 : (ConstantInfo.indInfo (S.members[0]'hi0).cvA (modeledStageCaps S.memberNames S.nP (S.members[0]'hi0))).name =
            Core.keyOf t (Core.iprjAddr B 0) := hspec_mem_name 0 hi0
        simp only [UniformBlockSpec.memberInfo, hnm0] at hf_all
        rw [hf0] at hf_all
        obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf_all)
        have hM0_eq : S.members[0]'hi0 = M₀_pos := Option.some.inj ((List.getElem?_eq_getElem hi0).symm.trans hM0_pos)
        rw [hM0_eq]
        exact ⟨rest₀_pos, hopP_pos⟩
      holes0_len := by rw [hholes0_eq, List.length_map, List.length_range, S.hmn_eq]; simp
      member_syn := by
        intro m hm
        have hm_s : m < S.members.length := S.hmem_len.symm ▸ hm
        have hspec_m := hspec_mems_get m hm_s
        have hf_all := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, List.mem_of_getElem? hspec_m, rfl⟩)))
        have hnm_m : (ConstantInfo.indInfo (S.members[m]'hm_s).cvA (modeledStageCaps S.memberNames S.nP (S.members[m]'hm_s))).name =
            Core.keyOf t (Core.iprjAddr B m) := hspec_mem_name m hm_s
        simp only [UniformBlockSpec.memberInfo, hnm_m] at hf_all
        obtain ⟨_, M, _, _, _, _, hM, _, _, _, hshape⟩ := hinfo_cb.members_out m hm_s
        have hMeq : M = S.members[m]'hm_s := Option.some.inj (hM.symm.trans (List.getElem?_eq_getElem hm_s))
        subst M
        let M := S.members[m]'hm_s
        obtain ⟨bs, s, hstrip, _, hs_eq⟩ := hshape.former_tele
        obtain ⟨M_i, hM_i, hinst⟩ := hholes_inst m hm_s
        have hMieq : M_i = M := Option.some.inj (hM_i.symm.trans hM)
        subst M_i
        have hni_get : (S.members.map Decl.ModeledMemberData.nIdx).getD m 0 = M.nIdx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hM]; rfl
        refine ⟨M.cvA, modeledStageCaps S.memberNames S.nP M, bs, s, Γ_root (S.nP + m),
          hf_all, keyOf_ne_role_of_no_role htwf (hinfo_cb.members_no_role m hm) .quot,
          hni_get ▸ hstrip, hs_eq, by rw [← uInstPisWith_eq]; exact hinst,
          by rw [hholes0_eq, List.getElem?_map, List.getElem?_range (hmem_len_mn ▸ hm_s)]; rfl⟩
      derived_eq := ⟨n_nw, hderived_R⟩
      root_pos := by
        intro m hm ind hind j hj
        have hm_s : m < S.members.length := S.hmem_len.symm ▸ hm
        obtain ⟨M', hM', rest⟩ := S.hpre m hm
        have hMeq : M' = S.members[m]'hm_s := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm_s))
        subst M'
        let M' := S.members[m]'hm_s
        obtain ⟨ind', hms_m, _, _, _, hclen, -⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms_m.symm.trans hind))
        subst ind'
        have hj_s : j < M'.ctors.length := hclen ▸ hj
        have hspec_m := hspec_mems_get m hm_s
        obtain ⟨_, hgetc⟩ := hspec_ctors_get m hm_s _ hspec_m
        have hfc_mem : (m, j, mkCtorSpec m hm_s j hj_s) ∈ spec.flatCtors :=
          (mem_flatCtors_iff_mh spec _).mpr ⟨_, hspec_m, hgetc j hj_s⟩
        have hf_all := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, hfc_mem, rfl⟩)))
        have hnm_c : (UniformBlockSpec.ctorInfo spec.nP (mkCtorSpec m hm_s j hj_s)).name =
            Core.keyOf t (Core.cprjAddr B m j) := hspec_ctor_name m hm_s j hj_s
        rw [hnm_c] at hf_all
        obtain ⟨hcv_eq, _, hnF_eq, tyC, sC, _, _, _, hcrest, hinf_cur, hsort_cur, _, _, _, _, _, hpt_m⟩ :=
          hmkCtor_spec m hm_s j hj_s
        have hpt_cert0 := modeledPosTeleD_toCertPos hpt_m
        rw [← certRootHoleTargets_eq] at hpt_cert0
        have hhi_c : (⟨(List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i), S.nP,
            S.members.map Decl.ModeledMemberData.nIdx, [], some resSort⟩ : PosCtx .anon).hi =
            S.nP + S.memberNames.length := by
          simp [PosCtx.hi, PosCtx.totalHoles, PosCtx.k, S.hmn_eq]
        refine ⟨(mkCtorSpec m hm_s j hj_s).cv, (mkCtorSpec m hm_s j hj_s).nF,
          (mkCtorSpec m hm_s j hj_s).openedCur, tyC, sC,
          (mkCtorSpec m hm_s j hj_s).ords, (mkCtorSpec m hm_s j hj_s).domNfs,
          (mkCtorSpec m hm_s j hj_s).resArgs, hf_all,
          by rw [hcv_eq, ← S.hmn_eq, ← uNestCrest_eq]; exact hcrest,
          by rw [hhi_c]; exact judgementsWWeaken_rulesJW.infer hext_all hinf_cur,
          by rw [hhi_c]; exact judgementsWWeaken_rulesJW.sort hext_all hsort_cur,
          ?_⟩
        have hpt_w := hpt_cert0.weaken Decl.judgementsWWeaken_rulesJWFramed hext_all
        simpa only [toUniformPosCtx, S.hmn_eq, lps, hhi_c] using hpt_w
      aux_pos := by
        intro eF heF hauxF
        obtain ⟨idx, hidx_F, rfl⟩ := List.mem_iff_getElem.mp heF
        have hidx_A : idx < entries.length := hlen_ent_F.symm ▸ hidx_F
        let eA := entries[idx]'hidx_A
        have heA_get : entries[idx]? = some eA := List.getElem?_eq_getElem hidx_A
        have heF_get : derivedF[idx]? = some (derivedF[idx]'hidx_F) := List.getElem?_eq_getElem hidx_F
        obtain ⟨haddr_eq, haux_eq, hus_eq, hsp_align⟩ := halign_ent_F idx eA (derivedF[idx]'hidx_F) heA_get heF_get
        have hauxA : eA.isAux = true := haux_eq.trans hauxF
        obtain ⟨hsp_len_eq, hsp_each⟩ := hsp_align hauxA
        obtain ⟨bCblk, aidx, cvC, capsC, nPc, nIc, hfind_c, hnq_c, ha_iprj, ⟨cmC, hcmC_at, hcmC_info, haidx_u64⟩, hblk_ne,
            hlvl_len, hsp_nPc, hsp_fb, hhead_A⟩ := haux_pos_all eA (List.getElem_mem hidx_A) hauxA
        have hκ_eA : cS₀.κ (Core.ixAddr eA.addr) = Core.keyOf t (Core.ixAddr eA.addr) := by
          have hne_u : cS₀.κ (Core.ixAddr eA.addr) ≠ Core.unresolvedKey := by
            intro hbad; change env.find? _ = _ at hfind_c; rw [hbad, hC.unresolved] at hfind_c; cases hfind_c
          exact cS₀.key_eq hne_u
        rw [hκ_eA, haddr_eq] at hfind_c hnq_c
        have hcmC_R : recordOf R_use (derivedF[idx]'hidx_F).addr = some cmC := by
          have hheld_c : Held R_use (derivedF[idx]'hidx_F).addr :=
            hR_env _ (Option.isSome_iff_exists.mpr ⟨_, hfind_c⟩)
          obtain ⟨cm', hcm'⟩ := Option.isSome_iff_exists.mp hheld_c
          have hcm'_at : Ix.Cert.recordAt Ec (derivedF[idx]'hidx_F).addr = some cm' :=
            recordAt_of_recordOf hst.decoded (hR_le_Ec _ _ hcm')
          rw [haddr_eq] at hcmC_at
          have hceq : cm' = cmC := Option.some.inj (hcm'_at.symm.trans hcmC_at)
          exact hceq ▸ hcm'
        -- Extract `TmOExact` for `(derivedF[idx]'hidx_F).params` for `hasFvar`
        obtain ⟨vF, hvF⟩ := repList_mem_mh hderivedF_rep (List.getElem_mem hidx_F)
        obtain ⟨_, _, _, _, _, _, _, hspF_rep, _⟩ := hvF
        refine ⟨eA.sp, Core.ixAddr bCblk, aidx, cvC, capsC, nPc, hsp_len_eq, ?_,
          hext_all.find hfind_c, hnq_c, haddr_eq ▸ ha_iprj,
          ⟨cmC, hcmC_R, hcmC_info, haidx_u64⟩, hblk_ne, hus_eq ▸ hlvl_len, hsp_nPc, ?_⟩
        · intro p s sF hs hsF
          obtain ⟨hlbF, hlv_eq⟩ := hsp_each p s sF hs hsF
          have hfvF : sF.hasFvar = false := by
            obtain ⟨_, ⟨_, htmF⟩⟩ := repList_mem_mh hspF_rep (List.mem_of_getElem? hsF)
            exact tmExact_zero_hasFvar_false htmF
          have heqPW : Ix.Kernel.Model.Uniform.ExprEqPW s (substBVarsPh S.nP 0 sF) := by
            rw [← substBVarsNb_uNestPhs_eq]; exact exprLvEq_to_exprEqPW hlv_eq
          exact ⟨hlbF, hfvF, hsp_fb s (List.mem_of_getElem? hs), heqPW⟩
        · intro ha0
          obtain ⟨ak, cIdxs, instTys, hak, hnd_g, hall_g, hnp_g, hcl, htl, hg0, hpa, ⟨tyF, hinfF⟩, hcm⟩ :=
            hhead_A ha0
          have hκ_grp : ∀ m' < ak, cS₀.κ (Core.iprjAddr (Core.ixAddr bCblk) m') =
              Core.keyOf t (Core.iprjAddr (Core.ixAddr bCblk) m') := by
            intro m' hm'
            -- Every member `m' < ak` appears in `hcm m' hm'`, whose `env.find? (grpNames.getD m' default) = some (.indInfo ...)`
            cases hcm' : hcm m' hm' with
            | mk hf_m' _ _ _ _ _ _ _ =>
              have hget_m : ((List.range ak).map fun m => cS₀.κ (Core.iprjAddr (Core.ixAddr bCblk) m)).getD m' default =
                  cS₀.κ (Core.iprjAddr (Core.ixAddr bCblk) m') := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm']; rfl
              rw [hget_m] at hf_m'
              have hne_u : cS₀.κ (Core.iprjAddr (Core.ixAddr bCblk) m') ≠ Core.unresolvedKey := by
                intro hbad; change env.find? _ = _ at hf_m'; rw [hbad, hC.unresolved] at hf_m'; cases hf_m'
              exact cS₀.key_eq hne_u
          have hgrp_eq : ((List.range ak).map fun m => cS₀.κ (Core.iprjAddr (Core.ixAddr bCblk) m)) =
              ((List.range ak).map fun m => Core.keyOf t (Core.iprjAddr (Core.ixAddr bCblk) m)) :=
            List.map_congr_left fun m' hm' => hκ_grp m' (List.mem_range.mp hm')
          rw [hgrp_eq] at hnd_g hall_g hg0 hinfF hcm
          rw [hκ_eA, haddr_eq] at hg0
          have hpArgs_eq : (eA.sp.map fun s =>
              Ix.Kernel.Model.Uniform.uReplaceFVars (Ix.Kernel.Model.Uniform.uNestKeyMap fvsP holes0)
                (Ix.Kernel.Model.Uniform.uReplaceApps
                  (Ix.Kernel.Model.Uniform.uNestCanonSub S.memberNames (lps.map .param) S.nP) 0 S.nP s)) =
              (eA.sp.map fun s =>
                Decl.uReplaceFVars (Decl.uNestKeyMap fvsP holes0)
                  (Decl.uReplaceApps (Decl.uNestCanonSub S.memberNames (lps.map .param) S.nP) 0 S.nP s)) := by
            apply List.map_congr_left; intro s _
            rw [uReplaceFVars_eq, uNestKeyMap_eq, uReplaceApps_eq, uNestCanonSub_eq]
          have hmn_len : S.memberNames.length = ms.size := by rw [S.hmn_eq]; simp
          refine ⟨ak, cIdxs, instTys, hak, hnd_g, hall_g, hnp_g, hcl, htl, hg0, ?_, ?_, fun c hc => ?_⟩
          · rw [← S.hmn_eq, ← hmn_len, show List.range S.bnl = lps from rfl, hpArgs_eq]
            exact hpa
          · refine ⟨tyF, ?_⟩
            rw [← S.hmn_eq, ← hmn_len, show List.range S.bnl = lps from rfl, hpArgs_eq, ← hus_eq]
            exact judgementsWWeaken_rulesJW.infer hext_all hinfF
          · have hcm_cert := (modeledPosContMem_toCertPos (hcm c hc)).weaken Decl.judgementsWWeaken_rulesJWFramed hext_all
            rw [← certRootHoleTargets_eq] at hcm_cert
            rw [← S.hmn_eq, show List.range S.bnl = lps from rfl, hpArgs_eq, ← hus_eq]
            exact hcm_cert
      before_set := fun a => (env.find? (Core.keyOf t a)).isSome = true
      before_disjoint := fun m hm => by
        simp [hfresh_mems m hm]
      before_unfold :=
        before_unfold_of_prov_mh htwf hpin hC.store.wf hR_env hR_bas hprov
      before_root_ctors :=
        before_root_ctors_mh ht htwf (held_of_agree hR_agree hR_B hrec₀.record) hrec₀.muts
          hrec₀.indcs hstored hprov
      before_aux_params := by
        intro eF heF hauxF sF hsF k hk hnm a ha
        obtain ⟨idx, hidx_F, rfl⟩ := List.mem_iff_getElem.mp heF
        have hidx_A : idx < entries.length := hlen_ent_F.symm ▸ hidx_F
        let eA := entries[idx]'hidx_A
        have heA_get : entries[idx]? = some eA := List.getElem?_eq_getElem hidx_A
        have heF_get : derivedF[idx]? = some (derivedF[idx]'hidx_F) := List.getElem?_eq_getElem hidx_F
        obtain ⟨_, haux_eq, _, hsp_align⟩ := halign_ent_F idx eA (derivedF[idx]'hidx_F) heA_get heF_get
        have hauxA : eA.isAux = true := haux_eq.trans hauxF
        obtain ⟨hsp_len_eq, hsp_each⟩ := hsp_align hauxA
        obtain ⟨p, hp_F, rfl⟩ := List.mem_iff_getElem.mp hsF
        have hp_A : p < eA.sp.length := hsp_len_eq.symm ▸ hp_F
        obtain ⟨_, hlv_eq⟩ := hsp_each p (eA.sp[p]'hp_A) ((derivedF[idx]'hidx_F).params[p]'hp_F)
          (List.getElem?_eq_getElem hp_A) (List.getElem?_eq_getElem hp_F)
        obtain ⟨vF, hvF⟩ := repList_mem_mh hderivedF_rep (List.getElem_mem hidx_F)
        obtain ⟨_, _, _, _, _, _, _, hspF_rep, _⟩ := hvF
        have hfvF : ((derivedF[idx]'hidx_F).params[p]'hp_F).hasFvar = false := by
          obtain ⟨_, ⟨_, htmF⟩⟩ := repList_mem_mh hspF_rep (List.getElem_mem hp_F)
          exact tmExact_zero_hasFvar_false htmF
        have hmf_F : exprMemberFree [k] ((derivedF[idx]'hidx_F).params[p]'hp_F) = false :=
          exprMemberFree_singleton_false_of_keyIn_mh hfvF hk
        have heqPW_sp : ExprEqPW (eA.sp[p]'hp_A) (substBVarsPh S.nP 0 ((derivedF[idx]'hidx_F).params[p]'hp_F)) := by
          rw [← substBVarsNb_uNestPhs_eq S.nP]; exact exprLvEq_to_exprEqPW hlv_eq
        have hmf_sA : exprMemberFree [k] (eA.sp[p]'hp_A) = false := by
          rw [exprMemberFree_of_exprEqPW_mh heqPW_sp, exprMemberFree_substBVarsPh_mh]
          exact hmf_F
        obtain ⟨vA, hvA⟩ := repList_mem_mh hrep_entries (List.getElem_mem hidx_A)
        obtain ⟨_, _, _, _, _, _, _, _, haux_rep⟩ := hvA
        have hspA_rep := haux_rep hauxA
        obtain ⟨_, htm_sA⟩ := repList_mem_mh hspA_rep (List.getElem_mem hp_A)
        by_contra hnot
        have hmf_true : exprMemberFree [k] (eA.sp[p]'hp_A) = true := by
          refine Decl.tm_exprMemberFree (fun b hb_ne => ?_) htm_sA
          simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne]
          intro heq
          have hb_key : cS₁.κ (Core.ixAddr b) = Core.keyOf t (Core.ixAddr b) := cS₁.key_eq hb_ne
          have hfind1 : (env₁.find? (Core.keyOf t (Core.ixAddr b))).isSome = true := by
            obtain ⟨ci, hci⟩ := Core.Ctx.stagedOver_key_ne (c := ⟨Ec, env₁, t, lim⟩) (pre := env)
              hb_ne (Core.not_isProjMarker_of_size (Core.ixAddr_size b))
            rw [hci]; rfl
          have hka_b := FamilyFlat.keyAddr_keyOf htwf (Core.ixAddr b)
          rw [← LoadedReads.keyOf_eq, ← hb_key, heq, ha, Option.some.injEq] at hka_b
          subst hka_b
          rw [← hb_key, heq] at hfind1
          have hnot_sf : ∀ c' ∈ stageFormerInfos S.members S.nP, c'.name ≠ k := by
            intro c' hc' hcn
            obtain ⟨M', hM', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc')
            obtain ⟨i, hi, hget⟩ := hmem_pre M' hM'
            obtain ⟨M₂, hM₂, rest⟩ := S.hpre i hi; rw [hget] at hM₂; cases hM₂
            have hmem_k : k ∈ ((List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i)) :=
              List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rest.2.2.1.symm.trans hcn⟩
            exact hnm hmem_k
          have hf_env : env₁.find? k = env.find? k := Ix.Kernel.EnvExt.find?_append_of_fresh hnot_sf
          rw [hf_env, ← heq, hb_key] at hfind1
          exact hnot hfind1
        rw [hmf_sA] at hmf_true; cases hmf_true
      before_aux_ctors := by
        intro E' hle' hblob' eF heF hauxF indD hindD j cty np hj_u64 hct k hk _ a ha
        obtain ⟨idx, hidx_F, rfl⟩ := List.mem_iff_getElem.mp heF
        have hidx_A : idx < entries.length := hlen_ent_F.symm ▸ hidx_F
        let eA := entries[idx]'hidx_A
        have heA_get : entries[idx]? = some eA := List.getElem?_eq_getElem hidx_A
        have heF_get : derivedF[idx]? = some (derivedF[idx]'hidx_F) := List.getElem?_eq_getElem hidx_F
        obtain ⟨haddr_eq, haux_eq, _, _⟩ := halign_ent_F idx eA (derivedF[idx]'hidx_F) heA_get heF_get
        have hauxA : eA.isAux = true := haux_eq.trans hauxF
        obtain ⟨_, _, cvC, capsC, _, _, hfind_c, _, _, _, _, _, _, _, _⟩ :=
          haux_pos_all eA (List.getElem_mem hidx_A) hauxA
        have hκ_eA : cS₀.κ (Core.ixAddr eA.addr) = Core.keyOf t (Core.ixAddr eA.addr) := by
          have hne_u : cS₀.κ (Core.ixAddr eA.addr) ≠ Core.unresolvedKey := by
            intro hbad; change env.find? _ = _ at hfind_c; rw [hbad, hC.unresolved] at hfind_c; cases hfind_c
          exact cS₀.key_eq hne_u
        rw [hκ_eA, haddr_eq] at hfind_c
        exact before_aux_ctor_one_mh ht htwf hpin hst.decoded hC.store.wf hnd_env hpins
          hC.indBlocks hR_le_Ec hR_cl hR_env hR_bas hprov hle' hblob' hfind_c hindD hj_u64 hct hk ha
    }
    hindStored := by
      intro i hi ind hind
      have hi_s : i < S.members.length := S.hmem_len.symm ▸ hi
      obtain ⟨M', hM', rest⟩ := S.hpre i hi
      have hMeq : M' = S.members[i]'hi_s := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hi_s))
      subst M'
      let M' := S.members[i]'hi_s
      obtain ⟨ind', hms_i, hnp, hnl, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms_i.symm.trans hind))
      subst ind'
      have hspec_m := hspec_mems_get i hi_s
      have hf_m := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_, List.mem_of_getElem? hspec_m, rfl⟩)))
      have hnm_m : (ConstantInfo.indInfo (S.members[i]'hi_s).cvA (modeledStageCaps S.memberNames S.nP (S.members[i]'hi_s))).name =
          Core.keyOf t (Core.iprjAddr B i) := hspec_mem_name i hi_s
      simp only [UniformBlockSpec.memberInfo, hnm_m] at hf_m
      have hctors_names : M'.ctorsA.map (·.1.name) =
          (List.range ind.ctors.size).map fun j => Core.keyOf t (Core.cprjAddr B i j) := by
        apply List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hclen])
        intro j hj₁ hj₂
        have hj : j < ind.ctors.size := by simpa using hj₂
        obtain ⟨_, _, cA', _, _, hcA', _, _, _, _, _, _, _, hnameCA, -⟩ := hct j hj
        have h1 : (M'.ctorsA.map (·.1.name))[j]? = some cA'.1.name := by rw [List.getElem?_map, hcA']; rfl
        have h2 : ((List.range ind.ctors.size).map fun j => Core.keyOf t (Core.cprjAddr B i j))[j]? =
            some (Core.keyOf t (Core.cprjAddr B i j)) := by rw [List.getElem?_map, List.getElem?_range hj]; rfl
        have hres := Option.some.inj ((List.getElem?_eq_getElem hj₁).symm.trans (h1.trans ((congrArg some hnameCA).trans (h2.symm.trans (List.getElem?_eq_getElem hj₂)))))
        exact hres
      refine ⟨⟨M'.cvA, modeledStageCaps S.memberNames S.nP M', hf_m, by simp [modeledStageCaps, S.hmn_eq],
        by simp [modeledStageCaps, hnp], by simp [modeledStageCaps, hctors_names]⟩, fun j hj => ?_⟩
      have hj_s : j < M'.ctors.length := hclen ▸ hj
      obtain ⟨_, hgetc⟩ := hspec_ctors_get i hi_s _ hspec_m
      have hfc_mem : (i, j, mkCtorSpec i hi_s j hj_s) ∈ spec.flatCtors :=
        (mem_flatCtors_iff_mh spec _).mpr ⟨_, hspec_m, hgetc j hj_s⟩
      have hf_c := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, hfc_mem, rfl⟩)))
      have hnm_c : (UniformBlockSpec.ctorInfo spec.nP (mkCtorSpec i hi_s j hj_s)).name =
          Core.keyOf t (Core.cprjAddr B i j) := hspec_ctor_name i hi_s j hj_s
      rw [hnm_c] at hf_c
      obtain ⟨_, M_o, _, _, _, _, hM_o, _, _, _, hshape_o⟩ := hinfo_cb.members_out i hi_s
      have hMo_eq : M_o = M' := Option.some.inj (hM_o.symm.trans hM')
      subst M_o
      obtain ⟨c_o, cA_o, _, hc_o, hcA_o, _, hcs_o⟩ := hshape_o.ctors_out j hj_s
      obtain ⟨canon, hcan_g2, hocc_g2⟩ := hcs_o.canon_g2
      have hceq : c_o = M'.ctors[j]'hj_s := Option.some.inj (hc_o.symm.trans (List.getElem?_eq_getElem hj_s))
      subst c_o
      have hca_eq : M'.ctorsA.getD j (M'.ctors[j]'hj_s) = cA_o := by rw [List.getD_eq_getElem?_getD, hcA_o]; rfl
      have hcv_eq : (mkCtorSpec i hi_s j hj_s).cv = cA_o.1 := by change (M'.ctorsA.getD j _).1 = _; rw [hca_eq]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlpsCA, -⟩ := hct j hj
      have hlps_eq_c : cA_o.1.levelParams = lps := by
        obtain ⟨_, _, cA₂, _, _, hcA₂, _, _, _, _, _, _, _, _, _, hlps₂, -⟩ := hct j hj
        rw [hcA_o] at hcA₂; cases hcA₂; exact hlps₂
      refine ⟨(mkCtorSpec i hi_s j hj_s).cv, S.nP, (mkCtorSpec i hi_s j hj_s).nF, hf_c, fun pbs body hst => ?_⟩
      rw [hcv_eq, hlps_eq_c, ← S.hmn_eq]
      rw [hcv_eq] at hst
      exact constsAtLevels_of_uNestCanonCrest hcan_g2 hocc_g2 hst
    hnewInd := by
      intro ci hci cv caps heq
      rcases hbi_mem_cases ci (List.mem_reverse.mp hci) with
        ⟨m, hm, mem, hget, hci_eq, _⟩ | ⟨_, _, _, _, hbad, _⟩ | ⟨_, _, hbad, _⟩
      · rw [hci_eq] at heq
        obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj heq
        rw [hspec_mems_get m hm] at hget; cases hget
        obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm)
        have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
        subst M'
        exact ⟨by rw [rest.2.2.2.2.1]; simp, m, S.hmem_len ▸ hm, rest.2.2.1⟩
      · rw [hbad] at heq; cases heq
      · rw [hbad] at heq; cases heq
    hnewCtor := by
      intro ci hci cv nP nF heq
      rcases hbi_mem_cases ci (List.mem_reverse.mp hci) with
        ⟨_, _, _, _, hbad, _⟩ | ⟨m, hm, j, hj, hci_eq, _⟩ | ⟨_, _, hbad, _⟩
      · rw [hbad] at heq; cases heq
      · rw [hci_eq] at heq
        obtain ⟨rfl, _, _⟩ := ConstantInfo.ctorInfo.inj heq
        obtain ⟨M', hM', rest⟩ := S.hpre m (S.hmem_len ▸ hm)
        have hMeq : M' = S.members[m]'hm := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hm))
        subst M'
        let M' := S.members[m]'hm
        obtain ⟨ind, _, _, _, _, hclen, _, _, _, _, _, hct⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        obtain ⟨_, c', cA', _, hc', hcA', _, _, _, _, _, _, _, _, _, hlpsCA, -⟩ := hct j (hclen ▸ hj)
        have hceq : c' = M'.ctors[j]'hj := Option.some.inj (hc'.symm.trans (List.getElem?_eq_getElem hj))
        subst c'
        have hcaeq : M'.ctorsA.getD j (M'.ctors[j]'hj) = cA' := by rw [List.getD_eq_getElem?_getD, hcA']; rfl
        change (M'.ctorsA.getD j _).1.levelParams = List.range (M'.ctorsA.getD j _).1.levelParams.length
        rw [hcaeq, hlpsCA]; simp
      · rw [hbad] at heq; cases heq
    hfound := by
      intro x hx
      rcases hx with ⟨rfl, hst⟩ | ⟨ms', i, m, hmuts', hget', hmem_or_ct⟩
      · simp [Standalone, hrec₀.muts] at hst
      · have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hmuts'.symm.trans hrec₀.muts)
        subst ms'
        have hi_lt : i < ms.size := (Array.getElem?_eq_some_iff.mp hget').1
        have hi_s : i < S.members.length := S.hmem_len.symm ▸ hi_lt
        obtain ⟨M', hM', rest⟩ := S.hpre i hi_lt
        have hMeq : M' = S.members[i]'hi_s := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hi_s))
        subst M'
        let M' := S.members[i]'hi_s
        obtain ⟨ind, hms_i, _, _, _, hclen, -⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have hm_eq : m = .indc ind := Option.some.inj (hget'.symm.trans hms_i)
        subst m
        have hspec_m := hspec_mems_get i hi_s
        rcases hmem_or_ct with rfl | ⟨ind', j, hind_eq, hj, rfl⟩
        · have hf := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨_, List.mem_of_getElem? hspec_m, rfl⟩)))
          have hnm : (ConstantInfo.indInfo (S.members[i]'hi_s).cvA (modeledStageCaps S.memberNames S.nP (S.members[i]'hi_s))).name =
              Core.keyOf t (Core.iprjAddr B i) := hspec_mem_name i hi_s
          simp only [UniformBlockSpec.memberInfo, hnm] at hf
          rw [LoadedReads.memberAddr_indc]
          exact ⟨_, hf⟩
        · cases hind_eq
          have hj_s : j < M'.ctors.length := hclen ▸ hj
          obtain ⟨_, hgetc⟩ := hspec_ctors_get i hi_s _ hspec_m
          have hfc_mem : (i, j, mkCtorSpec i hi_s j hj_s) ∈ spec.flatCtors :=
            (mem_flatCtors_iff_mh spec _).mpr ⟨_, hspec_m, hgetc j hj_s⟩
          have hf := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨_, hfc_mem, rfl⟩)))
          have hnm : (UniformBlockSpec.ctorInfo spec.nP (mkCtorSpec i hi_s j hj_s)).name =
              Core.keyOf t (Core.cprjAddr B i j) := hspec_ctor_name i hi_s j hj_s
          rw [hnm] at hf; exact ⟨_, hf⟩
    hunitFree := hunitFree
    hctorCounts := by
      intro ind ct hms hct ci hfind
      have h0_lt : 0 < ms.size := by rw [hms]; simp
      have h0_s : 0 < S.members.length := S.hmem_len.symm ▸ h0_lt
      obtain ⟨M', hM', rest⟩ := S.hpre 0 h0_lt
      have hMeq : M' = S.members[0]'h0_s := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem h0_s))
      subst M'
      let M' := S.members[0]'h0_s
      obtain ⟨ind', hms0, hnp0, _, _, hclen0, _, _, _, _, _, hct0⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have h0_get : ms[0]? = some (.indc ind) := by rw [hms]; rfl
      have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms0.symm.trans h0_get))
      subst ind'
      have hj0 : 0 < ind.ctors.size := (Array.getElem?_eq_some_iff.mp hct).1
      have hj0_s : 0 < M'.ctors.length := hclen0 ▸ hj0
      obtain ⟨ct', c', _, hct', hc', _, _, _, hnp_c, hnf_c, -⟩ := hct0 0 hj0
      have hct_eq : ct' = ct := Option.some.inj (hct'.symm.trans hct)
      subst ct'
      have hceq : c' = M'.ctors[0]'hj0_s := Option.some.inj (hc'.symm.trans (List.getElem?_eq_getElem hj0_s))
      subst c'
      have hspec_0 := hspec_mems_get 0 h0_s
      obtain ⟨_, hgetc⟩ := hspec_ctors_get 0 h0_s _ hspec_0
      have hfc_mem : (0, 0, mkCtorSpec 0 h0_s 0 hj0_s) ∈ spec.flatCtors :=
        (mem_flatCtors_iff_mh spec _).mpr ⟨_, hspec_0, hgetc 0 hj0_s⟩
      have hf := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, hfc_mem, rfl⟩)))
      have hnm : (UniformBlockSpec.ctorInfo spec.nP (mkCtorSpec 0 h0_s 0 hj0_s)).name =
          Core.keyOf t (Core.cprjAddr B 0 0) := hspec_ctor_name 0 h0_s 0 hj0_s
      dsimp only at hf
      rw [hnm, hfind] at hf
      have hci_eq : ci = UniformBlockSpec.ctorInfo spec.nP (mkCtorSpec 0 h0_s 0 hj0_s) := Option.some.inj hf
      refine ⟨(mkCtorSpec 0 h0_s 0 hj0_s).cv, ?_⟩
      rw [hci_eq]; change ConstantInfo.ctorInfo _ S.nP (M'.ctors[0]'hj0_s).2 = _
      rw [hnp_c, hnf_c]
    hctorTrees := by
      intro ind hms j hj
      have h0_get : ms[0]? = some (.indc ind) := by rw [hms]; rfl
      have hmem0 : recordOf Ec (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind)) := by
        simpa [LoadedReads.memberAddr_indc] using hrecEc.members 0 (.indc ind) h0_get
      exact modeledCtor_trees hgood_Ec hrecEc.record (hms ▸ hrecEc.muts) hmem0
        (modeledAt_of_blockRoute_true hroute_Ec) (hms ▸ hchk 0 (by rw [hms]; simp)) j hj
    hindForm₀ := by
      intro i ind hi hget
      have hi_lt : i < ms.size := (Array.getElem?_eq_some_iff.mp hget).1
      have hi_s : i < S.members.length := S.hmem_len.symm ▸ hi_lt
      obtain ⟨M', hM', rest⟩ := S.hpre i hi_lt
      have hMeq : M' = S.members[i]'hi_s := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hi_s))
      subst M'
      let M' := S.members[i]'hi_s
      obtain ⟨ind', hms_i, hnp, hnl, hni, hclen, _, _, hread₀, _, hcan, _⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms_i.symm.trans hget))
      subst ind'
      obtain ⟨_, M_o, _, _, _, _, hM_o, _, _, _, hshape_o⟩ := hinfo_cb.members_out i hi_s
      have hMo_eq : M_o = M' := Option.some.inj (hM_o.symm.trans hM')
      subst M_o
      obtain ⟨bs, s, hstrip, _, hs_eq⟩ := hshape_o.former_tele
      have hspec_m := hspec_mems_get i hi_s
      have hf := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_, List.mem_of_getElem? hspec_m, rfl⟩)))
      have hnm : (ConstantInfo.indInfo (S.members[i]'hi_s).cvA (modeledStageCaps S.memberNames S.nP (S.members[i]'hi_s))).name =
          Core.keyOf t (Core.iprjAddr B i) := hspec_mem_name i hi_s
      simp only [UniformBlockSpec.memberInfo, hnm] at hf
      have hcvA_eq : M'.cvA = ⟨Core.keyOf t (Core.iprjAddr B i), List.range ind.lvls.toNat, M'.cvA.type⟩ := by
        cases hcv : M'.cvA
        have h1 : M'.cvA.name = Core.keyOf t (Core.iprjAddr B i) := rest.2.2.1
        have h2 : M'.cvA.levelParams = List.range ind.lvls.toNat := by rw [hnl]; exact rest.2.2.2.2.1
        simp only [hcv] at h1 h2 ⊢; subst h1 h2; rfl
      have hdef0 : M'.cv.type.allLevelParamsDefined (List.range ind.lvls.toNat) = true := by
        obtain ⟨psm⟩ := rest.1
        have hp_ind : psm.ind = ind := Ixon.MutConst.indc.inj (Option.some.inj (psm.get.symm.trans hget))
        have hp_ty : psm.ty₀ = M'.cv.type := by
          have hr := psm.read₀; rw [hp_ind, hread₀] at hr; exact (Except.ok.inj hr).symm
        rw [← hp_ty, hnl]; exact psm.defL
      refine ⟨M'.cv.type, M'.cvA.type, modeledStageCaps S.memberNames S.nP M', bs, s,
        hread₀, rest.2.2.2.2.2.1, hdef0, hnl ▸ hcan, ?_,
        hnl ▸ S.hbnl_lt, hnp ▸ S.hnP_lt, hni ▸ rest.2.2.2.2.2.2.2.2.2.2.2.1,
        hclen ▸ rest.2.2.2.2.2.2.2.2.2.2.2.2.1, hnp ▸ hni ▸ hstrip, hs_eq⟩
      change (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.iprjAddr B i)) =
          some (.indInfo M'.cvA (modeledStageCaps S.memberNames S.nP M')) at hf
      rw [hcvA_eq] at hf; exact hf
    hctorForm₀ := by
      intro i ind j ct hi hj hget hct
      have hi_lt : i < ms.size := (Array.getElem?_eq_some_iff.mp hget).1
      have hi_s : i < S.members.length := S.hmem_len.symm ▸ hi_lt
      obtain ⟨M', hM', rest⟩ := S.hpre i hi_lt
      have hMeq : M' = S.members[i]'hi_s := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hi_s))
      subst M'
      let M' := S.members[i]'hi_s
      obtain ⟨ind', hms_i, _, _, _, hclen, _, _, _, _, _, hct_i⟩ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms_i.symm.trans hget))
      subst ind'
      have hj_lt : j < ind.ctors.size := (Array.getElem?_eq_some_iff.mp hct).1
      have hj_s : j < M'.ctors.length := hclen ▸ hj_lt
      obtain ⟨ct', c', cA', hct', hc', hcA', hcidx, hnl_c, hnp_c, hnf_c, _, hnf_lt, _, hnameCA, _, hlpsCA,
          hlbb_c, _, _, _, hread₀_c, _, hcan_c⟩ := hct_i j hj_lt
      have hct_eq : ct' = ct := Option.some.inj (hct'.symm.trans hct)
      subst ct'
      have hceq : c' = M'.ctors[j]'hj_s := Option.some.inj (hc'.symm.trans (List.getElem?_eq_getElem hj_s))
      subst c'
      let c' := M'.ctors[j]'hj_s
      have hca_get : M'.ctorsA.getD j c' = cA' := by rw [List.getD_eq_getElem?_getD, hcA']; rfl
      have hspec_m := hspec_mems_get i hi_s
      obtain ⟨_, hgetc⟩ := hspec_ctors_get i hi_s _ hspec_m
      have hfc_mem : (i, j, mkCtorSpec i hi_s j hj_s) ∈ spec.flatCtors :=
        (mem_flatCtors_iff_mh spec _).mpr ⟨_, hspec_m, hgetc j hj_s⟩
      have hf := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, hfc_mem, rfl⟩)))
      have hnm : (UniformBlockSpec.ctorInfo spec.nP (mkCtorSpec i hi_s j hj_s)).name =
          Core.keyOf t (Core.cprjAddr B i j) := hspec_ctor_name i hi_s j hj_s
      dsimp only at hf
      rw [hnm] at hf
      have hcvA_eq : cA'.1 = ⟨Core.keyOf t (Core.cprjAddr B i j), List.range ct.lvls.toNat, cA'.1.type⟩ := by
        cases hcv : cA'.1
        have h2 : cA'.1.levelParams = List.range ct.lvls.toNat := by rw [hnl_c]; exact hlpsCA
        simp only [hcv] at hnameCA h2 ⊢; subst hnameCA h2; rfl
      have hdef0 : c'.1.type.allLevelParamsDefined (List.range ct.lvls.toNat) = true := by
        obtain ⟨psm⟩ := rest.1
        have hp_ind : psm.ind = ind := Ixon.MutConst.indc.inj (Option.some.inj (psm.get.symm.trans hget))
        obtain ⟨psc⟩ := psm.ctors j (hp_ind ▸ hj_lt)
        have hct_eq' : psc.ct = ct := by
          have hg : ind.ctors[j]? = some psc.ct := by rw [← hp_ind]; exact psc.get
          rw [hct] at hg; exact (Option.some.inj hg).symm
        have hty0_eq : psc.ty₀ = c'.1.type := by
          have hr := psc.read₀; rw [hct_eq', hread₀_c] at hr; exact (Except.ok.inj hr).symm
        rw [← hty0_eq, hnl_c]; exact psc.defL
      refine ⟨hcidx, c'.1.type, cA'.1.type, hread₀_c, hlbb_c, hdef0, hnl_c ▸ hcan_c, ?_, hnf_c ▸ hnf_lt⟩
      have hmk_cv : (mkCtorSpec i hi_s j hj_s).cv = cA'.1 := by change (M'.ctorsA.getD j _).1 = _; rw [hca_get]
      have hmk_nf : (mkCtorSpec i hi_s j hj_s).nF = c'.2 := rfl
      change (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.cprjAddr B i j)) =
          some (.ctorInfo (mkCtorSpec i hi_s j hj_s).cv S.nP (mkCtorSpec i hi_s j hj_s).nF) at hf
      rw [hmk_cv, hmk_nf, hcvA_eq, ← hnp_c, ← hnf_c] at hf
      exact hf
    hprojEligible_of_facts := by
      intro pos hpos ind ct hget hct0 hni0 hnc1 hnf0 hnz
      have hpos_s : pos < S.members.length := S.hmem_len.symm ▸ hpos
      obtain ⟨M', hM', rest⟩ := S.hpre pos hpos
      have hMeq : M' = S.members[pos]'hpos_s := Option.some.inj (hM'.symm.trans (List.getElem?_eq_getElem hpos_s))
      subst M'
      let M' := S.members[pos]'hpos_s
      obtain ⟨ind', hms_p, hnp_p, hnl_p, hni_p, hclen_p, _, _, _, _, _, hct_p⟩ :=
        rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hind_eq : ind' = ind := Ixon.MutConst.indc.inj (Option.some.inj (hms_p.symm.trans hget))
      subst ind'
      have hniM : M'.nIdx = 0 := hni_p.symm.trans hni0
      have hlenM : M'.ctors.length = 1 := hclen_p.symm.trans hnc1
      have hlenA : M'.ctorsA.length = 1 := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hlenM
      obtain ⟨ct', c0, cA0, hct', hc0, hcA0, _, hnl_c, hnp_c, hnf_c, hca2, _, _, hnameCA, _, hlpsCA, -⟩ :=
        hct_p 0 (by omega)
      have hct_eq : ct' = ct := Option.some.inj (hct'.symm.trans hct0)
      subst ct'
      have hca_list : M'.ctorsA = [cA0] := by
        cases hl : M'.ctorsA with
        | nil => rw [hl] at hlenA; cases hlenA
        | cons x xs =>
          cases xs with
          | cons _ _ => rw [hl] at hlenA; simp at hlenA
          | nil =>
            rw [hl] at hcA0; simp only [List.getElem?_cons_zero, Option.some.injEq] at hcA0
            rw [hcA0]
      obtain ⟨_, M_o, T_o, _, sortss_o, _, hM_o, hT_o, _, hss_o, hshape_o⟩ := hinfo_cb.members_out pos hpos_s
      have hMo_eq : M_o = M' := Option.some.inj (hM_o.symm.trans hM')
      subst hMo_eq
      have hss_len1 : sortss_o.length = 1 := hshape_o.sortss_len.trans hlenM
      obtain ⟨sorts0, hsorts0⟩ : ∃ s0, sortss_o = [s0] := by
        cases hl : sortss_o with
        | nil => rw [hl] at hss_len1; cases hss_len1
        | cons x xs =>
          cases xs with
          | cons _ _ => rw [hl] at hss_len1; simp at hss_len1
          | nil => exact ⟨x, rfl⟩
      rw [hsorts0] at hss_o
      have hnf_ca : 0 < cA0.2 := by rw [hca2, ← hnf_c]; exact hnf0
      obtain ⟨bodies, tbl, env₂, hbod, htbl_eq, _, htow⟩ :=
        htable_data pos hpos_s cA0 sorts0 hniM hca_list hss_o hnf_ca hnz
      have htbl_mem : tbl ∈ spec.tables :=
        (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl).mpr
          ⟨hnz, pos, hpos_s, M', cA0, sorts0, bodies, List.getElem?_eq_getElem hpos_s,
            hss_o, hniM, hca_list, hnf_ca, hbod, htbl_eq⟩
      have hfind_tbl := hfind_all_mem (.projInfo tbl) (by rw [hbi_eq]; exact List.mem_append_right _ (List.mem_map.mpr ⟨tbl, htbl_mem, rfl⟩))
      have hspec_m := hspec_mems_get pos hpos_s
      obtain ⟨_, hgetc⟩ := hspec_ctors_get pos hpos_s _ hspec_m
      have hj0 : 0 < M'.ctors.length := by omega
      have hfc_mem : (pos, 0, mkCtorSpec pos hpos_s 0 hj0) ∈ spec.flatCtors :=
        (mem_flatCtors_iff_mh spec _).mpr ⟨_, hspec_m, hgetc 0 hj0⟩
      have hfind_c := hfind_all_mem _ (by rw [hbi_eq]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hfc_mem, rfl⟩)))
      have hca_get : M'.ctorsA.getD 0 (M'.ctors[0]'hj0) = cA0 := by rw [List.getD_eq_getElem?_getD, hca_list]; rfl
      have hc0_eq : M'.ctors[0]'hj0 = c0 := Option.some.inj ((List.getElem?_eq_getElem hj0).symm.trans hc0)
      have hmk_cv : (mkCtorSpec pos hpos_s 0 hj0).cv = cA0.1 := by change (M'.ctorsA.getD 0 _).1 = _; rw [hca_get]
      have hmk_nf : (mkCtorSpec pos hpos_s 0 hj0).nF = ct.fields.toNat := by
        change (M'.ctors[0]'hj0).2 = _; rw [hc0_eq, hnf_c]
      have hfind_c' : (⟨new ++ env.consts⟩ : Env .anon).find? (Core.keyOf t (Core.cprjAddr B pos 0)) =
          some (.ctorInfo cA0.1 ind.params.toNat ct.fields.toNat) := by
        have hnm := hspec_ctor_name pos hpos_s 0 hj0
        dsimp only at hfind_c
        change (⟨new ++ env.consts⟩ : Env .anon).find? (mkCtorSpec pos hpos_s 0 hj0).cv.name =
            some (.ctorInfo (mkCtorSpec pos hpos_s 0 hj0).cv S.nP (mkCtorSpec pos hpos_s 0 hj0).nF) at hfind_c
        rw [hnm, hmk_cv, hmk_nf, ← hnp_p] at hfind_c
        exact hfind_c
      obtain ⟨_, cA0_o, sorts0_o, _, hcA0_o, hs0_o, hcs0_o⟩ := hshape_o.ctors_out 0 hj0
      rw [hca_list] at hcA0_o; cases hcA0_o
      rw [hsorts0] at hs0_o; cases hs0_o
      obtain ⟨_, _, _, _, _, _, _, hbfs0⟩ := hcs0_o.open_resid
      obtain ⟨cbs, es, hstrip_c, _, hes_len, _, _⟩ := hcs0_o.strip_resid
      have hes_nil : es = [] := List.eq_nil_of_length_eq_zero (by rw [hes_len, hniM])
      rw [hes_nil, List.append_nil, ← hcs0_o.nF_eq, hca2, ← hnf_c, ← hnp_p] at hstrip_c
      obtain ⟨bsT, sT, hstripT, _, hsT_eq⟩ := hshape_o.former_tele
      rw [hniM, Nat.add_zero] at hstripT
      have hfindT_1 : env₁.find? M'.cvA.name = some (.indInfo M'.cvA (modeledStageCaps S.memberNames S.nP M')) := by
        rw [hspec_mem_name pos hpos_s]
        obtain ⟨M₂, hM₂, hf₁⟩ := hfind_stage_mem pos hpos
        have hM₂eq : M₂ = M' := Option.some.inj (hM₂.symm.trans hM')
        rwa [hM₂eq] at hf₁
      have hTeq_o : T_o = M'.cvA.name := by
        rw [hspec_mem_name pos hpos_s]
        have h0 := hmem_keyOf pos (hmem_len_mn ▸ hpos_s)
        rw [hT_o] at h0; exact Option.some.inj h0
      rw [hTeq_o] at hstrip_c
      have hpw_c : ∀ bm ∈ cbs, bm.2.pw = Ix.Kernel.Level.zeronessOf resSort :=
        ctorTelePw_of_cvCheck hfindT_1 rest.2.2.2.2.1 (hnp_p ▸ hstripT) hsT_eq hcs0_o.cv_check
          (by simp [Ix.Kernel.structPsAt]) hstrip_c
      have hfind_ctors_mono' : ∀ {k : Core.KKey} {ci : ConstantInfo .anon},
          (envAfterCtors spec env).find? k = some ci → (⟨new ++ env.consts⟩ : Env .anon).find? k = some ci := by
        intro k ci h
        exact hfind_ctors_to_all h fun tbl₂ htbl₂ heq₂ => by
          obtain ⟨_, m₂, hm₂, M₂, _, _, _, hM₂, _, _, _, _, _, rfl⟩ :=
            (buildModeledTables_mem_iff lps S.nP resSort S.members sortsss tbl₂).mp htbl₂
          have hM₂eq : M₂ = S.members[m₂]'hm₂ := Option.some.inj (hM₂.symm.trans (List.getElem?_eq_getElem hm₂))
          subst M₂
          have hne_pre : ∀ c' ∈ (spec.members.map UniformBlockSpec.memberInfo ++
              spec.flatCtors.map (fun e => UniformBlockSpec.ctorInfo spec.nP e.2.2)).reverse,
              c'.name ≠ Ix.Kernel.projTableName (S.members[m₂]'hm₂).cvA.name := by
            intro c' hc' heq'
            rcases List.mem_append.mp (List.mem_reverse.mp hc') with hm'' | hct''
            · obtain ⟨mem', hmem', rfl⟩ := List.mem_map.mp hm''
              obtain ⟨m₄, hm₄, hget₄⟩ := List.mem_iff_getElem.mp hmem'
              have hm₄_s : m₄ < S.members.length := hspec_mems_len ▸ hm₄
              have hcv₄ : mem'.cv = (S.members[m₄]'hm₄_s).cvA := by
                have := List.getElem?_eq_getElem hm₄; rw [hget₄, hspec_mems_get m₄ hm₄_s] at this; cases this; rfl
              change mem'.cv.name = _ at heq'
              rw [hcv₄, hspec_mem_name m₄ hm₄_s] at heq'
              exact hkeyOf_ne_projTable _ _ heq'
            · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hct''
              obtain ⟨mem', hm', hj'⟩ := (mem_flatCtors_iff_mh spec e').mp he'
              have hm'_s : e'.1 < S.members.length := hspec_mems_len ▸ (List.getElem?_eq_some_iff.mp hm').1
              obtain ⟨hlen', hget'⟩ := hspec_ctors_get e'.1 hm'_s mem' hm'
              have hj'_s : e'.2.1 < (S.members[e'.1]'hm'_s).ctors.length := hlen' ▸ (List.getElem?_eq_some_iff.mp hj').1
              have he'_eq : e'.2.2 = mkCtorSpec e'.1 hm'_s e'.2.1 hj'_s := Option.some.inj (hj'.symm.trans (hget' e'.2.1 hj'_s))
              change e'.2.2.cv.name = _ at heq'
              rw [he'_eq, hspec_ctor_name] at heq'
              exact hkeyOf_ne_projTable _ _ heq'
          have hf_c : (envAfterCtors spec env).find? (Ix.Kernel.projTableName (S.members[m₂]'hm₂).cvA.name) = some _ := heq₂ ▸ h
          unfold envAfterCtors envAfterFormers at hf_c
          rw [← Ix.Kernel.Model.Uniform.consInfos_append, Ix.Kernel.Model.Uniform.consInfos_eq_append,
            Ix.Kernel.EnvExt.find?_append_of_fresh hne_pre] at hf_c
          have hroot := hC.auxRoot _ (by rw [hf_c]; rfl)
          have hbase : (Ix.Kernel.projTableName (S.members[m₂]'hm₂).cvA.name).base =
              Core.keyOf t (Core.iprjAddr B m₂) := by
            rw [hspec_mem_name m₂ hm₂]; exact Decl.base_of_isBaseKey (Decl.isBaseKey_keyOf t _)
          rw [hbase, hfresh_mems m₂ (S.hmem_len ▸ hm₂)] at hroot
          cases hroot
      have hsn_eq : tbl.structName = Core.keyOf t (Core.iprjAddr B pos) := by
        rw [htbl_eq]; exact hspec_mem_name pos hpos_s
      have hnf_tbl : tbl.numFields = ct.fields.toNat := by rw [htbl_eq, hca2, ← hnf_c]
      refine ⟨⟨ind, ct, cA0.1, tbl, hget, hct0, hni0, hnc1, hnp_c.trans hnp_p.symm, hnf0, hfind_c',
        by simpa only [ConstantInfo.name, ConstantInfo.toConstantVal, hsn_eq] using hfind_tbl,
        hsn_eq, by rw [htbl_eq]; exact hnameCA, by rw [htbl_eq]; exact hnp_p.symm,
        hnf_tbl, by rw [htbl_eq]; exact hlpsCA.symm, by rw [htbl_eq]; exact hnz, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro f hf
        have hf_t : f < tbl.numFields := hnf_tbl ▸ hf
        have hfp : (⟨new ++ env.consts⟩ : Env .anon).findProj? tbl.structName f = some (tbl.entry f) := by
          unfold Ix.Kernel.Env.findProj?
          have hfind_tbl' : (⟨new ++ env.consts⟩ : Env .anon).find? (Ix.Kernel.projTableName tbl.structName) =
              some (.projInfo tbl) := hfind_tbl
          rw [hfind_tbl']
          simp [hf_t]
        exact ⟨hfp, towerHead_of_find (fun h => hfind_ctors_mono' h) (htow f (by rw [hca2, ← hnf_c]; exact hf)).1⟩
      · rw [htbl_eq]; dsimp only; rw [hnp_p, hnf_c, ← hca2]; exact hbod
      · exact ⟨sorts0, by rw [hbfs0.1, ← hcs0_o.nF_eq, hca2, ← hnf_c], by rw [htbl_eq]; dsimp only; rw [hnp_p, hnf_c, ← hca2]⟩
      · exact ⟨cbs, _, hstrip_c, by rw [htbl_eq]; exact hpw_c⟩
      · exact Ix.Kernel.Expr.ctorTeleOk_of hstrip_c (by rw [Ix.Kernel.Expr.getAppFn_mkAppN]; rfl)
    hroute_R := hroute_R
  }⟩

end IxVM.Refinement.Typing
