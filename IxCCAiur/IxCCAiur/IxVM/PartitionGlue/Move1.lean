import IxCCAiur.IxVM.PartitionGlue.Induction
import IxCCAiur.IxVM.PartitionGlue.Move1Base

/-! # PartitionGlue Move 1: Step Builders, Headline Dischargers, & Controls
(`IxCCAiur.IxVM.PartitionGlue.Move1`)

Sections 8.2–8.4 of `IxCCAiur.IxVM.PartitionGlue`:
- `AssumedBatchCoherentMove1`, `DeclsMove1Covered`, `StepsMove1Covered`, `ShardMove1Step`,
  `PartitionMove1DAG`;
- `PartitionMove1Closed`, `gluePartition_move1_sound`, `compiledPartitionCoherence_move1_VSet`,
  `gluePartition_move1_VSet_no_False`;
- Move 1 positive non-vacuity and strict-generalization controls. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IxCCAiur.IxVM.PartitionGlue

open Ix
open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.WireLift IxCCAiur.IxVM.ConditionalSound

universe w u
open Internal

section Move1PartitionDischarge

universe v

private theorem basisInstallRun_append :
    ∀ {env env₂ : Env .anon} {cis : List (ConstantInfo .anon)},
      BasisInstallRun env cis env₂ → env₂ = ⟨cis.reverse ++ env.consts⟩
  | _, _, [], h => by
    unfold BasisInstallRun at h; rw [h]; rfl
  | env, env₂, ci :: rest, h => by
    unfold BasisInstallRun at h
    have hr := basisInstallRun_append h.2
    rw [hr, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem addedSlice_cons (envLeaf : Env .anon) (ci : ConstantInfo .anon) :
    addedSlice envLeaf ⟨ci :: envLeaf.consts⟩ = [ci] :=
  addedSlice_append envLeaf [ci]

private theorem declRunJ_rulesJNDIn_addedSlice {env env1 X : Env .anon} {d : Declaration .anon}
    (hwf : EnvWF env)
    (hshape : ∀ block nP, d = .indDecl block nP → indShapeOk env.find? block = true)
    (hrun : DeclRunJ (Semantics.rulesJNDIn X) (DeclUniformRunJ Semantics.rulesJND Rules.RedND env) env d env1) :
    env1 = ⟨addedSlice env env1 ++ env.consts⟩ := by
  cases d with
  | defnDecl _ _ _ =>
    obtain ⟨_, _, _, _, henv', _, _⟩ := hrun
    rw [henv', addedSlice_cons]; rfl
  | thmDecl _ _ =>
    obtain ⟨_, _, _, _, _, henv'⟩ := hrun
    rw [henv', addedSlice_cons]; rfl
  | opaqueDecl _ _ =>
    obtain ⟨_, _, _, _, henv'⟩ := hrun
    rw [henv', addedSlice_cons]; rfl
  | axiomDecl _ =>
    rcases hrun with ⟨_, henv'⟩ | ⟨_, _, hbr⟩
    · rw [henv', addedSlice_self]; rfl
    · rcases hbr with ⟨_, henv'⟩ | ⟨_, _, _, _, henv'⟩
      · rw [henv', addedSlice_cons]; rfl
      · rw [henv', addedSlice_self]; rfl
  | basisDecl kind =>
    have hEq := basisInstallRun_append hrun.2
    rw [hEq, addedSlice_append]
  | quotDecl k _ =>
    cases k with
    | type =>
      have hEq := basisInstallRun_append hrun.2
      rw [hEq, addedSlice_append]
    | ctor | lift | ind | sound =>
      rw [hrun, addedSlice_self]; rfl
  | indDecl block nP =>
    cases hpin : basisPinHit block with
    | some kind =>
      simp only [DeclRunJ, hpin] at hrun
      have hEq := basisInstallRun_append hrun.2
      rw [hEq, addedSlice_append]
    | none =>
      simp only [DeclRunJ, hpin] at hrun
      obtain ⟨added, hEq, _⟩ :=
        DeclUniformRunJ.congr_cohEquiv_rulesJND (EnvCohEquiv.refl env) hwf (hshape block nP rfl) hrun
      rw [hEq, addedSlice_append]

theorem checkDeclTrieFinal_keptIn_natOpt
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {env env' X : Env .anon} {d : Declaration .anon}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : ctx.natOps = true → NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    DeclKeptIn env' d := by
  obtain ⟨_, _, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnla hcaps hwf hrc hnop hext hSCX hprimX hcheck
  cases d with
  | defnDecl cv value hint =>
    rcases hstep with heq | hrun
    · exact absurd heq (checkDeclTrieFinal_ne_env_of_defn_cp hcheck)
    · obtain ⟨type', value', hcv, _, henv', _, _⟩ := hrun
      refine ⟨type', value', hint, hcv.2.2.2.2.2.2.1, ?_⟩
      rw [henv', Env.find?_cons]
      simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]
  | thmDecl cv value =>
    rcases hstep with heq | hrun
    · exact absurd heq (checkDeclTrieFinal_ne_env_of_thm_cp hcheck)
    · obtain ⟨type', value', hcv, _, _, henv'⟩ := hrun
      refine ⟨type', (Semantics.rulesJNDIn X).thmValue value value', hcv.2.2.2.2.2.2.1, ?_⟩
      rw [henv', Env.find?_cons]
      simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]
  | opaqueDecl cv value =>
    intro hnt
    rcases hstep with heq | hrun
    · exact absurd heq (checkDeclTrieFinal_ne_env_of_opaque_cp hnt hcheck)
    · obtain ⟨type', _, hcv, _, henv'⟩ := hrun
      refine ⟨type', hcv.2.2.2.2.2.2.1, ?_⟩
      rw [henv', Env.find?_cons]
      simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]
  | axiomDecl cv =>
    intro hnt hnq hns
    rcases hstep with heq | hrun
    · exact absurd heq (checkDeclTrieFinal_ne_env_of_axiom_cp hnt hnq hns hcheck)
    · rcases hrun with ⟨hq, _⟩ | ⟨type', hcv, hbr⟩
      · exact absurd hq hnq
      · rcases hbr with ⟨_, henv'⟩ | ⟨_, _, _, hsor, _⟩
        · refine ⟨type', hcv.2.2.2.2.2.2.1, ?_⟩
          rw [henv', Env.find?_cons]
          simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]
        · exact absurd hsor hns
  | basisDecl _ | indDecl _ _ | quotDecl _ _ => trivial

/-- **Move 1 assumed-batch coherence (`AssumedBatchCoherentMove1`)**:
requires ZERO `primValid` (native prims are verified on the glued `X`), allows non-`Prop`
`ProjTable.guards` differences via `CoherentAssumed` (`ConstCoherent`), and makes `natOpGuard`
**COMPLETELY VACUOUS on validators `3`/`10`** (`prim.natAssumed = false`) because
`advanceAssumedListFinal` automatically disables `ctx.natOps` on any assumed `Nat` op role! -/
structure AssumedBatchCoherentMove1 (envLeaf X : Env .anon) (prim : PrimEnable)
    (cis : List (ConstantInfo .anon)) : Prop where
  coh : CoherentAssumed envLeaf X cis
  resolves : ∀ c ∈ cis, ConstResolvesIn (installIdempSpec envLeaf cis) c
  projHeads : ∀ c ∈ cis, ∀ tbl, c = .projInfo tbl →
    ((installIdempSpec envLeaf cis).find? tbl.structName).isSome = true ∧
    ((installIdempSpec envLeaf cis).find? tbl.ctor).isSome = true ∧
    (tbl.off ≤ 1 ∨ ∀ i, i < tbl.numFields →
      ((installIdempSpec envLeaf cis).find? (projChainKey tbl.structName i)).isSome = true)
  natOpsWhenAssumed : prim.natAssumed = true →
    ∀ c ∈ cis, (c.name ∈ natOpNames ∨ c.name ∈ natDivModNames) →
      natOpStored (installIdempSpec envLeaf cis) c.name = true →
      natOpGuard (installIdempSpec envLeaf cis) c.name = true

theorem AssumedBatchCoherentGlued.toMove1 {envLeaf X : Env .anon} {prim : PrimEnable}
    {cis : List (ConstantInfo .anon)} (h : AssumedBatchCoherentGlued envLeaf X cis) :
    AssumedBatchCoherentMove1 envLeaf X prim cis where
  coh := h.coh
  resolves := h.resolves
  projHeads := h.projHeads
  natOpsWhenAssumed := fun _ => h.natOps

/-- Constructive Move 1 declaration-list gluing: at each owned declaration `d`, requires ONLY
that `d` is EITHER fresh in `X` (`OwnedDeclFreshMove1` — ZERO `NoLateModel`!) OR already
coherently present in `X` (`CoherentAdded` — allowing non-`Prop` `ProjTable.guards` differences!),
recovering `addedSlice envLeaf env1` automatically. -/
inductive DeclsMove1Covered (fuel : Nat) (pre : Bool) (ev : Evidences .anon) :
    FinalEnv .anon → Nat → Env .anon → Env .anon → List (Declaration .anon) → Env .anon → Prop where
  | nil (ctx : FinalEnv .anon) (limit : Nat) (envLeaf X : Env .anon) :
      DeclsMove1Covered fuel pre ev ctx limit envLeaf X [] X
  | consFresh {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
      {envLeaf env1 X X2 : Env .anon} {d : Declaration .anon} {rest : List (Declaration .anon)}
      (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1))
      (hfresh : OwnedDeclFreshMove1 X d (addedSlice envLeaf env1))
      (hrest : DeclsMove1Covered fuel pre ev ctx1 limit1 env1
        ⟨addedSlice envLeaf env1 ++ X.consts⟩ rest X2) :
      DeclsMove1Covered fuel pre ev ctx limit envLeaf X (d :: rest) X2
  | consIdemp {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
      {envLeaf env1 X X2 : Env .anon} {d : Declaration .anon} {rest : List (Declaration .anon)}
      (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1))
      (hcoh : CoherentAdded envLeaf X (addedSlice envLeaf env1))
      (hrest : DeclsMove1Covered fuel pre ev ctx1 limit1 env1 X rest X2) :
      DeclsMove1Covered fuel pre ev ctx limit envLeaf X (d :: rest) X2

/-- Constructive Move 1 interleaved-step gluing: combines `AssumedBatchCoherentMove1`
(ZERO `primValid`, ZERO validator-3/10 `natOps`) with `DeclsMove1Covered` (ZERO `NoLateModel`). -/
inductive StepsMove1Covered (ev : Evidences .anon) :
    FinalEnv .anon → Nat → Env .anon → Env .anon → List InterleavedStep → Env .anon → Prop where
  | nil (ctx : FinalEnv .anon) (limit : Nat) (envLeaf X : Env .anon) :
      StepsMove1Covered ev ctx limit envLeaf X [] X
  | assumed {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
      {envLeaf env1 X X2 : Env .anon}
      {cis : List (ConstantInfo .anon)} {rest : List InterleavedStep}
      (hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis = some (ctx1, limit1, env1))
      (hbatch : AssumedBatchCoherentMove1 envLeaf X ctx.prim cis)
      (hrest : StepsMove1Covered ev ctx1 limit1 env1 X rest X2) :
      StepsMove1Covered ev ctx limit envLeaf X (.assumed cis :: rest) X2
  | owned {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
      {envLeaf env1 X X1 X2 : Env .anon}
      {ds : List (Declaration .anon)} {effPre : Bool} {rest : List InterleavedStep}
      (hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, envLeaf) ds =
        .ok (ctx1, limit1, env1))
      (hcov : DeclsMove1Covered claimKernelFuel effPre ev ctx limit envLeaf X ds X1)
      (hrest : StepsMove1Covered ev ctx1 limit1 env1 X1 rest X2) :
      StepsMove1Covered ev ctx limit envLeaf X (.owned ds effPre :: rest) X2

/-- Soundness of `DeclsMove1Covered` under `NonTwinDecl` (ZERO `NoLateModel`, ZERO leaf
`PrimEnableValidND`, weakened `ctx.natOps = true → NatOpGuardInv envLeaf`). -/
theorem checkDeclsTrieFinalLoop_move1_sound {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ds : List (Declaration .anon)}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' X X' : Env .anon}
    (hcov : DeclsMove1Covered fuel pre ev ctx limit envLeaf X ds X')
    (hntAll : ∀ d ∈ ds, NonTwinDecl d)
    (hinv : FinalTrieInv ctx.trie)
    (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hnlaEnd : NoLateAux ctx.trie limit')
    (hcaps : FinalCapsMatch ctx envLeaf)
    (hS : StoreInv envLeaf)
    (hrc : RecCtorsResolved envLeaf)
    (hnop : ctx.natOps = true → NatOpGuardInv envLeaf)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hM : EnvModelTU V .verified X)
    (hnpf : NoProjFnNames X)
    (hx : EnvExtCoherent envLeaf X)
    (h : checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, envLeaf) ds = .ok (ctx', limit', envLeaf')) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    ctx'.natOps = ctx.natOps ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' envLeaf' ∧
    FinalCapsMatch ctx' envLeaf' ∧
    StoreInv envLeaf' ∧
    RecCtorsResolved envLeaf' ∧
    (ctx'.natOps = true → NatOpGuardInv envLeaf') ∧
    PrimEnableValidND ctx'.prim X' ∧
    EnvExt X X' ∧
    EnvModelTU V .verified X' ∧
    NoProjFnNames X' ∧
    EnvExtCoherent envLeaf' X' ∧
    LeafScheduleMove1 envLeaf X envLeaf' X' ∧
    (∀ d ∈ ds, DeclKeptIn envLeaf' d ∧ DeclKeptIn X' d) := by
  induction hcov generalizing ctx' limit' envLeaf' with
  | nil ctx limit envLeaf X =>
    have ht := SilentM.ok.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : envLeaf = envLeaf' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, hag, hcaps, hS, hrc, hnop, hprimX,
      EnvExt.refl X, hM, hnpf, hx, .refl, fun _ hm => nomatch hm⟩
  | @consFresh ctx ctx1 limit limit1 envLeaf env1 X X2 d rest hchk hfresh hrest ih =>
    simp only [checkDeclsTrieFinalLoop, hchk] at h
    have hntD : NonTwinDecl d := hntAll d List.mem_cons_self
    have hntRest : ∀ d' ∈ rest, NonTwinDecl d' := fun d' hd' => hntAll d' (List.mem_cons_of_mem _ hd')
    obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hchk
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
    have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
    have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM.toT).wf
    have hnat1 : ctx1.natOps = ctx.natOps := checkDeclTrieFinal_natOps hchk
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, _, hstep1⟩ :=
      checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hshape1 : ∀ block nP, d = .indDecl block nP → indShapeOk envLeaf.find? block = true :=
      fun _ _ hd => by subst hd; exact checkDeclTrieFinal_indShape hag hchk
    have hSlice : env1 = ⟨addedSlice envLeaf env1 ++ envLeaf.consts⟩ := by
      rcases hstep1 with rfl | hrun
      · rw [addedSlice_self]; rfl
      · exact declRunJ_rulesJNDIn_addedSlice hS.wf hshape1 hrun
    have hnop1 : ctx1.natOps = true → NatOpGuardInv env1 := fun h1 => by
      have h0 : NatOpGuardInv envLeaf := hnop (hnat1 ▸ h1)
      rcases hstep1 with rfl | hrun
      · exact h0
      · exact declRunJ_rulesJNDIn_preserves_natOpGuardInv h0 hrun
    have hfreshPt : ∀ added, env1 = ⟨added ++ envLeaf.consts⟩ →
        ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none := by
      intro added hEq
      have haEq : added = addedSlice envLeaf env1 := by
        rw [hEq, addedSlice_append]
      rw [haEq]
      exact hfresh.2.2
    obtain ⟨X₁, hXX₁, hx₁, hM₁, hnpf₁, hprimX₁, hrel₁⟩ :=
      partition_owned_step_envModelT_move1 hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX
        hchk hx (Or.inl ⟨hntD, hfresh.2.1⟩) hfresh.1 hfreshPt hnpf hM
    let X1 : Env .anon := ⟨addedSlice envLeaf env1 ++ X.consts⟩
    have hEqX : X1 = X₁ := by
      rcases hrel₁ with ⟨heL, rfl⟩ | ⟨a2, h2, rfl⟩
      · subst heL; simp only [X1, addedSlice_self, List.nil_append]
      · have haEq : addedSlice envLeaf env1 = a2 := by rw [h2, addedSlice_append]
        simp only [X1, haEq]
    have hXX1 : EnvExt X X1 := hEqX.symm ▸ hXX₁
    have hM1 : EnvModelTU V .verified X1 := hEqX.symm ▸ hM₁
    have hnpf1 : NoProjFnNames X1 := hEqX.symm ▸ hnpf₁
    have hx1 : EnvExtCoherent env1 X1 := hEqX.symm ▸ hx₁
    have hS1 : StoreInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hS
      · exact declRunJ_rulesJNDIn_preserves_storeInv hS (EnvModelT.storeInv hM1.toT) hx1 hrc1 hrun
    have hprimX1 : PrimEnableValidND ctx1.prim X1 := hp1.symm ▸ hEqX.symm ▸ hprimX₁
    have hlstep1 : LeafStepMove1 envLeaf X env1 X1 :=
      .owned hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX hchk
        (Or.inl ⟨hntD, hfresh.2.1⟩) hfresh.1 hfreshPt (Or.inr ⟨addedSlice envLeaf env1, hSlice, rfl⟩)
    have hkept1 : DeclKeptIn env1 d :=
      checkDeclTrieFinal_keptIn_natOpt hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hnat2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hX12, hM2, hnpf2, hx2, hsched2, hkeptRest⟩ :=
      ih hntRest hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hnpf1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, hnat2.trans hnat1, Nat.le_trans hle1 hle2,
      ht1 ▸ hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hXX1.trans hX12, hM2, hnpf2, hx2,
      LeafScheduleMove1.trans (.step .refl hlstep1) hsched2, ?_⟩
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hmem
    · have hkEnd : DeclKeptIn envLeaf' d' :=
        hkept1.mono_find (fun hf => envAgree_mono_find hag1 (ht1 ▸ hag2) hle2 hf)
      exact ⟨hkEnd, hkEnd.to_glued_coherent hx2⟩
    · exact hkeptRest d' hmem
  | @consIdemp ctx ctx1 limit limit1 envLeaf env1 X X2 d rest hchk hcoh hrest ih =>
    simp only [checkDeclsTrieFinalLoop, hchk] at h
    have hntRest : ∀ d' ∈ rest, NonTwinDecl d' := fun d' hd' => hntAll d' (List.mem_cons_of_mem _ hd')
    obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hchk
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
    have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
    have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM.toT).wf
    have hnat1 : ctx1.natOps = ctx.natOps := checkDeclTrieFinal_natOps hchk
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, _, hstep1⟩ :=
      checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hshape1 : ∀ block nP, d = .indDecl block nP → indShapeOk envLeaf.find? block = true :=
      fun _ _ hd => by subst hd; exact checkDeclTrieFinal_indShape hag hchk
    have hSlice : env1 = ⟨addedSlice envLeaf env1 ++ envLeaf.consts⟩ := by
      rcases hstep1 with rfl | hrun
      · rw [addedSlice_self]; rfl
      · exact declRunJ_rulesJNDIn_addedSlice hS.wf hshape1 hrun
    have hnop1 : ctx1.natOps = true → NatOpGuardInv env1 := fun h1 => by
      have h0 : NatOpGuardInv envLeaf := hnop (hnat1 ▸ h1)
      rcases hstep1 with rfl | hrun
      · exact h0
      · exact declRunJ_rulesJNDIn_preserves_natOpGuardInv h0 hrun
    have hlstep1 : LeafStepMove1 envLeaf X env1 X :=
      .ownedIdemp hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX hchk hSlice hcoh
    obtain ⟨hXX1, hM1, hnpf1, hx1⟩ := leafStepMove1_envModelT hlstep1 hnpf hM hx
    have hS1 : StoreInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hS
      · exact declRunJ_rulesJNDIn_preserves_storeInv hS (EnvModelT.storeInv hM1.toT) hx1 hrc1 hrun
    have hprimX1 : PrimEnableValidND ctx1.prim X := hp1.symm ▸ hprimX
    have hkept1 : DeclKeptIn env1 d :=
      checkDeclTrieFinal_keptIn_natOpt hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hnat2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hX12, hM2, hnpf2, hx2, hsched2, hkeptRest⟩ :=
      ih hntRest hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hnpf1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, hnat2.trans hnat1, Nat.le_trans hle1 hle2,
      ht1 ▸ hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hXX1.trans hX12, hM2, hnpf2, hx2,
      LeafScheduleMove1.trans (.step .refl hlstep1) hsched2, ?_⟩
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hmem
    · have hkEnd : DeclKeptIn envLeaf' d' :=
        hkept1.mono_find (fun hf => envAgree_mono_find hag1 (ht1 ▸ hag2) hle2 hf)
      exact ⟨hkEnd, hkEnd.to_glued_coherent hx2⟩
    · exact hkeptRest d' hmem

/-- Soundness of `StepsMove1Covered` for compositional shards:
- ZERO `AssumedBatchCoherent.primValid` (native prims checked on glued `X`);
- ZERO `NoLateModel` (discharged via `hntAll` from `planInterleavedLoop_nonTwin`);
- ZERO `natOpGuard` on validator `3`/`10` (`ctx.prim.natAssumed = false`, discharged via
  `advanceAssumedListFinal_natOps_of_true` + `natOpGuardInv_installIdempSpec_of_noNatOpRole`)! -/
theorem execInterleavedFinalLoop_move1_sound {V : Type w} [SetTheory V]
    {ev : Evidences .anon} {steps : List InterleavedStep}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' X X' : Env .anon}
    (hcov : StepsMove1Covered ev ctx limit envLeaf X steps X')
    (hntAll : ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps → ∀ d ∈ ds, NonTwinDecl d)
    (hinv : FinalTrieInv ctx.trie)
    (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hnlaEnd : NoLateAux ctx.trie limit')
    (hcaps : FinalCapsMatch ctx envLeaf)
    (hS : StoreInv envLeaf)
    (hrc : RecCtorsResolved envLeaf)
    (hnop : ctx.natOps = true → NatOpGuardInv envLeaf)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hM : EnvModelTU V .verified X)
    (hnpf : NoProjFnNames X)
    (hx : EnvExtCoherent envLeaf X)
    (h : execInterleavedFinalLoop ev (ctx, limit, envLeaf) steps = some (ctx', limit', envLeaf')) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' envLeaf' ∧
    FinalCapsMatch ctx' envLeaf' ∧
    RecCtorsResolved envLeaf' ∧
    FinalEnvAgree envLeaf' ctx' ∧
    PrimEnableValidND ctx'.prim X' ∧
    EnvExt X X' ∧
    EnvModelTU V .verified X' ∧
    NoProjFnNames X' ∧
    EnvExtCoherent envLeaf' X' ∧
    LeafScheduleMove1 envLeaf X envLeaf' X' ∧
    (∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
      ∀ d ∈ ds, DeclKeptIn envLeaf' d ∧ DeclKeptIn X' d) := by
  induction hcov generalizing ctx' limit' envLeaf' with
  | nil ctx limit envLeaf X =>
    have ht := Option.some.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : envLeaf = envLeaf' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hrc,
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, hprimX, EnvExt.refl X, hM, hnpf, hx, .refl,
      fun _ _ hm => nomatch hm⟩
  | @assumed ctx ctx1 limit limit1 envLeaf env1 X X2 cis rest hadv hbatch hrest ih =>
    unfold execInterleavedFinalLoop at h; dsimp only at h
    rw [hadv] at h
    have hntRest : ∀ ds effPre, InterleavedStep.owned ds effPre ∈ rest → ∀ d ∈ ds, NonTwinDecl d :=
      fun ds effPre hm => hntAll ds effPre (List.mem_cons_of_mem _ hm)
    obtain ⟨ht1, hle1, hag1, hcaps1, hrc1, henv1, _⟩ :=
      advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
    have hp1 : ctx1.prim = ctx.prim := advanceAssumedListFinal_prim hadv
    have hx1 : EnvExtCoherent env1 X :=
      henv1 ▸ installIdempSpec_preserves_envExtCoherent hx hbatch.coh
    have hS1 : StoreInv env1 :=
      henv1 ▸ storeInv_installIdempSpec_of_coherent hS (EnvModelT.storeInv hM.toT) hx hbatch.coh
        (henv1 ▸ hrc1) hbatch.resolves hbatch.projHeads
    have hnop1 : ctx1.natOps = true → NatOpGuardInv env1 := fun h1 => by
      obtain ⟨h0, hnoNat⟩ := advanceAssumedListFinal_natOps_of_true hadv h1
      cases hna : ctx.prim.natAssumed with
      | false =>
        exact henv1 ▸ natOpGuardInv_installIdempSpec_of_noNatOpRole (hnoNat hna) (hnop h0)
      | true =>
        exact henv1 ▸ natOpGuardInv_installIdempSpec (hnop h0) (hbatch.natOpsWhenAssumed hna)
    have hprimX1 : PrimEnableValidND ctx1.prim X := hp1.symm ▸ hprimX
    have hlstep1 : LeafStepMove1 envLeaf X env1 X :=
      .assumed hinv hag hcaps hrc hadv hbatch.coh
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hnpf2, hx2, hsched2, hkeptRest⟩ :=
      ih hntRest hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM hnpf hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
      hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hnpf2, hx2,
      LeafScheduleMove1.trans (.step .refl hlstep1) hsched2, ?_⟩
    intro ds0 eff0 hm
    rcases List.mem_cons.mp hm with hEq | hmem
    · cases hEq
    · exact hkeptRest ds0 eff0 hmem
  | @owned ctx ctx1 limit limit1 envLeaf env1 X X1 X2 ds effPre rest hchk hdsCov hrest ih =>
    unfold execInterleavedFinalLoop at h; dsimp only at h
    rw [hchk] at h
    have hntHead : ∀ d ∈ ds, NonTwinDecl d := hntAll ds effPre List.mem_cons_self
    have hntRest : ∀ ds' eff', InterleavedStep.owned ds' eff' ∈ rest → ∀ d ∈ ds', NonTwinDecl d :=
      fun ds' eff' hm => hntAll ds' eff' (List.mem_cons_of_mem _ hm)
    obtain ⟨ht1, _, _⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    obtain ⟨_, _, hnlaRest⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
    obtain ⟨_, hp1, _, hle1, hag1, hcaps1, hS1, hrc1, hnop1, hprimX1, hXX1, hM1, hnpf1, hx1, hsched1, hkept1⟩ :=
      checkDeclsTrieFinalLoop_move1_sound hdsCov hntHead hinv hwfT hag hnlaLim1 hcaps
        hS hrc hnop hprimX hM hnpf hx hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hnpf2, hx2, hsched2, hkeptRest⟩ :=
      ih hntRest hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hnpf1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
      hcaps2, hrc2, hfa2, hprimX2, hXX1.trans hX12, hM2, hnpf2, hx2, hsched1.trans hsched2, ?_⟩
    intro ds0 eff0 hm
    rcases List.mem_cons.mp hm with hEq | hmem
    · cases hEq
      intro d hd
      have hkEnd : DeclKeptIn envLeaf' d :=
        (hkept1 d hd).1.mono_find (fun hf => envAgree_mono_find hag1 (ht1 ▸ hag2) hle2 hf)
      exact ⟨hkEnd, hkEnd.to_glued_coherent hx2⟩
    · exact hkeptRest ds0 eff0 hmem

/-- Single-shard Move 1 gluing witness (`ShardMove1Step`): couples an accepted `ShardExec` to
`DeclsMove1Covered` or `StepsMove1Covered` with ZERO `NoLateModel`, ZERO `primValid`, and ZERO
validator-3/10 `natOpGuard`. -/
inductive ShardMove1Step (rt : WRoleTable) (st : LoadedEnv) (seeds : List Addr64)
    (res : FinalEnv .anon × Env .anon) (X X' : Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (planned : List (ConstantInfo .anon))
      (hbuild : buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk))
      (hplan : planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds = some planned)
      (hrun : runCertifiedKernelTrie preOk ev ds = some res)
      (hseeds : seedsStored rt b2m16PureAddr64 st res.1.trie seeds = true)
      (hcov : DeclsMove1Covered claimKernelFuel preOk ev (mkFinalEnv (mkFinalTrie planned) 0)
        0 Env.empty X ds X') :
      ShardMove1Step rt st seeds res X X'
  | compositional (allowNativePrims : Bool)
      (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep)
      (hplan : planInterleavedLoop rt b2m16PureAddr64 st
        (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps))
      (hrun : runInterleavedWith allowNativePrims rt b2m16PureAddr64 st = some res)
      (hseeds : seedsStored rt b2m16PureAddr64 st res.1.trie seeds = true)
      (hcov : StepsMove1Covered
        (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1
        (mkFinalEnvWithPrim
          (match allowNativePrims with
           | true => primEnableForPlan (mkFinalTrie planned) steps
           | false => PrimEnable.none)
          (mkFinalTrie planned) 0)
        0 Env.empty X steps X') :
      ShardMove1Step rt st seeds res X X'

theorem shardMove1Step_advance (V : Type w) [SetTheory V]
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List Addr64}
    {res : FinalEnv .anon × Env .anon} {X X' : Env .anon}
    (hM : EnvModelTU V .verified X)
    (hnpf : NoProjFnNames X)
    (hPrimX : ∀ p : PrimEnable, PrimEnableValidND p X)
    (hStep : ShardMove1Step rt st seeds res X X') :
    EnvExt X X' ∧
    EnvModelTU V .verified X' ∧
    NoProjFnNames X' ∧
    EnvExtCoherent res.2 X' ∧
    (∀ a ∈ seeds, SeedStoredInEnv rt b2m16PureAddr64 st X' a) ∧
    LeafScheduleMove1 Env.empty X res.2 X' ∧
    ShardDeclKeptIn rt st X' := by
  cases hStep with
  | selfContained ds ev preOk planned hbuild hplan hrun hseeds hcov =>
    have hntAll := buildDeclsFromLoaded_nonTwin hbuild
    unfold runCertifiedKernelTrie at hrun
    rw [hplan] at hrun; dsimp only at hrun
    cases hchk : checkDeclsTrieFinalWithFinal claimKernelFuel preOk ev planned ds with
    | error _ => rw [hchk] at hrun; exact nomatch hrun
    | ok res0 =>
      rw [hchk] at hrun
      obtain rfl := Option.some.inj hrun
      unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hchk
      dsimp only at hchk
      rw [addedRecCtorsOkIdx_empty_false_pg] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hmkEq : mkFinalTrieFrom (Env.empty (md := .anon)) planned = mkFinalTrie planned := rfl
      have hlen0 : (Env.empty (md := .anon)).consts.length = 0 := rfl
      have hnat0 : (!listHasNatOpRoleFO (Env.empty (md := .anon)).consts) = true := rfl
      have hctx0 : mkFinalEnvWith true (mkFinalTrie planned) 0 = mkFinalEnv (mkFinalTrie planned) 0 := rfl
      rw [hmkEq, hlen0, Nat.zero_add, hnat0, hctx0] at hchk
      cases hl : checkDeclsTrieFinalLoop claimKernelFuel preOk ev
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
      | error _ => simp only [hl] at hchk; exact nomatch hchk
      | ok st1 =>
        obtain ⟨ctx', limit', env'⟩ := st1
        simp only [hl] at hchk
        by_cases hlim : Nat.beq limit' planned.length = true
        · simp only [hlim, ↓reduceIte] at hchk
          obtain rfl := SilentM.ok.inj hchk
          have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
          have hinv := mkFinalTrie_inv planned
          have hwfT := mkFinalTrie_wf planned
          have hag0 := mkFinalTrie_agree planned
          have hcaps0 := FinalCapsMatch.mkFinalEnv hag0
          have hnlaEnd : NoLateAux (mkFinalEnv (mkFinalTrie planned) 0).trie limit' :=
            NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
          obtain ⟨ht', _, _, _, hag', _, _, _, _, _, hXX', hM', hnpf', hx', hsched, hkept⟩ :=
            checkDeclsTrieFinalLoop_move1_sound hcov hntAll hinv hwfT hag0 hnlaEnd hcaps0
              StoreInv.empty RecCtorsResolved.empty (fun _ => NatOpGuardInv.empty)
              (hPrimX PrimEnable.none) hM hnpf (EnvExtCoherent.of_envExt (envExt_empty X)) hl
          have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
            rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
          exact ⟨hXX', hM', hnpf', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
            .selfContained ds ev preOk hbuild (fun d hd => (hkept d hd).2)⟩
        · simp only [hlim] at hchk; exact nomatch hchk
  | compositional allowNativePrims planned steps hplan hrun hseeds hcov =>
    have hntAll := planInterleavedLoop_nonTwin hplan
    unfold runInterleavedWith at hrun; dsimp only at hrun
    rw [hplan] at hrun; dsimp only at hrun
    let p : PrimEnable := match allowNativePrims with
      | true => primEnableForPlan (mkFinalTrie planned) steps
      | false => PrimEnable.none
    have hcov' : StepsMove1Covered
        (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1
        (mkFinalEnvWithPrim p (mkFinalTrie planned) 0)
        0 Env.empty X steps X' := by
      cases allowNativePrims <;> exact hcov
    have hrun' : (match execInterleavedFinalLoop (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1
          (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps with
        | none => none
        | some (ctx', limit', env') =>
          match Nat.beq limit' planned.length with
          | true => some (ctx', env')
          | false => none) = some res := by
      cases allowNativePrims <;> exact hrun
    cases hexec : execInterleavedFinalLoop (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1
        (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps with
    | none => rw [hexec] at hrun'; exact nomatch hrun'
    | some st1 =>
      obtain ⟨ctx', limit', env'⟩ := st1
      rw [hexec] at hrun'; dsimp only at hrun'
      cases hlim : Nat.beq limit' planned.length with
      | false => rw [hlim] at hrun'; exact nomatch hrun'
      | true =>
        rw [hlim] at hrun'
        obtain rfl := Option.some.inj hrun'
        have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
        have hinv : FinalTrieInv (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie :=
          mkFinalTrie_inv planned
        have hwfT : (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie.WF :=
          mkFinalTrie_wf planned
        have hag0 : EnvAgree (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie 0 Env.empty :=
          mkFinalTrie_agree planned
        have hcaps0 : FinalCapsMatch (mkFinalEnvWithPrim p (mkFinalTrie planned) 0) Env.empty :=
          FinalCapsMatch.mkFinalEnvWithPrim (prim := p) hag0
        have hnlaEnd : NoLateAux (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie limit' :=
          NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
        obtain ⟨ht', _, _, hag', _, _, _, _, hXX', hM', hnpf', hx', hsched, hkept⟩ :=
          execInterleavedFinalLoop_move1_sound hcov' hntAll hinv hwfT hag0 hnlaEnd hcaps0
            StoreInv.empty RecCtorsResolved.empty (fun _ => NatOpGuardInv.empty)
            (hPrimX p) hM hnpf (EnvExtCoherent.of_envExt (envExt_empty X)) hexec
        have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
          rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
        exact ⟨hXX', hM', hnpf', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
          .compositional allowNativePrims planned steps hplan (fun ds effPre hs d hd => (hkept ds effPre hs d hd).2)⟩

/-- Multi-shard Move 1 topological DAG chain (`PartitionMove1DAG`), completely universe-free! -/
inductive PartitionMove1DAG (rtB : WRoleTable) :
    Env .anon → List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon)) →
    Env .anon → Prop where
  | nil (X : Env .anon) : PartitionMove1DAG rtB X [] X
  | cons {X X1 Xfin : Env .anon}
      {st : LoadedEnv} {seeds : List Addr64} {res : FinalEnv .anon × Env .anon}
      {rest : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
      (hstep : ShardMove1Step rtB st seeds res X X1)
      (hrest : PartitionMove1DAG rtB X1 rest Xfin) :
      PartitionMove1DAG rtB X ((st, seeds, res) :: rest) Xfin

theorem PartitionMove1DAG.of_indexed {rtB : WRoleTable} {X₀ : Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    (accEnv : Fin (execs.length + 1) → Env .anon)
    (h0 : accEnv ⟨0, Nat.zero_lt_succ _⟩ = X₀)
    (hstep : ∀ i : Fin execs.length,
      ShardMove1Step rtB (execs[i.1]'i.2).1 (execs[i.1]'i.2).2.1 (execs[i.1]'i.2).2.2
        (accEnv ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (accEnv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) :
    PartitionMove1DAG rtB X₀ execs (accEnv ⟨execs.length, Nat.lt_succ_self _⟩) := by
  induction execs generalizing X₀ with
  | nil =>
    simp only [List.length_nil]
    rw [h0]; exact .nil X₀
  | cons ex rest ih =>
    rcases ex with ⟨st, seeds, res⟩
    have hHead : ShardMove1Step rtB st seeds res X₀ (accEnv ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) := by
      have h := hstep ⟨0, Nat.zero_lt_succ _⟩
      dsimp only [List.getElem_cons_zero] at h
      rwa [h0] at h
    let accTail : Fin (rest.length + 1) → Env .anon :=
      fun j => accEnv ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    have hTail := ih accTail rfl (fun i => by
      have h := hstep ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      exact h)
    exact .cons hHead hTail

theorem partitionMove1DAG_sound (V : Type w) [SetTheory V] {rtB : WRoleTable}
    {X₀ Xfin : Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    (hM0 : EnvModelTU V .verified X₀)
    (hnpf0 : NoProjFnNames X₀)
    (hPrimExt : ∀ X, EnvExt X₀ X → ∀ p : PrimEnable, PrimEnableValidND p X)
    (hDAG : PartitionMove1DAG rtB X₀ execs Xfin) :
    EnvExt X₀ Xfin ∧
    EnvModelT V .verified Xfin ∧
    PartitionScheduleFromMove1 execs.length X₀ (fun j => (execs[j.1]'j.2).2.2.2) Xfin ∧
    (∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin) ∧
    (∀ j : Fin execs.length, ∀ a ∈ (execs[j.1]'j.2).2.1,
      SeedStoredInEnv rtB b2m16PureAddr64 (execs[j.1]'j.2).1 Xfin a) ∧
    (∀ j : Fin execs.length, ShardDeclKeptIn rtB (execs[j.1]'j.2).1 Xfin) := by
  let consEnv : ∀ {n : Nat}, Env .anon → (Fin n → Env .anon) → Fin (n + 1) → Env .anon :=
    fun e0 f j => match j with
      | ⟨0, _⟩ => e0
      | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  have hLiftHead : ∀ {n : Nat} {X₀' X₁' X₂' : Env .anon} {e0 : Env .anon}
      {tailEnvs : Fin n → Env .anon},
      PartitionScheduleFromMove1 (n + 1) X₀' (consEnv e0 (fun _ => Env.empty)) X₁' →
      PartitionScheduleFromMove1 n X₁' tailEnvs X₂' →
      PartitionScheduleFromMove1 (n + 1) X₀' (consEnv e0 tailEnvs) X₂' := by
    intro n X₀' X₁' X₂' e0 tailEnvs hHead hTail
    have hFun : ∀ (l1 : Fin n → Env .anon) (k : Fin n) (e' : Env .anon),
        (fun j : Fin (n + 1) =>
          if j = ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ then e' else consEnv e0 l1 j) =
        consEnv e0 (fun m => if m = k then e' else l1 m) := by
      intro l1 k e'
      funext j
      cases j with
      | mk val hv =>
        cases val with
        | zero =>
          dsimp only [consEnv]
          rw [ite_eq_right (fun heq => Nat.noConfusion (congrArg Fin.val heq))]
        | succ m =>
          dsimp only [consEnv]
          by_cases hmk : m = k.1
          · have h1 : (⟨m + 1, hv⟩ : Fin (n + 1)) = ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ :=
              Fin.ext (congrArg Nat.succ hmk)
            have h2 : (⟨m, Nat.lt_of_succ_lt_succ hv⟩ : Fin n) = k := Fin.ext hmk
            rw [ite_eq_left h1, ite_eq_left h2]
          · have h1 : (⟨m + 1, hv⟩ : Fin (n + 1)) ≠ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ :=
              fun heq => hmk (Nat.succ.inj (congrArg Fin.val heq))
            have h2 : (⟨m, Nat.lt_of_succ_lt_succ hv⟩ : Fin n) ≠ k :=
              fun heq => hmk (congrArg Fin.val heq)
            rw [ite_eq_right h1, ite_eq_right h2]
    induction hTail with
    | empty => exact hHead
    | @step l1 l2 Xa Xb _ hst ih =>
      cases hst with
      | @ofLeaf k _ _ envLeaf' _ hleaf =>
        have hleaf' : LeafStepMove1 (consEnv e0 l1 ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) Xa envLeaf' Xb :=
          hleaf
        have hst' := PartitionStepMove1.ofLeaf (n := n + 1) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
          (leafEnvs := consEnv e0 l1) hleaf'
        rw [hFun l1 k envLeaf'] at hst'
        exact PartitionScheduleFromMove1.step ih hst'
  have hMain : ∀ {X₀ Xfin : Env .anon}
      {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))},
      EnvModelTU V .verified X₀ → NoProjFnNames X₀ →
      (∀ X, EnvExt X₀ X → ∀ p : PrimEnable, PrimEnableValidND p X) →
      PartitionMove1DAG rtB X₀ execs Xfin →
      EnvExt X₀ Xfin ∧
      EnvModelTU V .verified Xfin ∧
      NoProjFnNames Xfin ∧
      PartitionScheduleFromMove1 execs.length X₀ (fun j => (execs[j.1]'j.2).2.2.2) Xfin ∧
      (∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin) ∧
      (∀ j : Fin execs.length, ∀ a ∈ (execs[j.1]'j.2).2.1,
        SeedStoredInEnv rtB b2m16PureAddr64 (execs[j.1]'j.2).1 Xfin a) ∧
      (∀ j : Fin execs.length, ShardDeclKeptIn rtB (execs[j.1]'j.2).1 Xfin) := by
    intro X₀ Xfin execs hM0 hnpf0 hPrimExt hDAG
    induction hDAG with
    | nil X =>
      have hFun : (fun j : Fin ([] : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))).length =>
          (([] : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon)))[j.1]'j.2).2.2.2) =
          (fun _ => Env.empty) := by
        funext j; exact Fin.elim0 j
      rw [hFun]
      exact ⟨EnvExt.refl X, hM0, hnpf0, .empty, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | @cons X X1 Xfin st seeds res rest hstep hrest ih =>
      obtain ⟨hXX1, hM1, hnpf1, hx1, hSeeds1, hLeaf1, hKept1⟩ :=
        shardMove1Step_advance V hM0 hnpf0 (hPrimExt X (EnvExt.refl X)) hstep
      obtain ⟨hX1Fin, hMFin, hnpfFin, hTailSched, hTailExt, hTailSeeds, hTailKept⟩ :=
        ih hM1 hnpf1 (fun Y hExt1 => hPrimExt Y (hXX1.trans hExt1))
      have hHead0 : PartitionScheduleFromMove1 (rest.length + 1) X
          (fun j : Fin (rest.length + 1) =>
            if j = ⟨0, Nat.zero_lt_succ _⟩ then res.2 else Env.empty) X1 :=
        LeafScheduleMove1.liftToPartitionFrom ⟨0, Nat.zero_lt_succ _⟩
          PartitionScheduleFromMove1.empty hLeaf1
      have hHeadEq : (fun j : Fin (rest.length + 1) =>
            if j = ⟨0, Nat.zero_lt_succ _⟩ then res.2 else Env.empty) =
          consEnv res.2 (fun _ => Env.empty) := by
        funext j
        cases j with
        | mk val hv =>
          cases val with
          | zero => dsimp only [consEnv]; rw [ite_eq_left rfl]
          | succ _ => dsimp only [consEnv]; rw [ite_eq_right (fun heq => Nat.noConfusion (congrArg Fin.val heq))]
      rw [hHeadEq] at hHead0
      have hAllSched := hLiftHead hHead0 hTailSched
      have hFinalEq : consEnv res.2 (fun k : Fin rest.length => (rest[k.1]'k.2).2.2.2) =
          (fun j : Fin ((st, seeds, res) :: rest).length => (((st, seeds, res) :: rest)[j.1]'j.2).2.2.2) := by
        funext j; cases j with | mk val hv => cases val <;> rfl
      rw [hFinalEq] at hAllSched
      refine ⟨hXX1.trans hX1Fin, hMFin, hnpfFin, hAllSched, ?_, ?_, ?_⟩
      · intro j
        cases j with
        | mk val hv =>
          cases val with
          | zero => exact hx1.trans (EnvExtCoherent.of_envExt hX1Fin)
          | succ k => exact hTailExt ⟨k, Nat.lt_of_succ_lt_succ hv⟩
      · intro j a ha
        cases j with
        | mk val hv =>
          cases val with
          | zero => exact (hSeeds1 a ha).weaken hX1Fin
          | succ k => exact hTailSeeds ⟨k, Nat.lt_of_succ_lt_succ hv⟩ a ha
      · intro j
        cases j with
        | mk val hv =>
          cases val with
          | zero => exact hKept1.weaken hX1Fin
          | succ k => exact hTailKept ⟨k, Nat.lt_of_succ_lt_succ hv⟩
  obtain ⟨hExt, hM, _, hSched, hCoh, hSeeds, hKept⟩ := hMain hM0 hnpf0 hPrimExt hDAG
  exact ⟨hExt, hM.toT, hSched, hCoh, hSeeds, hKept⟩

/-! ### 8.3 Move 1 Headline Closure Predicate & `VerifiedPartition` Soundness / Coherence Dischargers -/

/-- **Move 1 topological DAG closure predicate (`PartitionMove1Closed`)**:
universe-free structural closure over the collector-pinned `(rtB, resB, execs)` unpacked from
`VerifiedPartition`:
- ZERO `AssumedBatchCoherent.primValid` (glued-`X` prims discharged from `BindingLeafWitness`);
- ZERO `NoLateModel` (eliminated via `NonTwinDecl` for all `IxCCAiur.IxVM` declarations);
- ZERO `natOpGuard` on validator `3`/`10` assumed `Nat` ops (`advanceAssumedListFinal_disables_natOps`);
- Full F44 Gap 1 support (`EnvExtCoherent` / `k2c_projInfo_nonProp_guards_coherent` on non-`Prop`
  structures like `Prod`). -/
def PartitionMove1Closed (pBind : VerifyParams) (b : Address) (shards : List ShardLeafInput) : Prop :=
  ∀ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
    (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
    (execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))),
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    ∃ X_fin, PartitionMove1DAG rtB resB.2 execs X_fin

private theorem forall₂_shardPreparedAt_unique_m1 {rtB : WRoleTable} {b : Address}
    {shards : List ShardLeafInput}
    {execs1 execs2 : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    (h1 : List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs1)
    (h2 : List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs2) :
    execs1 = execs2 := by
  induction h1 generalizing execs2 with
  | nil => cases h2; rfl
  | @cons s ex1 ss es1 hHead _ ih =>
    cases h2 with
    | cons hHead2 hTail2 =>
      rcases ex1 with ⟨st1, sd1, r1⟩
      rename_i ex2 es2
      rcases ex2 with ⟨st2, sd2, r2⟩
      obtain ⟨_, hst, hsd, hr⟩ := shardPreparedAt_unique hHead hHead2
      rw [Prod.ext hst (Prod.ext hsd hr), ih hTail2]

/-- 0-shard `PartitionMove1Closed` holds unconditionally over ANY binding leaf `(pBind, b)`. -/
theorem partitionMove1Closed_nil (pBind : VerifyParams) (b : Address) :
    PartitionMove1Closed pBind b [] := by
  intro _ _ _ _ _ resB execs _ hF2
  cases hF2
  exact ⟨resB.2, .nil resB.2⟩

/-- Singleton-witness constructor for `PartitionMove1Closed` (using collector determinism). -/
theorem partitionMove1Closed_of_witness {pBind : VerifyParams} {b : Address}
    {shards : List ShardLeafInput}
    {rtB : WRoleTable} {stB : LoadedEnv} {dsB : List (Declaration .anon)}
    {evB : Evidences .anon} {preB : Bool} {resB : FinalEnv .anon × Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    {X_fin : Env .anon}
    (hBindW : BindingLeafWitness pBind b rtB stB dsB evB preB resB)
    (hF2 : List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs)
    (hDAG : PartitionMove1DAG rtB resB.2 execs X_fin) :
    PartitionMove1Closed pBind b shards := by
  intro rtB' stB' dsB' evB' preB' resB' execs' hBindW' hF2'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := bindingLeafWitness_unique hBindW hBindW'
  have hExEq := forall₂_shardPreparedAt_unique_m1 hF2 hF2'
  subst hExEq
  exact ⟨X_fin, hDAG⟩

/-- Indexed `Fin n` constructor for `PartitionMove1Closed`. -/
theorem partitionMove1Closed_of_indexed {pBind : VerifyParams} {b : Address}
    {shards : List ShardLeafInput}
    {rtB : WRoleTable} {stB : LoadedEnv} {dsB : List (Declaration .anon)}
    {evB : Evidences .anon} {preB : Bool} {resB : FinalEnv .anon × Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    (hBindW : BindingLeafWitness pBind b rtB stB dsB evB preB resB)
    (hF2 : List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs)
    (accEnv : Fin (execs.length + 1) → Env .anon)
    (h0 : accEnv ⟨0, Nat.zero_lt_succ _⟩ = resB.2)
    (hstep : ∀ i : Fin execs.length,
      ShardMove1Step rtB (execs[i.1]'i.2).1 (execs[i.1]'i.2).2.1 (execs[i.1]'i.2).2.2
        (accEnv ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (accEnv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) :
    PartitionMove1Closed pBind b shards :=
  partitionMove1Closed_of_witness hBindW hF2 (PartitionMove1DAG.of_indexed accEnv h0 hstep)

/-- **Wave 18 Move 1 Headline Sharded Gluing Theorem (`gluePartition_move1_sound`)**:
discharges unified glued soundness directly from `VerifiedPartition` + `PartitionMove1Closed` —
completely eliminating `PartitionOrderedCoherent`, `CompositionalCompiledPartitionCoherence`,
`AssumedBatchCoherent.primValid`, `NoLateModel`, and validator-3/10 `NatOpGuardInv`! -/
theorem gluePartition_move1_sound (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hClosed : PartitionMove1Closed pBind b shards) :
    ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes)) ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
      (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
      (X_final : Env .anon)
      (leafSts : Fin shards.length → LoadedEnv)
      (leafSeeds : Fin shards.length → List Addr64)
      (leafRess : Fin shards.length → FinalEnv .anon × Env .anon),
      BindingLeafWitness pBind b rtB stB dsB evB preB resB ∧
      (∃ bsB, pBind.index.readRole (addr64OfAddress b) = some bsB ∧
        b2m16PureAddr64 bsB = addr64OfAddress b ∧
        parseWRoleTableExact bsB = some rtB ∧
        checkWRoleTable rtB = true) ∧
      Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals ∧
      (∀ p : PrimEnable, PrimEnableValidND p X_final ∧ PrimEnableValid p X_final) ∧
      EnvExt resB.2 X_final ∧
      EnvModelT V .verified X_final ∧
      (∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
      Ix.Kernel.Consistent X_final ∧
      (∀ c ∈ X_final.consts, c.toConstantVal.type = .const emptyName [] → False) ∧
      (shards ≠ [] → X_final.consts ≠ []) ∧
      PartitionScheduleFromMove1 shards.length resB.2 (fun j => (leafRess j).2) X_final ∧
      (∀ j : Fin shards.length, EnvExtCoherent (leafRess j).2 X_final) ∧
      (∀ s ∈ nonInertBindingAddrs rtB.bound, SeedStoredInEnv rtB b2m16PureAddr64 stB X_final s) ∧
      (∀ j : Fin shards.length,
        ShardPreparedAt rtB b (shards[j.1]'j.2) (leafSts j) (leafSeeds j) (leafRess j) ∧
        ∀ a ∈ leafSeeds j,
          SeedStoredInEnv rtB b2m16PureAddr64 (leafSts j) X_final a ∧
          SeedSingletonByteTied rtB (leafSts j) (shards[j.1]'j.2).params X_final a) := by
  have hMapFst : (shards.map fun s => (s.params, s.claimBytes)).map Prod.fst = shards.map (·.params) := by
    rw [List.map_map]; rfl
  have hMapSnd : (shards.map fun s => (s.params, s.claimBytes)).map Prod.snd = shards.map (·.claimBytes) := by
    rw [List.map_map]; rfl
  have hColCast : Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision
      (partitionRunHashedBytes pBind b (shards.map (·.params)))
      (bindRef :: shards.map (·.claimBytes)) →
      ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes)) := by
    intro hc; unfold ActuallyHashedCollision; rw [hMapFst, hMapSnd]; exact hc
  rcases verifyBinding_unpack_runHashed hPart.bindOk
      (mem_partitionRunHashedBytes_bind (mem_leafClaimRoleHashedBytes_claim pBind b))
      List.mem_cons_self hPart.bindDe hPart.bindVer with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, hBindW⟩
  · exact Or.inl (hColCast hCol)
  · rcases unpackAllShards_runHashed (bindRef := bindRef) hPart.bindOk hBindW.1 hPart.shardsValid
        shards (fun _ h => h) with hCol | ⟨execs, hF2⟩
    · exact Or.inl (hColCast hCol)
    · obtain ⟨hPeB, _⟩ := bindingLeafWitness_primEqnEnv V hBindW
      have hPrimExt : ∀ X : Env .anon, EnvExt resB.2 X → ∀ p : PrimEnable, PrimEnableValidND p X :=
        fun X hExt p =>
          (primEnableValidND_of_bindingPrimEqnEnv hPeB (EnvExtThmBlind.of_envExt hExt) p).1
      obtain ⟨X_final, hDAG⟩ := hClosed rtB stB dsB evB preB resB execs hBindW hF2
      obtain ⟨hLen, hGet⟩ := forall₂_getElem hF2
      obtain ⟨hMBV, hnpfB, _, _, hFindB⟩ := runCertifiedKernelTrie_envModelTU_facts V hBindW.2.2.2.2.1
      obtain ⟨hExtB, hMFin, hSchedEx, hExtEx, hSeedsEx, hKeptEx⟩ :=
        partitionMove1DAG_sound V hMBV hnpfB hPrimExt hDAG
      obtain ⟨bsB, hrBsB, _, hhBsB, hpBsB, hcBsB⟩ := loadRoleTableStore_bytes hPart.bindOk hBindW.1
      have hBindSeeds0 : ∀ s ∈ nonInertBindingAddrs rtB.bound,
          SeedStoredInEnv rtB b2m16PureAddr64 stB resB.2 s :=
        seedsStored_to_glued hFindB (EnvExtThmBlind.refl resB.2) hBindW.2.2.2.2.2.2
      have hUniv : ∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final) := by
        intro W _
        have hMBW := runCertifiedKernelTrie_envModelTU_facts W hBindW.2.2.2.2.1
        exact (partitionScheduleFromMove1_envModelT W hMBW.1 hMBW.2.1 hSchedEx).2.2.1
      obtain ⟨_, _, _, hCons, hNoEmpty⟩ := partitionScheduleFromMove1_envModelT V hMBV hnpfB hSchedEx
      have hReidx : ∀ {n m : Nat} (h : n = m) {f : Fin m → Env .anon},
          PartitionScheduleFromMove1 m resB.2 f X_final →
          PartitionScheduleFromMove1 n resB.2 (fun j : Fin n => f ⟨j.1, h ▸ j.2⟩) X_final := by
        intro n m h f hs; cases h; exact hs
      have hSchedSh : PartitionScheduleFromMove1 shards.length resB.2
          (fun j : Fin shards.length => (execs[j.1]'(hLen ▸ j.2)).2.2.2) X_final :=
        hReidx hLen hSchedEx
      have hNonEmptyFinal : shards ≠ [] → X_final.consts ≠ [] := by
        intro hne hempty
        have hpos : 0 < shards.length := by
          cases shards with
          | nil => exact absurd rfl hne
          | cons _ _ => exact Nat.zero_lt_succ _
        have hPrep0 := hGet 0 hpos (hLen ▸ hpos)
        have hSm0 := hPrep0.2.2.2.1
        have hNonEmptySeeds : (execs[0]'(hLen ▸ hpos)).2.1 ≠ [] := by
          cases hcl : (shards[0]'hpos).claim with
          | check _ _ _ =>
            rw [hcl] at hSm0; unfold shardSeedsOf at hSm0
            rw [← Option.some.inj hSm0]; exact List.cons_ne_nil _ _
          | checkEnv _ root _ =>
            rw [hcl] at hSm0; unfold shardSeedsOf at hSm0; dsimp only at hSm0
            cases hok : (loadAssumptionTreeStore (shards[0]'hpos).params.index (addr64OfAddress root)).ok with
            | false => rw [hok] at hSm0; exact nomatch hSm0
            | true =>
              rw [hok] at hSm0; dsimp only at hSm0
              cases hlv : (loadAssumptionTreeStore (shards[0]'hpos).params.index (addr64OfAddress root)).leaves with
              | nil => rw [hlv] at hSm0; exact nomatch hSm0
              | cons _ _ =>
                rw [hlv] at hSm0; dsimp only at hSm0
                rw [← Option.some.inj hSm0]; exact List.cons_ne_nil _ _
          | eval _ _ _ _ | reveal _ _ _ | contains _ _ | catalog _ | binding _ _ | compile _ | «elab» _ =>
            rw [hcl] at hSm0; exact nomatch hSm0
        cases hls : (execs[0]'(hLen ▸ hpos)).2.1 with
        | nil => exact hNonEmptySeeds hls
        | cons a0 _ =>
          have hst0 := hSeedsEx ⟨0, hLen ▸ hpos⟩ a0 (by rw [hls]; exact List.mem_cons_self)
          have hXempty : X_final = Env.empty := by
            cases X_final with
            | mk cs => simp only at hempty; subst hempty; rfl
          rw [hXempty] at hst0
          exact SeedStoredInEnv.not_empty rtB b2m16PureAddr64 (execs[0]'(hLen ▸ hpos)).1 a0 hst0
      refine Or.inr ⟨rtB, stB, dsB, evB, preB, resB, X_final,
        fun j => (execs[j.1]'(hLen ▸ j.2)).1,
        fun j => (execs[j.1]'(hLen ▸ j.2)).2.1,
        fun j => (execs[j.1]'(hLen ▸ j.2)).2.2,
        hBindW, ⟨bsB, hrBsB, hhBsB, hpBsB, hcBsB⟩, hPeB,
        fun p => primEnableValidND_of_bindingPrimEqnEnv hPeB (EnvExtThmBlind.of_envExt hExtB) p,
        hExtB, hMFin, hUniv, hCons, hNoEmpty, hNonEmptyFinal, hSchedSh,
        fun j => hExtEx ⟨j.1, hLen ▸ j.2⟩,
        fun s hs => (hBindSeeds0 s hs).weaken hExtB,
        fun j => ?_⟩
      have hPrepJ := hGet j.1 j.2 (hLen ▸ j.2)
      refine ⟨hPrepJ, fun a ha => ?_⟩
      have hSeedA := hSeedsEx ⟨j.1, hLen ▸ j.2⟩ a ha
      exact ⟨hSeedA, seedSingletonByteTied_of_prepared hPrepJ hSeedA (hKeptEx ⟨j.1, hLen ▸ j.2⟩) ha⟩

/-- **Move 1 assumed-`.axio` non-smuggling corollary (`gluePartition_move1_no_assumed_only_const_in_glued`)**. -/
theorem gluePartition_move1_no_assumed_only_const_in_glued (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hClosed : PartitionMove1Closed pBind b shards) :
    ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes)) ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
      (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
      (X_final : Env .anon),
      BindingLeafWitness pBind b rtB stB dsB evB preB resB ∧
      Ix.Kernel.Consistent X_final ∧
      ∀ c ∈ X_final.consts,
        c ∈ resB.2.consts ∨
        ∃ (fuel : Nat) (pre : Bool) (ev : Evidences .anon)
          (ctx ctx' : FinalEnv .anon) (limit limit' : Nat)
          (envLeaf envLeaf' : Env .anon) (d : Declaration .anon)
          (added : List (ConstantInfo .anon)),
          checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf') ∧
          envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧
          c ∈ added := by
  rcases gluePartition_move1_sound.{w, w} V hPart hClosed with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, X_final, _, _, _,
      hBindW, _, _, _, _, _, _, hCons, _, _, hSched, _, _, _⟩
  · exact Or.inl hCol
  · exact Or.inr ⟨rtB, stB, dsB, evB, preB, resB, X_final, hBindW, hCons,
      partitionScheduleFromMove1_const_origin hSched⟩

/-- **Wave 18 Move 1 Constructive `CompiledPartitionCoherence` Discharger
(`compiledPartitionCoherence_move1_of_partitionGlue`)**:
directly discharges `Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u}` from
`VerifiedPartition → PartitionMove1Closed` — eliminating `PartitionOrderedCoherent` and
`CompositionalCompiledPartitionCoherence` completely! -/
theorem compiledPartitionCoherence_move1_of_partitionGlue (V0 : Type w) [SetTheory V0]
    {Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {b : Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    (hbSize : b.hash.size = 64)
    (hToParams : LeafVerdictToVerifyParams Verdict b)
    (hRoleSpecBind : ∀ (tblBytes : ByteArray) (rtB : WRoleTable),
      Address.blake3Pure tblBytes = b →
      parseWRoleTableExact (byteListOfByteArray tblBytes) = some rtB →
      checkWRoleTable rtB = true →
      allRolesBoundB rtB = true →
      ∃ t, RoleTableRefinesSpec tblBytes rtB t)
    (hSeedsAlign : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry) (p : VerifyParams)
      (seeds : List Addr64),
      e ∈ entries →
      Ix.Cert.Aggr.ShardClaimSeeds e.claim V e.seeds →
      shardSeedsOf p e.claim = some seeds →
      ∀ s ∈ e.seeds, s.hash.size = 64 ∧ addr64OfAddress s ∈ seeds)
    (hCidx : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry) (p : VerifyParams)
      (s : Address) (raw : ByteList) (c : Ixon.Constant) (ms : Array Ixon.MutConst),
      e ∈ entries →
      ParamsByteListOk p →
      (let d := addr64OfAddress (Address.blake3Pure e.claimBytes)
       IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) →
      p.index.readConst (addr64OfAddress s) = some raw →
      Ixon.deConstantExact (byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j)
    (hClosed : ∀ (pB : VerifyParams) (bindingBytes : ByteArray) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      VerifiedPartition pB bindingBytes b shards →
      PartitionMove1Closed pB b shards) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u} Verdict b assumed V entries := by
  refine ⟨fun bindingBytes bindingSpec bindBlobs entryBlobs hBindDe hBindV hEntries _ => ?_⟩
  let hashed := bindBlobs ++ entryBlobs.flatten
  let refs := bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries
  obtain ⟨pB, hokB, hVerB, hClaimInB, hRoleInB, _, hSpecEq, _, _⟩ :=
    hToParams (Address.blake3Pure bindingBytes) bindingBytes (.binding bindingSpec b) bindBlobs rfl hBindV
  have hSpecB := hSpecEq bindingSpec rfl
  subst hSpecB
  rcases verifyBinding_unpack_runHashed (hashed := hashed) (refs := refs)
      hokB (List.mem_append_left _ hClaimInB) List.mem_cons_self hBindDe hVerB with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, hBindW⟩
  · exact Or.inl (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision.of_runHashed hCol)
  · obtain ⟨bsB, hrBsB, hokBsB, hHashBsB, hParseBsB, hChkBsB⟩ :=
      loadRoleTableStore_bytes hokB hBindW.1
    let tblBytes := byteArrayOfByteList bsB
    have hTblHash : Address.blake3Pure tblBytes = b :=
      addressBlake3_eq_of_b2m16PureAddr64_eq hbSize hHashBsB
    have hParseTbl : parseWRoleTableExact (byteListOfByteArray tblBytes) = some rtB := by
      rw [byteListOfByteArray_ofByteList hokBsB]; exact hParseBsB
    obtain ⟨t, hSpec⟩ := hRoleSpecBind tblBytes rtB hTblHash hParseTbl hChkBsB hBindW.2.1
    have hExtract :
        ∀ {subE : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
          {subB : List (List ByteArray)},
          List.Forall₂
            (fun e blobs =>
              Ix.Claim.de e.claimBytes = .ok e.claim ∧
              Ix.Cert.Aggr.InScopeConditionalTyping assumed e.claim ∧
              (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
              Ix.Cert.Aggr.ShardClaimSeeds e.claim V e.seeds ∧
              Ix.Cert.Aggr.ShardClaimAssumptions e.claim V e.asms ∧
              Verdict e.claimDigest e.claimBytes e.claim blobs)
            subE subB →
          (∀ e ∈ subE, e ∈ entries) →
          (∀ bs ∈ subB, ∀ x ∈ bs, x ∈ hashed) →
          Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashed refs ∨
            ∃ (shards : List ShardLeafInput)
              (execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))),
              shards.map (fun s => (s.claimBytes, s.claim)) =
                subE.map (fun e => (e.claimBytes, e.claim)) ∧
              (∀ s ∈ shards,
                ParamsByteListOk s.params ∧
                Ix.Claim.de s.claimBytes = .ok s.claim ∧
                ShardClaimInScope b s.claim ∧
                let d := addr64OfAddress (Address.blake3Pure s.claimBytes)
                IxCCAiur.IxVM.verify s.params d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) ∧
              List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs ∧
              List.Forall₂ (fun _ s =>
                ∀ a raw, s.params.index.readConst a = some raw → byteArrayOfByteList raw ∈ hashed)
                subE shards ∧
              List.Forall₂ (fun e ex =>
                ∀ s ∈ e.seeds, s.hash.size = 64 ∧ addr64OfAddress s ∈ ex.2.1)
                subE execs := by
      intro subE subB hF
      induction hF with
      | nil =>
        intro _ _
        exact Or.inr ⟨[], [], rfl, (fun _ hm => nomatch hm),
          List.Forall₂.nil, List.Forall₂.nil, List.Forall₂.nil⟩
      | @cons e blobs es bss hHead _ ih =>
        intro hSubE hSubB
        obtain ⟨hDeK, hInScK, ⟨ctxK, hCtxK, hBindK⟩, hSeedsK, _, hVerdictK⟩ := hHead
        have hBlobsSub : ∀ x ∈ blobs, x ∈ hashed := hSubB blobs List.mem_cons_self
        have hEMem : e ∈ entries := hSubE e List.mem_cons_self
        have hRefKMem : e.claimBytes ∈ refs :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, hEMem, rfl⟩)
        obtain ⟨pK, hokK, hVerK, hClaimInK, hRoleInK, hConstInK, _, hChkSpec, hChkEnvSpec⟩ :=
          hToParams (Address.blake3Pure e.claimBytes) e.claimBytes e.claim blobs rfl hVerdictK
        have hScopeK : ShardClaimInScope b e.claim := by
          cases hcl : e.claim with
          | check ctx tgt asm =>
            rw [hcl] at hCtxK
            simp only [Ix.Claim.context?, Option.some.injEq] at hCtxK
            subst hCtxK
            exact ⟨hChkSpec ctx tgt asm hcl, hBindK⟩
          | checkEnv ctx root asm =>
            rw [hcl] at hCtxK
            simp only [Ix.Claim.context?, Option.some.injEq] at hCtxK
            subst hCtxK
            obtain ⟨hs, hlc⟩ := hChkEnvSpec ctx root asm hcl
            exact ⟨hs, hlc, hBindK⟩
          | eval _ _ _ _ | reveal _ _ _ | contains _ _ | catalog _ | binding _ _ | compile _ | «elab» _ =>
            rw [hcl] at hInScK
            exact False.elim hInScK
        let sLeafK : ShardLeafInput := ⟨pK, e.claimBytes, e.claim⟩
        have hVerLeaf := verify_congr_claim (p₁ := pK) (p₂ := sLeafK.params)
          (a₁ := Address.blake3Pure e.claimBytes) (a₂ := Address.blake3Pure sLeafK.claimBytes)
          rfl rfl hVerK
        rcases verifyShard_unpack_runHashed (hashed := hashed) (refs := refs) (s := sLeafK)
            hokK (hBlobsSub _ hClaimInK) hRefKMem hDeK hScopeK hVerLeaf with
          hCol | ⟨rtK, stK, seedsK, resK, hPrepK⟩
        · exact Or.inl hCol
        · obtain ⟨bsK, hrBsK, hokBsK, hHashBsK, hParseBsK, _⟩ :=
            loadRoleTableStore_bytes hokK hPrepK.1
          have hAddrK : Address.blake3Pure (byteArrayOfByteList bsK) = b :=
            addressBlake3_eq_of_b2m16PureAddr64_eq hbSize hHashBsK
          by_cases hEqTbl : byteArrayOfByteList bsK = tblBytes
          · have hbsEq : bsK = bsB := by
              rw [← byteListOfByteArray_ofByteList hokBsK, hEqTbl,
                byteListOfByteArray_ofByteList hokBsB]
            have hrtEq : rtK = rtB := by
              rw [hbsEq] at hParseBsK
              exact Option.some.inj (hParseBsK.symm.trans hParseBsB)
            subst hrtEq
            rcases ih (fun x hx => hSubE x (List.mem_cons_of_mem _ hx))
                (fun bs hbs => hSubB bs (List.mem_cons_of_mem _ hbs)) with
              hCol | ⟨shRest, exRest, hMapR, hValR, hPrepR, hConstR, hSeedsR⟩
            · exact Or.inl hCol
            · refine Or.inr ⟨sLeafK :: shRest, (stK, seedsK, resK) :: exRest, ?_, ?_,
                .cons hPrepK hPrepR,
                .cons (fun a raw hrc => hBlobsSub _ (hConstInK a raw hrc)) hConstR,
                .cons (hSeedsAlign e pK seedsK hEMem hSeedsK hPrepK.2.2.2.1) hSeedsR⟩
              · rw [List.map_cons, List.map_cons, hMapR]
              · intro s hs
                rcases List.mem_cons.mp hs with rfl | hmem
                · exact ⟨hokK, hDeK, hScopeK, hVerLeaf⟩
                · exact hValR s hmem
          · exact Or.inl
              ⟨byteArrayOfByteList bsK, hBlobsSub _ (hRoleInK bsK hrBsK),
               tblBytes, List.mem_append_left refs (List.mem_append_left _ (hRoleInB bsB hrBsB)),
               hEqTbl, by rw [hAddrK, hTblHash]⟩
    rcases hExtract hEntries (fun _ h => h)
        (fun bs hbs x hx => List.mem_append_right bindBlobs (List.mem_flatten.mpr ⟨bs, hbs, hx⟩)) with
      hCol | ⟨shards, execs, hMapEq, hShardsValid, hF2Prep, hF2Const, hF2Seeds⟩
    · exact Or.inl (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision.of_runHashed hCol)
    · have hVP : VerifiedPartition pB bindingBytes b shards :=
        ⟨hokB, hBindDe, hVerB, hShardsValid⟩
      obtain ⟨hPeB, _⟩ := bindingLeafWitness_primEqnEnv V0 hBindW
      have hPrimExt : ∀ X : Env .anon, EnvExt resB.2 X → ∀ p : PrimEnable, PrimEnableValidND p X :=
        fun X hExt p =>
          (primEnableValidND_of_bindingPrimEqnEnv hPeB (EnvExtThmBlind.of_envExt hExt) p).1
      obtain ⟨X_final, hDAG⟩ :=
        hClosed pB bindingBytes shards hMapEq hVP rtB stB dsB evB preB resB execs hBindW hF2Prep
      obtain ⟨hMBV0, hnpfB0, _, _, _⟩ :=
        runCertifiedKernelTrie_envModelTU_facts V0 hBindW.2.2.2.2.1
      obtain ⟨_, _, hSchedEx, _, hSeedsEx, _⟩ :=
        partitionMove1DAG_sound V0 hMBV0 hnpfB0 hPrimExt hDAG
      obtain ⟨_, hGetPrep⟩ := forall₂_getElem hF2Prep
      obtain ⟨hLenEC, hGetConst⟩ := forall₂_getElem hF2Const
      obtain ⟨hLenES, hGetSeeds⟩ := forall₂_getElem hF2Seeds
      refine Or.inr ⟨tblBytes, t, X_final,
        List.mem_append_left _ (hRoleInB bsB hrBsB), hTblHash,
        hSpec.ofBytes, hSpec.checked, hSpec.allBound, ?_, ?_⟩
      · intro s hs
        dsimp only [Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds] at hs
        obtain ⟨e, he, hse⟩ := List.mem_flatMap.mp hs
        obtain ⟨k, hkE, rfl⟩ := List.mem_iff_getElem.mp he
        have hkSh : k < shards.length := hLenEC ▸ hkE
        have hkEx : k < execs.length := hLenES ▸ hkE
        have hPrepK := hGetPrep k hkSh hkEx
        have hConstK := hGetConst k hkE hkSh
        have hAlignK := hGetSeeds k hkE hkEx s hse
        obtain ⟨hokK, _, _, hVerK⟩ := hShardsValid (shards[k]'hkSh) (List.getElem_mem hkSh)
        have hClaimBytesEq : (shards[k]'hkSh).claimBytes = (entries[k]'hkE).claimBytes := by
          have hGetMap := congrArg (fun l => l[k]?) hMapEq
          simp only [List.getElem?_map, List.getElem?_eq_getElem hkSh,
            List.getElem?_eq_getElem hkE, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hGetMap
          exact hGetMap.1
        rw [hClaimBytesEq] at hVerK
        exact seedStoredAt_of_seedStoredInEnv hAlignK.1 hSpec hokK hPrepK.2.1
          (fun raw hrc => hConstK (addr64OfAddress s) raw hrc)
          (fun raw c ms hrc hde hc =>
            hCidx (entries[k]'hkE) (shards[k]'hkSh).params s raw c ms
              (List.getElem_mem hkE) hokK hVerK hrc hde hc)
          (hSeedsEx ⟨k, hkEx⟩ (addr64OfAddress s) hAlignK.2)
      · intro W _
        have hMBW := runCertifiedKernelTrie_envModelTU_facts W hBindW.2.2.2.2.1
        exact (partitionScheduleFromMove1_envModelT W hMBW.1 hMBW.2.1 hSchedEx).2.2.1

/-- **Concrete `VSet.{u}` Move 1 `CompiledPartitionCoherence` Discharger (`compiledPartitionCoherence_move1_VSet`)**. -/
theorem compiledPartitionCoherence_move1_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{v})
    {Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {b : Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    (hbSize : b.hash.size = 64)
    (hToParams : LeafVerdictToVerifyParams Verdict b)
    (hRoleSpecBind : ∀ (tblBytes : ByteArray) (rtB : WRoleTable),
      Address.blake3Pure tblBytes = b →
      parseWRoleTableExact (byteListOfByteArray tblBytes) = some rtB →
      checkWRoleTable rtB = true →
      allRolesBoundB rtB = true →
      ∃ t, RoleTableRefinesSpec tblBytes rtB t)
    (hSeedsAlign : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry) (p : VerifyParams)
      (seeds : List Addr64),
      e ∈ entries →
      Ix.Cert.Aggr.ShardClaimSeeds e.claim V e.seeds →
      shardSeedsOf p e.claim = some seeds →
      ∀ s ∈ e.seeds, s.hash.size = 64 ∧ addr64OfAddress s ∈ seeds)
    (hCidx : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry) (p : VerifyParams)
      (s : Address) (raw : ByteList) (c : Ixon.Constant) (ms : Array Ixon.MutConst),
      e ∈ entries →
      ParamsByteListOk p →
      (let d := addr64OfAddress (Address.blake3Pure e.claimBytes)
       IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1) →
      p.index.readConst (addr64OfAddress s) = some raw →
      Ixon.deConstantExact (byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j)
    (hClosed : ∀ (pB : VerifyParams) (bindingBytes : ByteArray) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      VerifiedPartition pB bindingBytes b shards →
      PartitionMove1Closed pB b shards) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u} Verdict b assumed V entries := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{v} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact compiledPartitionCoherence_move1_of_partitionGlue.{v + 1, u} Ix.Kernel.VSet.{v}
    hbSize hToParams hRoleSpecBind hSeedsAlign hCidx hClosed

/-- **Wave 18 Move 1 `VSet.{u}` `no-False` Headline Corollary (`gluePartition_move1_VSet_no_False`)**:
eliminates `PartitionOrderedCoherent`, `CompositionalCompiledPartitionCoherence`, `SetTheory`,
`AssumedBatchCoherent.primValid`, `NoLateModel`, and validator-3/10 `NatOpGuardInv`! -/
theorem gluePartition_move1_VSet_no_False
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hClosed : PartitionMove1Closed pBind b shards) :
    ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes)) ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
      (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
      (X_final : Env .anon)
      (leafSts : Fin shards.length → LoadedEnv)
      (leafSeeds : Fin shards.length → List Addr64)
      (leafRess : Fin shards.length → FinalEnv .anon × Env .anon),
      BindingLeafWitness pBind b rtB stB dsB evB preB resB ∧
      (∃ bsB, pBind.index.readRole (addr64OfAddress b) = some bsB ∧
        b2m16PureAddr64 bsB = addr64OfAddress b ∧
        parseWRoleTableExact bsB = some rtB ∧
        checkWRoleTable rtB = true) ∧
      @Nonempty (@Ix.Kernel.Model .anon Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) X_final) ∧
      Ix.Kernel.Consistent X_final ∧
      (∀ c ∈ X_final.consts, c.toConstantVal.type = .const emptyName [] → False) ∧
      (shards ≠ [] → X_final.consts ≠ []) ∧
      ∀ (j : Fin shards.length),
        ShardPreparedAt rtB b (shards[j.1]'j.2) (leafSts j) (leafSeeds j) (leafRess j) ∧
        ∀ a ∈ leafSeeds j,
          ∃ lc raw pc,
            constTrieLookup (leafSts j).consts a = some lc ∧
            (shards[j.1]'j.2).params.index.readConst a = some raw ∧
            lc.c = pc.c ∧
            parseWConstantWithRefs raw = some pc ∧
            (((∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) →
              ∀ d0 p1,
                wSingletonToDeclPre rtB a lc.c
                  (hintOfTag lc.hintTag) (leafSts j).blobs = some (d0, p1) →
                (∀ cv val hint, d0 = .defnDecl cv val hint → cv.type ≠ .const falseName []) ∧
                (∀ cv val, d0 = .thmDecl cv val → cv.type ≠ .const falseName []) ∧
                (∀ cv val, d0 = .opaqueDecl cv val → keyIsCompilerTrustOpaqueFO cv.name = false →
                  cv.type ≠ .const falseName []) ∧
                (∀ cv, d0 = .axiomDecl cv →
                  keyIsCompilerTrustAxiomFO cv.name = false →
                  cv.name ≠ quotSoundName →
                  cv.name ≠ sorryAxName →
                  cv.type ≠ .const falseName [])) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  rcases gluePartition_move1_sound.{u + 1, u + 1} Ix.Kernel.VSet.{u} hPart hClosed with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, X_final, leafSts, leafSeeds, leafRess,
      hBindW, hRoleBytes, _, _, _, _, hUniv, hCons, hNoEmpty, hNe, _, _, _, hJ⟩
  · exact Or.inl hCol
  · refine Or.inr ⟨rtB, stB, dsB, evB, preB, resB, X_final, leafSts, leafSeeds, leafRess,
      hBindW, hRoleBytes, hUniv Ix.Kernel.VSet.{u}, hCons, hNoEmpty, hNe, fun j => ?_⟩
    obtain ⟨hPrepJ, hCov⟩ := hJ j
    refine ⟨hPrepJ, fun a ha => ?_⟩
    have hTied := (hCov a ha).2
    obtain ⟨lc, raw, pc, hlk, hrc, hc, hparse, _⟩ := (hCov a ha).2
    exact ⟨lc, raw, pc, hlk, hrc, hc, hparse, fun hSing d0 p1 hw =>
      seedSingletonByteTied_no_False hCons hTied hlk hSing hw⟩

/-! ### 8.4 Move 1 Positive Non-Vacuity & Strict-Generalization Controls -/

private def move1ProdKey : Key .anon := witnessKey1
private def move1ProdMkKey : Key .anon := witnessKey2
private def move1ProdOwnedTbl : ProjTable .anon :=
  { structName := move1ProdKey, levelParams := [0, 1], numParams := 2,
    ctor := move1ProdMkKey, numFields := 2, structSort := .max (.succ (.param 0)) (.succ (.param 1)),
    bodies := #[.bvar 2, .bvar 1], off := 1, guards := [.succ (.param 0), .succ (.param 1)] }
private def move1ProdAssumedTbl : ProjTable .anon :=
  { move1ProdOwnedTbl with guards := [.zero, .zero] }

/-- **Move 1 F44 Gap 1 Positive Control (`move1_prod_nonProp_coherence_witness`)**:
proves constructively that an assumed non-`Prop` `Prod` projection table carrying dummy
`guards = [.zero, .zero]` satisfies `CoherentAssumed` and `EnvExtCoherent` against an owned
`Prod` projection table carrying real `[.succ (.param 0), .succ (.param 1)]` guards, while
failing strict `EnvExtThmBlind`! -/
theorem move1_prod_nonProp_coherence_witness :
    let ciAssumed : ConstantInfo .anon := .projInfo move1ProdAssumedTbl
    let ciOwned : ConstantInfo .anon := .projInfo move1ProdOwnedTbl
    CoherentAssumed Env.empty ⟨[ciOwned]⟩ [ciAssumed] ∧
    EnvExtCoherent ⟨[ciAssumed]⟩ ⟨[ciOwned]⟩ ∧
    ¬ EnvExtThmBlind ⟨[ciAssumed]⟩ ⟨[ciOwned]⟩ := by
  intro ciAssumed ciOwned
  have hCoh1 : ConstCoherent ciAssumed ciOwned :=
    k2c_projInfo_nonProp_guards_coherent move1ProdOwnedTbl [.zero, .zero]
      [.succ (.param 0), .succ (.param 1)] (by decide)
  have hFindOwned : (⟨[ciOwned]⟩ : Env .anon).find? ciAssumed.name = some ciOwned := by
    have hName : ciOwned.name = ciAssumed.name := rfl
    unfold Env.find?
    simp only [List.find?_cons, hName, beq_self_eq_true]
  have hCoh : CoherentAssumed Env.empty ⟨[ciOwned]⟩ [ciAssumed] :=
    { coherent := fun ci hci => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci
        exact ⟨ciOwned, hFindOwned, hCoh1⟩
      tablesMatch := fun ci hci _ _ hEq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci; exact nomatch hEq
      noBackTable := fun _ _ _ _ _ hf => nomatch hf }
  have hExtCoh : EnvExtCoherent ⟨[ciAssumed]⟩ ⟨[ciOwned]⟩ := by
    have hInst : installIdempSpec Env.empty [ciAssumed] = ⟨[ciAssumed]⟩ := rfl
    rw [← hInst]
    exact installIdempSpec_preserves_envExtCoherent (EnvExtCoherent.of_envExt (envExt_empty _)) hCoh
  refine ⟨hCoh, hExtCoh, fun hTB => ?_⟩
  have hFindA : (⟨[ciAssumed]⟩ : Env .anon).eraseThmVals.find? (projTableName move1ProdKey) =
      some ciAssumed.eraseThmVal := by
    show (if (projTableName move1ProdKey == projTableName move1ProdKey) = true then
      some ciAssumed.eraseThmVal else none) = some ciAssumed.eraseThmVal
    rw [beq_self_eq_true]; rfl
  have hF := hTB.toEnvExt_eraseThmVals.find hFindA
  have hFindO : (⟨[ciOwned]⟩ : Env .anon).eraseThmVals.find? (projTableName move1ProdKey) =
      some ciOwned.eraseThmVal := by
    show (if (projTableName move1ProdKey == projTableName move1ProdKey) = true then
      some ciOwned.eraseThmVal else none) = some ciOwned.eraseThmVal
    rw [beq_self_eq_true]; rfl
  rw [hFindO] at hF
  have hEq : ciAssumed.eraseThmVal = ciOwned.eraseThmVal := (Option.some.inj hF).symm
  have hNe : ciAssumed.eraseThmVal ≠ ciOwned.eraseThmVal := by
    intro h0
    have hG := congrArg (fun ci => match ci with | .projInfo t => t.guards | _ => []) h0
    simp only [ciAssumed, ciOwned, ConstantInfo.eraseThmVal, move1ProdAssumedTbl, move1ProdOwnedTbl] at hG
    exact nomatch hG
  exact hNe hEq

private def move1BogusNatAddCi : ConstantInfo .anon :=
  .defnInfo ⟨natAddName, [], .sort .zero⟩ (.sort .zero) .opaque

/-- **Move 1 F55/F60 Strict Separation Control (`move1_validator3_assumed_natAdd_no_natOpGuard`)**:
proves constructively that under `PrimEnable.none` (validators `3`/`10`, `natAssumed = false`),
an assumed `Nat.add` batch WITHOUT `Nat` prerequisites satisfies `AssumedBatchCoherentMove1`
(while `advanceAssumedListFinal` clears `ctx'.natOps = false`), whereas legacy
`AssumedBatchCoherentGlued` FAILS (`¬ AssumedBatchCoherentGlued`)! -/
theorem move1_validator3_assumed_natAdd_no_natOpGuard :
    AssumedBatchCoherentMove1 Env.empty ⟨[move1BogusNatAddCi]⟩ PrimEnable.none [move1BogusNatAddCi] ∧
    ¬ AssumedBatchCoherentGlued Env.empty ⟨[move1BogusNatAddCi]⟩ [move1BogusNatAddCi] := by
  refine ⟨?_, ?_⟩
  · exact
      { coh :=
          { coherent := fun ci hci => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
              subst hci
              exact ⟨move1BogusNatAddCi, by decide, ConstCoherent.refl _⟩
            tablesMatch := fun ci hci _ _ hEq => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
              subst hci; exact nomatch hEq
            noBackTable := fun _ _ _ _ _ hf => nomatch hf }
        resolves := fun ci hci => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
          subst hci
          exact ⟨rfl, fun _ _ _ h => (by cases h; rfl), fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
        projHeads := fun ci hci _ hEq => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
          subst hci; exact nomatch hEq
        natOpsWhenAssumed := fun h => nomatch h }
  · intro hGlued
    have hGuard := hGlued.natOps move1BogusNatAddCi List.mem_cons_self
      (Or.inl (by simp [move1BogusNatAddCi, ConstantInfo.name, ConstantInfo.toConstantVal, natOpNames]))
      (by decide)
    exact absurd hGuard (by decide)

/-- **Move 1 2-Shard Constructive Positive Control (`partitionMove1_two_shard_VSet_witness`)**:
builds an explicit 2-shard `PartitionMove1DAG` (ZERO `NoLateModel`, ZERO `primValid`, ZERO manual
`added` or `hX1`!) and runs `partitionMove1DAG_sound` directly into `VSet.{u}` via `OmegaUniverses.{u}`! -/
theorem partitionMove1_two_shard_VSet_witness
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    ∃ (res1 res2 : FinalEnv .anon × Env .anon),
      PartitionMove1DAG default Env.empty
        [(witnessStDefn, [witnessAddr1], res1),
         (witnessStAssumedAndOwned, [witnessAddr4], res2)]
        ⟨[witnessCi4, witnessCi1]⟩ ∧
      EnvModelT Ix.Kernel.VSet.{u} .verified ⟨[witnessCi4, witnessCi1]⟩ ∧
      Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ ∧
      SeedStoredInEnv default b2m16PureAddr64 witnessStDefn ⟨[witnessCi4, witnessCi1]⟩ witnessAddr1 ∧
      SeedStoredInEnv default b2m16PureAddr64 witnessStAssumedAndOwned ⟨[witnessCi4, witnessCi1]⟩ witnessAddr4 := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  let ctx0_1 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
  let res1 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx0_1 1, ⟨[witnessCi1]⟩)
  let ctx0_2 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0
  let ctx1_2 := refreshFinalEnvCaps ctx0_2 1
  let res2 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx1_2 2, ⟨[witnessCi4, witnessCi1]⟩)
  have hchk1 : checkDeclTrieFinal claimKernelFuel true [] (ctx0_1, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps ctx0_1 1, 1, ⟨[witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness1 fk
  have hloop1 : checkDeclsTrieFinalLoop claimKernelFuel true [] (ctx0_1, 0, Env.empty) [witnessDecl1] =
      .ok (refreshFinalEnvCaps ctx0_1 1, 1, ⟨[witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk1]
  have hrun1 : runInterleavedWith false default b2m16PureAddr64 witnessStDefn = some res1 := by
    have hev : resolveEvEntries default b2m16PureAddr64 witnessStDefn
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith; dsimp only; rw [hev]; dsimp only
    rw [plan_witnessDefn]; dsimp only [execInterleavedFinalLoop]
    rw [hloop1]; rfl
  have hadv1 : advanceAssumedListFinal (ctx0_2, 0, Env.empty) [witnessCi1] =
      some (ctx1_2, 1, ⟨[witnessCi1]⟩) := rfl
  have hchk4 : checkDeclTrieFinal claimKernelFuel true [] (ctx1_2, 1, ⟨[witnessCi1]⟩) witnessDecl4 =
      .ok (refreshFinalEnvCaps ctx1_2 2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness4 fk
  have hloop4 : checkDeclsTrieFinalLoop claimKernelFuel true [] (ctx1_2, 1, ⟨[witnessCi1]⟩) [witnessDecl4] =
      .ok (refreshFinalEnvCaps ctx1_2 2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk4]
  have hrun2 : runInterleavedWith false default b2m16PureAddr64 witnessStAssumedAndOwned = some res2 := by
    have hev : resolveEvEntries default b2m16PureAddr64 witnessStAssumedAndOwned
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith; dsimp only; rw [hev]; dsimp only
    rw [plan_witnessAssumedAndOwned]
    unfold execInterleavedFinalLoop; dsimp only
    rw [hadv1]
    unfold execInterleavedFinalLoop; dsimp only
    rw [hloop4]; rfl
  have hFresh1 : OwnedDeclFreshMove1 Env.empty witnessDecl1 (addedSlice Env.empty ⟨[witnessCi1]⟩) := by
    refine ⟨(by unfold DeclFresh; rfl), fun _ _ h _ => (by cases h), fun c hc _ _ hInd => ?_⟩
    have hSl : addedSlice Env.empty ⟨[witnessCi1]⟩ = [witnessCi1] := rfl
    rw [hSl] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; cases hInd
  have hCov1 : StepsMove1Covered [] ctx0_1 0 Env.empty Env.empty
      [.owned [witnessDecl1] true] ⟨[witnessCi1]⟩ :=
    .owned hloop1 (.consFresh hchk1 hFresh1 (.nil _ _ _ _)) (.nil _ _ _ _)
  have hBatch1 : AssumedBatchCoherentMove1 Env.empty ⟨[witnessCi1]⟩ PrimEnable.none [witnessCi1] :=
    { coh :=
        { coherent := fun ci hci => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
            subst hci; exact ⟨witnessCi1, by decide, ConstCoherent.refl _⟩
          tablesMatch := fun ci hci _ _ hEq => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
            subst hci; exact nomatch hEq
          noBackTable := fun _ _ _ _ _ hf => nomatch hf }
      resolves := fun ci hci => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci
        exact ⟨rfl, fun _ _ _ h => (by cases h; rfl), fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
      projHeads := fun ci hci _ hEq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci; exact nomatch hEq
      natOpsWhenAssumed := fun h => nomatch h }
  have hFresh4 : OwnedDeclFreshMove1 ⟨[witnessCi1]⟩ witnessDecl4
      (addedSlice ⟨[witnessCi1]⟩ ⟨[witnessCi4, witnessCi1]⟩) := by
    refine ⟨(by unfold DeclFresh; rfl), fun _ _ h _ => (by cases h), fun c hc _ _ hInd => ?_⟩
    have hSl : addedSlice ⟨[witnessCi1]⟩ ⟨[witnessCi4, witnessCi1]⟩ = [witnessCi4] := rfl
    rw [hSl] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; cases hInd
  have hCov2 : StepsMove1Covered [] ctx0_2 0 Env.empty ⟨[witnessCi1]⟩
      [.assumed [witnessCi1], .owned [witnessDecl4] true] ⟨[witnessCi4, witnessCi1]⟩ :=
    .assumed hadv1 hBatch1 (.owned hloop4 (.consFresh hchk4 hFresh4 (.nil _ _ _ _)) (.nil _ _ _ _))
  have hStep1 : ShardMove1Step default witnessStDefn [witnessAddr1] res1 Env.empty ⟨[witnessCi1]⟩ :=
    .compositional false [witnessCi1] [.owned [witnessDecl1] true] plan_witnessDefn hrun1 rfl hCov1
  have hStep2 : ShardMove1Step default witnessStAssumedAndOwned [witnessAddr4] res2
      ⟨[witnessCi1]⟩ ⟨[witnessCi4, witnessCi1]⟩ :=
    .compositional false [witnessCi1, witnessCi4] [.assumed [witnessCi1], .owned [witnessDecl4] true]
      plan_witnessAssumedAndOwned hrun2 rfl hCov2
  have hDAG : PartitionMove1DAG default Env.empty
      [(witnessStDefn, [witnessAddr1], res1),
       (witnessStAssumedAndOwned, [witnessAddr4], res2)]
      ⟨[witnessCi4, witnessCi1]⟩ :=
    .cons hStep1 (.cons hStep2 (.nil _))
  -- Trivial `PrimEnableValidND` on `{Env.empty, [witnessCi1]}` (no roles!)
  have hPrimX : ∀ X : Env .anon, EnvExt Env.empty X → ∀ p : PrimEnable,
      (X = Env.empty ∨ X = ⟨[witnessCi1]⟩) → PrimEnableValidND p X := by
    intro X _ p hOr
    have hNoRole : ∀ r : Role, (X.eraseThmVals.find? (.role r)).isSome = false := by
      rcases hOr with rfl | rfl <;> (intro r; rfl)
    refine ⟨fun _ =>
      { intNeg := fun _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        intNatAbs := fun _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        intAdd := fun _ _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        intSub := fun _ _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        intMul := fun _ _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        intEdiv := fun _ _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        intEmod := fun _ _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        intPow := fun _ _ _ _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        intBmod := fun _ _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        intBdiv := fun _ _ _ hf => by rw [hNoRole] at hf; exact nomatch hf },
      fun _ =>
      { bitVecToNat := fun _ _ _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        bitVecUlt := fun _ _ _ _ _ hf => by rw [hNoRole] at hf; exact nomatch hf },
      fun _ =>
      { charUtf8Size := fun _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        strUtf8ByteSize := fun _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        strBack := fun _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        strToByteArrayEmpty := fun _ hf => by rw [hNoRole] at hf; exact nomatch hf
        strDecEqRefl := fun _ _ hf => by rw [hNoRole] at hf; exact nomatch hf
        strAppend := fun _ _ _ hf => by rw [hNoRole] at hf; exact nomatch hf }⟩
  obtain ⟨_, hM1, hnpf1, _, hS1, hL1, _⟩ :=
    shardMove1Step_advance Ix.Kernel.VSet.{u} (EnvModelTU.empty (V := Ix.Kernel.VSet.{u})) NoProjFnNames.empty
      (fun p => hPrimX Env.empty (EnvExt.refl _) p (Or.inl rfl)) hStep1
  obtain ⟨hX12, hM2, _, _, hS2, _, _⟩ :=
    shardMove1Step_advance Ix.Kernel.VSet.{u} hM1 hnpf1
      (fun p => hPrimX ⟨[witnessCi1]⟩ (envExt_empty _) p (Or.inr rfl)) hStep2
  have hM2T : EnvModelT Ix.Kernel.VSet.{u} .verified ⟨[witnessCi4, witnessCi1]⟩ := hM2.toT
  have hCons2 : Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ := by
    obtain ⟨⟨mp, _⟩, _⟩ := hM2T
    exact fun c hc hty => no_constant_of_False mp c hc hty
  exact ⟨res1, res2, hDAG, hM2T, hCons2,
    (hS1 witnessAddr1 List.mem_cons_self).weaken hX12,
    hS2 witnessAddr4 List.mem_cons_self⟩

end Move1PartitionDischarge


end IxCCAiur.IxVM.PartitionGlue
