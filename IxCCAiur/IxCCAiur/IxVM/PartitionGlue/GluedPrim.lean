import IxCCAiur.IxVM.PartitionGlue.Induction
import IxCCAiur.IxVM.PartitionGlue.Move1Base

/-! # PartitionGlue GluedPrim: Compositional Glued-Primitive Partition Gluing
(`IxCCAiur.IxVM.PartitionGlue.GluedPrim`)

Section 7 of `IxCCAiur.IxVM.PartitionGlue`:
eliminates `AssumedBatchCoherent.primValid` on partial compositional shard leaves by checking
`PrimEnableValidND` solely on the enclosing glued environment `X` (discharged unconditionally
from `BindingLeafWitness`). Compiles in parallel with `Move1` and `Move1Constructive`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IxCCAiur.IxVM.PartitionGlue

open Ix
open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.WireLift IxCCAiur.IxVM.ConditionalSound

universe w u
open Internal

/-! ## Section 7: Compositional Glued-Primitive Partition Gluing (Eliminating `AssumedBatchCoherent.primValid`)

Wires `IxCK.Kernel.Verify.CompositionalPrim` directly into `IxCCAiur.IxVM.PartitionGlue` so that
partial compositional shards running with enabled native primitives (`ctx.prim = primEnableAll` /
`primEnableForPlan ...`) NEVER require `PrimEnableValidND ctx.prim envLeaf` or
`AssumedBatchCoherent.primValid` on partial shard leaves — requiring `PrimEnableValidND` ONLY on
the enclosing glued environment `X` (discharged unconditionally for every `p : PrimEnable` from
`BindingLeafWitness` via `bindingLeafWitness_primEqnEnv` and
`Ix.Kernel.primEnableValidND_of_bindingPrimEqnEnv`).

Additive section only: preserves every existing definition and theorem in Sections 1–6 verbatim.
Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`. -/

section CompositionalGluedPrim

universe v

/-- Full native-primitive enablement (`int = true, bitVec = true, str = true`). -/
def primEnableAll : PrimEnable :=
  { int := true, bitVec := true, str := true }

/-! ### 7.1 `primValid`-Free `DeclKeptIn` & `checkDeclsTrieFinalLoop` Schedule Soundness -/

/-- **Glued-prim `DeclKeptIn` extraction (`checkDeclTrieFinal_keptIn_gluedPrim`)**:
generalizes `ConditionalSound.checkDeclTrieFinal_keptIn` using
`Ix.Kernel.checkDeclTrieFinal_step_rulesJNDIn` so that `PrimEnableValidND ctx.prim` is required
ONLY on the enclosing glued environment `X` (never on the partial leaf `env`). -/
theorem checkDeclTrieFinal_keptIn_gluedPrim
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {env env' X : Env .anon} {d : Declaration .anon}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit env) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx env) (hwf : EnvWF env)
    (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hext : EnvExtAssumed env X) (hSCX : StoreClosed X)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    DeclKeptIn env' d := by
  obtain ⟨_, _, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJNDIn hinv hwfT hag hnla hcaps hwf hrc hnop hext hSCX hprimX hcheck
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

/-- **Glued-prim declaration-list schedule construction (`checkDeclsTrieFinalLoop_leafSchedule_gluedPrim`)**:
generalizes `ConditionalSound.checkDeclsTrieFinalLoop_leafSchedule` via
`IxCK.Kernel.Verify.CompositionalPrim`: eliminates `PrimEnableValidND ctx.prim envLeaf` completely
and requires `PrimEnableValidND ctx.prim X` ONLY on the enclosing glued environment `X`,
propagating `PrimEnableValidND ctx'.prim X'`, `LeafScheduleGluedPrim`, and `DeclKeptIn` into both
`envLeaf'` and `X'`. -/
theorem checkDeclsTrieFinalLoop_leafSchedule_gluedPrim {V : Type w} [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ds : List (Declaration .anon)}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' X X' : Env .anon}
    (hglue : DeclsGlueFrom fuel pre ev ctx limit envLeaf X ds X')
    (hinv : FinalTrieInv ctx.trie)
    (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hnlaEnd : NoLateAux ctx.trie limit')
    (hcaps : FinalCapsMatch ctx envLeaf)
    (hS : StoreInv envLeaf)
    (hrc : RecCtorsResolved envLeaf)
    (hnop : NatOpGuardInv envLeaf)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hM : EnvModelTU V .verified X)
    (hnpf : NoProjFnNames X)
    (hx : EnvExtCoherent envLeaf X)
    (h : checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, envLeaf) ds = .ok (ctx', limit', envLeaf')) :
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' envLeaf' ∧
    FinalCapsMatch ctx' envLeaf' ∧
    StoreInv envLeaf' ∧
    RecCtorsResolved envLeaf' ∧
    NatOpGuardInv envLeaf' ∧
    PrimEnableValidND ctx'.prim X' ∧
    EnvExt X X' ∧
    EnvModelTU V .verified X' ∧
    NoProjFnNames X' ∧
    EnvExtCoherent envLeaf' X' ∧
    LeafScheduleGluedPrim envLeaf X envLeaf' X' ∧
    (∀ d ∈ ds, DeclKeptIn envLeaf' d ∧ DeclKeptIn X' d) := by
  induction hglue generalizing ctx' limit' envLeaf' with
  | nil ctx limit envLeaf X =>
    have ht := SilentM.ok.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : envLeaf = envLeaf' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, rfl, Nat.le_refl _, hag, hcaps, hS, hrc, hnop, hprimX,
      EnvExt.refl X, hM, hnpf, hx, .refl, fun _ hm => nomatch hm⟩
  | @consFresh ctx ctx1 limit limit1 envLeaf env1 X X1 X2 d rest hchk hnlm hfresh hfreshInd
      hfreshPt hX1 hrest ih =>
    simp only [checkDeclsTrieFinalLoop, hchk] at h
    obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hchk
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
    have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
    have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM.toT).wf
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, _, hstep1⟩ :=
      checkDeclTrieFinal_step_rulesJNDIn hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hnop1 : NatOpGuardInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hnop
      · exact declRunJ_rulesJNDIn_preserves_natOpGuardInv hnop hrun
    have hcompat : TwinEnvCompat envLeaf X :=
      twinEnvCompat_of_leaf_invariants hS.wf hrc hnlm
    obtain ⟨X₁, hXX₁, hx₁, hM₁, hnpf₁, hprimX₁, hrel₁⟩ :=
      partition_owned_step_envModelT_gluedPrim hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX
        hchk hx hcompat hfresh hfreshInd hfreshPt hnpf hM
    have hEqX : X1 = X₁ := by
      rcases hX1 with ⟨heL, rfl⟩ | ⟨a1, h1, rfl⟩
      · rcases hrel₁ with ⟨_, rfl⟩ | ⟨a2, h2, rfl⟩
        · rfl
        · have hl := congrArg (fun e : Env .anon => e.consts.length) (heL.symm.trans h2)
          simp only [List.length_append] at hl
          have hnil : a2 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
      · rcases hrel₁ with ⟨heL, rfl⟩ | ⟨a2, h2, rfl⟩
        · have hl := congrArg (fun e : Env .anon => e.consts.length) (heL.symm.trans h1)
          simp only [List.length_append] at hl
          have hnil : a1 = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil; rfl
        · have hc : a1 ++ envLeaf.consts = a2 ++ envLeaf.consts :=
            congrArg Env.consts (h1.symm.trans h2)
          have ha : a1 = a2 := list_append_cancel_right_pg hc
          subst ha; rfl
    have hXX1 : EnvExt X X1 := hEqX.symm ▸ hXX₁
    have hM1 : EnvModelTU V .verified X1 := hEqX.symm ▸ hM₁
    have hnpf1 : NoProjFnNames X1 := hEqX.symm ▸ hnpf₁
    have hx1 : EnvExtCoherent env1 X1 := hEqX.symm ▸ hx₁
    have hS1 : StoreInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hS
      · exact declRunJ_rulesJNDIn_preserves_storeInv hS (EnvModelT.storeInv hM1.toT) hx1 hrc1 hrun
    have hprimX1 : PrimEnableValidND ctx1.prim X1 := hp1.symm ▸ hEqX.symm ▸ hprimX₁
    have hlstep1 : LeafStepGluedPrim envLeaf X env1 X1 :=
      .owned hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX hchk
        hnlm hfresh hfreshInd hfreshPt hX1
    have hkept1 : DeclKeptIn env1 d :=
      checkDeclTrieFinal_keptIn_gluedPrim hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hX12, hM2, hnpf2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hnpf1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2,
      hS2, hrc2, hnop2, hprimX2, hXX1.trans hX12, hM2, hnpf2, hx2,
      LeafScheduleGluedPrim.trans (.step .refl hlstep1) hsched2, ?_⟩
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hmem
    · have hkEnd : DeclKeptIn envLeaf' d' :=
        hkept1.mono_find (fun hf => envAgree_mono_find hag1 (ht1 ▸ hag2) hle2 hf)
      exact ⟨hkEnd, hkEnd.to_glued_coherent hx2⟩
    · exact hkeptRest d' hmem
  | @consIdemp ctx ctx1 limit limit1 envLeaf env1 X X2 d rest added hchk hadded hcoh hrest ih =>
    simp only [checkDeclsTrieFinalLoop, hchk] at h
    obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hchk
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
    have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
    have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM.toT).wf
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, _, hstep1⟩ :=
      checkDeclTrieFinal_step_rulesJNDIn hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hnop1 : NatOpGuardInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hnop
      · exact declRunJ_rulesJNDIn_preserves_natOpGuardInv hnop hrun
    have hlstep1 : LeafStepGluedPrim envLeaf X env1 X :=
      .ownedIdemp hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX hchk hadded hcoh
    obtain ⟨hXX1, hM1, hnpf1, hx1⟩ := leafStepGluedPrim_envModelT hlstep1 hnpf hM hx
    have hS1 : StoreInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hS
      · exact declRunJ_rulesJNDIn_preserves_storeInv hS (EnvModelT.storeInv hM1.toT) hx1 hrc1 hrun
    have hprimX1 : PrimEnableValidND ctx1.prim X := hp1.symm ▸ hprimX
    have hkept1 : DeclKeptIn env1 d :=
      checkDeclTrieFinal_keptIn_gluedPrim hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hX12, hM2, hnpf2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hnpf1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2,
      hS2, hrc2, hnop2, hprimX2, hXX1.trans hX12, hM2, hnpf2, hx2,
      LeafScheduleGluedPrim.trans (.step .refl hlstep1) hsched2, ?_⟩
    intro d' hd'
    rcases List.mem_cons.mp hd' with rfl | hmem
    · have hkEnd : DeclKeptIn envLeaf' d' :=
        hkept1.mono_find (fun hf => envAgree_mono_find hag1 (ht1 ▸ hag2) hle2 hf)
      exact ⟨hkEnd, hkEnd.to_glued_coherent hx2⟩
    · exact hkeptRest d' hmem

/-! ### 7.2 `primValid`-Free `InterleavedStepsGlueCompositional` & Per-Leaf Soundness -/

/-- **`primValid`-free execution-coupled interleaved-step gluing relation (`InterleavedStepsGlueCompositional`)**:
exact compositional analogue of `ConditionalSound.InterleavedStepsGlue` whose `.assumed` step
requires ONLY `AssumedBatchCoherentGlued envLeaf X cis` — completely eliminating
`AssumedBatchCoherent.primValid` on every partial shard leaf! -/
inductive InterleavedStepsGlueCompositional (ev : Evidences .anon) :
    FinalEnv .anon → Nat → Env .anon → Env .anon → List InterleavedStep → Env .anon → Prop where
  | nil (ctx : FinalEnv .anon) (limit : Nat) (envLeaf X : Env .anon) :
      InterleavedStepsGlueCompositional ev ctx limit envLeaf X [] X
  | assumed {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
      {envLeaf env1 X X2 : Env .anon}
      {cis : List (ConstantInfo .anon)} {rest : List InterleavedStep}
      (hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis = some (ctx1, limit1, env1))
      (hbatch : AssumedBatchCoherentGlued envLeaf X cis)
      (hrest : InterleavedStepsGlueCompositional ev ctx1 limit1 env1 X rest X2) :
      InterleavedStepsGlueCompositional ev ctx limit envLeaf X (.assumed cis :: rest) X2
  | owned {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
      {envLeaf env1 X X1 X2 : Env .anon}
      {ds : List (Declaration .anon)} {effPre : Bool} {rest : List InterleavedStep}
      (hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, envLeaf) ds =
        .ok (ctx1, limit1, env1))
      (hglue : DeclsGlueFrom claimKernelFuel effPre ev ctx limit envLeaf X ds X1)
      (hrest : InterleavedStepsGlueCompositional ev ctx1 limit1 env1 X1 rest X2) :
      InterleavedStepsGlueCompositional ev ctx limit envLeaf X (.owned ds effPre :: rest) X2

/-- Every legacy `InterleavedStepsGlue` weakens to `InterleavedStepsGlueCompositional`
by forgetting `AssumedBatchCoherent.primValid`. -/
theorem interleavedStepsGlue_toCompositional {ev : Evidences .anon}
    {ctx : FinalEnv .anon} {limit : Nat} {envLeaf X X' : Env .anon}
    {steps : List InterleavedStep}
    (h : InterleavedStepsGlue ev ctx limit envLeaf X steps X') :
    InterleavedStepsGlueCompositional ev ctx limit envLeaf X steps X' := by
  induction h with
  | nil ctx limit envLeaf X => exact .nil ctx limit envLeaf X
  | assumed hadv hbatch _ ih =>
    exact .assumed hadv ⟨hbatch.coh, hbatch.resolves, hbatch.projHeads, hbatch.natOps⟩ ih
  | owned hchk hglue _ ih =>
    exact .owned hchk hglue ih

/-- **`primValid`-free compositional leaf contract (`InterleavedLeafCoherentCompositional`)**:
glues a partial compositional leaf onto `X₀` via `InterleavedStepsGlueCompositional` with ZERO
`AssumedBatchCoherent.primValid` obligation on the leaf. -/
def InterleavedLeafCoherentCompositional (rt : WRoleTable) (hashWordsFn : ByteList → Addr64)
    (st : LoadedEnv) (X₀ : Env .anon) (prim : PrimEnable) : Prop :=
  ∀ planned steps,
    planInterleavedLoop rt hashWordsFn st (resolveEvEntries rt hashWordsFn st rt.evidence).2
      .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := prim.natAssumed } [] st.order =
      some (planned, steps) →
    ∃ X',
      InterleavedStepsGlueCompositional (resolveEvEntries rt hashWordsFn st rt.evidence).1
        (mkFinalEnvWithPrim prim (mkFinalTrie planned) 0) 0 Env.empty X₀ steps X'

/-- **`primValid`-free core interleaved executor soundness (`execInterleavedFinalLoop_leafSchedule_gluedPrim`)**:
works for arbitrary native primitive configuration `ctx.prim` (including `primEnableAll` /
validators `4`/`11`) requiring `PrimEnableValidND ctx.prim X` ONLY on the enclosing glued
environment `X` — NEVER on the partial shard leaf `envLeaf`! -/
theorem execInterleavedFinalLoop_leafSchedule_gluedPrim {V : Type w} [SetTheory V]
    {ev : Evidences .anon} {steps : List InterleavedStep}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' X X' : Env .anon}
    (hglue : InterleavedStepsGlueCompositional ev ctx limit envLeaf X steps X')
    (hinv : FinalTrieInv ctx.trie)
    (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hnlaEnd : NoLateAux ctx.trie limit')
    (hcaps : FinalCapsMatch ctx envLeaf)
    (hS : StoreInv envLeaf)
    (hrc : RecCtorsResolved envLeaf)
    (hnop : NatOpGuardInv envLeaf)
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
    LeafScheduleGluedPrim envLeaf X envLeaf' X' ∧
    (∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
      ∀ d ∈ ds, DeclKeptIn envLeaf' d ∧ DeclKeptIn X' d) := by
  induction hglue generalizing ctx' limit' envLeaf' with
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
    unfold execInterleavedFinalLoop at h
    dsimp only at h
    rw [hadv] at h
    obtain ⟨ht1, hle1, hag1, hcaps1, hrc1, henv1, _⟩ :=
      advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
    have hp1 : ctx1.prim = ctx.prim := advanceAssumedListFinal_prim hadv
    have hx1 : EnvExtCoherent env1 X :=
      henv1 ▸ installIdempSpec_preserves_envExtCoherent hx hbatch.coh
    have hS1 : StoreInv env1 :=
      henv1 ▸ storeInv_installIdempSpec_of_coherent hS (EnvModelT.storeInv hM.toT) hx hbatch.coh
        (henv1 ▸ hrc1) hbatch.resolves hbatch.projHeads
    have hnop1 : NatOpGuardInv env1 :=
      henv1 ▸ natOpGuardInv_installIdempSpec hnop hbatch.natOps
    have hprimX1 : PrimEnableValidND ctx1.prim X := hp1.symm ▸ hprimX
    have hlstep1 : LeafStepGluedPrim envLeaf X env1 X :=
      .assumed hinv hag hcaps hrc hadv hbatch.coh
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hnpf2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM hnpf hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
      hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hnpf2, hx2,
      LeafScheduleGluedPrim.trans (.step .refl hlstep1) hsched2, ?_⟩
    intro ds0 eff0 hm
    rcases List.mem_cons.mp hm with hEq | hmem
    · cases hEq
    · exact hkeptRest ds0 eff0 hmem
  | @owned ctx ctx1 limit limit1 envLeaf env1 X X1 X2 ds effPre rest hchk hdsGlue hrest ih =>
    unfold execInterleavedFinalLoop at h
    dsimp only at h
    rw [hchk] at h
    obtain ⟨ht1, _, _⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
    have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
    have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
    obtain ⟨_, _, hnlaRest⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 h
    have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
    have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hS1, hrc1, hnop1, hprimX1, hXX1, hM1, hnpf1, hx1, hsched1, hkept1⟩ :=
      checkDeclsTrieFinalLoop_leafSchedule_gluedPrim hdsGlue hinv hwfT hag hnlaLim1 hcaps
        hS hrc hnop hprimX hM hnpf hx hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hnpf2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hnpf1 hx1 h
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

/-! ### 7.3 `PartitionScheduleFromGluedPrim`, `ShardExecChainCompositional`, & Compositional Coherence Predicate -/

/-- Multi-leaf partition schedule over `Ix.Kernel.PartitionStepGluedPrim` (from
`IxCK.Kernel.Verify.CompositionalPrim`) starting from a certified base environment `X₀`
(e.g., `resB.2`). Universe-free and requiring ZERO `PrimEnableValidND` on partial leaf
environments — `PrimEnableValidND` is checked ONLY on the enclosing glued environment `X`. -/
inductive PartitionScheduleFromGluedPrim (n : Nat) (X₀ : Env .anon) :
    (Fin n → Env .anon) → Env .anon → Prop where
  | empty : PartitionScheduleFromGluedPrim n X₀ (fun _ => Env.empty) X₀
  | step {leafEnvs leafEnvs' : Fin n → Env .anon} {X X' : Env .anon} :
      PartitionScheduleFromGluedPrim n X₀ leafEnvs X →
      PartitionStepGluedPrim n leafEnvs X leafEnvs' X' →
      PartitionScheduleFromGluedPrim n X₀ leafEnvs' X'

/-- Lift any single-leaf glued-prim schedule `LeafScheduleGluedPrim (leafEnvs k) X envLeaf' X'`
at slot `k` onto `PartitionScheduleFromGluedPrim n X₀ leafEnvs X`. -/
theorem LeafScheduleGluedPrim.liftToPartitionFrom {n : Nat} {X₀ : Env .anon} (k : Fin n)
    {leafEnvs : Fin n → Env .anon} {X envLeaf' X' : Env .anon}
    (hpart : PartitionScheduleFromGluedPrim n X₀ leafEnvs X)
    (hleaf : LeafScheduleGluedPrim (leafEnvs k) X envLeaf' X') :
    PartitionScheduleFromGluedPrim n X₀ (fun j => if j = k then envLeaf' else leafEnvs j) X' := by
  induction hleaf with
  | refl =>
    have hfun : (fun j => if j = k then leafEnvs k else leafEnvs j) = leafEnvs := by
      funext j
      by_cases hjk : j = k <;> simp [hjk]
    rw [hfun]
    exact hpart
  | @step e1 X1 e2 X2 _ hstep ih =>
    have hstepAt : LeafStepGluedPrim ((fun j => if j = k then e1 else leafEnvs j) k) X1 e2 X2 := by
      simpa only [↓reduceIte] using hstep
    have hnext := PartitionScheduleFromGluedPrim.step ih (PartitionStepGluedPrim.ofLeaf k hstepAt)
    have hfun : (fun j => if j = k then e2 else if j = k then e1 else leafEnvs j) =
        (fun j => if j = k then e2 else leafEnvs j) := by
      funext j
      by_cases hjk : j = k <;> simp [hjk]
    rw [hfun] at hnext
    exact hnext

/-- **Universe-polymorphic soundness of `PartitionScheduleFromGluedPrim`**:
given `EnvModelT W .verified X₀` in ANY set theory `W : Type u`, a completed
`PartitionScheduleFromGluedPrim n X₀ leafEnvs X` yields `EnvModelT W .verified X`,
`∀ j, EnvExtThmBlind (leafEnvs j) X`, `Nonempty (Ix.Kernel.Model W X)`,
`Ix.Kernel.Consistent X` (no `False`), and no `Empty`. -/
theorem partitionScheduleFromGluedPrim_envModelT (W : Type u) [SetTheory W] {n : Nat}
    {X₀ : Env .anon} {leafEnvs : Fin n → Env .anon} {X : Env .anon}
    (hM0 : EnvModelTU W .verified X₀)
    (hnpf0 : NoProjFnNames X₀)
    (hsched : PartitionScheduleFromGluedPrim n X₀ leafEnvs X) :
    EnvModelT W .verified X ∧
    (∀ j : Fin n, EnvExtCoherent (leafEnvs j) X) ∧
    Nonempty (Ix.Kernel.Model W X) ∧
    Ix.Kernel.Consistent X ∧
    (∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False) := by
  have hcore : EnvModelTU W .verified X ∧ NoProjFnNames X ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X := by
    induction hsched with
    | empty => exact ⟨hM0, hnpf0, fun _ => EnvExtCoherent.of_envExt (envExt_empty X₀)⟩
    | step _ hstep ih => exact partitionStepGluedPrim_envModelTU hstep ih.2.1 ih.1 ih.2.2
  obtain ⟨hM, _, hExt⟩ := hcore
  have hMT : EnvModelT W .verified X := hM.toT
  have hM' := hMT
  obtain ⟨⟨mp, _⟩, _⟩ := hM'
  refine ⟨hMT, hExt, ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩,
    fun c hc hty => no_constant_of_False mp c hc hty,
    fun c hc hty => no_constant_of_Empty mp c hc hty⟩

/-- **Constant-origin provenance along `PartitionScheduleFromGluedPrim`**:
assumed and idempotent steps never modify `X`, so every constant `c ∈ X_final.consts` originates
either in `X₀.consts` or in a freshly checked `checkDeclTrieFinal` owned step. -/
theorem partitionScheduleFromGluedPrim_const_origin {n : Nat} {X₀ X_final : Env .anon}
    {leafEnvs : Fin n → Env .anon}
    (hSched : PartitionScheduleFromGluedPrim n X₀ leafEnvs X_final) :
    ∀ c ∈ X_final.consts,
      c ∈ X₀.consts ∨
      ∃ (fuel : Nat) (pre : Bool) (ev : Evidences .anon)
        (ctx ctx' : FinalEnv .anon) (limit limit' : Nat)
        (envLeaf envLeaf' : Env .anon) (d : Declaration .anon)
        (added : List (ConstantInfo .anon)),
        checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf') ∧
        envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧
        c ∈ added := by
  induction hSched with
  | empty => intro c hc; exact Or.inl hc
  | @step _ _ _ _ _ hst ih =>
    intro c hc
    cases hst with
    | ofLeaf _ hleaf =>
      cases hleaf with
      | assumed _ _ _ _ _ _ => exact ih c hc
      | ownedIdemp _ _ _ _ _ _ _ _ _ _ _ _ => exact ih c hc
      | owned _ _ _ _ _ _ _ _ _ hcheck _ _ _ _ hXeq =>
        rcases hXeq with ⟨_, rfl⟩ | ⟨added, hEnvEq, hX'Eq⟩
        · exact ih c hc
        · rw [hX'Eq] at hc
          rcases List.mem_append.mp hc with hInAdd | hInPrev
          · exact Or.inr ⟨_, _, _, _, _, _, _, _, _, _, added, hcheck, hEnvEq, hInAdd⟩
          · exact ih c hInPrev

/-- **`primValid`-free single-shard execution-coupled gluing witness (`ShardGluesFromCompositional`)**:
exact compositional analogue of `ShardGluesFrom` using `InterleavedStepsGlueCompositional`
(`AssumedBatchCoherentGlued` — ZERO `AssumedBatchCoherent.primValid`!). -/
inductive ShardGluesFromCompositional (rt : WRoleTable) (st : LoadedEnv) (seeds : List Addr64)
    (res : FinalEnv .anon × Env .anon) (X X' : Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (planned : List (ConstantInfo .anon))
      (hbuild : buildDeclsFromLoaded rt b2m16PureAddr64 st = some (ds, ev, preOk))
      (hplan : planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds = some planned)
      (hrun : runCertifiedKernelTrie preOk ev ds = some res)
      (hseeds : seedsStored rt b2m16PureAddr64 st res.1.trie seeds = true)
      (hglue : DeclsGlueFrom claimKernelFuel preOk ev (mkFinalEnv (mkFinalTrie planned) 0)
        0 Env.empty X ds X') :
      ShardGluesFromCompositional rt st seeds res X X'
  | compositional (allowNativePrims : Bool)
      (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep)
      (hplan : planInterleavedLoop rt b2m16PureAddr64 st
        (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps))
      (hrun : runInterleavedWith allowNativePrims rt b2m16PureAddr64 st = some res)
      (hseeds : seedsStored rt b2m16PureAddr64 st res.1.trie seeds = true)
      (hglue : InterleavedStepsGlueCompositional
        (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1
        (mkFinalEnvWithPrim
          (match allowNativePrims with
           | true => primEnableForPlan (mkFinalTrie planned) steps
           | false => PrimEnable.none)
          (mkFinalTrie planned) 0)
        0 Env.empty X steps X') :
      ShardGluesFromCompositional rt st seeds res X X'

/-- Every legacy `ShardGluesFrom` weakens to `ShardGluesFromCompositional`. -/
theorem ShardGluesFrom.toCompositional {rt : WRoleTable} {st : LoadedEnv}
    {seeds : List Addr64} {res : FinalEnv .anon × Env .anon} {X X' : Env .anon}
    (h : ShardGluesFrom rt st seeds res X X') :
    ShardGluesFromCompositional rt st seeds res X X' := by
  cases h with
  | selfContained ds ev preOk planned hbuild hplan hrun hseeds hglue =>
    exact .selfContained ds ev preOk planned hbuild hplan hrun hseeds hglue
  | compositional allowNativePrims planned steps hplan hrun hseeds hglue =>
    exact .compositional allowNativePrims planned steps hplan hrun hseeds
      (interleavedStepsGlue_toCompositional hglue)

/-- **`primValid`-free single-shard execution-coupled advance (`shardGluesFromCompositional_advance`)**:
advances `X` to `X'` via `ShardGluesFromCompositional`, requiring `PrimEnableValidND` ONLY on the
enclosing glued environment `X` (never on partial shard leaves!). -/
theorem shardGluesFromCompositional_advance (V : Type w) [SetTheory V]
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List Addr64}
    {res : FinalEnv .anon × Env .anon} {X X' : Env .anon}
    (hM : EnvModelTU V .verified X)
    (hnpf : NoProjFnNames X)
    (hPrimX : ∀ p : PrimEnable, PrimEnableValidND p X)
    (hGlue : ShardGluesFromCompositional rt st seeds res X X') :
    EnvExt X X' ∧
    EnvModelTU V .verified X' ∧
    NoProjFnNames X' ∧
    EnvExtCoherent res.2 X' ∧
    (∀ a ∈ seeds, SeedStoredInEnv rt b2m16PureAddr64 st X' a) ∧
    LeafScheduleGluedPrim Env.empty X res.2 X' ∧
    ShardDeclKeptIn rt st X' := by
  cases hGlue with
  | selfContained ds ev preOk planned hbuild hplan hrun hseeds hglue =>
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
          obtain ⟨ht', _, _, hag', _, _, _, _, _, hXX', hM', hnpf', hx', hsched, hkept⟩ :=
            checkDeclsTrieFinalLoop_leafSchedule_gluedPrim hglue hinv hwfT hag0 hnlaEnd hcaps0
              StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
              (hPrimX PrimEnable.none) hM hnpf (EnvExtCoherent.of_envExt (envExt_empty X)) hl
          have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
            rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
          exact ⟨hXX', hM', hnpf', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
            .selfContained ds ev preOk hbuild (fun d hd => (hkept d hd).2)⟩
        · simp only [hlim] at hchk; exact nomatch hchk
  | compositional allowNativePrims planned steps hplan hrun hseeds hglue =>
    unfold runInterleavedWith at hrun
    dsimp only at hrun
    rw [hplan] at hrun; dsimp only at hrun
    let p : PrimEnable := match allowNativePrims with
      | true => primEnableForPlan (mkFinalTrie planned) steps
      | false => PrimEnable.none
    have hglue' : InterleavedStepsGlueCompositional
        (resolveEvEntries rt b2m16PureAddr64 st rt.evidence).1
        (mkFinalEnvWithPrim p (mkFinalTrie planned) 0)
        0 Env.empty X steps X' := by
      cases allowNativePrims <;> exact hglue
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
          execInterleavedFinalLoop_leafSchedule_gluedPrim hglue' hinv hwfT hag0 hnlaEnd hcaps0
            StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
            (hPrimX p) hM hnpf (EnvExtCoherent.of_envExt (envExt_empty X)) hexec
        have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
          rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
        exact ⟨hXX', hM', hnpf', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
          .compositional allowNativePrims planned steps hplan (fun ds effPre hs d hd => (hkept ds effPre hs d hd).2)⟩

/-- **`primValid`-free multi-shard execution-coupled chain (`ShardExecChainCompositional`)**:
inductively threads `ShardGluesFromCompositional` across `X₀ → X₁ → ... → X_fin` with ZERO
`AssumedBatchCoherent.primValid` on any shard leaf. Universe-free! -/
inductive ShardExecChainCompositional (rtB : WRoleTable) :
    Env .anon → List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon)) →
    Env .anon → Prop where
  | nil (X : Env .anon) : ShardExecChainCompositional rtB X [] X
  | cons {X X1 Xfin : Env .anon}
      {st : LoadedEnv} {seeds : List Addr64} {res : FinalEnv .anon × Env .anon}
      {rest : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
      (hstep : ShardGluesFromCompositional rtB st seeds res X X1)
      (hrest : ShardExecChainCompositional rtB X1 rest Xfin) :
      ShardExecChainCompositional rtB X ((st, seeds, res) :: rest) Xfin

/-- Every legacy `ShardExecChain` weakens to `ShardExecChainCompositional`. -/
theorem ShardExecChain.toCompositional {rtB : WRoleTable} {X₀ Xfin : Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    (h : ShardExecChain rtB X₀ execs Xfin) :
    ShardExecChainCompositional rtB X₀ execs Xfin := by
  induction h with
  | nil X => exact .nil X
  | cons hstep _ ih => exact .cons hstep.toCompositional ih

/-- **Soundness of `ShardExecChainCompositional` (`shardExecChainCompositional_sound`)**:
requires `PrimEnableValidND` ONLY on enclosing glued extensions of `X₀`
(`hPrimExt : ∀ X, EnvExt X₀ X → ∀ p : PrimEnable, PrimEnableValidND p X`) — NEVER on any partial
shard leaf — and produces `EnvExt X₀ Xfin`, `EnvModelT V .verified Xfin`,
`PartitionScheduleFromGluedPrim`, per-shard `EnvExtThmBlind`, per-shard `SeedStoredInEnv`, AND
per-shard `ShardDeclKeptIn`! -/
theorem shardExecChainCompositional_sound (V : Type w) [SetTheory V] {rtB : WRoleTable}
    {X₀ Xfin : Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    (hM0 : EnvModelTU V .verified X₀)
    (hnpf0 : NoProjFnNames X₀)
    (hPrimExt : ∀ X, EnvExt X₀ X → ∀ p : PrimEnable, PrimEnableValidND p X)
    (hChain : ShardExecChainCompositional rtB X₀ execs Xfin) :
    EnvExt X₀ Xfin ∧
    EnvModelT V .verified Xfin ∧
    PartitionScheduleFromGluedPrim execs.length X₀ (fun j => (execs[j.1]'j.2).2.2.2) Xfin ∧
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
      PartitionScheduleFromGluedPrim (n + 1) X₀' (consEnv e0 (fun _ => Env.empty)) X₁' →
      PartitionScheduleFromGluedPrim n X₁' tailEnvs X₂' →
      PartitionScheduleFromGluedPrim (n + 1) X₀' (consEnv e0 tailEnvs) X₂' := by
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
        have hleaf' : LeafStepGluedPrim (consEnv e0 l1 ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) Xa envLeaf' Xb :=
          hleaf
        have hst' := PartitionStepGluedPrim.ofLeaf (n := n + 1) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
          (leafEnvs := consEnv e0 l1) hleaf'
        rw [hFun l1 k envLeaf'] at hst'
        exact PartitionScheduleFromGluedPrim.step ih hst'
  have hMain : ∀ {X₀ Xfin : Env .anon}
      {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))},
      EnvModelTU V .verified X₀ → NoProjFnNames X₀ →
      (∀ X, EnvExt X₀ X → ∀ p : PrimEnable, PrimEnableValidND p X) →
      ShardExecChainCompositional rtB X₀ execs Xfin →
      EnvExt X₀ Xfin ∧
      EnvModelTU V .verified Xfin ∧
      NoProjFnNames Xfin ∧
      PartitionScheduleFromGluedPrim execs.length X₀ (fun j => (execs[j.1]'j.2).2.2.2) Xfin ∧
      (∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin) ∧
      (∀ j : Fin execs.length, ∀ a ∈ (execs[j.1]'j.2).2.1,
        SeedStoredInEnv rtB b2m16PureAddr64 (execs[j.1]'j.2).1 Xfin a) ∧
      (∀ j : Fin execs.length, ShardDeclKeptIn rtB (execs[j.1]'j.2).1 Xfin) := by
    intro X₀ Xfin execs hM0 hnpf0 hPrimExt hChain
    induction hChain with
    | nil X =>
      have hFun : (fun j : Fin ([] : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))).length =>
          (([] : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon)))[j.1]'j.2).2.2.2) =
          (fun _ => Env.empty) := by
        funext j; exact Fin.elim0 j
      rw [hFun]
      exact ⟨EnvExt.refl X, hM0, hnpf0, .empty, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | @cons X X1 Xfin st seeds res rest hstep hrest ih =>
      obtain ⟨hXX1, hM1, hnpf1, hx1, hSeeds1, hLeaf1, hKept1⟩ :=
        shardGluesFromCompositional_advance V hM0 hnpf0 (hPrimExt X (EnvExt.refl X)) hstep
      obtain ⟨hX1Fin, hMFin, hnpfFin, hTailSched, hTailExt, hTailSeeds, hTailKept⟩ :=
        ih hM1 hnpf1 (fun Y hExt1 => hPrimExt Y (hXX1.trans hExt1))
      have hHead0 : PartitionScheduleFromGluedPrim (rest.length + 1) X
          (fun j : Fin (rest.length + 1) =>
            if j = ⟨0, Nat.zero_lt_succ _⟩ then res.2 else Env.empty) X1 :=
        LeafScheduleGluedPrim.liftToPartitionFrom ⟨0, Nat.zero_lt_succ _⟩
          PartitionScheduleFromGluedPrim.empty hLeaf1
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
  obtain ⟨hExt, hM, _, hSched, hCoh, hSeeds, hKept⟩ := hMain hM0 hnpf0 hPrimExt hChain
  exact ⟨hExt, hM.toT, hSched, hCoh, hSeeds, hKept⟩

/-- **Compositional compiled-partition coherence predicate (`PartitionOrderedCoherentCompositional`)**:
universe-free, execution-coupled ordered partition coherence requiring ONLY
`AssumedBatchCoherentGlued` on every partial shard leaf — **ZERO `AssumedBatchCoherent.primValid`**!
`PrimEnableValidND` is required ONLY on the enclosing full glued environment `X` (where it is
discharged automatically for every `p : PrimEnable` from `BindingLeafWitness` via
`bindingLeafWitness_primEqnEnv` and `Ix.Kernel.primEnableValidND_of_bindingPrimEqnEnv`). -/
def PartitionOrderedCoherentCompositional
    (pBind : VerifyParams) (b : Address) (shards : List ShardLeafInput) : Prop :=
  ∀ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
    (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
    (execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))),
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    ∃ X_fin, ShardExecChainCompositional rtB resB.2 execs X_fin

/-- Every legacy `PartitionOrderedCoherent V` implies `PartitionOrderedCoherentCompositional`. -/
theorem PartitionOrderedCoherent.toCompositional {V : Type w} [SetTheory V]
    {pBind : VerifyParams} {b : Address} {shards : List ShardLeafInput}
    (h : PartitionOrderedCoherent V pBind b shards) :
    PartitionOrderedCoherentCompositional pBind b shards := by
  intro rtB stB dsB evB preB resB execs hBindW hF2
  obtain ⟨X_fin, hChain⟩ := h rtB stB dsB evB preB resB execs hBindW hF2
  exact ⟨X_fin, hChain.toCompositional⟩

/-- **Explicit enclosing-environment compositional coherence predicate (`CompositionalCompiledPartitionCoherence`)**:
makes explicit that `PrimEnableValidND` is required ONLY on the enclosing glued environment
extensions `X` of `resB.2` (NEVER on partial shard leaves!), while shards glue via
`ShardExecChainCompositional` (`AssumedBatchCoherentGlued`, zero `primValid`). -/
def CompositionalCompiledPartitionCoherence
    (pBind : VerifyParams) (b : Address) (shards : List ShardLeafInput) : Prop :=
  ∀ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
    (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
    (execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))),
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    (∀ X : Env .anon, EnvExt resB.2 X → ∀ p : PrimEnable, PrimEnableValidND p X) →
    ∃ X_fin, ShardExecChainCompositional rtB resB.2 execs X_fin

theorem PartitionOrderedCoherentCompositional.toExplicit
    {pBind : VerifyParams} {b : Address} {shards : List ShardLeafInput}
    (h : PartitionOrderedCoherentCompositional pBind b shards) :
    CompositionalCompiledPartitionCoherence pBind b shards :=
  fun rtB stB dsB evB preB resB execs hBindW hF2 _ => h rtB stB dsB evB preB resB execs hBindW hF2

/-! ### 7.4 `primValid`-Free Headline Gluing, `CompiledPartitionCoherence`, & `VSet.{u}` `no-False` Theorems -/

/-- **Headline `primValid`-Free Compositional Sharded Gluing Theorem (`gluePartition_compositional_sound`)**:
Eliminates `AssumedBatchCoherent.primValid` completely using `IxCK.Kernel.Verify.CompositionalPrim`!
From a `VerifiedPartition` and `CompositionalCompiledPartitionCoherence` (which requires ONLY
`AssumedBatchCoherentGlued` on partial leaves and checks `PrimEnableValidND` ONLY on the enclosing
glued environment `X`, discharged automatically from `BindingLeafWitness` via
`Ix.Kernel.primEnableValidND_of_bindingPrimEqnEnv`), proves EITHER a strictly verifier-hashed
`ActuallyHashedCollision` OR a unified glued environment `X_final` with:
- Collector-pinned `BindingLeafWitness` & content-tied role-table bytes;
- `Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals` and
  `∀ p : PrimEnable, PrimEnableValidND p X_final ∧ PrimEnableValid p X_final`;
- `EnvExt resB.2 X_final` and `EnvModelT V .verified X_final`;
- Universal models across EVERY `SetTheory W` in ANY universe `u`;
- `Ix.Kernel.Consistent X_final` (no `False`), no `Empty`, and `shards ≠ [] → X_final.consts ≠ []`;
- `PartitionScheduleFromGluedPrim` and per-shard `EnvExtThmBlind`;
- Concrete `SeedStoredInEnv` AND authenticated `SeedSingletonByteTied` for every seed of every shard! -/
theorem gluePartition_compositional_sound (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : CompositionalCompiledPartitionCoherence pBind b shards) :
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
      PartitionScheduleFromGluedPrim shards.length resB.2 (fun j => (leafRess j).2) X_final ∧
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
      obtain ⟨X_final, hChain⟩ := hCoh rtB stB dsB evB preB resB execs hBindW hF2 hPrimExt
      obtain ⟨hLen, hGet⟩ := forall₂_getElem hF2
      obtain ⟨hMBV, hnpfB, _, _, hFindB⟩ := runCertifiedKernelTrie_envModelTU_facts V hBindW.2.2.2.2.1
      obtain ⟨hExtB, hMFin, hSchedEx, hExtEx, hSeedsEx, hKeptEx⟩ :=
        shardExecChainCompositional_sound V hMBV hnpfB hPrimExt hChain
      obtain ⟨bsB, hrBsB, _, hhBsB, hpBsB, hcBsB⟩ := loadRoleTableStore_bytes hPart.bindOk hBindW.1
      have hBindSeeds0 : ∀ s ∈ nonInertBindingAddrs rtB.bound,
          SeedStoredInEnv rtB b2m16PureAddr64 stB resB.2 s :=
        seedsStored_to_glued hFindB (EnvExtThmBlind.refl resB.2) hBindW.2.2.2.2.2.2
      have hUniv : ∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final) := by
        intro W _
        have hMBW := runCertifiedKernelTrie_envModelTU_facts W hBindW.2.2.2.2.1
        exact (partitionScheduleFromGluedPrim_envModelT W hMBW.1 hMBW.2.1 hSchedEx).2.2.1
      obtain ⟨_, _, _, hCons, hNoEmpty⟩ := partitionScheduleFromGluedPrim_envModelT V hMBV hnpfB hSchedEx
      have hReidx : ∀ {n m : Nat} (h : n = m) {f : Fin m → Env .anon},
          PartitionScheduleFromGluedPrim m resB.2 f X_final →
          PartitionScheduleFromGluedPrim n resB.2 (fun j : Fin n => f ⟨j.1, h ▸ j.2⟩) X_final := by
        intro n m h f hs; cases h; exact hs
      have hSchedSh : PartitionScheduleFromGluedPrim shards.length resB.2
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

/-- **`primValid`-free assumed-`.axio` non-smuggling corollary (`gluePartition_compositional_no_assumed_only_const_in_glued`)**:
every constant in `X_final.consts` originates either in `resB.2.consts` or in a checked owned
`checkDeclTrieFinal` step (never smuggled solely via an assumed step). -/
theorem gluePartition_compositional_no_assumed_only_const_in_glued (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : CompositionalCompiledPartitionCoherence pBind b shards) :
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
  rcases gluePartition_compositional_sound.{w, w} V hPart hCoh with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, X_final, _, _, _,
      hBindW, _, _, _, _, _, _, hCons, _, _, hSched, _, _, _⟩
  · exact Or.inl hCol
  · exact Or.inr ⟨rtB, stB, dsB, evB, preB, resB, X_final, hBindW, hCons,
      partitionScheduleFromGluedPrim_const_origin hSched⟩

/-- **Headline `primValid`-Free Constructive `CompiledPartitionCoherence` Bridge
(`compiledPartitionCoherence_compositional_of_partitionGlue`)**:
exact `primValid`-free drop-in replacement for `compiledPartitionCoherence_of_partitionGlue`,
building `Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u} Verdict b assumed V entries`
directly from `CompositionalCompiledPartitionCoherence pB b shards` (ZERO `AssumedBatchCoherent.primValid`
on any partial shard leaf — `PrimEnableValidND` is checked ONLY on the enclosing glued environment `X`
and discharged automatically via `IxCK.Kernel.Verify.CompositionalPrim`!). -/
theorem compiledPartitionCoherence_compositional_of_partitionGlue (V0 : Type w) [SetTheory V0]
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
    (hCoh : ∀ (pB : VerifyParams) (bindingBytes : ByteArray) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      VerifiedPartition pB bindingBytes b shards →
      CompositionalCompiledPartitionCoherence pB b shards) :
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
      obtain ⟨X_final, hChain⟩ :=
        hCoh pB bindingBytes shards hMapEq hVP rtB stB dsB evB preB resB execs hBindW hF2Prep hPrimExt
      obtain ⟨hMBV0, hnpfB0, _, _, _⟩ :=
        runCertifiedKernelTrie_envModelTU_facts V0 hBindW.2.2.2.2.1
      obtain ⟨_, _, hSchedEx, _, hSeedsEx, _⟩ :=
        shardExecChainCompositional_sound V0 hMBV0 hnpfB0 hPrimExt hChain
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
        exact (partitionScheduleFromGluedPrim_envModelT W hMBW.1 hMBW.2.1 hSchedEx).2.2.1

/-- **Concrete `VSet.{u}` Specialization of `compiledPartitionCoherence_compositional_of_partitionGlue`**:
eliminates both `AssumedBatchCoherent.primValid` AND the abstract `SetTheory V0` parameter via
`Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ`. -/
theorem compiledPartitionCoherence_compositional_VSet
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
    (hCoh : ∀ (pB : VerifyParams) (bindingBytes : ByteArray) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      VerifiedPartition pB bindingBytes b shards →
      CompositionalCompiledPartitionCoherence pB b shards) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u} Verdict b assumed V entries := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{v} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact compiledPartitionCoherence_compositional_of_partitionGlue.{v + 1, u} Ix.Kernel.VSet.{v}
    hbSize hToParams hRoleSpecBind hSeedsAlign hCidx hCoh

/-- **Headline `VSet.{u}` `no-False` Sharded Gluing Corollary (`gluePartition_compositional_VSet_no_False`)**:
Eliminates BOTH `AssumedBatchCoherent.primValid` (via `IxCK.Kernel.Verify.CompositionalPrim`) AND
any abstract `SetTheory` parameter (via `Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ`)!
From `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`, a `VerifiedPartition`, and `primValid`-free
`CompositionalCompiledPartitionCoherence`, yields EITHER a strictly verifier-hashed
`ActuallyHashedCollision` OR a unified glued environment `X_final` with:
- Concrete `Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} X_final)`;
- `Ix.Kernel.Consistent X_final` (`∀ c ∈ X_final.consts, c.toConstantVal.type = .const falseName [] → False`);
- No `Empty` constant in `X_final`;
- `shards ≠ [] → X_final.consts ≠ []`;
- Collector-pinned `BindingLeafWitness` + content-tied role-table bytes;
- Collector-pinned per-shard `ShardPreparedAt` and authenticated byte-tied `no-False` for EVERY
  singleton seed `a ∈ leafSeeds j`! -/
theorem gluePartition_compositional_VSet_no_False
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : CompositionalCompiledPartitionCoherence pBind b shards) :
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
  rcases gluePartition_compositional_sound.{u + 1, u + 1} Ix.Kernel.VSet.{u} hPart hCoh with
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

/-! ### 7.5 Non-Vacuity & Strict Separation Sanity Checks (Partial Leaves Need NOT Carry `primValid`) -/

private def exprNoConst (k : Key .anon) : Expr .anon → Bool
  | .bvar _ | .sort _ | .lit _ => true
  | .fvar _ _ => true
  | .const c _ => !(c == k)
  | .app f a => exprNoConst k f && exprNoConst k a
  | .lam ty body _ => exprNoConst k ty && exprNoConst k body
  | .forallE ty body _ => exprNoConst k ty && exprNoConst k body
  | .letE ty val body _ => exprNoConst k ty && exprNoConst k val && exprNoConst k body
  | .proj _ _ e => exprNoConst k e

private theorem exprNoConst_instantiate1 (k : Key .anon) :
    ∀ (e v : Expr .anon) (d : Nat),
      exprNoConst k e = true → exprNoConst k v = true →
      exprNoConst k (e.instantiate1 v d) = true
  | .bvar i, v, d, _, hv => by
    unfold Expr.instantiate1
    split
    · exact hv
    · split <;> rfl
  | .fvar _ _, _, _, _, _ => rfl
  | .sort _, _, _, _, _ => rfl
  | .const _ _, _, _, he, _ => he
  | .lit _, _, _, _, _ => rfl
  | .app f a, v, d, he, hv => by
    simp only [Expr.instantiate1, exprNoConst, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoConst_instantiate1 k f v d he.1 hv, exprNoConst_instantiate1 k a v d he.2 hv⟩
  | .lam ty body _, v, d, he, hv => by
    simp only [Expr.instantiate1, exprNoConst, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoConst_instantiate1 k ty v d he.1 hv, exprNoConst_instantiate1 k body v (d + 1) he.2 hv⟩
  | .forallE ty body _, v, d, he, hv => by
    simp only [Expr.instantiate1, exprNoConst, Bool.and_eq_true] at he ⊢
    exact ⟨exprNoConst_instantiate1 k ty v d he.1 hv, exprNoConst_instantiate1 k body v (d + 1) he.2 hv⟩
  | .letE ty val body _, v, d, he, hv => by
    simp only [Expr.instantiate1, exprNoConst, Bool.and_eq_true] at he ⊢
    exact ⟨⟨exprNoConst_instantiate1 k ty v d he.1.1 hv, exprNoConst_instantiate1 k val v d he.1.2 hv⟩,
      exprNoConst_instantiate1 k body v (d + 1) he.2 hv⟩
  | .proj _ _ e, v, d, he, hv => by
    simp only [Expr.instantiate1, exprNoConst] at he ⊢
    exact exprNoConst_instantiate1 k e v d he hv

private theorem exprNoConst_of_instantiate1 (k : Key .anon) :
    ∀ (e v : Expr .anon) (d : Nat),
      exprNoConst k (e.instantiate1 v d) = true → exprNoConst k e = true
  | .bvar _, _, _, _ => rfl
  | .fvar _ _, _, _, _ => rfl
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, h => h
  | .lit _, _, _, _ => rfl
  | .app f a, v, d, h => by
    simp only [Expr.instantiate1, exprNoConst, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoConst_of_instantiate1 k f v d h.1, exprNoConst_of_instantiate1 k a v d h.2⟩
  | .lam ty body _, v, d, h => by
    simp only [Expr.instantiate1, exprNoConst, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoConst_of_instantiate1 k ty v d h.1, exprNoConst_of_instantiate1 k body v (d + 1) h.2⟩
  | .forallE ty body _, v, d, h => by
    simp only [Expr.instantiate1, exprNoConst, Bool.and_eq_true] at h ⊢
    exact ⟨exprNoConst_of_instantiate1 k ty v d h.1, exprNoConst_of_instantiate1 k body v (d + 1) h.2⟩
  | .letE ty val body _, v, d, h => by
    simp only [Expr.instantiate1, exprNoConst, Bool.and_eq_true] at h ⊢
    exact ⟨⟨exprNoConst_of_instantiate1 k ty v d h.1.1, exprNoConst_of_instantiate1 k val v d h.1.2⟩,
      exprNoConst_of_instantiate1 k body v (d + 1) h.2⟩
  | .proj _ _ e, v, d, h => by
    simp only [Expr.instantiate1, exprNoConst] at h ⊢
    exact exprNoConst_of_instantiate1 k e v d h

private def sepAxiomCi : ConstantInfo .anon :=
  .axiomInfo ⟨intNegName, [], .sort .zero⟩

private def sepAxiomEnv : Env .anon := ⟨[sepAxiomCi]⟩

private theorem sepAxiomEnv_find_eq {k : Key .anon} {ci : ConstantInfo .anon}
    (h : sepAxiomEnv.find? k = some ci) :
    k = intNegName ∧ ci = sepAxiomCi := by
  unfold sepAxiomEnv Env.find? at h
  simp only [List.find?_cons, List.find?_nil, sepAxiomCi, ConstantInfo.name,
    ConstantInfo.toConstantVal] at h
  cases heq : (intNegName == k) with
  | false => rw [heq] at h; exact nomatch h
  | true =>
    rw [heq] at h
    exact ⟨(beq_iff_eq.mp heq).symm, (Option.some.inj h).symm⟩

private theorem sepAxiomEnv_no_natLit : natLitSupported sepAxiomEnv = false := by decide
private theorem sepAxiomEnv_no_strLit : strLitSupported sepAxiomEnv = false := by decide

private theorem sepAxiomEnv_no_unfold {e e' : Expr .anon}
    (h : unfoldDefinition sepAxiomEnv e = some e') : False := by
  unfold unfoldDefinition at h
  cases hfn : e.getAppFn with
  | const n us =>
    rw [hfn] at h; dsimp only at h
    cases hf : sepAxiomEnv.find? n with
    | none => rw [hf] at h; exact nomatch h
    | some ci =>
      obtain ⟨_, rfl⟩ := sepAxiomEnv_find_eq hf
      rw [hf] at h; exact nomatch h
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
  | lit _ | proj _ _ _ => rw [hfn] at h; exact nomatch h

private theorem sepAxiomEnv_no_natOpStored {c : Key .anon}
    (h : natOpStored sepAxiomEnv c = true) : False := by
  unfold natOpStored at h
  cases hf : sepAxiomEnv.find? c with
  | none => rw [hf] at h; exact nomatch h
  | some ci =>
    obtain ⟨_, rfl⟩ := sepAxiomEnv_find_eq hf
    rw [hf] at h; exact nomatch h

private theorem sepAxiomEnv_no_findProj {sn : Key .anon} {i : Nat} {entry : ProjEntry .anon}
    (h : sepAxiomEnv.findProj? sn i = some entry) : False := by
  unfold Env.findProj? at h
  cases hf : sepAxiomEnv.find? (projTableName sn) with
  | none => rw [hf] at h; exact nomatch h
  | some ci =>
    obtain ⟨_, rfl⟩ := sepAxiomEnv_find_eq hf
    rw [hf] at h; exact nomatch h

mutual

private theorem sepAxiomEnv_red_noIntNegSucc :
    ∀ {d : Nat} {e₁ e₂ : Expr .anon},
      Rules.Red sepAxiomEnv d e₁ e₂ →
      exprNoConst intNegSuccName e₁ = true →
      exprNoConst intNegSuccName e₂ = true
  | _, _, _, .refl, h => h
  | _, _, _, .trans h1 h2, h => sepAxiomEnv_red_noIntNegSucc h2 (sepAxiomEnv_red_noIntNegSucc h1 h)
  | _, _, _, .appFn h1, h => by
    simp only [exprNoConst, Bool.and_eq_true] at h ⊢
    exact ⟨sepAxiomEnv_red_noIntNegSucc h1 h.1, h.2⟩
  | _, _, _, .projArg h1, h => by
    simp only [exprNoConst] at h ⊢
    exact sepAxiomEnv_red_noIntNegSucc h1 h
  | _, _, _, .appArg h1, h => by
    simp only [exprNoConst, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, sepAxiomEnv_red_noIntNegSucc h1 h.2⟩
  | _, _, _, .betaGate _, h => by
    simp only [exprNoConst, Bool.and_eq_true] at h
    exact exprNoConst_instantiate1 intNegSuccName _ _ 0 h.1.2 h.2
  | _, _, _, .beta _ _, h => by
    simp only [exprNoConst, Bool.and_eq_true] at h
    exact exprNoConst_instantiate1 intNegSuccName _ _ 0 h.1.2 h.2
  | _, _, _, .delta hu, _ => False.elim (sepAxiomEnv_no_unfold hu)
  | _, _, _, .deltaThm hf _ _ _ _ _ _ _ _, _ => by
    obtain ⟨_, hci⟩ := sepAxiomEnv_find_eq hf; exact nomatch hci
  | _, _, _, .eqProof _ hf _ _ _ _ _ _ _ _ _ _ _, _ => by
    obtain ⟨hk, _⟩ := sepAxiomEnv_find_eq hf; exact nomatch hk
  | _, _, _, .defEqClosed _ _ _ _ _ _ _ _ _ _ _ hib hrb _, _ =>
    sepAxiomEnv_red_noIntNegSucc hrb (sepAxiomEnv_infer_noIntNegSucc hib rfl)
  | _, _, _, .natLit hns, _ => by rw [sepAxiomEnv_no_natLit] at hns; exact nomatch hns
  | _, _, _, .natZeroLit hns, _ => by rw [sepAxiomEnv_no_natLit] at hns; exact nomatch hns
  | _, _, _, .strLit hss, _ => by rw [sepAxiomEnv_no_strLit] at hss; exact nomatch hss
  | _, _, _, .strLitFold hss, _ => by rw [sepAxiomEnv_no_strLit] at hss; exact nomatch hss
  | _, _, _, .natSucc hns _ _, _ => by rw [sepAxiomEnv_no_natLit] at hns; exact nomatch hns
  | _, _, _, .natPred hno _ _, _ => False.elim (sepAxiomEnv_no_natOpStored hno)
  | _, _, _, .natOp _ hno _ _ _ _ _, _ => False.elim (sepAxiomEnv_no_natOpStored hno)
  | _, _, _, .natAddSucc hns _, _ => by rw [sepAxiomEnv_no_natLit] at hns; exact nomatch hns
  | _, _, _, .natAddZero hns _ _ _, _ => by rw [sepAxiomEnv_no_natLit] at hns; exact nomatch hns
  | _, _, _, .proj hfp _ _ _ _ _ _ _, _ => False.elim (sepAxiomEnv_no_findProj hfp)
  | _, _, _, .iota _ hf _ _ _ _ _ _ _ _ _ _ _ _ _ _, _ => by
    obtain ⟨_, hci⟩ := sepAxiomEnv_find_eq hf; exact nomatch hci
  | _, _, _, .rescueK hf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, _ => by
    obtain ⟨_, hci⟩ := sepAxiomEnv_find_eq hf; exact nomatch hci
  | _, _, _, .rescueEta hf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, _ => by
    obtain ⟨_, hci⟩ := sepAxiomEnv_find_eq hf; exact nomatch hci
  | _, _, _, .rescueAnd hf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, _ => by
    obtain ⟨_, hci⟩ := sepAxiomEnv_find_eq hf; exact nomatch hci

private theorem sepAxiomEnv_infer_noIntNegSucc :
    ∀ {g : Rules.Grade} {d : Nat} {e ty : Expr .anon},
      Rules.Infer sepAxiomEnv g d e ty →
      g = .full →
      exprNoConst intNegSuccName e = true
  | _, _, _, _, .sort, _ => rfl
  | _, _, _, _, .fvar _, _ => rfl
  | _, _, _, _, .const hf _ _, _ => by
    obtain ⟨rfl, _⟩ := sepAxiomEnv_find_eq hf
    dsimp only [exprNoConst]
    decide
  | _, _, _, _, .natLit hns, _ => by rw [sepAxiomEnv_no_natLit] at hns; exact nomatch hns
  | _, _, _, _, .strLit hss, _ => by rw [sepAxiomEnv_no_strLit] at hss; exact nomatch hss
  | _, _, _, _, .forallE ht _ hb _ _, hg => by
    simp only [exprNoConst, Bool.and_eq_true]
    exact ⟨sepAxiomEnv_infer_noIntNegSucc ht hg,
      exprNoConst_of_instantiate1 intNegSuccName _ _ 0 (sepAxiomEnv_infer_noIntNegSucc hb hg)⟩
  | _, _, _, _, .lam ht _ hb _ _ _ _, hg => by
    simp only [exprNoConst, Bool.and_eq_true]
    exact ⟨sepAxiomEnv_infer_noIntNegSucc (ht hg) rfl,
      exprNoConst_of_instantiate1 intNegSuccName _ _ 0 (sepAxiomEnv_infer_noIntNegSucc hb hg)⟩
  | _, _, _, _, .lamPW ht _ hb _ _, hg => by
    simp only [exprNoConst, Bool.and_eq_true]
    exact ⟨sepAxiomEnv_infer_noIntNegSucc (ht hg) rfl,
      exprNoConst_of_instantiate1 intNegSuccName _ _ 0 (sepAxiomEnv_infer_noIntNegSucc hb hg)⟩
  | _, _, _, _, .app hf _ ha _, hg => by
    simp only [exprNoConst, Bool.and_eq_true]
    exact ⟨sepAxiomEnv_infer_noIntNegSucc hf hg, sepAxiomEnv_infer_noIntNegSucc ha hg⟩
  | _, _, _, _, .appSkip _ _ _, hg => nomatch hg
  | _, _, _, _, .proj _ _ _ hfp _ _ _, _ => False.elim (sepAxiomEnv_no_findProj hfp)

end

/-- **Strict Separation / Non-Vacuity Sanity Check (`assumedBatchCoherentGlued_strictly_weaker_than_assumedBatchCoherent`)**:
proves constructively that `AssumedBatchCoherentGlued` is STRICTLY WEAKER than
`AssumedBatchCoherent` under `primEnableAll` — confirming that partial compositional leaves
using `InterleavedStepsGlueCompositional` genuinely do NOT need to carry
`AssumedBatchCoherent.primValid`! -/
theorem assumedBatchCoherentGlued_strictly_weaker_than_assumedBatchCoherent :
    ∃ (envLeaf X : Env .anon) (cis : List (ConstantInfo .anon)),
      AssumedBatchCoherentGlued envLeaf X cis ∧
      ¬ AssumedBatchCoherent envLeaf X primEnableAll cis := by
  refine ⟨Env.empty, sepAxiomEnv, [sepAxiomCi], ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro ci hci
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
      subst hci
      exact ⟨sepAxiomCi, by decide, ConstCoherent.refl _⟩
    · intro ci hci _ _ hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
      subst hci; exact nomatch hEq
    · intro _ _ _ _ _ hT; exact nomatch hT
    · intro ci hci
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
      subst hci
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro _ _ _ _ h; cases h
      · intro _ h; cases h
    · intro ci hci _ hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
      subst hci; exact nomatch hEq
    · intro ci hci hNat _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
      subst hci
      rcases hNat with h1 | h2
      · simp [sepAxiomCi, ConstantInfo.name, ConstantInfo.toConstantVal, intNegName, natOpNames,
          natPredName, natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName] at h1
      · simp [sepAxiomCi, ConstantInfo.name, ConstantInfo.toConstantVal, intNegName, natDivModNames,
          natDivName, natModName, natGcdName, natLandName, natLorName, natXorName,
          natShiftLeftName, natShiftRightName] at h2
  · intro hBatch
    have hPrim : PrimEnableValidND primEnableAll (installIdempSpec Env.empty [sepAxiomCi]) :=
      hBatch.primValid (PrimEnableValidND.empty primEnableAll)
    have hInst : installIdempSpec Env.empty [sepAxiomCi] = sepAxiomEnv := rfl
    have hErase : sepAxiomEnv.eraseThmVals = sepAxiomEnv := rfl
    rw [hInst] at hPrim
    have hInt := hPrim.1 rfl
    have hRed : Rules.Red sepAxiomEnv 0 (.app (.const intNegName []) (intLitExpr 1)) (intLitExpr (-1)) := by
      simpa only [hErase] using hInt.intNeg 0 1 (by decide)
    have hNo1 : exprNoConst intNegSuccName (.app (.const intNegName []) (intLitExpr 1)) = true := by decide
    have hNo2 : exprNoConst intNegSuccName (intLitExpr (-1)) = true :=
      sepAxiomEnv_red_noIntNegSucc hRed hNo1
    exact absurd hNo2 (by decide)

private theorem annotateFinal_sort_cp (f : Nat) (ctx : FinalEnv .anon) (pre : Bool) (d : Nat)
    (u : Ix.Kernel.Level) :
    annotateFinal (f + 1) ctx pre d (.sort u) = .ok (.sort u) := by
  rw [annotateFinal]

private theorem annotateFinal_const_cp (f : Nat) (ctx : FinalEnv .anon) (pre : Bool) (d : Nat)
    (k : Key .anon) (us : List Ix.Kernel.Level) :
    annotateFinal (f + 1) ctx pre d (.const k us) = .ok (.const k us) := by
  rw [annotateFinal]

private theorem inferFinal_sort_cp (f : Nat) (ctx : FinalEnv .anon) (d : Nat) (u : Ix.Kernel.Level) :
    inferFinal (f + 1) ctx d (.sort u) = .ok (.sort (.succ u)) := by
  rw [inferFinal]

private theorem inferFinal_const_cp (f : Nat) (ctx : FinalEnv .anon) (d : Nat)
    (k : Key .anon) (us : List Ix.Kernel.Level) (ci : ConstantInfo .anon)
    (hf : finalFind? ctx.trie k = some ci) (hnt : ci.isTowerEntry = false)
    (hlen : Nat.beq us.length ci.toConstantVal.levelParams.length = true) :
    inferFinal (f + 1) ctx d (.const k us) =
      .ok (exprInstLevelParamsFO ci.toConstantVal.levelParams us ci.toConstantVal.type) := by
  rw [inferFinal]
  simp only [hf, hnt, Bool.false_eq_true, ↓reduceIte, hlen]

private theorem whnfFinal_sort_cp (f : Nat) (ctx : FinalEnv .anon) (d : Nat) (u : Ix.Kernel.Level) :
    whnfFinal (f + 1) ctx d (.sort u) = .ok (.sort u) := by
  rw [whnfFinal]; rfl

private theorem ensureSortFinal_sort_cp (f : Nat) (ctx : FinalEnv .anon) (d : Nat) (u : Ix.Kernel.Level) :
    ensureSortFinal (f + 1) ctx d (.sort u) = .ok u := by
  unfold ensureSortFinal
  rw [whnfFinal_sort_cp]
  rfl

private theorem isDefEqFinal_refl_cp (f : Nat) (ctx : FinalEnv .anon) (d : Nat) (e : Expr .anon)
    (heq : exprEqFO e e = true) :
    isDefEqFinal (f + 1) ctx d e e = .ok true := by
  unfold isDefEqFinal
  rw [defeqFinal]
  simp only [heq, ↓reduceIte]

/-- **Non-Vacuity Positive Control (`execInterleavedFinalLoop_compositional_primAll_no_leaf_primValid`)**:
runs the concrete compositional shard `witnessStAssumedAndOwned` (`[.assumed [witnessCi1], .owned [witnessDecl4] true]`)
with **`ctx.prim = primEnableAll`** (ALL three native primitive families enabled!) using
`InterleavedStepsGlueCompositional` + `execInterleavedFinalLoop_leafSchedule_gluedPrim`, requiring
`PrimEnableValidND primEnableAll X` ONLY on the enclosing glued environment `X` and ZERO
`AssumedBatchCoherent.primValid` on the partial shard leaf! -/
theorem execInterleavedFinalLoop_compositional_primAll_no_leaf_primValid (W : Type u) [SetTheory W] :
    let planned := [witnessCi1, witnessCi4]
    let steps : List InterleavedStep := [.assumed [witnessCi1], .owned [witnessDecl4] true]
    let ctx0 := mkFinalEnvWithPrim primEnableAll (mkFinalTrie planned) 0
    let ctx1 := refreshFinalEnvCaps ctx0 1
    let ctx2 := refreshFinalEnvCaps ctx1 2
    InterleavedStepsGlueCompositional [] ctx0 0 Env.empty ⟨[witnessCi1]⟩ steps ⟨[witnessCi4, witnessCi1]⟩ ∧
    execInterleavedFinalLoop [] (ctx0, 0, Env.empty) steps = some (ctx2, 2, ⟨[witnessCi4, witnessCi1]⟩) ∧
    EnvModelT W .verified ⟨[witnessCi4, witnessCi1]⟩ ∧
    PrimEnableValidND primEnableAll ⟨[witnessCi4, witnessCi1]⟩ ∧
    Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ := by
  intro planned steps ctx0 ctx1 ctx2
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  have hadv1 : advanceAssumedListFinal (ctx0, 0, Env.empty) [witnessCi1] =
      some (ctx1, 1, ⟨[witnessCi1]⟩) := rfl
  have hchk4 : checkDeclTrieFinal claimKernelFuel true [] (ctx1, 1, ⟨[witnessCi1]⟩) witnessDecl4 =
      .ok (ctx2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    rw [hfk]
    have h16 : fk + 16 = (fk + 15) + 1 := rfl
    rw [h16]
    unfold checkDeclTrieFinal
    have hanc : declAnchorOkFO witnessDecl4 = true := rfl
    rw [hanc]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp only [witnessDecl4]
    have hguard : (keyIsCompilerTrustFO witnessKey4 ||
        (ctx1.prim.any && keyIsEnabledPrimOpFO ctx1.prim witnessKey4)) = false := rfl
    rw [hguard]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hcv : checkConstantValFinal (fk + 15 + 1) true ctx1 1
        ⟨witnessKey4, [], .sort (.succ .zero)⟩ = .ok ⟨witnessKey4, [], .sort (.succ .zero)⟩ := by
      unfold checkConstantValFinal; dsimp only
      have hidx : (indexedFind? ctx1.trie 1 witnessKey4).isSome = false := rfl
      have hrb : keyListContainsFO reservedBasisNames witnessKey4 = false := rfl
      have hpf : keyIsProjFnShapeFO witnessKey4 = false := rfl
      have hnd : natListNodupFO [] = true := rfl
      have hlb : looseBVarsBoundedFO 0 (.sort (.succ .zero) : Expr .anon) = true := rfl
      have hfv : hasFvarFO (.sort (.succ .zero) : Expr .anon) = false := rfl
      have hres : constsResolveIdx ctx1.trie 1 (.sort (.succ .zero)) = true := rfl
      rw [hidx, hrb, hpf, hnd, hlb, hfv, hres]
      simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      rw [annotateFinal_sort_cp]; dsimp only
      have hlp : exprAllLevelParamsDefinedFO [] (.sort (.succ .zero) : Expr .anon) = true := rfl
      rw [hlp]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [inferFinal_sort_cp]; dsimp only
      rw [ensureSortFinal_sort_cp]
    rw [hcv]; dsimp only
    have hdv : checkDefnValFinal (fk + 15 + 1) true ctx1 1 ⟨[witnessCi1]⟩
        ⟨witnessKey4, [], .sort (.succ .zero)⟩ (.const witnessKey1 []) .opaque =
        .ok (ctx2, 2, ⟨[witnessCi4, witnessCi1]⟩, .const witnessKey1 []) := by
      unfold checkDefnValFinal; dsimp only
      have hlb : looseBVarsBoundedFO 0 (.const witnessKey1 [] : Expr .anon) = true := rfl
      have hfv : hasFvarFO (.const witnessKey1 [] : Expr .anon) = false := rfl
      have hres : constsResolveIdx ctx1.trie 1 (.const witnessKey1 []) = true := rfl
      rw [hlb, hfv, hres]
      simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      rw [annotateFinal_const_cp]; dsimp only
      have hlp : exprAllLevelParamsDefinedFO [] (.const witnessKey1 [] : Expr .anon) = true := rfl
      rw [hlp]; simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hinf : inferFinal (fk + 15 + 1) ctx1 0 (.const witnessKey1 []) = .ok (.sort (.succ .zero)) := by
        have hf1 : finalFind? ctx1.trie witnessKey1 = some witnessCi1 := rfl
        exact inferFinal_const_cp (fk + 15) ctx1 0 witnessKey1 [] witnessCi1 hf1 rfl rfl
      rw [hinf]; dsimp only
      rw [isDefEqFinal_refl_cp _ _ _ _ rfl]; dsimp only
      have hsa : slotAdvance? ctx1.trie 1
          (.defnInfo ⟨witnessKey4, [], .sort (.succ .zero)⟩ (.const witnessKey1 []) .opaque) = some 2 := rfl
      rw [hsa]; rfl
    rw [hdv]; dsimp only
    have hno : keyListContainsFO natOpNames witnessKey4 = false := rfl
    have hdm : keyListContainsFO natDivModNames witnessKey4 = false := rfl
    rw [hno, hdm]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hloop4 : checkDeclsTrieFinalLoop claimKernelFuel true [] (ctx1, 1, ⟨[witnessCi1]⟩) [witnessDecl4] =
      .ok (ctx2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk4]
  have hexec : execInterleavedFinalLoop [] (ctx0, 0, Env.empty) steps =
      some (ctx2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    unfold execInterleavedFinalLoop; dsimp only [steps]
    rw [hadv1]
    unfold execInterleavedFinalLoop; dsimp only
    rw [hloop4]; rfl
  have hBatchGlued : AssumedBatchCoherentGlued Env.empty ⟨[witnessCi1]⟩ [witnessCi1] := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro ci hci
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
      subst hci
      exact ⟨witnessCi1, by decide, ConstCoherent.refl _⟩
    · intro ci hci _ _ hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
      subst hci; exact nomatch hEq
    · intro _ _ _ _ _ hT; exact nomatch hT
    · intro ci hci
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
      subst hci
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro _ _ _ h; cases h; rfl
      · intro _ _ _ _ h; cases h
      · intro _ h; cases h
    · intro ci hci _ hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
      subst hci; exact nomatch hEq
    · intro ci hci hNat _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
      subst hci
      rcases hNat with h1 | h2
      · simp [witnessCi1, witnessKey1, ConstantInfo.name, ConstantInfo.toConstantVal, natOpNames,
          natPredName, natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName] at h1
      · simp [witnessCi1, witnessKey1, ConstantInfo.name, ConstantInfo.toConstantVal, natDivModNames,
          natDivName, natModName, natGcdName, natLandName, natLorName, natXorName,
          natShiftLeftName, natShiftRightName] at h2
  have hDecls4 : DeclsGlueFrom claimKernelFuel true [] ctx1 1 ⟨[witnessCi1]⟩ ⟨[witnessCi1]⟩
      [witnessDecl4] ⟨[witnessCi4, witnessCi1]⟩ := by
    refine .consFresh hchk4 (fun _ h => h) (by unfold DeclFresh; rfl) (fun _ _ hd => nomatch hd) ?_
      (Or.inr ⟨[witnessCi4], rfl, rfl⟩) (.nil _ _ _ _)
    intro added hEq c hc _ _ hcInd
    have hcL : added ++ [witnessCi1] = [witnessCi4, witnessCi1] := (congrArg Env.consts hEq).symm
    have hAdd : added = [witnessCi4] := list_append_cancel_right_pg hcL
    subst hAdd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact nomatch hcInd
  have hStepsGlue : InterleavedStepsGlueCompositional [] ctx0 0 Env.empty ⟨[witnessCi1]⟩
      steps ⟨[witnessCi4, witnessCi1]⟩ :=
    .assumed hadv1 hBatchGlued (.owned hloop4 hDecls4 (.nil _ _ _ _))
  -- Enclosing `X = ⟨[witnessCi1]⟩` satisfies `EnvModelTU W .verified`, `NoProjFnNames`, and `PrimEnableValidND primEnableAll`
  have hM1Npf : EnvModelTU W .verified ⟨[witnessCi1]⟩ ∧ NoProjFnNames ⟨[witnessCi1]⟩ := by
    let ctx1_0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
    have hchk1 : checkDeclTrieFinal claimKernelFuel true [] (ctx1_0, 0, Env.empty) witnessDecl1 =
        .ok (refreshFinalEnvCaps ctx1_0 1, 1, ⟨[witnessCi1]⟩) := by
      rw [hfk]; exact checkDecl_witness1 fk
    have hloop1 : checkDeclsTrieFinalLoop claimKernelFuel true [] (ctx1_0, 0, Env.empty) [witnessDecl1] =
        .ok (refreshFinalEnvCaps ctx1_0 1, 1, ⟨[witnessCi1]⟩) := by
      simp only [checkDeclsTrieFinalLoop, hchk1]
    have hDecls1 : DeclsGlueFrom claimKernelFuel true [] ctx1_0 0 Env.empty Env.empty
        [witnessDecl1] ⟨[witnessCi1]⟩ :=
      .consFresh hchk1 (fun _ h => h) (by unfold DeclFresh; rfl) (fun _ _ hd => nomatch hd)
        (fun added hEq c hc _ _ hcInd => by
          have hAdd : added = [witnessCi1] := by
            simpa only [Env.empty, List.append_nil] using (congrArg Env.consts hEq).symm
          subst hAdd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc; exact nomatch hcInd)
        (Or.inr ⟨[witnessCi1], rfl, rfl⟩) (.nil _ _ _ _)
    have hag1_0 : EnvAgree ctx1_0.trie 0 Env.empty := mkFinalTrie_agree [witnessCi1]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hM1', hnpf1', _, _, _⟩ :=
      checkDeclsTrieFinalLoop_leafSchedule_gluedPrim hDecls1
        (mkFinalTrie_inv [witnessCi1]) (mkFinalTrie_wf [witnessCi1]) hag1_0
        (NoLateAux.of_bound (fun _ _ _ hf => mkFinalTrie_bound [witnessCi1] hf))
        (FinalCapsMatch.mkFinalEnvWithPrim (prim := PrimEnable.none) hag1_0)
        StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
        (PrimEnableValidND.none Env.empty) (EnvModelTU.empty (V := W)) NoProjFnNames.empty
        (EnvExtCoherent.refl Env.empty) hloop1
    exact ⟨hM1', hnpf1'⟩
  have hM1 : EnvModelTU W .verified ⟨[witnessCi1]⟩ := hM1Npf.1
  have hnpf1 : NoProjFnNames ⟨[witnessCi1]⟩ := hM1Npf.2
  have hPrimX1 : PrimEnableValidND primEnableAll ⟨[witnessCi1]⟩ := by
    have hNoRole : ∀ r : Role, ((⟨[witnessCi1]⟩ : Env .anon).eraseThmVals.find? (.role r)).isSome = false := by
      intro r; rfl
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
  have hag0 : EnvAgree ctx0.trie 0 Env.empty := mkFinalTrie_agree planned
  obtain ⟨_, hp2, _, _, _, _, _, hPrimX2, _, hM2, _, _, _, _⟩ :=
    execInterleavedFinalLoop_leafSchedule_gluedPrim hStepsGlue
      (mkFinalTrie_inv planned) (mkFinalTrie_wf planned) hag0
      (NoLateAux.of_bound (fun _ _ _ hf => mkFinalTrie_bound planned hf))
      (FinalCapsMatch.mkFinalEnvWithPrim (prim := primEnableAll) hag0)
      StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
      hPrimX1 hM1 hnpf1 (EnvExtCoherent.of_envExt (envExt_empty ⟨[witnessCi1]⟩)) hexec
  rw [hp2] at hPrimX2
  have hM2T : EnvModelT W .verified ⟨[witnessCi4, witnessCi1]⟩ := hM2.toT
  have hCons2 : Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ := by
    obtain ⟨⟨mp, _⟩, _⟩ := hM2T
    exact fun c hc hty => no_constant_of_False mp c hc hty
  exact ⟨hStepsGlue, hexec, hM2T, hPrimX2, hCons2⟩

/-- **2-Shard Compositional Positive Control (`partitionGluesChainCompositional_inhabited_two_shard_VSet`)**:
constructs an explicit 2-shard `ShardExecChainCompositional` (ZERO `AssumedBatchCoherent.primValid`!)
and runs `shardExecChainCompositional_sound` in `VSet.{u}` via `OmegaUniverses.{u}`. -/
theorem partitionGluesChainCompositional_inhabited_two_shard_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    ∃ (res1 res2 : FinalEnv .anon × Env .anon),
      ShardExecChainCompositional default Env.empty
        [(witnessStDefn, [witnessAddr1], res1),
         (witnessStAssumedAndOwned, [witnessAddr4], res2)]
        ⟨[witnessCi4, witnessCi1]⟩ ∧
      EnvModelT Ix.Kernel.VSet.{u} .verified ⟨[witnessCi4, witnessCi1]⟩ ∧
      Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ ∧
      SeedStoredInEnv default b2m16PureAddr64 witnessStDefn ⟨[witnessCi4, witnessCi1]⟩ witnessAddr1 ∧
      SeedStoredInEnv default b2m16PureAddr64 witnessStAssumedAndOwned ⟨[witnessCi4, witnessCi1]⟩ witnessAddr4 := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨res1, res2, hChain, hM, hCons, hS1, hS2⟩ :=
    partitionGluesChain_inhabited_two_shard Ix.Kernel.VSet.{u}
  exact ⟨res1, res2, hChain.toCompositional, hM, hCons, hS1, hS2⟩

end CompositionalGluedPrim


end IxCCAiur.IxVM.PartitionGlue
