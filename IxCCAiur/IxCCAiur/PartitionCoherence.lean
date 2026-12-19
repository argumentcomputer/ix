import IxCCAiur.IxVM.PartitionGlue
import IxCCAiur.IxVMCertChain
import IxCK.Kernel.SetTheory.FiniteChain

/-! # General Arbitrary-Length Topological Partition Coherence (`IxCCAiur.PartitionCoherence`)

Discharges `PartitionGlue.PartitionOrderedCoherent` (`hCoh`) for ANY
finite topologically ordered, dependency-closed DAG of `n` shards (`shards : List ShardLeafInput`)
over a shared verified binding leaf `(pB, b)`, generalizing the hardcoded 2-shard synthetic witness
`PartitionGlue.partitionGluesChain_inhabited_two_shard` to arbitrary finite `n : Nat`, and
producing `hCoh`-free composed sharded soundness headlines:

1. **Section 1 — General Inductive Construction of `ShardExecChain` & `PartitionOrderedCoherent`
   for ANY Finite `n`-Shard Topological DAG:**
   - **Added-slice recovery & `EnvExt` coherence monotonicity:**
     `addedSlice`, `checkDeclTrieFinal_addedSlice`, `coherentAssumed_weaken`,
     `assumedBatchCoherentGlued_weaken`, `assumedBatchCoherent_weaken`,
     `coherentAdded_weaken`, `assumedBatchCoherent_of_bindingWitness`.
   - **Constructive step-level gluing builders (universe-free, zero manual `DeclsGlueFrom` /
     `InterleavedStepsGlue` / `hX1` / `added` witnesses):**
     `OwnedDeclFresh`, `ownedDeclFresh_of_nonInd`, `DeclsTopoCovered`,
     `declsGlueFrom_of_topoCovered`, `StepsTopoCovered`,
     `interleavedStepsGlue_of_topoCovered`, `ShardTopoStep`, `shardGluesFrom_of_topoStep`.
   - **Arbitrary-length `n`-shard topological DAG & general induction:**
     `TopoExecDAG` (with `.trans`, `.snoc`, `.of_indexed`),
     `shardExecChain_of_topoOrdered`, `shardExecChain_sound_of_topoOrdered`,
     `TopoShardOrderedCore`, `TopoShardOrdered`,
     `topoShardOrdered_nil`, `topoShardOrdered_of_witness`, `topoShardOrdered_of_indexed`,
     and `partitionOrderedCoherent_of_topoOrdered`.
   - **Concrete multi-shard non-vacuity witnesses (0, 1, 2, 3, and arbitrary `n + 2` shards):**
     `topoExecDAG_zero_shard`, `topoExecDAG_one_shard_witness`,
     `topoExecDAG_one_shard_selfContained_witness`, `topoExecDAG_two_shard_witness`,
     `topoExecDAG_three_shard_witness`, and `topoExecDAG_n_shard_witness` (proving constructive
     inhabitation for EVERY finite length `n : Nat`!).
     *Honest scope note:* as in `PartitionGlue.partitionGluesChain_inhabited_two_shard`, the
     concrete `1..n+2`-shard positive controls inhabit `TopoExecDAG` / `ShardExecChain` on
     synthetic `LoadedEnv` shards under `default` role table and `PrimEnable.none` (while
     `topoShardOrdered_nil` inhabits `TopoShardOrdered` unconditionally for 0 shards on any
     `(pB, b)`, and `topoShardOrdered_of_witness` / `topoShardOrdered_of_indexed` lift any
     concrete `BindingLeafWitness` + `ShardPreparedAt` + `TopoExecDAG` into `TopoShardOrdered`).
2. **Section 2 — `hCoh`-Free Composed Sharded Headlines:**
   - `gluePartition_actually_hashed_byte_tied_of_topoOrdered`
   - `gluePartition_no_False_seed_of_topoOrdered`
   - `gluePartition_no_assumed_only_const_in_glued_of_topoOrdered`
   - `compiledPartitionCoherence_of_topoOrdered`
   - `ixvmC_partition_glued_of_runOk_coherent` & `ixvmC_partition_glued_of_runOk_coherent_VSet`
   - `ixvmC_compiled_partition_glued_sound_coherent` &
     `ixvmC_compiled_partition_glued_sound_coherent_VSet`
3. **Section 3 — Mechanical Axiom Hygiene Fences:**
   - `#guard_msgs in #print axioms` pinning every flagship theorem strictly to
     `[propext, Classical.choice, Quot.sound]` (or subset).

Strictly pure Lean 4: zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`,
zero `bv_decide`, zero `partial`, zero `unsafe`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.PartitionCoherence

open Ix
open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open IxCC.Fir (Program Fun FunId)
open IxCC.Key (CtorKey)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower (qualified funName)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.ParamsEntry (ParamsDesc ParamsReadersWorld paramsEntryParamNames paramsEntryBody)
open IxCC.AiurBackend.FirPassCompose (FirChain)
open IxCC.AiurBackend.BigNatLower (BigNatPlan)
open IxCC.AiurBackend.BigNatWholeProof (BigLoweredWorld bigCoreProgram BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.IxVMCertChain
  (G toPureVerifyParams paramsByteListOk_toPureVerifyParams IxVMKernelConclusion IxVMLeafRunOk
   paramsBigRepClean CD3RootAgreement CompiledLeafCircuitWitness compiledLeafSound_of_ixvmC
   ixvmC_partition_glued_of_runOk ixvmC_compiled_partition_glued_sound)
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.WireLift IxCCAiur.IxVM.ConditionalSound
open IxCCAiur.IxVM.PartitionGlue

universe w u v

/-! ## Section 1: General Inductive Construction of `ShardExecChain` & `PartitionOrderedCoherent`
    for ANY Finite `n`-Shard Topological DAG -/

/-! ### 1.1 Exact Added-Slice Recovery & `EnvExt` Coherence Monotonicity -/

/-- Exact slice of constants prepended when advancing a leaf environment from `envLeaf` to `env1`.
Whenever `env1 = ⟨added ++ envLeaf.consts⟩`, `addedSlice envLeaf env1 = added`. -/
def addedSlice (envLeaf env1 : Env .anon) : List (ConstantInfo .anon) :=
  env1.consts.take (env1.consts.length - envLeaf.consts.length)

theorem addedSlice_append (envLeaf : Env .anon) (added : List (ConstantInfo .anon)) :
    addedSlice envLeaf ⟨added ++ envLeaf.consts⟩ = added := by
  unfold addedSlice
  simp only [List.length_append, Nat.add_sub_cancel]
  exact List.take_left

theorem addedSlice_self (envLeaf : Env .anon) : addedSlice envLeaf envLeaf = [] := by
  unfold addedSlice
  simp only [Nat.sub_self, List.take_zero]

theorem addedSlice_cons (envLeaf : Env .anon) (ci : ConstantInfo .anon) :
    addedSlice envLeaf ⟨ci :: envLeaf.consts⟩ = [ci] :=
  addedSlice_append envLeaf [ci]

theorem addedSlice_empty_singleton (ci : ConstantInfo .anon) :
    addedSlice Env.empty ⟨[ci]⟩ = [ci] := rfl

private theorem basisInstallRun_append_pc {env env' : Env .anon} {cs : List (ConstantInfo .anon)}
    (h : BasisInstallRun env cs env') : env' = ⟨cs.reverse ++ env.consts⟩ := by
  induction cs generalizing env with
  | nil => rw [h]; rfl
  | cons c rest ih =>
    unfold BasisInstallRun at h
    have hr := ih h.2
    rw [hr, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Every `DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND envLeaf)` step prepends
`addedSlice envLeaf env1` onto `envLeaf.consts`. -/
theorem declRunJ_addedSlice {envLeaf env1 : Env .anon} {d : Declaration .anon}
    (hwf : EnvWF envLeaf)
    (hshape : ∀ block nP, d = .indDecl block nP → indShapeOk envLeaf.find? block = true)
    (hrun : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND envLeaf) envLeaf d env1) :
    env1 = ⟨addedSlice envLeaf env1 ++ envLeaf.consts⟩ := by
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
  | basisDecl _ =>
    have hEq := basisInstallRun_append_pc hrun.2
    rw [hEq, addedSlice_append]
  | quotDecl k _ =>
    cases k with
    | type =>
      have hEq := basisInstallRun_append_pc hrun.2
      rw [hEq, addedSlice_append]
    | ctor | lift | ind | sound =>
      rw [hrun, addedSlice_self]; rfl
  | indDecl block nP =>
    cases hpin : basisPinHit block with
    | some kind =>
      simp only [DeclRunJ, hpin] at hrun
      have hEq := basisInstallRun_append_pc hrun.2
      rw [hEq, addedSlice_append]
    | none =>
      simp only [DeclRunJ, hpin] at hrun
      obtain ⟨added, hEq, _⟩ :=
        DeclUniformRunJ.congr_cohEquiv_rulesJND (EnvCohEquiv.refl envLeaf) hwf (hshape block nP rfl) hrun
      rw [hEq, addedSlice_append]

/-- Every accepted `checkDeclTrieFinal` step under syntactic leaf invariants prepends
`addedSlice envLeaf env1` onto `envLeaf.consts`. -/
theorem checkDeclTrieFinal_addedSlice
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {envLeaf env1 : Env .anon}
    {d : Declaration .anon}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprim : PrimEnableValidND ctx.prim envLeaf)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1)) :
    env1 = ⟨addedSlice envLeaf env1 ++ envLeaf.consts⟩ := by
  obtain ⟨_, _, _, _, _, _, _, hstep⟩ :=
    checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnla hcaps hwf hrc hnop hprim hchk
  rcases hstep with rfl | hrun
  · rw [addedSlice_self]; rfl
  · exact declRunJ_addedSlice hwf (fun _ _ hd => by subst hd; exact checkDeclTrieFinal_indShape hag hchk) hrun

/-- **DAG Monotonicity of `CoherentAssumed` under `EnvExt`:**
if an assumed constant batch `cis` is coherent against an earlier accumulated environment `X`
(e.g. `resB.2` plus shards `0 .. k`), it remains coherent against EVERY later extension `Y`
satisfying `EnvExt X Y` (e.g. after intermediate shards `k+1 .. i-1`). -/
theorem coherentAssumed_weaken {envLeaf X Y : Env .anon} {cis : List (ConstantInfo .anon)}
    (hExt : EnvExt X Y) (h : CoherentAssumed envLeaf X cis) :
    CoherentAssumed envLeaf Y cis where
  coherent := fun ci hci => by
    obtain ⟨cX, hFind, hCoh⟩ := h.coherent ci hci
    exact ⟨cX, hExt.find hFind, hCoh⟩
  tablesMatch := fun ci hci cv caps hEq => by
    obtain ⟨cX, hFind, hCoh⟩ := h.coherent ci hci
    have hcX : cX = .indInfo cv caps := by
      rw [hEq] at hCoh
      exact ConstantInfo.canonCoherent_eq_nonThmProj_mp hCoh.symm rfl
    subst hcX
    rw [hEq] at hFind
    have hTab : Y.find? (projTableName cv.name) = X.find? (projTableName cv.name) :=
      hExt.tables hFind
    rw [hTab]
    exact h.tablesMatch ci hci cv caps hEq
  noBackTable := h.noBackTable

/-- **DAG Monotonicity of `AssumedBatchCoherentGlued` under `EnvExt`.** -/
theorem assumedBatchCoherentGlued_weaken {envLeaf X Y : Env .anon}
    {cis : List (ConstantInfo .anon)}
    (hExt : EnvExt X Y) (h : AssumedBatchCoherentGlued envLeaf X cis) :
    AssumedBatchCoherentGlued envLeaf Y cis where
  coh := coherentAssumed_weaken hExt h.coh
  resolves := h.resolves
  projHeads := h.projHeads
  natOps := h.natOps

/-- **DAG Monotonicity of `AssumedBatchCoherent` under `EnvExt`.** -/
theorem assumedBatchCoherent_weaken {envLeaf X Y : Env .anon} {prim : PrimEnable}
    {cis : List (ConstantInfo .anon)}
    (hExt : EnvExt X Y) (h : AssumedBatchCoherent envLeaf X prim cis) :
    AssumedBatchCoherent envLeaf Y prim cis where
  coh := coherentAssumed_weaken hExt h.coh
  resolves := h.resolves
  projHeads := h.projHeads
  natOps := h.natOps
  primValid := h.primValid

/-- **DAG Monotonicity of `CoherentAdded` under `EnvExt`:**
a re-checked / idempotent owned constant slice `added` already covered by an earlier accumulated
environment `X` remains coherently covered by EVERY later extension `Y` (`EnvExt X Y`). -/
theorem coherentAdded_weaken {envLeaf X Y : Env .anon} {added : List (ConstantInfo .anon)}
    (hExt : EnvExt X Y) (h : CoherentAdded envLeaf X added) :
    CoherentAdded envLeaf Y added where
  coherent := fun ci hci => by
    obtain ⟨cX, hFind, hCoh⟩ := h.coherent ci hci
    exact ⟨cX, hExt.find hFind, hCoh⟩
  tablesMatch := fun ci hci cv caps hEq => by
    obtain ⟨cX, hFind, hCoh⟩ := h.coherent ci hci
    have hcX : cX = .indInfo cv caps := by
      rw [hEq] at hCoh
      exact ConstantInfo.canonCoherent_eq_nonThmProj_mp hCoh.symm rfl
    subst hcX
    rw [hEq] at hFind
    have hTab : Y.find? (projTableName cv.name) = X.find? (projTableName cv.name) :=
      hExt.tables hFind
    rw [hTab]
    exact h.tablesMatch ci hci cv caps hEq
  noBackTable := h.noBackTable

/-- **Binding-Backed Native-Primitive Assumed-Batch Discharge:**
upgrades `AssumedBatchCoherentGlued` to full `AssumedBatchCoherent envLeaf X prim cis` for ANY
`prim : PrimEnable` (including `PrimEnable.all` / validator 4/11) directly from
`BindingLeafWitness` via `bindingLeafWitness_primEqnEnv`. -/
theorem assumedBatchCoherent_of_bindingWitness (V : Type w) [SetTheory V]
    {pB : VerifyParams} {b : Address} {rtB : WRoleTable} {stB : LoadedEnv}
    {dsB : List (Declaration .anon)} {evB : Evidences .anon} {preB : Bool}
    {resB : FinalEnv .anon × Env .anon} {envLeaf X : Env .anon} {prim : PrimEnable}
    {cis : List (ConstantInfo .anon)}
    (hBindW : BindingLeafWitness pB b rtB stB dsB evB preB resB)
    (hExtB : EnvExtThmBlind resB.2 (installIdempSpec envLeaf cis))
    (hGlued : AssumedBatchCoherentGlued envLeaf X cis) :
    AssumedBatchCoherent envLeaf X prim cis :=
  AssumedBatchCoherent.of_glued_binding (bindingLeafWitness_primEqnEnv V hBindW).1 hExtB hGlued

/-! ### 1.2 Universe-Free Constructive Builders for `DeclsGlueFrom`, `InterleavedStepsGlue` & `ShardGluesFrom` -/

/-- Structural freshness obligation for a newly owned declaration `d` checked from `envLeaf` to
`env1` against the current accumulated glued environment `X`. -/
def OwnedDeclFresh (envLeaf env1 X : Env .anon) (d : Declaration .anon) : Prop :=
  NoLateModel envLeaf X ∧
  DeclFresh X d ∧
  (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFresh X block nP) ∧
  (∀ c ∈ addedSlice envLeaf env1, ∀ cv caps, c = .indInfo cv caps →
    X.find? (projTableName cv.name) = none)

/-- For any non-inductive singleton declaration (`.defnDecl`, `.thmDecl`, `.opaqueDecl`,
`.axiomDecl`) accepted by `DeclRunJ` (or no-op), `NoLateModel envLeaf X ∧ DeclFresh X d`
automatically discharges the full `OwnedDeclFresh` obligation (no `.indInfo` is ever emitted). -/
theorem ownedDeclFresh_of_nonInd {envLeaf env1 X : Env .anon} {d : Declaration .anon}
    (hNonInd : (∃ cv val hint, d = .defnDecl cv val hint) ∨
               (∃ cv val, d = .thmDecl cv val) ∨
               (∃ cv val, d = .opaqueDecl cv val) ∨
               (∃ cv, d = .axiomDecl cv))
    (hstep : env1 = envLeaf ∨ DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND envLeaf) envLeaf d env1)
    (hnlm : NoLateModel envLeaf X)
    (hfresh : DeclFresh X d) :
    OwnedDeclFresh envLeaf env1 X d := by
  refine ⟨hnlm, hfresh, ?_, ?_⟩
  · intro block nP hd
    rcases hNonInd with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;>
      rw [h] at hd <;> exact nomatch hd
  · intro c hc cv caps hcInd
    rcases hstep with rfl | hrun
    · rw [addedSlice_self] at hc; exact nomatch hc
    · rcases hNonInd with ⟨cv0, val0, hint0, rfl⟩ | ⟨cv0, val0, rfl⟩ |
        ⟨cv0, val0, rfl⟩ | ⟨cv0, rfl⟩
      · obtain ⟨type', value', _, _, rfl, _, _⟩ := hrun
        rw [addedSlice_cons] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rw [hc] at hcInd; exact nomatch hcInd
      · obtain ⟨type', value', _, _, _, rfl⟩ := hrun
        rw [addedSlice_cons] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rw [hc] at hcInd; exact nomatch hcInd
      · obtain ⟨type', value', _, _, rfl⟩ := hrun
        rw [addedSlice_cons] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rw [hc] at hcInd; exact nomatch hcInd
      · rcases hrun with ⟨_, rfl⟩ | ⟨type', _, ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩
        · rw [addedSlice_self] at hc; exact nomatch hc
        · rw [addedSlice_cons] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rw [hc] at hcInd; exact nomatch hcInd
        · rw [addedSlice_self] at hc; exact nomatch hc

/-- **Purely structural topological coverage along an owned declaration list `ds`**:
tracks the actual `checkDeclTrieFinal` trace from `(ctx, limit, envLeaf)` against the evolving
accumulated glued environment `X`: each declaration `d` is EITHER freshly owned (`OwnedDeclFresh`,
prepending `addedSlice envLeaf env1` onto `X`) OR already coherently covered by `X`
(`CoherentAdded`, leaving `X` unchanged). Requires ZERO manual `DeclsGlueFrom`, ZERO `hX1`, and
ZERO existential `added` proofs! -/
def DeclsTopoCovered (fuel : Nat) (pre : Bool) (ev : Evidences .anon) :
    FinalEnv .anon → Nat → Env .anon → Env .anon → List (Declaration .anon) → Env .anon → Prop
  | _, _, _, X, [], X' => X' = X
  | ctx, limit, envLeaf, X, d :: rest, X' =>
      match checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d with
      | .error _ => True
      | .ok (ctx1, limit1, env1) =>
          (OwnedDeclFresh envLeaf env1 X d ∧
            DeclsTopoCovered fuel pre ev ctx1 limit1 env1
              ⟨addedSlice envLeaf env1 ++ X.consts⟩ rest X') ∨
          (CoherentAdded envLeaf X (addedSlice envLeaf env1) ∧
            DeclsTopoCovered fuel pre ev ctx1 limit1 env1 X rest X')

/-- **Constructive `DeclsGlueFrom` builder (universe-free):**
for ANY accepted `checkDeclsTrieFinalLoop` run under syntactic leaf invariants and `StoreInv X`,
`DeclsTopoCovered` constructively builds `DeclsGlueFrom` while preserving all syntactic leaf
invariants, `EnvExt X X'`, `StoreInv X'`, and `EnvExtCoherent envLeaf' X'`. -/
private theorem declRunJ_preserves_storeInv_uniform_of_coherent_pc
    {env env₂ X' : Env .anon} {d : Declaration .anon}
    (hS : StoreInv env) (hSX' : StoreInv X')
    (hx' : EnvExtCoherent env₂ X') (hrc' : RecCtorsResolved env₂)
    (hrun : DeclRunJ rulesJND (DeclUniformRunJ rulesJND Rules.RedND env) env d env₂) :
    StoreInv env₂ := by
  cases d with
  | indDecl block nP =>
    cases hpin : basisPinHit block with
    | some kind =>
      exact declRunJ_preserves_storeInv_rulesJND hS
        ((DeclRunJ.indDecl_pinned_iff (Ind₂ := IndRoutesJ rulesJND env) hpin).mp hrun)
    | none =>
      simp only [DeclRunJ, hpin] at hrun
      exact storeInv_declUniformRunJ_of_coherent hS hSX' hx' hrc' hrun
  | defnDecl cv val hint =>
    exact declRunJ_preserves_storeInv_rulesJND (d := .defnDecl cv val hint) hS hrun
  | thmDecl cv val =>
    exact declRunJ_preserves_storeInv_rulesJND (d := .thmDecl cv val) hS hrun
  | opaqueDecl cv val =>
    exact declRunJ_preserves_storeInv_rulesJND (d := .opaqueDecl cv val) hS hrun
  | axiomDecl cv =>
    exact declRunJ_preserves_storeInv_rulesJND (d := .axiomDecl cv) hS hrun
  | basisDecl kind =>
    exact declRunJ_preserves_storeInv_rulesJND (d := .basisDecl kind) hS hrun
  | quotDecl k cv =>
    exact declRunJ_preserves_storeInv_rulesJND (d := .quotDecl k cv) hS hrun

theorem declsGlueFrom_of_topoCovered (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ds : List (Declaration .anon)}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' X X' : Env .anon}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnlaEnd : NoLateAux ctx.trie limit')
    (hcaps : FinalCapsMatch ctx envLeaf) (hS : StoreInv envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprim : PrimEnableValidND ctx.prim envLeaf)
    (hM : EnvModelTU V .verified X) (hnpf : NoProjFnNames X) (hx : EnvExtCoherent envLeaf X)
    (hloop : checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, envLeaf) ds = .ok (ctx', limit', envLeaf'))
    (htopo : DeclsTopoCovered fuel pre ev ctx limit envLeaf X ds X') :
    DeclsGlueFrom fuel pre ev ctx limit envLeaf X ds X' ∧
    ctx'.trie = ctx.trie ∧
    ctx'.prim = ctx.prim ∧
    limit ≤ limit' ∧
    EnvAgree ctx.trie limit' envLeaf' ∧
    FinalCapsMatch ctx' envLeaf' ∧
    StoreInv envLeaf' ∧
    RecCtorsResolved envLeaf' ∧
    NatOpGuardInv envLeaf' ∧
    PrimEnableValidND ctx'.prim envLeaf' ∧
    EnvExt X X' ∧
    EnvModelTU V .verified X' ∧
    NoProjFnNames X' ∧
    EnvExtCoherent envLeaf' X' := by
  induction ds generalizing ctx limit envLeaf X with
  | nil =>
    dsimp only [DeclsTopoCovered] at htopo
    subst X'
    have ht := SilentM.ok.inj hloop
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : envLeaf = envLeaf' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨.nil _ _ _ _, rfl, rfl, Nat.le_refl _, hag, hcaps, hS, hrc, hnop, hprim,
      EnvExt.refl X, hM, hnpf, hx⟩
  | cons d rest ih =>
    unfold checkDeclsTrieFinalLoop at hloop
    cases hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d with
    | error err =>
      rw [hchk] at hloop; exact nomatch hloop
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      rw [hchk] at hloop; dsimp only at hloop
      unfold DeclsTopoCovered at htopo
      rw [hchk] at htopo; dsimp only at htopo
      obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv hchk
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
      obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 hloop
      have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
      have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
      have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 hnlaLim1
      obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, hpres1, hstep1⟩ :=
        checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk
      have hnop1 : NatOpGuardInv env1 := by
        rcases hstep1 with rfl | hrun
        · exact hnop
        · exact declRunJ_preserves_natOpGuardInv_uniform hnop hrun
      have hprim1 : PrimEnableValidND ctx1.prim env1 := by
        rw [hp1]
        rcases hstep1 with rfl | hrun
        · exact hprim
        · exact hprim.weaken_thmBlind (EnvExtThmBlind.of_envExt (declRunJ_envExt_uniform hrun)) hpres1
      have hAddEq : env1 = ⟨addedSlice envLeaf env1 ++ envLeaf.consts⟩ := by
        rcases hstep1 with rfl | hrun
        · rw [addedSlice_self]; rfl
        · exact declRunJ_addedSlice hS.wf
            (fun _ _ hd => by subst hd; exact checkDeclTrieFinal_indShape hag hchk) hrun
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      rcases htopo with ⟨hFresh, hTopoRest⟩ | ⟨hCohAdd, hTopoRest⟩
      · obtain ⟨hnlm, hdf, hindF, hptF⟩ := hFresh
        let X1 : Env .anon := ⟨addedSlice envLeaf env1 ++ X.consts⟩
        have hfreshPt' : ∀ added, env1 = ⟨added ++ envLeaf.consts⟩ →
            ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps →
              X.find? (projTableName cv.name) = none := by
          intro added hEq c hc cv caps hcInd
          have hSl : addedSlice envLeaf env1 = added := by rw [hEq, addedSlice_append]
          exact hptF c (hSl.symm ▸ hc) cv caps hcInd
        have hlstep1 : LeafStep envLeaf X env1 X1 :=
          .owned hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprim hchk
            hnlm hdf hindF hfreshPt' (Or.inr ⟨addedSlice envLeaf env1, hAddEq, rfl⟩)
        obtain ⟨hXX1, hM1, hnpf1, hx1⟩ := leafStep_envModelTU hlstep1 hM hnpf hx
        have hS1 : StoreInv env1 := by
          rcases hstep1 with rfl | hrun
          · exact hS
          · exact declRunJ_preserves_storeInv_uniform_of_coherent_pc hS (EnvModelT.storeInv hM1.toT) hx1 hrc1 hrun
        obtain ⟨hGlueRest, ht2, hp2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprim2,
          hX1X', hM', hnpf', hx'⟩ :=
          ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprim1 hM1 hnpf1 hx1 hloop hTopoRest
        exact ⟨.consFresh hchk hnlm hdf hindF hfreshPt'
            (Or.inr ⟨addedSlice envLeaf env1, hAddEq, rfl⟩) hGlueRest,
          ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2,
          hS2, hrc2, hnop2, hprim2, hXX1.trans hX1X', hM', hnpf', hx'⟩
      · have hx1 : EnvExtCoherent env1 X := hAddEq ▸ hx.append_coherent hCohAdd
        have hS1 : StoreInv env1 := by
          rcases hstep1 with rfl | hrun
          · exact hS
          · exact declRunJ_preserves_storeInv_uniform_of_coherent_pc hS (EnvModelT.storeInv hM.toT) hx1 hrc1 hrun
        obtain ⟨hGlueRest, ht2, hp2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprim2,
          hXX', hM', hnpf', hx'⟩ :=
          ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprim1 hM hnpf hx1 hloop hTopoRest
        exact ⟨.consIdemp hchk hAddEq hCohAdd hGlueRest,
          ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2,
          hS2, hrc2, hnop2, hprim2, hXX', hM', hnpf', hx'⟩

/-- **Purely structural topological coverage along an interleaved step list `steps`**:
tracks the actual `execInterleavedFinalLoop` trace against the evolving accumulated glued
environment `X`:
- each `.assumed cis` batch is coherently covered by `X` (`AssumedBatchCoherent`), leaving `X`
  unchanged;
- each `.owned ds effPre` block satisfies `DeclsTopoCovered`, advancing `X` to `X1`. -/
def StepsTopoCovered (ev : Evidences .anon) :
    FinalEnv .anon → Nat → Env .anon → Env .anon → List InterleavedStep → Env .anon → Prop
  | _, _, _, X, [], X' => X' = X
  | ctx, limit, envLeaf, X, .assumed cis :: rest, X' =>
      match advanceAssumedListFinal (ctx, limit, envLeaf) cis with
      | none => True
      | some (ctx1, limit1, env1) =>
          AssumedBatchCoherent envLeaf X ctx.prim cis ∧
          StepsTopoCovered ev ctx1 limit1 env1 X rest X'
  | ctx, limit, envLeaf, X, .owned ds effPre :: rest, X' =>
      match checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, envLeaf) ds with
      | .error _ => True
      | .ok (ctx1, limit1, env1) =>
          ∃ X1,
            DeclsTopoCovered claimKernelFuel effPre ev ctx limit envLeaf X ds X1 ∧
            StepsTopoCovered ev ctx1 limit1 env1 X1 rest X'

/-- **Constructive `InterleavedStepsGlue` builder (universe-free):**
for ANY accepted `execInterleavedFinalLoop` run under syntactic leaf invariants and `StoreInv X`,
`StepsTopoCovered` constructively builds `InterleavedStepsGlue` while preserving `EnvExt X X'`,
`StoreInv X'`, and `EnvExtCoherent envLeaf' X'`. -/
theorem interleavedStepsGlue_of_topoCovered (V : Type w) [SetTheory V]
    {ev : Evidences .anon} {steps : List InterleavedStep}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' X X' : Env .anon}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnlaEnd : NoLateAux ctx.trie limit')
    (hcaps : FinalCapsMatch ctx envLeaf) (hS : StoreInv envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : NatOpGuardInv envLeaf)
    (hprim : PrimEnableValidND ctx.prim envLeaf)
    (hM : EnvModelTU V .verified X) (hnpf : NoProjFnNames X) (hx : EnvExtCoherent envLeaf X)
    (hexec : execInterleavedFinalLoop ev (ctx, limit, envLeaf) steps = some (ctx', limit', envLeaf'))
    (htopo : StepsTopoCovered ev ctx limit envLeaf X steps X') :
    InterleavedStepsGlue ev ctx limit envLeaf X steps X' ∧
    EnvExt X X' ∧
    EnvModelTU V .verified X' ∧
    NoProjFnNames X' ∧
    EnvExtCoherent envLeaf' X' := by
  induction steps generalizing ctx limit envLeaf X with
  | nil =>
    dsimp only [StepsTopoCovered] at htopo
    subst X'
    have ht := Option.some.inj hexec
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : envLeaf = envLeaf' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨.nil _ _ _ _, EnvExt.refl X, hM, hnpf, hx⟩
  | cons st rest ih =>
    cases st with
    | assumed cis =>
      unfold execInterleavedFinalLoop at hexec; dsimp only at hexec
      cases hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis with
      | none => rw [hadv] at hexec; exact nomatch hexec
      | some st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hadv] at hexec; dsimp only at hexec
        unfold StepsTopoCovered at htopo
        rw [hadv] at htopo; dsimp only at htopo
        obtain ⟨hbatch, hTopoRest⟩ := htopo
        obtain ⟨ht1, _, hag1, hcaps1, hrc1, henv1, _⟩ :=
          advanceAssumedListFinal_spec hinv hag hcaps hrc hadv
        have hp1 : ctx1.prim = ctx.prim := advanceAssumedListFinal_prim hadv
        have hx1 : EnvExtCoherent env1 X :=
          henv1 ▸ installIdempSpec_preserves_envExtCoherent hx hbatch.coh
        have hS1 : StoreInv env1 :=
          henv1 ▸ storeInv_installIdempSpec_of_coherent hS (EnvModelT.storeInv hM.toT) hx hbatch.coh
            (henv1 ▸ hrc1) hbatch.resolves hbatch.projHeads
        have hnop1 : NatOpGuardInv env1 :=
          henv1 ▸ natOpGuardInv_installIdempSpec hnop hbatch.natOps
        have hprim1 : PrimEnableValidND ctx1.prim env1 :=
          hp1.symm ▸ henv1 ▸ hbatch.primValid hprim
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
        have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
        have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
        obtain ⟨hGlueRest, hXX', hM', hnpf', hx'⟩ :=
          ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprim1 hM hnpf hx1 hexec hTopoRest
        exact ⟨.assumed hadv hbatch hGlueRest, hXX', hM', hnpf', hx'⟩
    | owned ds effPre =>
      unfold execInterleavedFinalLoop at hexec; dsimp only at hexec
      cases hchk : checkDeclsTrieFinalLoop claimKernelFuel effPre ev (ctx, limit, envLeaf) ds with
      | error err => rw [hchk] at hexec; exact nomatch hexec
      | ok st1 =>
        obtain ⟨ctx1, limit1, env1⟩ := st1
        rw [hchk] at hexec; dsimp only at hexec
        unfold StepsTopoCovered at htopo
        rw [hchk] at htopo; dsimp only at htopo
        obtain ⟨X1, hDeclsTopo, hTopoRest⟩ := htopo
        obtain ⟨ht1, _, _⟩ := checkDeclsTrieFinalLoop_noLateAux hinv hchk
        have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
        have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
        obtain ⟨_, _, hnlaRest⟩ := execInterleavedFinalLoop_noLateAux rest hinv1 hexec
        have hnlaEnd1 : NoLateAux ctx1.trie limit' := ht1.symm ▸ hnlaEnd
        have hnlaLim1 : NoLateAux ctx.trie limit1 := ht1 ▸ hnlaRest hnlaEnd1
        obtain ⟨hDeclsGlue, _, _, _, hag1, hcaps1, hS1, hrc1, hnop1, hprim1,
          hXX1, hM1, hnpf1, hx1⟩ :=
          declsGlueFrom_of_topoCovered V hinv hwfT hag hnlaLim1 hcaps hS hrc hnop hprim
            hM hnpf hx hchk hDeclsTopo
        have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
        obtain ⟨hGlueRest, hX1X', hM', hnpf', hx'⟩ :=
          ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprim1 hM1 hnpf1 hx1 hexec hTopoRest
        exact ⟨.owned hchk hDeclsGlue hGlueRest, hXX1.trans hX1X', hM', hnpf', hx'⟩

private theorem addedRecCtorsOkIdx_empty_false_sq8 (final : FinalTrie .anon) :
    (!addedRecCtorsOkIdx final (Env.empty (md := .anon)).consts.length
      (Env.empty (md := .anon)).consts) = false := rfl

/-- Primitive-enable selector for a compositional shard plan. -/
def shardPrimEnable (allowNativePrims : Bool)
    (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep) : PrimEnable :=
  match allowNativePrims with
  | true => primEnableForPlan (mkFinalTrie planned) steps
  | false => PrimEnable.none

/-- **Single-shard topological coverage step (`ShardTopoStep`):**
expresses that an accepted shard execution `(st, seeds, res)` under role table `rt` glues
topologically onto the accumulated environment `X` yielding `X'`:
- either as a self-contained shard (`buildDeclsFromLoaded` + `runCertifiedKernelTrie` +
  `seedsStored = true`) whose declarations satisfy `DeclsTopoCovered`,
- or as a compositional shard (`runInterleavedWith` + `seedsStored = true`) whose interleaved
  assumed/owned steps satisfy `StepsTopoCovered` (assumed batches covered by `X`, owned
  declarations fresh or coherently idempotent in `X`). -/
inductive ShardTopoStep (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords)
    (res : FinalEnv .anon × Env .anon) (X X' : Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (hbuild : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk))
      (hrun : runCertifiedKernelTrie preOk ev ds = some res)
      (hseeds : seedsStored rt blake3PureWords st res.1.trie seeds = true)
      (htopo : ∀ planned, planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds = some planned →
        DeclsTopoCovered claimKernelFuel preOk ev
          (mkFinalEnv (mkFinalTrie planned) 0) 0 Env.empty X ds X') :
      ShardTopoStep rt st seeds res X X'
  | compositional (allowNativePrims : Bool)
      (hrun : runInterleavedWith allowNativePrims rt blake3PureWords st = some res)
      (hseeds : seedsStored rt blake3PureWords st res.1.trie seeds = true)
      (htopo : ∀ planned steps,
        planInterleavedLoop rt blake3PureWords st
          (resolveEvEntries rt blake3PureWords st rt.evidence).2 .empty
          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
            natOps := true, natAssumed := allowNativePrims } [] st.order =
          some (planned, steps) →
        StepsTopoCovered (resolveEvEntries rt blake3PureWords st rt.evidence).1
          (mkFinalEnvWithPrim (shardPrimEnable allowNativePrims planned steps)
            (mkFinalTrie planned) 0)
          0 Env.empty X steps X') :
      ShardTopoStep rt st seeds res X X'

/-- **Constructive Single-Shard Gluing Theorem (`shardGluesFrom_of_topoStep`, universe-free):**
transforms any `ShardTopoStep rt st seeds res X X'` on a store-invariant accumulated environment
`StoreInv X` into a concrete `ShardGluesFrom rt st seeds res X X'`, together with `EnvExt X X'`,
`StoreInv X'`, and `EnvExtCoherent res.2 X'`. -/
theorem shardGluesFrom_of_topoStep (V : Type w) [SetTheory V]
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {res : FinalEnv .anon × Env .anon} {X X' : Env .anon}
    (hM : EnvModelTU V .verified X) (hnpf : NoProjFnNames X)
    (hStep : ShardTopoStep rt st seeds res X X') :
    ShardGluesFrom rt st seeds res X X' ∧
    EnvExt X X' ∧
    EnvModelTU V .verified X' ∧
    NoProjFnNames X' ∧
    EnvExtCoherent res.2 X' := by
  cases hStep with
  | selfContained ds ev preOk hbuild hrun hseeds htopo =>
    have hrun0 := hrun
    unfold runCertifiedKernelTrie at hrun0
    cases hplan : planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds with
    | none => rw [hplan] at hrun0; exact nomatch hrun0
    | some planned =>
      rw [hplan] at hrun0; dsimp only at hrun0
      cases hchk : checkDeclsTrieFinalWithFinal claimKernelFuel preOk ev planned ds with
      | error _ => rw [hchk] at hrun0; exact nomatch hrun0
      | ok res0 =>
        rw [hchk] at hrun0
        obtain rfl := Option.some.inj hrun0
        unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hchk
        dsimp only at hchk
        rw [addedRecCtorsOkIdx_empty_false_sq8] at hchk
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
            obtain ⟨hGlue, _, _, _, _, _, _, _, _, _, hXX', hM', hnpf', hx'⟩ :=
              declsGlueFrom_of_topoCovered V hinv hwfT hag0 hnlaEnd hcaps0
                StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
                (PrimEnableValidND.empty PrimEnable.none) hM hnpf
                (EnvExtCoherent.of_envExt (envExt_empty X)) hl (htopo planned hplan)
            exact ⟨.selfContained ds ev preOk planned hbuild hplan hrun hseeds hGlue,
              hXX', hM', hnpf', hx'⟩
          · simp only [hlim] at hchk; exact nomatch hchk
  | compositional allowNativePrims hrun hseeds htopo =>
    have hCompCore : ∀ (p : PrimEnable) (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep),
        (match execInterleavedFinalLoop (resolveEvEntries rt blake3PureWords st rt.evidence).1
            (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps with
         | none => none
         | some (ctx', limit', env') =>
           match Nat.beq limit' planned.length with
           | true => some (ctx', env')
           | false => none) = some res →
        StepsTopoCovered (resolveEvEntries rt blake3PureWords st rt.evidence).1
          (mkFinalEnvWithPrim p (mkFinalTrie planned) 0) 0 Env.empty X steps X' →
        InterleavedStepsGlue (resolveEvEntries rt blake3PureWords st rt.evidence).1
          (mkFinalEnvWithPrim p (mkFinalTrie planned) 0) 0 Env.empty X steps X' ∧
        EnvExt X X' ∧ EnvModelTU V .verified X' ∧ NoProjFnNames X' ∧ EnvExtCoherent res.2 X' := by
      intro p planned steps hrun' htp
      cases hexec : execInterleavedFinalLoop (resolveEvEntries rt blake3PureWords st rt.evidence).1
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
          have hag0 : EnvAgree (mkFinalEnvWithPrim p (mkFinalTrie planned) 0).trie 0 Env.empty :=
            mkFinalTrie_agree planned
          exact interleavedStepsGlue_of_topoCovered V (mkFinalTrie_inv planned)
            (mkFinalTrie_wf planned) hag0
            (NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf))
            (FinalCapsMatch.mkFinalEnvWithPrim (prim := p) hag0)
            StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
            (PrimEnableValidND.empty p) hM hnpf
            (EnvExtCoherent.of_envExt (envExt_empty X)) hexec htp
    cases allowNativePrims with
    | false =>
      have hrun0 := hrun; unfold runInterleavedWith at hrun0; dsimp only at hrun0
      cases hplan : planInterleavedLoop rt blake3PureWords st
          (resolveEvEntries rt blake3PureWords st rt.evidence).2 .empty
          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
            natOps := true, natAssumed := false } [] st.order with
      | none => rw [hplan] at hrun0; exact nomatch hrun0
      | some ps =>
        obtain ⟨planned, steps⟩ := ps; rw [hplan] at hrun0; dsimp only at hrun0
        obtain ⟨hGlue, hXX', hM', hnpf', hx'⟩ := hCompCore PrimEnable.none planned steps hrun0 (htopo planned steps hplan)
        exact ⟨.compositional false planned steps hplan hrun hseeds hGlue, hXX', hM', hnpf', hx'⟩
    | true =>
      have hrun0 := hrun; unfold runInterleavedWith at hrun0; dsimp only at hrun0
      cases hplan : planInterleavedLoop rt blake3PureWords st
          (resolveEvEntries rt blake3PureWords st rt.evidence).2 .empty
          { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
            natOps := true, natAssumed := true } [] st.order with
      | none => rw [hplan] at hrun0; exact nomatch hrun0
      | some ps =>
        obtain ⟨planned, steps⟩ := ps; rw [hplan] at hrun0; dsimp only at hrun0
        obtain ⟨hGlue, hXX', hM', hnpf', hx'⟩ :=
          hCompCore (primEnableForPlan (mkFinalTrie planned) steps) planned steps hrun0 (htopo planned steps hplan)
        exact ⟨.compositional true planned steps hplan hrun hseeds hGlue, hXX', hM', hnpf', hx'⟩

/-! ### 1.3 Arbitrary-Length `n`-Shard Topological DAG (`TopoExecDAG` & `TopoShardOrdered`) -/

/-- **Arbitrary-length `n`-shard topological DAG ordering (`TopoExecDAG`):**
inductively witnesses a finite topologically ordered dependency-closed execution chain
`X₀ → X₁ → ... → X_n` across any finite list `execs` of length `n = execs.length`, where each
shard `i` glues cleanly onto `X_i` (covering all assumed dependencies from `X₀` plus shards
`0 .. i-1`) via `ShardTopoStep`. Completely universe-free! -/
inductive TopoExecDAG (rtB : WRoleTable) :
    Env .anon → List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon)) →
    Env .anon → Prop where
  | nil (X : Env .anon) : TopoExecDAG rtB X [] X
  | cons {X X1 Xfin : Env .anon}
      {st : LoadedEnv} {seeds : List DigestWords} {res : FinalEnv .anon × Env .anon}
      {rest : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
      (hstep : ShardTopoStep rtB st seeds res X X1)
      (hrest : TopoExecDAG rtB X1 rest Xfin) :
      TopoExecDAG rtB X ((st, seeds, res) :: rest) Xfin

/-- Concatenation of two adjacent topological shard DAGs (`execs₁ ++ execs₂`). -/
theorem TopoExecDAG.trans {rtB : WRoleTable} {X0 X1 X2 : Env .anon}
    {execs1 execs2 : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (h1 : TopoExecDAG rtB X0 execs1 X1) (h2 : TopoExecDAG rtB X1 execs2 X2) :
    TopoExecDAG rtB X0 (execs1 ++ execs2) X2 := by
  induction h1 with
  | nil _ => exact h2
  | cons hstep _ ih => exact .cons hstep (ih h2)

/-- Append a single topologically covered shard at the tail of an existing `TopoExecDAG`. -/
theorem TopoExecDAG.snoc {rtB : WRoleTable} {X0 X1 X2 : Env .anon}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    {st : LoadedEnv} {seeds : List DigestWords} {res : FinalEnv .anon × Env .anon}
    (hpref : TopoExecDAG rtB X0 execs X1)
    (hlast : ShardTopoStep rtB st seeds res X1 X2) :
    TopoExecDAG rtB X0 (execs ++ [(st, seeds, res)]) X2 :=
  hpref.trans (.cons hlast (.nil X2))

/-- **Indexed `Fin n` Constructor for `TopoExecDAG`:**
builds `TopoExecDAG rtB X₀ execs (accEnv ⟨execs.length, _⟩)` for ANY finite list `execs` of length
`n = execs.length` from a sequence of accumulated environments `accEnv : Fin (n + 1) → Env .anon`
starting at `accEnv 0 = X₀` with a per-index `ShardTopoStep` from `accEnv i` to `accEnv (i + 1)`. -/
theorem TopoExecDAG.of_indexed {rtB : WRoleTable} {X₀ : Env .anon}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (accEnv : Fin (execs.length + 1) → Env .anon)
    (h0 : accEnv ⟨0, Nat.zero_lt_succ _⟩ = X₀)
    (hstep : ∀ i : Fin execs.length,
      ShardTopoStep rtB (execs[i.1]'i.2).1 (execs[i.1]'i.2).2.1 (execs[i.1]'i.2).2.2
        (accEnv ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (accEnv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) :
    TopoExecDAG rtB X₀ execs (accEnv ⟨execs.length, Nat.lt_succ_self _⟩) := by
  induction execs generalizing X₀ with
  | nil =>
    rw [← h0]; exact .nil _
  | cons hd tl ih =>
    obtain ⟨st, seeds, res⟩ := hd
    have hfirst : ShardTopoStep rtB st seeds res X₀ (accEnv ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) := by
      rw [← h0]
      exact hstep ⟨0, Nat.zero_lt_succ _⟩
    let accTail : Fin (tl.length + 1) → Env .anon :=
      fun j => accEnv ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    have hrest : TopoExecDAG rtB (accEnv ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) tl
        (accTail ⟨tl.length, Nat.lt_succ_self _⟩) :=
      ih accTail rfl (fun i => hstep ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
    exact .cons hfirst hrest

/-- Concatenation of two adjacent `ShardExecChain` derivations. -/
theorem shardExecChain_trans {rtB : WRoleTable} {X0 X1 X2 : Env .anon}
    {execs1 execs2 : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (h1 : ShardExecChain rtB X0 execs1 X1) (h2 : ShardExecChain rtB X1 execs2 X2) :
    ShardExecChain rtB X0 (execs1 ++ execs2) X2 := by
  induction h1 with
  | nil _ => exact h2
  | cons hstep _ ih => exact .cons hstep (ih h2)

/-- **General Arbitrary-Length `n`-Shard Induction Theorem (`shardExecChain_of_topoOrdered`, `S8-08` part 1):**
for ANY finite list of shard executions `execs` (of arbitrary length `n = execs.length`) starting
from ANY store-invariant base environment `StoreInv X₀`, a topological dependency-closed DAG
witness `TopoExecDAG rtB X₀ execs Xfin` constructively yields:
- a full `ShardExecChain rtB X₀ execs Xfin`,
- `EnvExt X₀ Xfin` (every base constant preserved in `Xfin`),
- `StoreInv Xfin`, and
- `∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin`!

Generalizes `PartitionGlue.partitionGluesChain_inhabited_two_shard` from hardcoded `n = 2` to
arbitrary finite `n : Nat` (completely universe-free). -/
theorem shardExecChain_of_topoOrdered (V : Type w) [SetTheory V]
    {rtB : WRoleTable} {X₀ Xfin : Env .anon}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (hM0 : EnvModelTU V .verified X₀) (hnpf0 : NoProjFnNames X₀)
    (hTopo : TopoExecDAG rtB X₀ execs Xfin) :
    ShardExecChain rtB X₀ execs Xfin ∧
    EnvExt X₀ Xfin ∧
    EnvModelTU V .verified Xfin ∧
    NoProjFnNames Xfin ∧
    (∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin) := by
  induction hTopo with
  | nil X =>
    exact ⟨.nil X, EnvExt.refl X, hM0, hnpf0, fun j => Fin.elim0 j⟩
  | @cons X X1 Xfin st seeds res rest hstep _ ih =>
    obtain ⟨hGlue1, hXX1, hM1, hnpf1, hx1⟩ := shardGluesFrom_of_topoStep V hM0 hnpf0 hstep
    obtain ⟨hChainRest, hX1Fin, hMFin, hnpfFin, hExtRest⟩ := ih hM1 hnpf1
    refine ⟨.cons hGlue1 hChainRest, hXX1.trans hX1Fin, hMFin, hnpfFin, fun j => ?_⟩
    cases j with
    | mk idx hidx =>
      cases idx with
      | zero => exact hx1.trans (EnvExtCoherent.of_envExt hX1Fin)
      | succ k => exact hExtRest ⟨k, Nat.lt_of_succ_lt_succ hidx⟩

/-- **Full Soundness of Any Finite `n`-Shard Topological DAG (`shardExecChain_sound_of_topoOrdered`):**
composes `shardExecChain_of_topoOrdered` with `PartitionGlue.shardExecChain_sound`, lifting any
`EnvModelTU V .verified X₀` + `NoProjFnNames X₀` and `TopoExecDAG rtB X₀ execs Xfin` directly to `ShardExecChain`,
`EnvExt X₀ Xfin`, `EnvModelT V .verified Xfin`, `PartitionScheduleFrom`, per-shard
`EnvExtCoherent`, per-shard `SeedStoredInEnv`, and per-shard `ShardDeclKeptIn`. -/
theorem shardExecChain_sound_of_topoOrdered (V : Type w) [SetTheory V]
    {rtB : WRoleTable} {X₀ Xfin : Env .anon}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (hM0 : EnvModelTU V .verified X₀) (hnpf0 : NoProjFnNames X₀)
    (hTopo : TopoExecDAG rtB X₀ execs Xfin) :
    ShardExecChain rtB X₀ execs Xfin ∧
    EnvExt X₀ Xfin ∧
    EnvModelT V .verified Xfin ∧
    PartitionScheduleFrom execs.length X₀ (fun j => (execs[j.1]'j.2).2.2.2) Xfin ∧
    (∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin) ∧
    (∀ j : Fin execs.length, ∀ a ∈ (execs[j.1]'j.2).2.1,
      SeedStoredInEnv rtB blake3PureWords (execs[j.1]'j.2).1 Xfin a) ∧
    (∀ j : Fin execs.length, ShardDeclKeptIn rtB (execs[j.1]'j.2).1 Xfin) := by
  have hChain : ShardExecChain rtB X₀ execs Xfin :=
    (shardExecChain_of_topoOrdered V hM0 hnpf0 hTopo).1
  obtain ⟨hExt, hMFin, hSched, hExtLeaf, hSeeds, hKept⟩ := shardExecChain_sound V hM0 hnpf0 hChain
  exact ⟨hChain, hExt, hMFin, hSched, hExtLeaf, hSeeds, hKept⟩

/-- Universe-free core topological ordering & dependency-closure predicate for a binding leaf
`(pB, b)` and an arbitrary finite list `shards : List ShardLeafInput`:
for the uniquely determined binding leaf witness `(rtB, ..., resB)` (`BindingLeafWitness`) and
uniquely determined collector-pinned shard executions `execs` matching `rtB` (`ShardPreparedAt`),
`execs` forms a topologically ordered dependency-closed DAG `TopoExecDAG rtB resB.2 execs X_fin`
starting from the verified binding environment `resB.2`. -/
def TopoShardOrderedCore (pB : VerifyParams) (b : Address) (shards : List ShardLeafInput) : Prop :=
  ∀ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
    (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
    (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))),
    BindingLeafWitness pB b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    ∃ X_fin, TopoExecDAG rtB resB.2 execs X_fin

/-- **Topological Shard Ordering & Dependency Closure (`TopoShardOrdered`, `S8-08` part 1):**
structural topological DAG condition parameterized in the exact `(V : Type w) [SetTheory V]`
signature matching `PartitionOrderedCoherent` (definitionally equal to the universe-free
`TopoShardOrderedCore pB b shards`). -/
def TopoShardOrdered (_V : Type w) [_inst : SetTheory _V]
    (pB : VerifyParams) (b : Address) (shards : List ShardLeafInput) : Prop :=
  TopoShardOrderedCore pB b shards

private theorem forall₂_shardPreparedAt_unique {rtB : WRoleTable} {b : Address}
    {shards : List ShardLeafInput}
    {execs1 execs2 : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (h1 : List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs1)
    (h2 : List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs2) :
    execs1 = execs2 := by
  induction h1 generalizing execs2 with
  | nil =>
    cases h2; rfl
  | @cons s ex1 ss es1 hHead _ ih =>
    cases h2 with
    | cons hHead2 hTail2 =>
      rcases ex1 with ⟨st1, sd1, r1⟩
      rename_i ex2 es2
      rcases ex2 with ⟨st2, sd2, r2⟩
      obtain ⟨_, hst, hsd, hr⟩ := shardPreparedAt_unique hHead hHead2
      have hPair : (st1, sd1, r1) = (st2, sd2, r2) := Prod.ext hst (Prod.ext hsd hr)
      rw [hPair, ih hTail2]

/-- **0-Shard `TopoShardOrdered` (Unconditional):**
an empty shard list is unconditionally topologically ordered over ANY binding leaf `(pB, b)`. -/
theorem topoShardOrdered_nil (V : Type w) [SetTheory V] (pB : VerifyParams) (b : Address) :
    TopoShardOrdered V pB b [] := by
  intro _ _ _ _ _ resB execs _ hF2
  cases hF2
  exact ⟨resB.2, .nil resB.2⟩

/-- **Singleton-Witness Constructor for `TopoShardOrdered` (via Collector Determinism):**
because `bindingLeafWitness_unique` and `shardPreparedAt_unique` uniquely determine
`(rtB, ..., resB)` and `execs` from `(pB, b, shards)`, exhibiting `TopoExecDAG` on the SINGLE
concrete binding/shard witness discharges `TopoShardOrdered V pB b shards`. -/
theorem topoShardOrdered_of_witness (V : Type w) [SetTheory V]
    {pB : VerifyParams} {b : Address} {shards : List ShardLeafInput}
    {rtB : WRoleTable} {stB : LoadedEnv} {dsB : List (Declaration .anon)}
    {evB : Evidences .anon} {preB : Bool} {resB : FinalEnv .anon × Env .anon}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    {X_fin : Env .anon}
    (hBindW : BindingLeafWitness pB b rtB stB dsB evB preB resB)
    (hF2 : List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs)
    (hDAG : TopoExecDAG rtB resB.2 execs X_fin) :
    TopoShardOrdered V pB b shards := by
  intro rtB' stB' dsB' evB' preB' resB' execs' hBindW' hF2'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := bindingLeafWitness_unique hBindW hBindW'
  have hExEq : execs = execs' := forall₂_shardPreparedAt_unique hF2 hF2'
  subst hExEq
  exact ⟨X_fin, hDAG⟩

/-- **Indexed `Fin n` Constructor for `TopoShardOrdered`:**
builds `TopoShardOrdered V pB b shards` from a concrete binding witness, `Forall₂ ShardPreparedAt`,
and an indexed sequence `accEnv : Fin (execs.length + 1) → Env .anon` of accumulated verified
environments with `accEnv 0 = resB.2` and per-shard `ShardTopoStep`. -/
theorem topoShardOrdered_of_indexed (V : Type w) [SetTheory V]
    {pB : VerifyParams} {b : Address} {shards : List ShardLeafInput}
    {rtB : WRoleTable} {stB : LoadedEnv} {dsB : List (Declaration .anon)}
    {evB : Evidences .anon} {preB : Bool} {resB : FinalEnv .anon × Env .anon}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (hBindW : BindingLeafWitness pB b rtB stB dsB evB preB resB)
    (hF2 : List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs)
    (accEnv : Fin (execs.length + 1) → Env .anon)
    (h0 : accEnv ⟨0, Nat.zero_lt_succ _⟩ = resB.2)
    (hstep : ∀ i : Fin execs.length,
      ShardTopoStep rtB (execs[i.1]'i.2).1 (execs[i.1]'i.2).2.1 (execs[i.1]'i.2).2.2
        (accEnv ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (accEnv ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) :
    TopoShardOrdered V pB b shards :=
  topoShardOrdered_of_witness V hBindW hF2 (TopoExecDAG.of_indexed accEnv h0 hstep)

/-- **Main Discharger (`partitionOrderedCoherent_of_topoOrdered`, `S8-08` part 1):**
constructs `PartitionGlue.PartitionOrderedCoherent V pB b shards` for ANY finite list
`shards : List ShardLeafInput` directly from `TopoShardOrdered V pB b shards`! -/
theorem partitionOrderedCoherent_of_topoOrdered (V : Type w) [SetTheory V]
    {pB : VerifyParams} {b : Address} {shards : List ShardLeafInput}
    (hTopo : TopoShardOrdered V pB b shards) :
    PartitionOrderedCoherent V pB b shards := by
  intro rtB stB dsB evB preB resB execs hBindW hF2
  obtain ⟨X_fin, hDAG⟩ := hTopo rtB stB dsB evB preB resB execs hBindW hF2
  obtain ⟨hMB, hnpfB, _, _, _⟩ := runCertifiedKernelTrie_envModelTU_facts V hBindW.2.2.2.2.1
  exact ⟨X_fin, (shardExecChain_of_topoOrdered V hMB hnpfB hDAG).1⟩

/-! ### 1.4 Concrete Multi-Shard Non-Vacuity Witnesses (0, 1, 2, 3, and Arbitrary `n + 2` Shards) -/

private theorem noLateModel_empty (X : Env .anon) : NoLateModel Env.empty X :=
  fun hf => nomatch hf

private theorem noLateModel_witnessCi1 (X : Env .anon) : NoLateModel ⟨[witnessCi1]⟩ X := by
  intro k cv mI rP rules hf
  unfold Env.find? at hf
  simp only [List.find?_cons, witnessCi1, ConstantInfo.name, ConstantInfo.toConstantVal] at hf
  split at hf
  · exact nomatch hf
  · exact nomatch hf

private theorem coherentAdded_witnessCi1 :
    CoherentAdded Env.empty ⟨[witnessCi1]⟩ [witnessCi1] where
  coherent := fun ci hci => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
    subst hci
    exact ⟨witnessCi1, by decide, ConstCoherent.refl _⟩
  tablesMatch := fun ci hci _ _ hEq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
    subst hci; exact nomatch hEq
  noBackTable := fun _ _ _ _ _ hf => nomatch hf

private theorem witness_shard1_facts :
    let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
    let res1 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx0 1, ⟨[witnessCi1]⟩)
    checkDeclTrieFinal claimKernelFuel true [] (ctx0, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps ctx0 1, 1, ⟨[witnessCi1]⟩) ∧
    runInterleavedWith false default blake3PureWords witnessStDefn = some res1 ∧
    seedsStored default blake3PureWords witnessStDefn res1.1.trie [witnessAddr1] = true := by
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
  let res1 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx0 1, ⟨[witnessCi1]⟩)
  have hchk1 : checkDeclTrieFinal claimKernelFuel true [] (ctx0, 0, Env.empty) witnessDecl1 =
      .ok (refreshFinalEnvCaps ctx0 1, 1, ⟨[witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness1 fk
  have hloop1 : checkDeclsTrieFinalLoop claimKernelFuel true [] (ctx0, 0, Env.empty) [witnessDecl1] =
      .ok (refreshFinalEnvCaps ctx0 1, 1, ⟨[witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk1]
  have hrun1 : runInterleavedWith false default blake3PureWords witnessStDefn = some res1 := by
    have hev : resolveEvEntries default blake3PureWords witnessStDefn
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith; dsimp only; rw [hev]; dsimp only
    rw [plan_witnessDefn]; dsimp only [execInterleavedFinalLoop]
    rw [hloop1]; rfl
  exact ⟨hchk1, hrun1, rfl⟩

private theorem witness_shard1_topoStep :
    let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
    let res1 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx0 1, ⟨[witnessCi1]⟩)
    ShardTopoStep default witnessStDefn [witnessAddr1] res1 Env.empty ⟨[witnessCi1]⟩ := by
  obtain ⟨hchk1, hrun1, hseeds1⟩ := witness_shard1_facts
  refine .compositional false hrun1 hseeds1 (fun planned steps hp => ?_)
  have hEq := Option.some.inj (hp.symm.trans plan_witnessDefn)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  have hloop1 : checkDeclsTrieFinalLoop claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0, 0, Env.empty)
      [witnessDecl1] =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk1]
  have hev : (resolveEvEntries default blake3PureWords witnessStDefn
      (default : WRoleTable).evidence).1 = [] := rfl
  dsimp only [StepsTopoCovered, shardPrimEnable]
  rw [hev, hloop1]; dsimp only
  refine ⟨⟨[witnessCi1]⟩, ?_, rfl⟩
  unfold DeclsTopoCovered; rw [hchk1]; dsimp only
  left
  refine ⟨⟨noLateModel_empty Env.empty, rfl, (fun _ _ h _ => by cases h), ?_⟩, rfl⟩
  intro c hc _ _ hEq
  rw [addedSlice_empty_singleton] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; exact nomatch hEq

private theorem witness_shard1_idemp_topoStep {X : Env .anon}
    (hExt : EnvExt ⟨[witnessCi1]⟩ X) :
    let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
    let res1 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx0 1, ⟨[witnessCi1]⟩)
    ShardTopoStep default witnessStDefn [witnessAddr1] res1 X X := by
  obtain ⟨hchk1, hrun1, hseeds1⟩ := witness_shard1_facts
  refine .compositional false hrun1 hseeds1 (fun planned steps hp => ?_)
  have hEq := Option.some.inj (hp.symm.trans plan_witnessDefn)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  have hloop1 : checkDeclsTrieFinalLoop claimKernelFuel true []
      (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0, 0, Env.empty)
      [witnessDecl1] =
      .ok (refreshFinalEnvCaps (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0) 1,
        1, ⟨[witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk1]
  have hev : (resolveEvEntries default blake3PureWords witnessStDefn
      (default : WRoleTable).evidence).1 = [] := rfl
  dsimp only [StepsTopoCovered, shardPrimEnable]
  rw [hev, hloop1]; dsimp only
  refine ⟨X, ?_, rfl⟩
  unfold DeclsTopoCovered; rw [hchk1]; dsimp only
  right
  refine ⟨?_, rfl⟩
  rw [addedSlice_empty_singleton]
  exact coherentAdded_weaken hExt coherentAdded_witnessCi1

private theorem witness_shard2_topoStep :
    let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0
    let ctx1 := refreshFinalEnvCaps ctx0 1
    let res2 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx1 2, ⟨[witnessCi4, witnessCi1]⟩)
    ShardTopoStep default witnessStAssumedAndOwned [witnessAddr4] res2
      ⟨[witnessCi1]⟩ ⟨[witnessCi4, witnessCi1]⟩ := by
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0
  let ctx1 := refreshFinalEnvCaps ctx0 1
  let ctx2 := refreshFinalEnvCaps ctx1 2
  have hadv1 : advanceAssumedListFinal (ctx0, 0, Env.empty) [witnessCi1] =
      some (ctx1, 1, ⟨[witnessCi1]⟩) := rfl
  have hchk4 : checkDeclTrieFinal claimKernelFuel true [] (ctx1, 1, ⟨[witnessCi1]⟩) witnessDecl4 =
      .ok (ctx2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    rw [hfk]; exact checkDecl_witness4 fk
  have hloop4 : checkDeclsTrieFinalLoop claimKernelFuel true [] (ctx1, 1, ⟨[witnessCi1]⟩)
      [witnessDecl4] = .ok (ctx2, 2, ⟨[witnessCi4, witnessCi1]⟩) := by
    simp only [checkDeclsTrieFinalLoop, hchk4]
  have hrun2 : runInterleavedWith false default blake3PureWords witnessStAssumedAndOwned =
      some (ctx2, ⟨[witnessCi4, witnessCi1]⟩) := by
    have hev : resolveEvEntries default blake3PureWords witnessStAssumedAndOwned
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith; dsimp only; rw [hev]; dsimp only
    rw [plan_witnessAssumedAndOwned]
    unfold execInterleavedFinalLoop; dsimp only
    rw [hadv1]
    unfold execInterleavedFinalLoop; dsimp only
    rw [hloop4]; rfl
  have hseeds2 : seedsStored default blake3PureWords witnessStAssumedAndOwned
      ctx2.trie [witnessAddr4] = true := rfl
  have hcoh1 : CoherentAssumed Env.empty ⟨[witnessCi1]⟩ [witnessCi1] :=
    { coherent := fun ci hci => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci
        exact ⟨witnessCi1, by decide, ConstCoherent.refl _⟩
      tablesMatch := fun ci hci _ _ hEq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
        subst hci; exact nomatch hEq
      noBackTable := fun _ _ _ _ _ hf => nomatch hf }
  have hbatch1 : AssumedBatchCoherent Env.empty ⟨[witnessCi1]⟩ PrimEnable.none [witnessCi1] :=
    assumedBatchCoherent_of_singleton hcoh1
      ⟨rfl, (fun _ _ _ h => by cases h; rfl), (fun _ _ _ _ h => nomatch h), (fun _ h => nomatch h)⟩
      (fun _ h => nomatch h)
      ⟨by decide, by decide⟩
  refine .compositional false hrun2 hseeds2 (fun planned steps hp => ?_)
  have hEq := Option.some.inj (hp.symm.trans plan_witnessAssumedAndOwned)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  have hev : (resolveEvEntries default blake3PureWords witnessStAssumedAndOwned
      (default : WRoleTable).evidence).1 = [] := rfl
  dsimp only [StepsTopoCovered, shardPrimEnable]
  rw [hev, hadv1]; dsimp only
  refine ⟨hbatch1, ?_⟩
  rw [hloop4]; dsimp only
  refine ⟨⟨[witnessCi4, witnessCi1]⟩, ?_, rfl⟩
  unfold DeclsTopoCovered; rw [hchk4]; dsimp only
  left
  refine ⟨⟨noLateModel_witnessCi1 _, by unfold DeclFresh witnessDecl4; decide,
    (fun _ _ h _ => by cases h), ?_⟩, ?_⟩
  · intro c hc _ _ hEq
    rw [addedSlice_cons] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact nomatch hEq
  · rw [addedSlice_cons]; rfl

/-- **Non-Vacuity Witness 0 (0-Shard `TopoExecDAG` + `TopoShardOrdered`):**
constructs the empty topological DAG for any `(rtB, X₀)` and unconditionally inhabits
`TopoShardOrdered W pB b []` for any `(pB, b)`. -/
theorem topoExecDAG_zero_shard (W : Type u) [SetTheory W]
    (rtB : WRoleTable) (X₀ : Env .anon) (pB : VerifyParams) (b : Address)
    (hM0 : EnvModelT W .verified X₀) :
    TopoExecDAG rtB X₀ [] X₀ ∧
    ShardExecChain rtB X₀ [] X₀ ∧
    EnvModelT W .verified X₀ ∧
    TopoShardOrdered W pB b [] := by
  have hDAG : TopoExecDAG rtB X₀ [] X₀ := .nil X₀
  have hChain : ShardExecChain rtB X₀ [] X₀ := .nil X₀
  exact ⟨hDAG, hChain, hM0, topoShardOrdered_nil W pB b⟩

/-- **Non-Vacuity Witness 1 (1-Shard Compositional `TopoExecDAG`):**
single fresh definition shard (`d₁ : Type 0 := Prop`) glued from `Env.empty` via
`shardExecChain_sound_of_topoOrdered`. -/
theorem topoExecDAG_one_shard_witness (W : Type u) [SetTheory W] :
    ∃ (res1 : FinalEnv .anon × Env .anon),
      TopoExecDAG default Env.empty [(witnessStDefn, [witnessAddr1], res1)] ⟨[witnessCi1]⟩ ∧
      ShardExecChain default Env.empty [(witnessStDefn, [witnessAddr1], res1)] ⟨[witnessCi1]⟩ ∧
      EnvModelT W .verified ⟨[witnessCi1]⟩ ∧
      Ix.Kernel.Consistent ⟨[witnessCi1]⟩ ∧
      SeedStoredInEnv default blake3PureWords witnessStDefn ⟨[witnessCi1]⟩ witnessAddr1 := by
  let ctx0 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
  let res1 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx0 1, ⟨[witnessCi1]⟩)
  have hDAG : TopoExecDAG default Env.empty [(witnessStDefn, [witnessAddr1], res1)] ⟨[witnessCi1]⟩ :=
    .cons witness_shard1_topoStep (.nil _)
  obtain ⟨hChain, _, hMW, hSchedW, _, hSeedsW, _⟩ :=
    shardExecChain_sound_of_topoOrdered W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hDAG
  obtain ⟨_, _, _, hConsW, _⟩ :=
    partitionScheduleFrom_envModelT W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hSchedW
  exact ⟨res1, hDAG, hChain, hMW, hConsW,
    hSeedsW ⟨0, Nat.zero_lt_succ 0⟩ witnessAddr1 List.mem_cons_self⟩

private theorem wExprDepthFuel_eq_add8_sq8 : ∃ fw, wExprDepthFuel = fw + 8 :=
  ⟨wExprDepthFuel - 8, by unfold wExprDepthFuel; omega⟩

private theorem convertRootSlotCtx_sort_eq_sq8 (rctx : RootConvCtx) (rootIdx uIdx : Nat)
    (u : Ix.Kernel.Level)
    (hnb : lookupBinderTree rctx.rootTree rootIdx 0 = none)
    (hu : idxLevelLookup rctx.actx.conv.univsTree uIdx = some u) :
    convertRootSlotCtx rctx rootIdx (.sort uIdx) = .okPre (.sort u) := by
  obtain ⟨fw, hfw⟩ := wExprDepthFuel_eq_add8_sq8
  unfold convertRootSlotCtx
  rw [hnb, hfw]
  dsimp only [convPlainSlotFuel, convPlainSlotColdFuel]
  rw [hu]

private theorem wSingleton_witness1_sq8 :
    wSingletonToDeclPre default witnessAddr1 witnessWConst1 .opaque .empty =
      some (witnessDecl1, true) := by
  unfold wSingletonToDeclPre
  dsimp only [witnessWConst1]
  rw [convertRootSlotCtx_sort_eq_sq8 _ 0 1 (.succ .zero) rfl rfl]
  rw [convertRootSlotCtx_sort_eq_sq8 _ 1 0 .zero rfl rfl]
  rfl

/-- **Non-Vacuity Witness 1b (1-Shard Self-Contained `ShardTopoStep.selfContained`):**
inhabits the `selfContained` constructor of `ShardTopoStep` & `TopoExecDAG` using
`selfContainedLeafCoherent_inhabited_defn` on `[witnessDecl1]`! -/
theorem topoExecDAG_one_shard_selfContained_witness (W : Type u) [SetTheory W] :
    ∃ (res1 : FinalEnv .anon × Env .anon),
      buildDeclsFromLoaded default blake3PureWords witnessStDefn = some ([witnessDecl1], [], true) ∧
      ShardTopoStep default witnessStDefn [witnessAddr1] res1 Env.empty ⟨[witnessCi1]⟩ ∧
      TopoExecDAG default Env.empty [(witnessStDefn, [witnessAddr1], res1)] ⟨[witnessCi1]⟩ ∧
      ShardExecChain default Env.empty [(witnessStDefn, [witnessAddr1], res1)] ⟨[witnessCi1]⟩ ∧
      EnvModelT W .verified ⟨[witnessCi1]⟩ ∧
      Ix.Kernel.Consistent ⟨[witnessCi1]⟩ := by
  obtain ⟨_, res1, hrun1⟩ := selfContainedLeafCoherent_inhabited_defn
  have hbuild1 : buildDeclsFromLoaded default blake3PureWords witnessStDefn =
      some ([witnessDecl1], [], true) := by
    unfold buildDeclsFromLoaded
    have hev : resolveEvEntries default blake3PureWords witnessStDefn
        (default : WRoleTable).evidence = ([], true) := rfl
    rw [hev]; dsimp only
    have hord : witnessStDefn.order = [witnessAddr1] := rfl
    rw [hord]
    unfold buildDeclsFromLoaded.buildList
    have hna : addrSetContains witnessStDefn.assumedSet witnessAddr1 = false := rfl
    have hlk : constTrieLookup witnessStDefn.consts witnessAddr1 =
        some { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } := rfl
    rw [hna, hlk]; dsimp only [hintOfTag]
    have hinfo : witnessWConst1.info = .defn (WDef.mk .defn .safe 0 0 (.sort 1) (.sort 0)) := rfl
    have hbl : witnessStDefn.blobs = .empty := rfl
    rw [hinfo, hbl]; dsimp only
    rw [wSingleton_witness1_sq8]; rfl
  have hplanSC : planDeclsFinalFrom true KeyTrie.empty Env.empty [witnessDecl1] = some [witnessCi1] := rfl
  have hUnpack : ∃ c' e',
      checkDeclTrieFinal claimKernelFuel true []
        (mkFinalEnv (mkFinalTrie [witnessCi1]) 0, 0, Env.empty) witnessDecl1 = .ok (c', 1, e') ∧
      res1 = (c', e') := by
    have hr := hrun1
    unfold runCertifiedKernelTrie at hr
    rw [hplanSC] at hr; dsimp only at hr
    unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hr
    dsimp only at hr
    rw [addedRecCtorsOkIdx_empty_false_sq8] at hr
    simp only [Bool.false_eq_true, ↓reduceIte] at hr
    have hmkEq : mkFinalTrieFrom (Env.empty (md := .anon)) [witnessCi1] = mkFinalTrie [witnessCi1] := rfl
    have hlen0 : (Env.empty (md := .anon)).consts.length = 0 := rfl
    have hnat0 : (!listHasNatOpRoleFO (Env.empty (md := .anon)).consts) = true := rfl
    have hctx0 : mkFinalEnvWith true (mkFinalTrie [witnessCi1]) 0 = mkFinalEnv (mkFinalTrie [witnessCi1]) 0 := rfl
    rw [hmkEq, hlen0, Nat.zero_add, hnat0, hctx0] at hr
    unfold checkDeclsTrieFinalLoop at hr
    cases hc : checkDeclTrieFinal claimKernelFuel true []
        (mkFinalEnv (mkFinalTrie [witnessCi1]) 0, 0, Env.empty) witnessDecl1 with
    | error _ => rw [hc] at hr; exact nomatch hr
    | ok st =>
      obtain ⟨c', l', e'⟩ := st
      rw [hc] at hr; dsimp only [checkDeclsTrieFinalLoop, List.length] at hr
      cases hl : Nat.beq l' 1 with
      | false => simp only [hl, Bool.false_eq_true, ↓reduceIte] at hr; exact nomatch hr
      | true =>
        simp only [hl, ↓reduceIte] at hr
        have hl1 : l' = 1 := (natBeq_eq_true l' 1).mp hl
        subst hl1
        exact ⟨c', e', rfl, (Option.some.inj hr).symm⟩
  obtain ⟨c', e', hchk1, hres1Eq⟩ := hUnpack
  obtain ⟨_, _, hnla0⟩ := checkDeclTrieFinal_noLateAux (mkFinalTrie_inv [witnessCi1]) hchk1
  have hnlaLim0 : NoLateAux (mkFinalEnv (mkFinalTrie [witnessCi1]) 0).trie 0 :=
    hnla0 (NoLateAux.of_bound (fun _ _ _ h => mkFinalTrie_bound [witnessCi1] h))
  obtain ⟨ht1, _, _, hag1, _, _, _, hstep1⟩ := checkDeclTrieFinal_step_rulesJND
    (mkFinalTrie_inv [witnessCi1]) (mkFinalTrie_wf [witnessCi1]) (mkFinalTrie_agree [witnessCi1])
    hnlaLim0
    (FinalCapsMatch.mkFinalEnv (mkFinalTrie_agree [witnessCi1]))
    StoreInv.empty.wf RecCtorsResolved.empty NatOpGuardInv.empty
    (PrimEnableValidND.empty PrimEnable.none) hchk1
  have he'Eq : e' = ⟨[witnessCi1]⟩ := by
    rcases hstep1 with hEq | hrun
    · exfalso
      have hW := hag1 witnessKey1
      rw [hEq] at hW
      exact absurd hW (by decide)
    · obtain ⟨type', value', _, _, rfl, _, _⟩ := hrun
      have hW := hag1 witnessKey1
      dsimp only [mkFinalEnv, mkFinalEnvWith] at hW
      have hL : indexedFind? (mkFinalTrie [witnessCi1]) 1 witnessKey1 = some witnessCi1 := by decide
      have hR : (⟨ConstantInfo.defnInfo
          { name := witnessKey1, levelParams := [], type := type' }
          value' .opaque :: Env.empty.consts⟩ : Env .anon).find? witnessKey1 =
          some (.defnInfo { name := witnessKey1, levelParams := [], type := type' } value' .opaque) := by
        rw [Env.find?_cons]
        simp only [ConstantInfo.name, ConstantInfo.toConstantVal, ↓reduceIte]
      rw [hL, hR] at hW
      have hCiEq := Option.some.inj hW.symm
      rw [hCiEq]; rfl
  subst he'Eq
  have hseeds1 : seedsStored default blake3PureWords witnessStDefn res1.1.trie [witnessAddr1] = true := by
    rw [hres1Eq]; dsimp only; rw [ht1]; rfl
  have hStep : ShardTopoStep default witnessStDefn [witnessAddr1] res1 Env.empty ⟨[witnessCi1]⟩ := by
    refine .selfContained [witnessDecl1] [] true hbuild1 hrun1 hseeds1 (fun planned hp => ?_)
    have hEq := Option.some.inj (hp.symm.trans hplanSC)
    subst hEq
    unfold DeclsTopoCovered; rw [hchk1]; dsimp only
    left
    refine ⟨⟨noLateModel_empty Env.empty, rfl, (fun _ _ h _ => by cases h), ?_⟩, rfl⟩
    intro c hc _ _ hEq
    rw [addedSlice_empty_singleton] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact nomatch hEq
  have hDAG : TopoExecDAG default Env.empty [(witnessStDefn, [witnessAddr1], res1)] ⟨[witnessCi1]⟩ :=
    .cons hStep (.nil _)
  obtain ⟨hChain, _, hMW, hSchedW, _, _, _⟩ :=
    shardExecChain_sound_of_topoOrdered W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hDAG
  obtain ⟨_, _, _, hConsW, _⟩ :=
    partitionScheduleFrom_envModelT W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hSchedW
  exact ⟨res1, hbuild1, hStep, hDAG, hChain, hMW, hConsW⟩

/-- **Non-Vacuity Witness 2 (2-Shard Compositional DAG via `shardExecChain_sound_of_topoOrdered`):**
generalizes `PartitionGlue.partitionGluesChain_inhabited_two_shard` by proving `TopoExecDAG`
from purely local topological steps (`witness_shard1_topoStep` + `witness_shard2_topoStep`)
and deriving `ShardExecChain`, `EnvModelT W .verified`, `Consistent`, and `SeedStoredInEnv`
through `shardExecChain_sound_of_topoOrdered`! -/
theorem topoExecDAG_two_shard_witness (W : Type u) [SetTheory W] :
    ∃ (res1 res2 : FinalEnv .anon × Env .anon),
      TopoExecDAG default Env.empty
        [(witnessStDefn, [witnessAddr1], res1),
         (witnessStAssumedAndOwned, [witnessAddr4], res2)]
        ⟨[witnessCi4, witnessCi1]⟩ ∧
      ShardExecChain default Env.empty
        [(witnessStDefn, [witnessAddr1], res1),
         (witnessStAssumedAndOwned, [witnessAddr4], res2)]
        ⟨[witnessCi4, witnessCi1]⟩ ∧
      EnvModelT W .verified ⟨[witnessCi4, witnessCi1]⟩ ∧
      Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ ∧
      SeedStoredInEnv default blake3PureWords witnessStDefn ⟨[witnessCi4, witnessCi1]⟩ witnessAddr1 ∧
      SeedStoredInEnv default blake3PureWords witnessStAssumedAndOwned ⟨[witnessCi4, witnessCi1]⟩ witnessAddr4 := by
  let ctx0_1 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
  let res1 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx0_1 1, ⟨[witnessCi1]⟩)
  let ctx0_2 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0
  let res2 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps (refreshFinalEnvCaps ctx0_2 1) 2, ⟨[witnessCi4, witnessCi1]⟩)
  have hDAG : TopoExecDAG default Env.empty
      [(witnessStDefn, [witnessAddr1], res1),
       (witnessStAssumedAndOwned, [witnessAddr4], res2)]
      ⟨[witnessCi4, witnessCi1]⟩ :=
    .cons witness_shard1_topoStep (.cons witness_shard2_topoStep (.nil _))
  obtain ⟨hChain, _, hMW, hSchedW, _, hSeedsW, _⟩ :=
    shardExecChain_sound_of_topoOrdered W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hDAG
  obtain ⟨_, _, _, hConsW, _⟩ :=
    partitionScheduleFrom_envModelT W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hSchedW
  exact ⟨res1, res2, hDAG, hChain, hMW, hConsW,
    hSeedsW ⟨0, Nat.zero_lt_succ 1⟩ witnessAddr1 List.mem_cons_self,
    hSeedsW ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ witnessAddr4 List.mem_cons_self⟩

/-- **Non-Vacuity Witness 3 (3-Shard Compositional + Idempotent-Weakening DAG):**
genuinely extends the 2-shard witness to 3 shards:
- Shard 0 (`witnessStDefn`): fresh owned `d₁ : Type 0 := Prop` (`Env.empty → X₁`);
- Shard 1 (`witnessStAssumedAndOwned`): assumes `d₁` from `X₁`, owns `d₄ : Type 0 := d₁` (`X₁ → X₂`);
- Shard 2 (`witnessStDefn`): re-checks `d₁` idempotently against `X₂` via `coherentAdded_weaken`
  across `EnvExt X₁ X₂` (`X₂ → X₂`)! -/
theorem topoExecDAG_three_shard_witness (W : Type u) [SetTheory W] :
    ∃ (res1 res2 : FinalEnv .anon × Env .anon),
      TopoExecDAG default Env.empty
        [(witnessStDefn, [witnessAddr1], res1),
         (witnessStAssumedAndOwned, [witnessAddr4], res2),
         (witnessStDefn, [witnessAddr1], res1)]
        ⟨[witnessCi4, witnessCi1]⟩ ∧
      ShardExecChain default Env.empty
        [(witnessStDefn, [witnessAddr1], res1),
         (witnessStAssumedAndOwned, [witnessAddr4], res2),
         (witnessStDefn, [witnessAddr1], res1)]
        ⟨[witnessCi4, witnessCi1]⟩ ∧
      EnvModelT W .verified ⟨[witnessCi4, witnessCi1]⟩ ∧
      Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ ∧
      SeedStoredInEnv default blake3PureWords witnessStDefn ⟨[witnessCi4, witnessCi1]⟩ witnessAddr1 ∧
      SeedStoredInEnv default blake3PureWords witnessStAssumedAndOwned ⟨[witnessCi4, witnessCi1]⟩ witnessAddr4 := by
  let ctx0_1 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
  let res1 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx0_1 1, ⟨[witnessCi1]⟩)
  let ctx0_2 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0
  let res2 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps (refreshFinalEnvCaps ctx0_2 1) 2, ⟨[witnessCi4, witnessCi1]⟩)
  obtain ⟨_, _, hM1, hnpf1, _⟩ :=
    shardGluesFrom_of_topoStep W (EnvModelTU.empty (V := W)) NoProjFnNames.empty witness_shard1_topoStep
  have hExt12 : EnvExt ⟨[witnessCi1]⟩ ⟨[witnessCi4, witnessCi1]⟩ :=
    (shardGluesFrom_of_topoStep W hM1 hnpf1 witness_shard2_topoStep).2.1
  have hStep3 : ShardTopoStep default witnessStDefn [witnessAddr1] res1
      ⟨[witnessCi4, witnessCi1]⟩ ⟨[witnessCi4, witnessCi1]⟩ :=
    witness_shard1_idemp_topoStep hExt12
  have hDAG : TopoExecDAG default Env.empty
      [(witnessStDefn, [witnessAddr1], res1),
       (witnessStAssumedAndOwned, [witnessAddr4], res2),
       (witnessStDefn, [witnessAddr1], res1)]
      ⟨[witnessCi4, witnessCi1]⟩ :=
    .cons witness_shard1_topoStep (.cons witness_shard2_topoStep (.cons hStep3 (.nil _)))
  obtain ⟨hChain, _, hMW, hSchedW, _, hSeedsW, _⟩ :=
    shardExecChain_sound_of_topoOrdered W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hDAG
  obtain ⟨_, _, _, hConsW, _⟩ :=
    partitionScheduleFrom_envModelT W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hSchedW
  exact ⟨res1, res2, hDAG, hChain, hMW, hConsW,
    hSeedsW ⟨0, Nat.zero_lt_succ 2⟩ witnessAddr1 List.mem_cons_self,
    hSeedsW ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ witnessAddr4 List.mem_cons_self⟩

/-- **Non-Vacuity Witness 4 (Arbitrary-Length `(n + 2)`-Shard Concrete `TopoExecDAG` for EVERY `n : Nat`):**
proves constructive inhabitation of `TopoExecDAG`, `ShardExecChain`, `EnvModelT W .verified`,
`Ix.Kernel.Consistent`, and `PartitionScheduleFrom` for ANY finite shard count `n + 2`! -/
theorem topoExecDAG_n_shard_witness (n : Nat) (W : Type u) [SetTheory W] :
    ∃ (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))),
      execs.length = n + 2 ∧
      TopoExecDAG default Env.empty execs ⟨[witnessCi4, witnessCi1]⟩ ∧
      ShardExecChain default Env.empty execs ⟨[witnessCi4, witnessCi1]⟩ ∧
      EnvModelT W .verified ⟨[witnessCi4, witnessCi1]⟩ ∧
      Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ := by
  let ctx0_1 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1]) 0
  let res1 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps ctx0_1 1, ⟨[witnessCi1]⟩)
  let ctx0_2 := mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie [witnessCi1, witnessCi4]) 0
  let res2 : FinalEnv .anon × Env .anon := (refreshFinalEnvCaps (refreshFinalEnvCaps ctx0_2 1) 2, ⟨[witnessCi4, witnessCi1]⟩)
  obtain ⟨_, _, hM1, hnpf1, _⟩ :=
    shardGluesFrom_of_topoStep W (EnvModelTU.empty (V := W)) NoProjFnNames.empty witness_shard1_topoStep
  have hExt12 : EnvExt ⟨[witnessCi1]⟩ ⟨[witnessCi4, witnessCi1]⟩ :=
    (shardGluesFrom_of_topoStep W hM1 hnpf1 witness_shard2_topoStep).2.1
  have hStepIdemp : ShardTopoStep default witnessStDefn [witnessAddr1] res1
      ⟨[witnessCi4, witnessCi1]⟩ ⟨[witnessCi4, witnessCi1]⟩ :=
    witness_shard1_idemp_topoStep hExt12
  have hTail : ∀ k : Nat,
      TopoExecDAG default ⟨[witnessCi4, witnessCi1]⟩
        (List.replicate k (witnessStDefn, [witnessAddr1], res1))
        ⟨[witnessCi4, witnessCi1]⟩ := by
    intro k
    induction k with
    | zero => exact .nil _
    | succ k ih => exact .cons hStepIdemp ih
  let execs := (witnessStDefn, [witnessAddr1], res1) ::
    (witnessStAssumedAndOwned, [witnessAddr4], res2) ::
    List.replicate n (witnessStDefn, [witnessAddr1], res1)
  have hLen : execs.length = n + 2 := by
    simp only [execs, List.length_cons, List.length_replicate]
  have hDAG : TopoExecDAG default Env.empty execs ⟨[witnessCi4, witnessCi1]⟩ :=
    .cons witness_shard1_topoStep (.cons witness_shard2_topoStep (hTail n))
  obtain ⟨hChain, _, hMW, hSchedW, _, _, _⟩ :=
    shardExecChain_sound_of_topoOrdered W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hDAG
  obtain ⟨_, _, _, hConsW, _⟩ :=
    partitionScheduleFrom_envModelT W (EnvModelTU.empty (V := W)) NoProjFnNames.empty hSchedW
  exact ⟨execs, hLen, hDAG, hChain, hMW, hConsW⟩

/-! ## Section 2: `hCoh`-Free Composed Sharded Headlines (`S8-08` part 1) -/

/-- **`hCoh`-Free Strictly-Hashed, Byte-Tied Partition Gluing Headline:**
composes `partitionOrderedCoherent_of_topoOrdered` into
`PartitionGlue.gluePartition_actually_hashed_byte_tied`. -/
theorem gluePartition_actually_hashed_byte_tied_of_topoOrdered (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hTopo : TopoShardOrdered V pBind b shards) :
    ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes)) ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
      (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
      (X_final : Env .anon)
      (leafSts : Fin shards.length → LoadedEnv)
      (leafSeeds : Fin shards.length → List DigestWords)
      (leafRess : Fin shards.length → FinalEnv .anon × Env .anon),
      BindingLeafWitness pBind b rtB stB dsB evB preB resB ∧
      (∃ bsB, pBind.index.readRole (digestWordsOfAddress b) = some bsB ∧
        blake3PureWords bsB = digestWordsOfAddress b ∧
        parseWRoleTableExact bsB = some rtB ∧
        checkWRoleTable rtB = true) ∧
      Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals ∧
      (∀ p : PrimEnable, PrimEnableValidND p X_final ∧ PrimEnableValid p X_final) ∧
      EnvExt resB.2 X_final ∧
      EnvModelT V .verified X_final ∧
      (∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
      Ix.Kernel.Consistent X_final ∧
      (∀ c ∈ X_final.consts, c.toConstantVal.type = .const emptyName [] → False) ∧
      PartitionScheduleFrom shards.length resB.2 (fun j => (leafRess j).2) X_final ∧
      (∀ j : Fin shards.length, EnvExtCoherent (leafRess j).2 X_final) ∧
      (∀ s ∈ nonInertBindingAddrs rtB.bound, SeedStoredInEnv rtB blake3PureWords stB X_final s) ∧
      (∀ j : Fin shards.length,
        ShardPreparedAt rtB b (shards[j.1]'j.2) (leafSts j) (leafSeeds j) (leafRess j) ∧
        ∀ a ∈ leafSeeds j,
          SeedStoredInEnv rtB blake3PureWords (leafSts j) X_final a ∧
          SeedSingletonByteTied rtB (leafSts j) (shards[j.1]'j.2).params X_final a) :=
  gluePartition_actually_hashed_byte_tied.{w, u} V hPart
    (partitionOrderedCoherent_of_topoOrdered V hTopo)

/-- **`hCoh`-Free Collector-Pinned `no-False` Seed Corollary:**
composes `partitionOrderedCoherent_of_topoOrdered` into `PartitionGlue.gluePartition_no_False_seed`. -/
theorem gluePartition_no_False_seed_of_topoOrdered (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hTopo : TopoShardOrdered V pBind b shards) :
    ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes)) ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
      (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
      (leafSts : Fin shards.length → LoadedEnv)
      (leafSeeds : Fin shards.length → List DigestWords)
      (leafRess : Fin shards.length → FinalEnv .anon × Env .anon),
      BindingLeafWitness pBind b rtB stB dsB evB preB resB ∧
      (∃ bsB, pBind.index.readRole (digestWordsOfAddress b) = some bsB ∧
        blake3PureWords bsB = digestWordsOfAddress b ∧
        parseWRoleTableExact bsB = some rtB ∧
        checkWRoleTable rtB = true) ∧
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
                  cv.type ≠ .const falseName [])) :=
  gluePartition_no_False_seed V hPart (partitionOrderedCoherent_of_topoOrdered V hTopo)

/-- **`hCoh`-Free Assumed-`.axio` Non-Smuggling Corollary:**
composes `partitionOrderedCoherent_of_topoOrdered` into
`PartitionGlue.gluePartition_no_assumed_only_const_in_glued`. -/
theorem gluePartition_no_assumed_only_const_in_glued_of_topoOrdered (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hTopo : TopoShardOrdered V pBind b shards) :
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
          c ∈ added :=
  gluePartition_no_assumed_only_const_in_glued V hPart
    (partitionOrderedCoherent_of_topoOrdered V hTopo)

/-- **`hCoh`-Free Constructive `CompiledLeaf.CompiledPartitionCoherence` Bridge (`S8-08` part 1):**
composes `partitionOrderedCoherent_of_topoOrdered` into
`PartitionGlue.compiledPartitionCoherence_of_partitionGlue`, replacing `PartitionOrderedCoherent`
with structural `TopoShardOrdered`! -/
theorem compiledPartitionCoherence_of_topoOrdered (V0 : Type w) [SetTheory V0]
    {Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {b : Address} {assumed : Bool} {V : IxVM.Refinement.View}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    (hbSize : b.hash.size = 32)
    (hToParams : LeafVerdictToVerifyParams Verdict b)
    (hRoleSpecBind : ∀ (tblBytes : ByteArray) (rtB : WRoleTable),
      Address.blake3Pure tblBytes = b →
      parseWRoleTableExact (byteListOfByteArray tblBytes) = some rtB →
      checkWRoleTable rtB = true →
      allRolesBoundB rtB = true →
      ∃ t, RoleTableRefinesSpec tblBytes rtB t)
    (hSeedsAlign : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry) (p : VerifyParams)
      (seeds : List DigestWords),
      e ∈ entries →
      Ix.Cert.Aggr.ShardClaimSeeds e.claim V e.seeds →
      shardSeedsOf p e.claim = some seeds →
      ∀ s ∈ e.seeds, s.hash.size = 32 ∧ digestWordsOfAddress s ∈ seeds)
    (hCidx : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry) (p : VerifyParams)
      (s : Address) (raw : ByteList) (c : Ixon.Constant) (ms : Array Ixon.MutConst),
      e ∈ entries →
      ParamsByteListOk p →
      (let d := digestWordsOfAddress (Address.blake3Pure e.claimBytes)
       IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) →
      p.index.readConst (digestWordsOfAddress s) = some raw →
      Ixon.deConstantExact (byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j)
    (hTopo : ∀ (pB : VerifyParams) (bindingBytes : ByteArray) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      VerifiedPartition pB bindingBytes b shards →
      TopoShardOrdered V0 pB b shards) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u} Verdict b assumed V entries :=
  compiledPartitionCoherence_of_partitionGlue.{w, u} V0 hbSize hToParams hRoleSpecBind
    hSeedsAlign hCidx
    (fun pB bindingBytes shards hMap hVP =>
      partitionOrderedCoherent_of_topoOrdered V0 (hTopo pB bindingBytes shards hMap hVP))

/-- **`hCoh`-Free Sharded Partition Gluing from `IxVMLeafRunOk` (`ixvmC_partition_glued_of_runOk_coherent`, `S8-08` part 1):**
composes `partitionOrderedCoherent_of_topoOrdered` into `IxVMCertChain.ixvmC_partition_glued_of_runOk`,
replacing `PartitionOrderedCoherent` with structural `TopoShardOrdered`! -/
theorem ixvmC_partition_glued_of_runOk_coherent (V : Type w) [Ix.Kernel.SetTheory V]
    {bindRef : ByteArray} {b : Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hBindDe : Ix.Claim.de bindRef =
      .ok (.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b))
    (hBindRun : ∃ bindBlobs, IxVMLeafRunOk V (Address.blake3Pure bindRef) bindBlobs)
    (hShards : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b pr.2 ∧
      ∃ blobs, IxVMLeafRunOk V (Address.blake3Pure pr.1) blobs)
    (hTopo : ∀ (pBind : IxCCAiur.IxVM.VerifyParams)
        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
      TopoShardOrdered V pBind b shards) :
    ∃ (pBind : ParamsEntry.VerifyParams)
      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      IxVMKernelConclusion V pBind
        (IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef)) ∧
      (∀ s ∈ shards, ∃ ps : ParamsEntry.VerifyParams,
        s.params = toPureVerifyParams ps ∧
        IxVMKernelConclusion V ps
          (IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure s.claimBytes))) ∧
      (IxCCAiur.IxVM.PartitionGlue.HashedCollision
          (IxCCAiur.IxVM.PartitionGlue.partitionHashedBytes (toPureVerifyParams pBind) bindRef
            (shards.map fun s => (s.params, s.claimBytes))) ∨
        ∃ (rtB : IxCCAiur.IxVM.IxonWire.WRoleTable) (sts : List IxCCAiur.IxVM.ClaimVerify.LoadedEnv)
          (X_final : Ix.Kernel.Env .anon),
          IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true ∧
          (∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
          Ix.Kernel.Consistent X_final ∧
          (∀ c ∈ X_final.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
          (shardSpecs ≠ [] → X_final.consts ≠ []) ∧
          (∀ (j : Fin shards.length) (seeds : List DigestWords),
            IxCCAiur.IxVM.PartitionGlue.shardSeedsOf
              (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
            ∀ a : Address, IxCCAiur.IxVM.WireLift.digestWordsOfAddress a ∈ seeds →
              IxCCAiur.IxVM.PartitionGlue.PartitionSeedCovered rtB sts X_final a)) :=
  ixvmC_partition_glued_of_runOk.{w, u} V hBindDe hBindRun hShards
    (fun pBind shards hMap hVP =>
      partitionOrderedCoherent_of_topoOrdered V (hTopo pBind shards hMap hVP))

/-- **Concrete `VSet.{u}` Specialization of `ixvmC_partition_glued_of_runOk_coherent` (`S8-08` part 1):**
eliminates the abstract `SetTheory V` parameter via `Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ`. -/
theorem ixvmC_partition_glued_of_runOk_coherent_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bindRef : ByteArray} {b : Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hBindDe : Ix.Claim.de bindRef =
      .ok (.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b))
    (hBindRun : ∃ bindBlobs,
      @IxVMLeafRunOk.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
        (Address.blake3Pure bindRef) bindBlobs)
    (hShards : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b pr.2 ∧
      ∃ blobs,
        @IxVMLeafRunOk.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
          (Address.blake3Pure pr.1) blobs)
    (hTopo : ∀ (pBind : IxCCAiur.IxVM.VerifyParams)
        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
      @TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
        pBind b shards) :
    ∃ (pBind : ParamsEntry.VerifyParams)
      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
        pBind (IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef)) ∧
      (∀ s ∈ shards, ∃ ps : ParamsEntry.VerifyParams,
        s.params = toPureVerifyParams ps ∧
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
          ps (IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure s.claimBytes))) ∧
      (IxCCAiur.IxVM.PartitionGlue.HashedCollision
          (IxCCAiur.IxVM.PartitionGlue.partitionHashedBytes (toPureVerifyParams pBind) bindRef
            (shards.map fun s => (s.params, s.claimBytes))) ∨
        ∃ (rtB : IxCCAiur.IxVM.IxonWire.WRoleTable) (sts : List IxCCAiur.IxVM.ClaimVerify.LoadedEnv)
          (X_final : Ix.Kernel.Env .anon),
          IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true ∧
          (∀ (W : Type v) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
          Ix.Kernel.Consistent X_final ∧
          (∀ c ∈ X_final.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
          (shardSpecs ≠ [] → X_final.consts ≠ []) ∧
          (∀ (j : Fin shards.length) (seeds : List DigestWords),
            IxCCAiur.IxVM.PartitionGlue.shardSeedsOf
              (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
            ∀ a : Address, IxCCAiur.IxVM.WireLift.digestWordsOfAddress a ∈ seeds →
              IxCCAiur.IxVM.PartitionGlue.PartitionSeedCovered rtB sts X_final a)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_partition_glued_of_runOk_coherent.{u + 1, v} Ix.Kernel.VSet.{u}
    hBindDe hBindRun hShards hTopo

/-- **`hCoh`-Free End-to-End Compiled-Circuit Closed-Ordered Partition Gluing
(`ixvmC_compiled_partition_glued_sound_coherent`, `S8-08` part 1):**
composes `partitionOrderedCoherent_of_topoOrdered` into
`IxVMCertChain.ixvmC_compiled_partition_glued_sound`, replacing `PartitionOrderedCoherent` with
structural `TopoShardOrdered`! -/
theorem ixvmC_compiled_partition_glued_sound_coherent (V : Type w) [Ix.Kernel.SetTheory V]
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hExt : CompiledLeafCircuitWitness cfg minFuel prepared compiled physical groupPlan entry
      bindSlope bindSlack ptrSlope ptrSlack)
    {bindRef : ByteArray} {b : Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hBindDe : Ix.Claim.de bindRef =
      .ok (.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b))
    (hBindAcc : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg (Address.blake3Pure bindRef))
    (hShardsAcc : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b pr.2 ∧
      Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg (Address.blake3Pure pr.1))
    (hTopo : ∀ (pBind : IxCCAiur.IxVM.VerifyParams)
        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
      TopoShardOrdered V pBind b shards) :
    ∃ (pBind : ParamsEntry.VerifyParams)
      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      IxVMKernelConclusion V pBind
        (IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef)) ∧
      (∀ s ∈ shards, ∃ ps : ParamsEntry.VerifyParams,
        s.params = toPureVerifyParams ps ∧
        IxVMKernelConclusion V ps
          (IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure s.claimBytes))) ∧
      (IxCCAiur.IxVM.PartitionGlue.HashedCollision
          (IxCCAiur.IxVM.PartitionGlue.partitionHashedBytes (toPureVerifyParams pBind) bindRef
            (shards.map fun s => (s.params, s.claimBytes))) ∨
        ∃ (rtB : IxCCAiur.IxVM.IxonWire.WRoleTable) (sts : List IxCCAiur.IxVM.ClaimVerify.LoadedEnv)
          (X_final : Ix.Kernel.Env .anon),
          IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true ∧
          (∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
          Ix.Kernel.Consistent X_final ∧
          (∀ c ∈ X_final.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
          (shardSpecs ≠ [] → X_final.consts ≠ []) ∧
          (∀ (j : Fin shards.length) (seeds : List DigestWords),
            IxCCAiur.IxVM.PartitionGlue.shardSeedsOf
              (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
            ∀ a : Address, IxCCAiur.IxVM.WireLift.digestWordsOfAddress a ∈ seeds →
              IxCCAiur.IxVM.PartitionGlue.PartitionSeedCovered rtB sts X_final a)) :=
  ixvmC_compiled_partition_glued_sound.{w, u} V hc prepared lw hbc hix compiled physical
    certified bits groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean
    hentry hreaders hFront hP0 hsrc hexpFront hCD3 hbud hBound hEmpty hExt
    hBindDe hBindAcc hShardsAcc
    (fun pBind shards hMap hVP =>
      partitionOrderedCoherent_of_topoOrdered V (hTopo pBind shards hMap hVP))

/-- **Concrete `VSet.{u}` Specialization of `ixvmC_compiled_partition_glued_sound_coherent` (`S8-08` part 1):**
eliminates the abstract `SetTheory V` parameter via `Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ`. -/
theorem ixvmC_compiled_partition_glued_sound_coherent_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hExt : CompiledLeafCircuitWitness cfg minFuel prepared compiled physical groupPlan entry
      bindSlope bindSlack ptrSlope ptrSlack)
    {bindRef : ByteArray} {b : Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hBindDe : Ix.Claim.de bindRef =
      .ok (.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b))
    (hBindAcc : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg (Address.blake3Pure bindRef))
    (hShardsAcc : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b pr.2 ∧
      Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg (Address.blake3Pure pr.1))
    (hTopo : ∀ (pBind : IxCCAiur.IxVM.VerifyParams)
        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
      @TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
        pBind b shards) :
    ∃ (pBind : ParamsEntry.VerifyParams)
      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
        pBind (IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure bindRef)) ∧
      (∀ s ∈ shards, ∃ ps : ParamsEntry.VerifyParams,
        s.params = toPureVerifyParams ps ∧
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
          ps (IxCCAiur.IxVM.WireLift.digestWordsOfAddress (Address.blake3Pure s.claimBytes))) ∧
      (IxCCAiur.IxVM.PartitionGlue.HashedCollision
          (IxCCAiur.IxVM.PartitionGlue.partitionHashedBytes (toPureVerifyParams pBind) bindRef
            (shards.map fun s => (s.params, s.claimBytes))) ∨
        ∃ (rtB : IxCCAiur.IxVM.IxonWire.WRoleTable) (sts : List IxCCAiur.IxVM.ClaimVerify.LoadedEnv)
          (X_final : Ix.Kernel.Env .anon),
          IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true ∧
          (∀ (W : Type v) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
          Ix.Kernel.Consistent X_final ∧
          (∀ c ∈ X_final.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
          (shardSpecs ≠ [] → X_final.consts ≠ []) ∧
          (∀ (j : Fin shards.length) (seeds : List DigestWords),
            IxCCAiur.IxVM.PartitionGlue.shardSeedsOf
              (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
            ∀ a : Address, IxCCAiur.IxVM.WireLift.digestWordsOfAddress a ∈ seeds →
              IxCCAiur.IxVM.PartitionGlue.PartitionSeedCovered rtB sts X_final a)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_compiled_partition_glued_sound_coherent.{u + 1, v} Ix.Kernel.VSet.{u}
    hc prepared lw hbc hix compiled physical certified bits groupPlan activated selected hname
    hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hFront hP0 hsrc hexpFront hCD3
    hbud hBound hEmpty hExt hBindDe hBindAcc hShardsAcc hTopo

/-! ## Section 2b: Wave 18 Move 1 Canonical Discharge Bridges (ZERO `TopoShardOrdered`, ZERO `PartitionOrderedCoherent`, ZERO `CrossEnvKernelEvalAgree`) -/

/-- **Move 1 Canonical Discharge of `PartitionMove1Closed` (`partitionMove1Closed_of_canonical`):**
re-exports Stage 2 Packet 2A's constructive `PartitionGlue.partitionMove1Closed_of_verifiedPartition_canonical`,
discharging `PartitionMove1Closed` directly from `VerifiedPartition` + `¬ PartitionLoadedCollision` +
`PartitionChannelConsistent` + `PartitionDagClosed` + `PartitionCanonicalPreAnnot`. -/
theorem partitionMove1Closed_of_canonical
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hNoCol : ¬ PartitionLoadedCollision pBind bindRef b shards)
    (hChan : PartitionChannelConsistent pBind b shards)
    (hDag : PartitionDagClosed pBind b shards)
    (hCanon : PartitionCanonicalPreAnnot pBind b shards) :
    PartitionMove1Closed pBind b shards :=
  partitionMove1Closed_of_verifiedPartition_canonical hPart hNoCol hChan hDag hCanon

/-- **Universe-Polymorphic Move 1 Canonical Gluing Headline (`gluePartition_move1_of_canonical`):**
discharges `PartitionMove1Closed` constructively from `VerifiedPartition` + `PartitionChannelConsistent` +
`PartitionDagClosed` + `PartitionCanonicalPreAnnot` (ZERO `TopoShardOrdered`, ZERO
`PartitionOrderedCoherent`, ZERO `CrossEnvKernelEvalAgree`), yielding either a `PartitionLoadedCollision`
or the full `EnvExtCoherent` glued `EnvModelT V .verified X_final`, universal `Model W X_final`,
`Consistent X_final`, `PrimEnableValidND`, and per-seed byte-tied provenance. -/
theorem gluePartition_move1_of_canonical (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hChan : PartitionChannelConsistent pBind b shards)
    (hDag : PartitionDagClosed pBind b shards)
    (hCanon : PartitionCanonicalPreAnnot pBind b shards) :
    PartitionLoadedCollision pBind bindRef b shards ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
      (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
      (X_final : Env .anon)
      (leafSts : Fin shards.length → LoadedEnv)
      (leafSeeds : Fin shards.length → List DigestWords)
      (leafRess : Fin shards.length → FinalEnv .anon × Env .anon),
      BindingLeafWitness pBind b rtB stB dsB evB preB resB ∧
      (∃ bsB, pBind.index.readRole (digestWordsOfAddress b) = some bsB ∧
        blake3PureWords bsB = digestWordsOfAddress b ∧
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
      (∀ s ∈ nonInertBindingAddrs rtB.bound, SeedStoredInEnv rtB blake3PureWords stB X_final s) ∧
      (∀ j : Fin shards.length,
        ShardPreparedAt rtB b (shards[j.1]'j.2) (leafSts j) (leafSeeds j) (leafRess j) ∧
        ∀ a ∈ leafSeeds j,
          SeedStoredInEnv rtB blake3PureWords (leafSts j) X_final a ∧
          SeedSingletonByteTied rtB (leafSts j) (shards[j.1]'j.2).params X_final a) := by
  by_cases hCol : PartitionLoadedCollision pBind bindRef b shards
  · exact Or.inl hCol
  · have hClosed := partitionMove1Closed_of_verifiedPartition_canonical hPart hCol hChan hDag hCanon
    rcases gluePartition_move1_sound.{w, u} V hPart hClosed with hActCol | hRest
    · exact Or.inl (actuallyHashedCollision_imp_partitionLoadedCollision hActCol)
    · exact Or.inr hRest

/-- **`VSet.{u}` Move 1 Canonical `no-False` Headline (`gluePartition_move1_VSet_canonical_headline`):**
re-exports `PartitionGlue.gluePartition_move1_VSet_canonical` directly inside `PartitionCoherence`. -/
theorem gluePartition_move1_VSet_canonical_headline
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hChan : PartitionChannelConsistent pBind b shards)
    (hDag : PartitionDagClosed pBind b shards)
    (hCanon : PartitionCanonicalPreAnnot pBind b shards) :
    PartitionLoadedCollision pBind bindRef b shards ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
      (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
      (X_final : Env .anon)
      (leafSts : Fin shards.length → LoadedEnv)
      (leafSeeds : Fin shards.length → List DigestWords)
      (leafRess : Fin shards.length → FinalEnv .anon × Env .anon),
      BindingLeafWitness pBind b rtB stB dsB evB preB resB ∧
      (∃ bsB, pBind.index.readRole (digestWordsOfAddress b) = some bsB ∧
        blake3PureWords bsB = digestWordsOfAddress b ∧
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
                  cv.type ≠ .const falseName [])) :=
  gluePartition_move1_VSet_canonical hΩ hPart hChan hDag hCanon

private theorem shardLeafInputs_of_runOk_sq8 (V : Type w) [Ix.Kernel.SetTheory V] {b : Address}
    {shardSpecs : List (ByteArray × Ix.Claim)}
    (hShards : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      ShardClaimInScope b pr.2 ∧
      ∃ blobs, IxVMLeafRunOk V (Address.blake3Pure pr.1) blobs) :
    ∃ shards : List ShardLeafInput,
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      (∀ s ∈ shards,
        ParamsByteListOk s.params ∧
        Ix.Claim.de s.claimBytes = .ok s.claim ∧
        ShardClaimInScope b s.claim ∧
        (let d := digestWordsOfAddress (Address.blake3Pure s.claimBytes)
         IxCCAiur.IxVM.verify s.params d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) ∧
        ∃ ps : ParamsEntry.VerifyParams,
          s.params = toPureVerifyParams ps ∧
          IxVMKernelConclusion V ps
            (digestWordsOfAddress (Address.blake3Pure s.claimBytes))) := by
  induction shardSpecs with
  | nil => exact ⟨[], rfl, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    rcases hd with ⟨cb, cl⟩
    obtain ⟨hDe, hScope, _, pHd, _, hConcHd⟩ := hShards (cb, cl) List.mem_cons_self
    obtain ⟨shardsTl, hMapTl, hAllTl⟩ :=
      ih (fun pr hmem => hShards pr (List.mem_cons_of_mem (cb, cl) hmem))
    let sHd : ShardLeafInput := { params := toPureVerifyParams pHd, claimBytes := cb, claim := cl }
    refine ⟨sHd :: shardsTl, by simp only [List.map_cons, sHd, hMapTl], ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact ⟨paramsByteListOk_toPureVerifyParams pHd, hDe, hScope,
        hConcHd.2.2.2.2.1, pHd, rfl, hConcHd⟩
    · exact hAllTl s hmem

/-- **Wave 18 Move 1 Canonical Sharded Partition Gluing from `IxVMLeafRunOk`
(`ixvmC_partition_glued_of_runOk_move1_canonical`):**
replaces `TopoShardOrdered` / `PartitionOrderedCoherent` with constructive Move 1 canonical discharge
(`PartitionChannelConsistent` + `PartitionDagClosed` + `PartitionCanonicalPreAnnot`) via
`partitionMove1Closed_of_verifiedPartition_canonical` and `gluePartition_move1_sound`! -/
theorem ixvmC_partition_glued_of_runOk_move1_canonical (V : Type w) [Ix.Kernel.SetTheory V]
    {bindRef : ByteArray} {b : Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hBindDe : Ix.Claim.de bindRef =
      .ok (.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b))
    (hBindRun : ∃ bindBlobs, IxVMLeafRunOk V (Address.blake3Pure bindRef) bindBlobs)
    (hShards : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      ShardClaimInScope b pr.2 ∧
      ∃ blobs, IxVMLeafRunOk V (Address.blake3Pure pr.1) blobs)
    (hChan : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionChannelConsistent pBind b shards)
    (hDag : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionDagClosed pBind b shards)
    (hCanon : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionCanonicalPreAnnot pBind b shards) :
    ∃ (pBind : ParamsEntry.VerifyParams)
      (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      IxVMKernelConclusion V pBind (digestWordsOfAddress (Address.blake3Pure bindRef)) ∧
      (∀ s ∈ shards, ∃ ps : ParamsEntry.VerifyParams,
        s.params = toPureVerifyParams ps ∧
        IxVMKernelConclusion V ps (digestWordsOfAddress (Address.blake3Pure s.claimBytes))) ∧
      (HashedCollision
          (partitionHashedBytes (toPureVerifyParams pBind) bindRef
            (shards.map fun s => (s.params, s.claimBytes))) ∨
        ∃ (rtB : WRoleTable) (sts : List LoadedEnv) (X_final : Env .anon),
          allRolesBoundB rtB = true ∧
          (∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
          Ix.Kernel.Consistent X_final ∧
          (∀ c ∈ X_final.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
          (shardSpecs ≠ [] → X_final.consts ≠ []) ∧
          (∀ (j : Fin shards.length) (seeds : List DigestWords),
            shardSeedsOf (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
            ∀ a : Address, digestWordsOfAddress a ∈ seeds →
              PartitionSeedCovered rtB sts X_final a)) := by
  obtain ⟨_, pBind, _, hConcBind⟩ := hBindRun
  obtain ⟨shards, hMapEq, hShardFacts⟩ := shardLeafInputs_of_runOk_sq8 V hShards
  have hVerPart : VerifiedPartition (toPureVerifyParams pBind) bindRef b shards :=
    { bindOk := paramsByteListOk_toPureVerifyParams pBind
      bindDe := hBindDe
      bindVer := hConcBind.2.2.2.2.1
      shardsValid := fun s hs =>
        let ⟨hok, hde, hsc, hver, _⟩ := hShardFacts s hs
        ⟨hok, hde, hsc, hver⟩ }
  refine ⟨pBind, shards, hMapEq, hConcBind, fun s hs => (hShardFacts s hs).2.2.2.2, ?_⟩
  rcases gluePartition_move1_of_canonical.{w, u} V hVerPart
      (hChan (toPureVerifyParams pBind) shards hMapEq hVerPart)
      (hDag (toPureVerifyParams pBind) shards hMapEq hVerPart)
      (hCanon (toPureVerifyParams pBind) shards hMapEq hVerPart) with
    hCol | ⟨rtB, _, _, _, _, _, X_final, leafSts, leafSeeds, _,
      hBindW, _, _, _, _, _, hUniv, hCons, hNoEmpty, hNe, _, _, _, hJ⟩
  · exact Or.inl (partitionLoadedCollision_imp_hashedCollision hCol)
  · let sts : List LoadedEnv := (List.finRange shards.length).map leafSts
    refine Or.inr ⟨rtB, sts, X_final, hBindW.2.1, hUniv, hCons, hNoEmpty, ?_, ?_⟩
    · intro hneSpecs
      apply hNe
      intro hNil
      rw [hNil, List.map_nil] at hMapEq
      exact hneSpecs hMapEq.symm
    · intro j seeds hSm a ha
      obtain ⟨hPrepJ, hCovJ⟩ := hJ j
      have hSeedsEq : seeds = leafSeeds j := Option.some.inj (hSm.symm.trans hPrepJ.2.2.2.1)
      subst hSeedsEq
      exact ⟨leafSts j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, (hCovJ _ ha).1⟩

/-- **Concrete `VSet.{u}` Specialization of `ixvmC_partition_glued_of_runOk_move1_canonical`:**
eliminates abstract `[SetTheory V]` via `Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ`. -/
theorem ixvmC_partition_glued_of_runOk_move1_canonical_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bindRef : ByteArray} {b : Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hBindDe : Ix.Claim.de bindRef =
      .ok (.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b))
    (hBindRun : ∃ bindBlobs,
      @IxVMLeafRunOk.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
        (Address.blake3Pure bindRef) bindBlobs)
    (hShards : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      ShardClaimInScope b pr.2 ∧
      ∃ blobs,
        @IxVMLeafRunOk.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
          (Address.blake3Pure pr.1) blobs)
    (hChan : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionChannelConsistent pBind b shards)
    (hDag : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionDagClosed pBind b shards)
    (hCanon : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionCanonicalPreAnnot pBind b shards) :
    ∃ (pBind : ParamsEntry.VerifyParams)
      (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
        pBind (digestWordsOfAddress (Address.blake3Pure bindRef)) ∧
      (∀ s ∈ shards, ∃ ps : ParamsEntry.VerifyParams,
        s.params = toPureVerifyParams ps ∧
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
          ps (digestWordsOfAddress (Address.blake3Pure s.claimBytes))) ∧
      (HashedCollision
          (partitionHashedBytes (toPureVerifyParams pBind) bindRef
            (shards.map fun s => (s.params, s.claimBytes))) ∨
        ∃ (rtB : WRoleTable) (sts : List LoadedEnv) (X_final : Env .anon),
          allRolesBoundB rtB = true ∧
          (∀ (W : Type v) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
          Ix.Kernel.Consistent X_final ∧
          (∀ c ∈ X_final.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
          (shardSpecs ≠ [] → X_final.consts ≠ []) ∧
          (∀ (j : Fin shards.length) (seeds : List DigestWords),
            shardSeedsOf (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
            ∀ a : Address, digestWordsOfAddress a ∈ seeds →
              PartitionSeedCovered rtB sts X_final a)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_partition_glued_of_runOk_move1_canonical.{u + 1, v} Ix.Kernel.VSet.{u}
    hBindDe hBindRun hShards hChan hDag hCanon

/-- **Wave 18 Move 1 Canonical End-to-End Compiled-Circuit Partition Gluing
(`ixvmC_compiled_partition_glued_sound_move1_canonical`):**
composes `compiledLeafSound_of_ixvmC` with `ixvmC_partition_glued_of_runOk_move1_canonical` —
ZERO `TopoShardOrdered`, ZERO `PartitionOrderedCoherent`, ZERO `CrossEnvKernelEvalAgree`! -/
theorem ixvmC_compiled_partition_glued_sound_move1_canonical (V : Type w) [Ix.Kernel.SetTheory V]
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hExt : CompiledLeafCircuitWitness cfg minFuel prepared compiled physical groupPlan entry
      bindSlope bindSlack ptrSlope ptrSlack)
    {bindRef : ByteArray} {b : Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hBindDe : Ix.Claim.de bindRef =
      .ok (.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b))
    (hBindAcc : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg (Address.blake3Pure bindRef))
    (hShardsAcc : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      ShardClaimInScope b pr.2 ∧
      Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg (Address.blake3Pure pr.1))
    (hChan : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionChannelConsistent pBind b shards)
    (hDag : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionDagClosed pBind b shards)
    (hCanon : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionCanonicalPreAnnot pBind b shards) :
    ∃ (pBind : ParamsEntry.VerifyParams)
      (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      IxVMKernelConclusion V pBind (digestWordsOfAddress (Address.blake3Pure bindRef)) ∧
      (∀ s ∈ shards, ∃ ps : ParamsEntry.VerifyParams,
        s.params = toPureVerifyParams ps ∧
        IxVMKernelConclusion V ps (digestWordsOfAddress (Address.blake3Pure s.claimBytes))) ∧
      (HashedCollision
          (partitionHashedBytes (toPureVerifyParams pBind) bindRef
            (shards.map fun s => (s.params, s.claimBytes))) ∨
        ∃ (rtB : WRoleTable) (sts : List LoadedEnv) (X_final : Env .anon),
          allRolesBoundB rtB = true ∧
          (∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
          Ix.Kernel.Consistent X_final ∧
          (∀ c ∈ X_final.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
          (shardSpecs ≠ [] → X_final.consts ≠ []) ∧
          (∀ (j : Fin shards.length) (seeds : List DigestWords),
            shardSeedsOf (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
            ∀ a : Address, digestWordsOfAddress a ∈ seeds →
              PartitionSeedCovered rtB sts X_final a)) := by
  have hLeafSound := compiledLeafSound_of_ixvmC V hc prepared lw hbc hix compiled physical
    certified bits groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean
    hentry hreaders hFront hP0 hsrc hexpFront hCD3 hbud hBound hEmpty hExt
  have hBindRun : ∃ bindBlobs, IxVMLeafRunOk V (Address.blake3Pure bindRef) bindBlobs := by
    obtain ⟨blobs, hRun, _⟩ := hLeafSound.sound (Address.blake3Pure bindRef) bindRef _
      hBindAcc rfl hBindDe
    exact ⟨blobs, hRun⟩
  have hShardsRun : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      ShardClaimInScope b pr.2 ∧
      ∃ blobs, IxVMLeafRunOk V (Address.blake3Pure pr.1) blobs := by
    intro pr hpr
    obtain ⟨hDe, hSc, hAcc⟩ := hShardsAcc pr hpr
    obtain ⟨blobs, hRun, _⟩ := hLeafSound.sound (Address.blake3Pure pr.1) pr.1 pr.2 hAcc rfl hDe
    exact ⟨hDe, hSc, blobs, hRun⟩
  exact ixvmC_partition_glued_of_runOk_move1_canonical.{w, u} V
    hBindDe hBindRun hShardsRun hChan hDag hCanon

/-- **Concrete `VSet.{u}` Specialization of `ixvmC_compiled_partition_glued_sound_move1_canonical`.** -/
theorem ixvmC_compiled_partition_glued_sound_move1_canonical_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hExt : CompiledLeafCircuitWitness cfg minFuel prepared compiled physical groupPlan entry
      bindSlope bindSlack ptrSlope ptrSlack)
    {bindRef : ByteArray} {b : Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hBindDe : Ix.Claim.de bindRef =
      .ok (.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b))
    (hBindAcc : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg (Address.blake3Pure bindRef))
    (hShardsAcc : ∀ pr ∈ shardSpecs,
      Ix.Claim.de pr.1 = .ok pr.2 ∧
      ShardClaimInScope b pr.2 ∧
      Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg (Address.blake3Pure pr.1))
    (hChan : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionChannelConsistent pBind b shards)
    (hDag : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionDagClosed pBind b shards)
    (hCanon : ∀ (pBind : VerifyParams) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      VerifiedPartition pBind bindRef b shards →
      PartitionCanonicalPreAnnot pBind b shards) :
    ∃ (pBind : ParamsEntry.VerifyParams)
      (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
      @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
        pBind (digestWordsOfAddress (Address.blake3Pure bindRef)) ∧
      (∀ s ∈ shards, ∃ ps : ParamsEntry.VerifyParams,
        s.params = toPureVerifyParams ps ∧
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
          ps (digestWordsOfAddress (Address.blake3Pure s.claimBytes))) ∧
      (HashedCollision
          (partitionHashedBytes (toPureVerifyParams pBind) bindRef
            (shards.map fun s => (s.params, s.claimBytes))) ∨
        ∃ (rtB : WRoleTable) (sts : List LoadedEnv) (X_final : Env .anon),
          allRolesBoundB rtB = true ∧
          (∀ (W : Type v) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
          Ix.Kernel.Consistent X_final ∧
          (∀ c ∈ X_final.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
          (shardSpecs ≠ [] → X_final.consts ≠ []) ∧
          (∀ (j : Fin shards.length) (seeds : List DigestWords),
            shardSeedsOf (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
            ∀ a : Address, digestWordsOfAddress a ∈ seeds →
              PartitionSeedCovered rtB sts X_final a)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_compiled_partition_glued_sound_move1_canonical.{u + 1, v} Ix.Kernel.VSet.{u}
    hc prepared lw hbc hix compiled physical certified bits groupPlan activated selected hname
    hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hFront hP0 hsrc hexpFront hCD3
    hbud hBound hEmpty hExt hBindDe hBindAcc hShardsAcc hChan hDag hCanon

/-! ## Section 3: Mechanical Axiom Hygiene Fences -/

/-- info: 'IxCC.AiurBackend.PartitionCoherence.declsGlueFrom_of_topoCovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declsGlueFrom_of_topoCovered

/-- info: 'IxCC.AiurBackend.PartitionCoherence.interleavedStepsGlue_of_topoCovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms interleavedStepsGlue_of_topoCovered

/-- info: 'IxCC.AiurBackend.PartitionCoherence.shardGluesFrom_of_topoStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shardGluesFrom_of_topoStep

/-- info: 'IxCC.AiurBackend.PartitionCoherence.shardExecChain_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shardExecChain_of_topoOrdered

/-- info: 'IxCC.AiurBackend.PartitionCoherence.shardExecChain_sound_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shardExecChain_sound_of_topoOrdered

/-- info: 'IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionOrderedCoherent_of_topoOrdered

/-- info: 'IxCC.AiurBackend.PartitionCoherence.topoExecDAG_zero_shard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms topoExecDAG_zero_shard

/-- info: 'IxCC.AiurBackend.PartitionCoherence.topoExecDAG_one_shard_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms topoExecDAG_one_shard_witness

/-- info: 'IxCC.AiurBackend.PartitionCoherence.topoExecDAG_one_shard_selfContained_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms topoExecDAG_one_shard_selfContained_witness

/-- info: 'IxCC.AiurBackend.PartitionCoherence.topoExecDAG_two_shard_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms topoExecDAG_two_shard_witness

/-- info: 'IxCC.AiurBackend.PartitionCoherence.topoExecDAG_three_shard_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms topoExecDAG_three_shard_witness

/-- info: 'IxCC.AiurBackend.PartitionCoherence.topoExecDAG_n_shard_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms topoExecDAG_n_shard_witness

/-- info: 'IxCC.AiurBackend.PartitionCoherence.gluePartition_actually_hashed_byte_tied_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_actually_hashed_byte_tied_of_topoOrdered

/-- info: 'IxCC.AiurBackend.PartitionCoherence.gluePartition_no_False_seed_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_no_False_seed_of_topoOrdered

/-- info: 'IxCC.AiurBackend.PartitionCoherence.gluePartition_no_assumed_only_const_in_glued_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_no_assumed_only_const_in_glued_of_topoOrdered

/-- info: 'IxCC.AiurBackend.PartitionCoherence.compiledPartitionCoherence_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compiledPartitionCoherence_of_topoOrdered

/-- info: 'IxCC.AiurBackend.PartitionCoherence.ixvmC_partition_glued_of_runOk_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ixvmC_partition_glued_of_runOk_coherent

/-- info: 'IxCC.AiurBackend.PartitionCoherence.ixvmC_partition_glued_of_runOk_coherent_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ixvmC_partition_glued_of_runOk_coherent_VSet

/-- info: 'IxCC.AiurBackend.PartitionCoherence.ixvmC_compiled_partition_glued_sound_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ixvmC_compiled_partition_glued_sound_coherent

/-- info: 'IxCC.AiurBackend.PartitionCoherence.ixvmC_compiled_partition_glued_sound_coherent_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ixvmC_compiled_partition_glued_sound_coherent_VSet

/-- info: 'IxCC.AiurBackend.PartitionCoherence.partitionMove1Closed_of_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionMove1Closed_of_canonical

/-- info: 'IxCC.AiurBackend.PartitionCoherence.gluePartition_move1_of_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_move1_of_canonical

/-- info: 'IxCC.AiurBackend.PartitionCoherence.gluePartition_move1_VSet_canonical_headline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_move1_VSet_canonical_headline

/-- info: 'IxCC.AiurBackend.PartitionCoherence.ixvmC_partition_glued_of_runOk_move1_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ixvmC_partition_glued_of_runOk_move1_canonical

/-- info: 'IxCC.AiurBackend.PartitionCoherence.ixvmC_partition_glued_of_runOk_move1_canonical_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ixvmC_partition_glued_of_runOk_move1_canonical_VSet

/-- info: 'IxCC.AiurBackend.PartitionCoherence.ixvmC_compiled_partition_glued_sound_move1_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ixvmC_compiled_partition_glued_sound_move1_canonical

/-- info: 'IxCC.AiurBackend.PartitionCoherence.ixvmC_compiled_partition_glued_sound_move1_canonical_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ixvmC_compiled_partition_glued_sound_move1_canonical_VSet

end IxCC.AiurBackend.PartitionCoherence
