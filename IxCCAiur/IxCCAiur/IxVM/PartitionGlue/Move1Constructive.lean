import IxCCAiur.IxVM.PartitionGlue.Induction
import IxCCAiur.IxVM.PartitionGlue.Move1Base
import IxCCAiur.IxVM.PartitionGlue.Move1

/-! # PartitionGlue Move 1 Constructive Discharge
(`IxCCAiur.IxVM.PartitionGlue.Move1Constructive`)

Sections 8.6.1 and 8.6.3–8.6.6 of `IxCCAiur.IxVM.PartitionGlue`:
- Verifier-authenticated loaded-store collision pool (`PartitionLoadedCollision`);
- Concrete non-circular cross-shard predicates and canonical F42 pre-annotation discharge;
- Inductive constructive discharge of `PartitionMove1DAG` & `PartitionMove1Closed`;
- Discharged Move 1 headline theorems (`partitionMove1Closed_of_verifiedPartition*`,
  `gluePartition_move1_of_verifiedPartition`, `compiledPartitionCoherence_move1_of_verifiedPartition`,
  `gluePartition_move1_VSet_*`) and 2-shard positive non-vacuity control. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IxCCAiur.IxVM.PartitionGlue

open Ix
open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.WireLift IxCCAiur.IxVM.ConditionalSound

universe w u
open Internal

/-! ## Section 8.6: Constructive Discharge of `PartitionMove1Closed` (`P0-2`)

Derives `PartitionMove1Closed pBind b shards` (and hence `gluePartition_move1_sound`,
`compiledPartitionCoherence_move1_VSet`, and `gluePartition_move1_VSet_no_False`) **constructively**
directly from `VerifiedPartition` plus concrete, non-circular cross-shard predicates:
- `PartitionLoadedCollision` (verifier-authenticated BLAKE3 collision disjunct);
- `AuxOwnedByInd` & `BasisClosed` (pure kernel glued-env structural invariants, proved for `resB.2`
  and preserved across every accepted `checkDeclTrieFinal` step);
- `PartitionDagClosed` (unidirectional DAG ownership closure + non-basis owned-key disjointness +
  intra-shard assumed dependency completeness);
- `CrossEnvKernelEvalAgree` (strictly isolated to non-canonical evaluation fallbacks — ZERO
  assumption for canonical pre-annotated `.okPre` singletons via F42, ALL 6 basis families,
  ALL non-`Prop` 1-ctor structure `ProjTable.guards` via `k2c_projInfo_nonProp_guards_coherent`,
  or ALL native single-former recursors via `buildAssumedNativeRecCi_coherent_of_nativeOwner`!). -/

section Move1ConstructiveDischarge

open Ix.Kernel.Cached

/-! ### 8.6.1 Verifier-Authenticated Loaded-Store Collision Pool (`PartitionLoadedCollision`) -/

/-- **Strictly verifier-authenticated loaded-store BLAKE3 collision (`PartitionLoadedCollision`)**:
either an `ActuallyHashedCollision` on claims/role-tables, OR two leaves in `pBind :: shards`
loaded distinct `ByteList`s via authenticated `readConst` / `readBlob` at the same `Addr64`
address (hence colliding under `Address.blake3Pure`). Every colliding byte array is strictly inside
`partitionHashedBytes` and was directly authenticated by `Store.readAuth`. -/
def PartitionLoadedCollision (pBind : VerifyParams) (bindRef : ByteArray) (b : Address)
    (shards : List ShardLeafInput) : Prop :=
  ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes)) ∨
  ∃ (p₁ p₂ : VerifyParams) (bs₁ bs₂ : ByteList),
    p₁ ∈ pBind :: shards.map (·.params) ∧
    p₂ ∈ pBind :: shards.map (·.params) ∧
    ((∃ addr, p₁.index.readConst addr = some bs₁ ∧ p₂.index.readConst addr = some bs₂) ∨
     (∃ addr, p₁.index.readBlob addr = some bs₁ ∧ p₂.index.readBlob addr = some bs₂)) ∧
    byteArrayOfByteList bs₁ ≠ byteArrayOfByteList bs₂ ∧
    Address.blake3Pure (byteArrayOfByteList bs₁) = Address.blake3Pure (byteArrayOfByteList bs₂)

theorem actuallyHashedCollision_imp_partitionLoadedCollision
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (h : ActuallyHashedCollision pBind bindRef b (shards.map fun s => (s.params, s.claimBytes))) :
    PartitionLoadedCollision pBind bindRef b shards :=
  Or.inl h

theorem partitionLoadedCollision_imp_hashedCollision
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (h : PartitionLoadedCollision pBind bindRef b shards) :
    HashedCollision (partitionHashedBytes pBind bindRef (shards.map fun s => (s.params, s.claimBytes))) := by
  have hSubParam : ∀ p ∈ pBind :: shards.map (·.params),
      ∀ ba ∈ paramsHashedBytes p,
        ba ∈ partitionHashedBytes pBind bindRef (shards.map fun s => (s.params, s.claimBytes)) := by
    intro p hp ba hba
    rcases List.mem_cons.mp hp with rfl | hs
    · exact mem_partitionHashedBytes_bindParam hba
    · obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp hs
      exact mem_partitionHashedBytes_shardParam
        (List.mem_map.mpr ⟨s, hsMem, rfl⟩) hba
  rcases h with hAct | ⟨p₁, p₂, bs₁, bs₂, hp₁, hp₂, hRd, hne, hEq⟩
  · exact actuallyHashedCollision_imp_hashedCollision hAct
  · rcases hRd with ⟨addr, hr1, hr2⟩ | ⟨addr, hr1, hr2⟩
    · exact ⟨byteArrayOfByteList bs₁,
        hSubParam p₁ hp₁ _ (mem_paramsHashedBytes_consts (index_consts_mem (readAuth_sound hr1).1)),
        byteArrayOfByteList bs₂,
        hSubParam p₂ hp₂ _ (mem_paramsHashedBytes_consts (index_consts_mem (readAuth_sound hr2).1)),
        hne, congrArg Ix.Cert.Aggr.CompiledLeaf.packDigest16F hEq⟩
    · exact ⟨byteArrayOfByteList bs₁,
        hSubParam p₁ hp₁ _ (mem_paramsHashedBytes_blobs (index_blobs_mem (readAuth_sound hr1).1)),
        byteArrayOfByteList bs₂,
        hSubParam p₂ hp₂ _ (mem_paramsHashedBytes_blobs (index_blobs_mem (readAuth_sound hr2).1)),
        hne, congrArg Ix.Cert.Aggr.CompiledLeaf.packDigest16F hEq⟩

theorem no_partitionLoadedCollision_readConst_eq
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hNoCol : ¬ PartitionLoadedCollision pBind bindRef b shards)
    {p₁ p₂ : VerifyParams} {addr : Addr64} {bs₁ bs₂ : ByteList}
    (hp₁ : p₁ ∈ pBind :: shards.map (·.params)) (hp₂ : p₂ ∈ pBind :: shards.map (·.params))
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (h1 : p₁.index.readConst addr = some bs₁) (h2 : p₂.index.readConst addr = some bs₂) :
    bs₁ = bs₂ := by
  obtain ⟨hlk1, hh1⟩ := readAuth_sound h1
  obtain ⟨hlk2, hh2⟩ := readAuth_sound h2
  have hokBs1 : ByteListOk bs₁ := hok₁.2.1 (addr.lo, bs₁) (index_consts_mem hlk1)
  have hokBs2 : ByteListOk bs₂ := hok₂.2.1 (addr.lo, bs₂) (index_consts_mem hlk2)
  by_cases hbaEq : byteArrayOfByteList bs₁ = byteArrayOfByteList bs₂
  · rw [← byteListOfByteArray_ofByteList hokBs1, hbaEq, byteListOfByteArray_ofByteList hokBs2]
  · exact absurd (Or.inr ⟨p₁, p₂, bs₁, bs₂, hp₁, hp₂, Or.inl ⟨addr, h1, h2⟩, hbaEq,
      addressBlake3_eq_of_b2m16PureAddr64_eq_words (hh1.trans hh2.symm)⟩) hNoCol

theorem no_partitionLoadedCollision_readBlob_eq
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hNoCol : ¬ PartitionLoadedCollision pBind bindRef b shards)
    {p₁ p₂ : VerifyParams} {addr : Addr64} {bs₁ bs₂ : ByteList}
    (hp₁ : p₁ ∈ pBind :: shards.map (·.params)) (hp₂ : p₂ ∈ pBind :: shards.map (·.params))
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (h1 : p₁.index.readBlob addr = some bs₁) (h2 : p₂.index.readBlob addr = some bs₂) :
    bs₁ = bs₂ := by
  obtain ⟨hlk1, hh1⟩ := readAuth_sound h1
  obtain ⟨hlk2, hh2⟩ := readAuth_sound h2
  have hokBs1 : ByteListOk bs₁ := hok₁.2.2.1 (addr.lo, bs₁) (index_blobs_mem hlk1)
  have hokBs2 : ByteListOk bs₂ := hok₂.2.2.1 (addr.lo, bs₂) (index_blobs_mem hlk2)
  by_cases hbaEq : byteArrayOfByteList bs₁ = byteArrayOfByteList bs₂
  · rw [← byteListOfByteArray_ofByteList hokBs1, hbaEq, byteListOfByteArray_ofByteList hokBs2]
  · exact absurd (Or.inr ⟨p₁, p₂, bs₁, bs₂, hp₁, hp₂, Or.inr ⟨addr, h1, h2⟩, hbaEq,
      addressBlake3_eq_of_b2m16PureAddr64_eq_words (hh1.trans hh2.symm)⟩) hNoCol


end Move1ConstructiveDischarge

/-! ### 8.6.3 Concrete Non-Circular Cross-Shard Predicates & Canonical F42 Pre-Annotation Discharge -/

private theorem listAppendWorkItem_mkWorkItems (b : Bool) :
    ∀ (xs ys : List Addr64),
      listAppendWorkItem (mkWorkItems b xs) (mkWorkItems b ys) = mkWorkItems b (xs ++ ys)
  | [], _ => rfl
  | _ :: xs, ys => congrArg (List.cons _) (listAppendWorkItem_mkWorkItems b xs ys)

/-- Every `BindingLeafWitness` authenticates every loaded constant in `stB.consts` against
`pB.index` (`ConstTrieAuthBoth pB.index stB.consts`). -/
theorem bindingLeafWitness_constTrieAuthBoth
    {pB : VerifyParams} {b : Address} {rtB : WRoleTable} {stB : LoadedEnv}
    {dsB : List (Declaration .anon)} {evB : Evidences .anon} {preB : Bool}
    {resB : FinalEnv .anon × Env .anon}
    (hBindW : BindingLeafWitness pB b rtB stB dsB evB preB resB) :
    ConstTrieAuthBoth pB.index stB.consts := by
  have hAllB := hBindW.2.1
  have hCol := hBindW.2.2.1
  rw [listAppendWorkItem_mkWorkItems] at hCol
  have hNe : bindingAddrs rtB.bound ++ collectEvProofAddrs rtB.evidence ≠ [] := by
    cases hb : rtB.bound with
    | nil =>
      unfold allRolesBoundB at hAllB
      rw [hb] at hAllB
      exact nomatch hAllB
    | cons b0 bs =>
      unfold bindingAddrs
      exact List.cons_ne_nil _ _
  exact (collectStoreFuel_from_empty_selfContained hNe hCol).1

/-- Earlier owner `(stOwn, envOwn)` strictly preceding shard index `i` in the partition
topological order: either the binding leaf `(stB, envB)` or an earlier shard `j < i`. -/
def OwnerLeafBefore (stB : LoadedEnv) (envB : Env .anon)
    (execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon)))
    (i : Nat) (stOwn : LoadedEnv) (envOwn : Env .anon) : Prop :=
  (stOwn = stB ∧ envOwn = envB) ∨
  ∃ (j : Nat) (hj : j < execs.length), j < i ∧
    stOwn = (execs[j]'hj).1 ∧ envOwn = (execs[j]'hj).2.2.2

/-- Non-basis member-key disjointness of an owned declaration `d` against an owner env `env`.
Basis declarations (`Nat`/`Eq`/`PUnit`/`Empty`/`False`/`Quot`) are unconditionally allowed
(idempotent sharing is handled automatically via `BasisClosed`). -/
def DeclNonBasisFreshIn (env : Env .anon) : Declaration .anon → Prop
  | .defnDecl cv _ _ => env.find? cv.name = none
  | .thmDecl cv _ => env.find? cv.name = none
  | .opaqueDecl cv _ => env.find? cv.name = none
  | .axiomDecl cv => env.find? cv.name = none
  | .indDecl block _ => basisPinHit block = none → ∀ ci ∈ block, env.find? ci.name = none
  | .basisDecl _ | .quotDecl _ _ => True

/-- Concrete, non-circular topological DAG closure at shard index `i` over `(stB, envB, execs)`
(ZERO mention of any glued environment `X`, `CoherentAssumed`, `CoherentAdded`, `DeclsMove1Covered`,
`StepsMove1Covered`, `ShardMove1Step`, `PartitionMove1DAG`, `AssumedBatchCoherentMove1`, or
`OwnedDeclFreshMove1`):
- Either shard `i` is `selfContained` (`buildDeclsFromLoaded` + `runCertifiedKernelTrie` +
  `seedsStored`) and every non-basis owned declaration has member keys absent from `envB` and
  from every earlier shard `j < i`;
- Or shard `i` is `compositional` (`planInterleavedLoop` + `runInterleavedWith` + `seedsStored`),
  every non-basis owned declaration has member keys absent from `OwnerLeafBefore`, and every
  assumed step `StepPlanRecord.assumed` emitting `cis` from `(addr, acc)` satisfies:
  1. leaf-local syntactic resolution (`ConstResolvesIn (installIdempSpec acc.env cis) c`);
  2. leaf-local first-arrival structure table discipline (`c = .projInfo tbl → acc.env.find? tbl.structName = none`);
  3. pure key-level DAG provenance (`∃ stOwn envOwn, OwnerLeafBefore ... ∧ (envOwn.find? c.name).isSome = true`);
  4. pure key-level structure projection-table sync (ZERO `ProjTable.guards` equality!);
  5. validator-5/11 `Nat` op dependency presence (100% VACUOUS on validators `3`/`10` where `allowNativePrims = false`). -/
def ShardDagClosedAt (rtB : WRoleTable) (stB : LoadedEnv) (envB : Env .anon)
    (execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon)))
    (i : Fin execs.length) : Prop :=
  let st := (execs[i.1]'i.2).1
  let seeds := (execs[i.1]'i.2).2.1
  let res := (execs[i.1]'i.2).2.2
  (∃ ds ev preOk,
    buildDeclsFromLoaded rtB b2m16PureAddr64 st = some (ds, ev, preOk) ∧
    runCertifiedKernelTrie preOk ev ds = some res ∧
    seedsStored rtB b2m16PureAddr64 st res.1.trie seeds = true ∧
    ∀ d ∈ ds, ∀ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn →
      DeclNonBasisFreshIn envOwn d) ∨
  (∃ allowNativePrims planned steps,
    planInterleavedLoop rtB b2m16PureAddr64 st
      (resolveEvEntries rtB b2m16PureAddr64 st rtB.evidence).2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := allowNativePrims } [] st.order =
      some (planned, steps) ∧
    runInterleavedWith allowNativePrims rtB b2m16PureAddr64 st = some res ∧
    seedsStored rtB b2m16PureAddr64 st res.1.trie seeds = true ∧
    (allowNativePrims = true →
      ∀ k, (k ∈ natOpNames ∨ k ∈ natDivModNames) → natOpGuard envB k = true) ∧
    (∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
      ∀ d ∈ ds, ∀ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn →
        DeclNonBasisFreshIn envOwn d) ∧
    (∀ acc0 acc1 cis,
      StepPlanRecord rtB b2m16PureAddr64 st (.assumed cis) acc0 acc1 →
      (∀ c ∈ cis, ConstResolvesIn (installIdempSpec acc0.env cis) c) ∧
      (∀ c ∈ cis, ∀ tbl, c = .projInfo tbl → acc0.env.find? tbl.structName = none) ∧
      (∀ c ∈ cis, ∃ stOwn envOwn,
        OwnerLeafBefore stB envB execs i.1 stOwn envOwn ∧
        (envOwn.find? c.name).isSome = true) ∧
      (∀ c ∈ cis, ∀ cv caps, c = .indInfo cv caps →
        ∀ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn →
          (envOwn.find? (projTableName cv.name)).isSome = true →
          ((installIdempSpec acc0.env cis).find? (projTableName cv.name)).isSome = true) ∧
      (acc0.natAssumed = true →
        ∀ c ∈ cis, (c.name ∈ natOpNames ∨ c.name ∈ natDivModNames) →
          natOpStored (installIdempSpec acc0.env cis) c.name = true →
          let e1 := installIdempSpec acc0.env cis
          (e1.find? natName).isSome = true ∧
          (e1.find? natZeroName).isSome = true ∧
          (e1.find? natSuccName).isSome = true ∧
          (∀ n ∈ natOpDeps c.name, (e1.find? n).isSome = true) ∧
          ((c.name = natBeqName ∨ c.name = natBleName ∨ c.name ∈ natDivModNames) →
            (e1.find? boolTrueName).isSome = true ∧ (e1.find? boolFalseName).isSome = true))))

/-- Unpacked DAG closure across all shards `i : Fin execs.length`. -/
def ExecDagClosed (rtB : WRoleTable) (stB : LoadedEnv) (envB : Env .anon)
    (execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))) : Prop :=
  ∀ i : Fin execs.length, ShardDagClosedAt rtB stB envB execs i

/-- Partition-wide topological DAG closure predicate (`PartitionDagClosed`), completely
universe-free and non-circular. -/
def PartitionDagClosed (pBind : VerifyParams) (b : Address)
    (shards : List ShardLeafInput) : Prop :=
  ∀ rtB stB dsB evB preB resB execs,
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    ExecDagClosed rtB stB resB.2 execs

/-- Isolated cross-environment kernel evaluation agreement for non-basis assumed constants
(`CrossEnvKernelEvalAgreeExec`):
- ZERO obligation on empty assumed steps or basis packages (`Nat`/`Eq`/`PUnit`/`Empty`/`False`/`Quot`,
  including `PUnit` prepended onto modeled-proj `.defn`s — all discharged automatically via `BasisClosed`);
- ZERO obligation on `ProjTable.guards` of non-`Prop` structures (`ConstCoherent` ignores `guards`
  when `resSort.evalOne ≠ 0 ∧ off = 1`);
- ZERO obligation on theorem proof values (`ConstCoherent` erases `.thmInfo` proof values);
- ZERO mention of any glued environment `X` or `CoherentAssumed`. -/
def CrossEnvKernelEvalAgreeExec (rtB : WRoleTable) (stB : LoadedEnv) (envB : Env .anon)
    (execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))) : Prop :=
  ∀ (i : Fin execs.length) (allowNativePrims : Bool)
    (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep),
    let st := (execs[i.1]'i.2).1
    planInterleavedLoop rtB b2m16PureAddr64 st
      (resolveEvEntries rtB b2m16PureAddr64 st rtB.evidence).2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := allowNativePrims } [] st.order =
      some (planned, steps) →
    ∀ acc0 acc1 cis,
      StepPlanRecord rtB b2m16PureAddr64 st (.assumed cis) acc0 acc1 →
      (∀ bk : BasisKind, cis ≠ bk.declsA) →
      ∀ ci ∈ cis,
        (∃ bk : BasisKind, ci ∈ (bk.declsA (md := .anon))) ∨
        ∃ stOwn envOwn cOwn,
          OwnerLeafBefore stB envB execs i.1 stOwn envOwn ∧
          envOwn.find? ci.name = some cOwn ∧
          ConstCoherent ci cOwn

/-- Partition-wide isolated cross-environment evaluation agreement (`CrossEnvKernelEvalAgree`). -/
def CrossEnvKernelEvalAgree (pBind : VerifyParams) (b : Address)
    (shards : List ShardLeafInput) : Prop :=
  ∀ rtB stB dsB evB preB resB execs,
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    CrossEnvKernelEvalAgreeExec rtB stB resB.2 execs

/-! #### Constructive F42 (`checkOwnedPreSlotsAt`) + `pre=true` Canonical Pre-Annotation Discharge -/

theorem checkPreSlotType_eq_of_true {postTrie : FinalTrie .anon} {selfKey : Key .anon}
    {tyPre : Ix.Kernel.Expr .anon} {ci : ConstantInfo .anon}
    (hChk : checkPreSlotType postTrie selfKey (.okPre tyPre) = true)
    (hFind : indexedFind? postTrie 0 selfKey = some ci) :
    (constantInfoToConstantValFO ci).type = zetaElimIfHasLet tyPre := by
  unfold checkPreSlotType at hChk
  rw [hFind] at hChk
  exact beq_iff_eq.mp (by simpa only [exprEqFO_eq] using hChk)

theorem checkPreSlotDefVal_eq_of_true {postTrie : FinalTrie .anon} {selfKey : Key .anon}
    {valPre : Ix.Kernel.Expr .anon} {cvA : ConstantVal .anon} {valA : Ix.Kernel.Expr .anon}
    {hint : ReducibilityHint}
    (hChk : checkPreSlotDefVal postTrie selfKey (.okPre valPre) = true)
    (hFind : indexedFind? postTrie 0 selfKey = some (.defnInfo cvA valA hint)) :
    valA = zetaElimIfHasLet valPre := by
  unfold checkPreSlotDefVal at hChk
  rw [hFind] at hChk
  exact beq_iff_eq.mp (by simpa only [exprEqFO_eq] using hChk)

/-- Under `¬ PartitionLoadedCollision`, any `.axio` or `d.kind = .defn` constant loaded in two
authenticated stores of the partition has identical `WConstant` payload (`lc₁.c = lc₂.c`). -/
theorem constTrieLookup_c_eq_of_noCollision
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hNoCol : ¬ PartitionLoadedCollision pBind bindRef b shards)
    {p₁ p₂ : VerifyParams} {st₁ st₂ : LoadedEnv} {addr : Addr64} {lc₁ lc₂ : LoadedConst}
    (hp₁ : p₁ ∈ pBind :: shards.map (·.params)) (hp₂ : p₂ ∈ pBind :: shards.map (·.params))
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (hAuth₁ : ConstTrieAuthBoth p₁.index st₁.consts) (hAuth₂ : ConstTrieAuthBoth p₂.index st₂.consts)
    (hlk₁ : constTrieLookup st₁.consts addr = some lc₁)
    (hlk₂ : constTrieLookup st₂.consts addr = some lc₂)
    (hNotTO₁ : ∀ d, lc₁.c.info = .defn d → d.kind = .defn)
    (hNotTO₂ : ∀ d, lc₂.c.info = .defn d → d.kind = .defn) :
    lc₁.c = lc₂.c := by
  obtain ⟨raw₁, pc₁, hr₁, hc₁, hp1⟩ := hAuth₁ addr lc₁ hlk₁
  obtain ⟨raw₂, pc₂, hr₂, hc₂, hp2⟩ := hAuth₂ addr lc₂ hlk₂
  have hRawEq : raw₁ = raw₂ :=
    no_partitionLoadedCollision_readConst_eq hNoCol hp₁ hp₂ hok₁ hok₂ hr₁ hr₂
  subst hRawEq
  have hFull₁ : parseWConstantWithRefs raw₁ = some pc₁ := by
    rcases hp1 with h | ⟨_, h⟩
    · exact h
    · exact parseWConstantAssumedWithRefs_of_not_thmOpaq h (fun d hd => hNotTO₁ d (by rw [hc₁]; exact hd))
  have hFull₂ : parseWConstantWithRefs raw₁ = some pc₂ := by
    rcases hp2 with h | ⟨_, h⟩
    · exact h
    · exact parseWConstantAssumedWithRefs_of_not_thmOpaq h (fun d hd => hNotTO₂ d (by rw [hc₂]; exact hd))
  have hpcEq : pc₁ = pc₂ := Option.some.inj (hFull₁.symm.trans hFull₂)
  rw [hc₁, hc₂, hpcEq]

/-- Direct F42 extraction for a canonical pre-annotated `.defn` (`d.kind = .defn`, `c.binders ≠ []`):
`checkOwnedPreSlotsAt = true` pins BOTH `cvA.type` and `valA` to `zetaElimIfHasLet` of the
converted `.okPre` wire slots! -/
theorem checkOwnedPreSlotsAt_defn_eq
    {rt : WRoleTable} {hashWordsFn : ByteList → Addr64} {st : LoadedEnv}
    {postTrie : FinalTrie .anon} {addr : Addr64}
    {lc : LoadedConst} {wd : WDef} {tyPre valPre : Ix.Kernel.Expr .anon}
    {cvA : ConstantVal .anon} {valA : Ix.Kernel.Expr .anon} {hint : ReducibilityHint}
    (hChk : checkOwnedPreSlotsAt rt hashWordsFn st postTrie addr = true)
    (hlk : constTrieLookup st.consts addr = some lc)
    (hBind : lc.c.binders ≠ [])
    (hInfo : lc.c.info = .defn wd)
    (hFind : indexedFind? postTrie 0 (keyOfAddr rt addr) = some (.defnInfo cvA valA hint))
    (hTyp :
      let selfKey := keyOfAddr rt addr
      let conv : ConvCtx :=
        { refsTree := buildIdxDigestTree lc.c.refs
          refKeysTree := buildRefKeysTree rt lc.c.refs
          recurKeysTree := idxKeyInsert .empty 0 selfKey
          univsTree := buildIdxLevelTree (mapWUnivs lc.c.univs)
          blobs := st.blobs }
      let rctx := mkRootConvCtx conv lc.c.binders lc.c.sharing
      convertRootSlotCtx rctx 0 wd.typ = .okPre tyPre)
    (hVal :
      let selfKey := keyOfAddr rt addr
      let conv : ConvCtx :=
        { refsTree := buildIdxDigestTree lc.c.refs
          refKeysTree := buildRefKeysTree rt lc.c.refs
          recurKeysTree := idxKeyInsert .empty 0 selfKey
          univsTree := buildIdxLevelTree (mapWUnivs lc.c.univs)
          blobs := st.blobs }
      let rctx := mkRootConvCtx conv lc.c.binders lc.c.sharing
      convertRootSlotCtx rctx 1 wd.value = .okPre valPre) :
    cvA.type = zetaElimIfHasLet tyPre ∧ valA = zetaElimIfHasLet valPre := by
  unfold checkOwnedPreSlotsAt at hChk
  rw [hlk] at hChk; dsimp only at hChk
  cases hb : lc.c.binders with
  | nil => exact absurd hb hBind
  | cons b0 bs =>
    rw [hb] at hChk hTyp hVal; dsimp only at hChk hTyp hVal
    rw [hInfo] at hChk; dsimp only at hChk
    rw [hTyp, hVal, Bool.and_eq_true] at hChk
    exact ⟨checkPreSlotType_eq_of_true hChk.1 hFind,
           checkPreSlotDefVal_eq_of_true hChk.2 hFind⟩

/-- Direct F42 extraction for a canonical pre-annotated `.axio` (`a.isUnsafe = false`,
`isQuotSoundKey = false`, `c.binders ≠ []`). -/
theorem checkOwnedPreSlotsAt_axio_eq
    {rt : WRoleTable} {hashWordsFn : ByteList → Addr64} {st : LoadedEnv}
    {postTrie : FinalTrie .anon} {addr : Addr64}
    {lc : LoadedConst} {wa : WAxiom} {tyPre : Ix.Kernel.Expr .anon}
    {cvA : ConstantVal .anon}
    (hChk : checkOwnedPreSlotsAt rt hashWordsFn st postTrie addr = true)
    (hlk : constTrieLookup st.consts addr = some lc)
    (hBind : lc.c.binders ≠ [])
    (hInfo : lc.c.info = .axio wa)
    (hSafe : wa.isUnsafe = false)
    (hNoQS : isQuotSoundKey (keyOfAddr rt addr) = false)
    (hFind : indexedFind? postTrie 0 (keyOfAddr rt addr) = some (.axiomInfo cvA))
    (hTyp :
      let selfKey := keyOfAddr rt addr
      let conv : ConvCtx :=
        { refsTree := buildIdxDigestTree lc.c.refs
          refKeysTree := buildRefKeysTree rt lc.c.refs
          recurKeysTree := idxKeyInsert .empty 0 selfKey
          univsTree := buildIdxLevelTree (mapWUnivs lc.c.univs)
          blobs := st.blobs }
      let rctx := mkRootConvCtx conv lc.c.binders lc.c.sharing
      convertRootSlotCtx rctx 0 wa.typ = .okPre tyPre) :
    cvA.type = zetaElimIfHasLet tyPre := by
  unfold checkOwnedPreSlotsAt at hChk
  rw [hlk] at hChk; dsimp only at hChk
  cases hb : lc.c.binders with
  | nil => exact absurd hb hBind
  | cons b0 bs =>
    rw [hb] at hChk hTyp; dsimp only at hChk hTyp
    rw [hInfo] at hChk; dsimp only at hChk
    rw [hSafe] at hChk; dsimp only at hChk
    rw [hNoQS] at hChk; dsimp only at hChk
    rw [hTyp] at hChk
    exact checkPreSlotType_eq_of_true hChk hFind

/-- Canonical pre-annotated partition discipline (`PartitionCanonicalPreAnnot`):
every non-basis assumed step `(addr, acc, cis)` in a compositional shard is either a basis package
(handled unconditionally by `BasisClosed`) or a pre-annotated `.defn` (`d.kind = .defn`) whose
earlier owner `(stOwn, envOwn)` in `OwnerLeafBefore` loaded `addr` (with consistent blob
environment) and verified it via F42 `checkOwnedPreSlotsAt` (when `c.binders ≠ []`) or
`preAnnotated = true` with `hasLetFO = false`.
Under `VerifiedPartition` + `¬ PartitionLoadedCollision`, this
constructively DISCHARGES `CrossEnvKernelEvalAgree` in full! -/
def PartitionCanonicalPreAnnot (pBind : VerifyParams) (b : Address)
    (shards : List ShardLeafInput) : Prop :=
  ∀ rtB stB dsB evB preB resB execs,
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    ∀ (i : Fin execs.length) (allowNativePrims : Bool)
      (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep),
      let st := (execs[i.1]'i.2).1
      planInterleavedLoop rtB b2m16PureAddr64 st
        (resolveEvEntries rtB b2m16PureAddr64 st rtB.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps) →
      ∀ addr emitted emitted' (acc0 : PlanAcc) cis,
        addr ∈ st.order →
        isAssumedStepNode b2m16PureAddr64 st addr = true →
        stepAssumedAt rtB b2m16PureAddr64 st emitted addr acc0.trie acc0.natOps acc0.natAssumed =
          some (emitted', cis) →
        cis ≠ [] →
        (∀ bk : BasisKind, cis ≠ bk.declsA) →
        ∃ lc wd stOwn envOwn lcOwn tyPre valPre,
          constTrieLookup st.consts addr = some lc ∧
          lc.c.info = .defn wd ∧
          wd.kind = .defn ∧
          OwnerLeafBefore stB resB.2 execs i.1 stOwn envOwn ∧
          constTrieLookup stOwn.consts addr = some lcOwn ∧
          (∀ d', lcOwn.c.info = .defn d' → d'.kind = .defn) ∧
          stOwn.blobs = st.blobs ∧
          (let selfKey := keyOfAddr rtB addr
           let conv : ConvCtx :=
             { refsTree := buildIdxDigestTree lc.c.refs
               refKeysTree := buildRefKeysTree rtB lc.c.refs
               recurKeysTree := idxKeyInsert .empty 0 selfKey
               univsTree := buildIdxLevelTree (mapWUnivs lc.c.univs)
               blobs := st.blobs }
           let rctx := mkRootConvCtx conv lc.c.binders lc.c.sharing
           convertRootSlotCtx rctx 0 wd.typ = .okPre tyPre ∧
           convertRootSlotCtx rctx 1 wd.value = .okPre valPre) ∧
          ((∃ postTrie cvOwn valOwn,
              lc.c.binders ≠ [] ∧
              checkOwnedPreSlotsAt rtB b2m16PureAddr64 stOwn postTrie addr = true ∧
              indexedFind? postTrie 0 (keyOfAddr rtB addr) =
                some (.defnInfo cvOwn valOwn (hintOfTag lcOwn.hintTag)) ∧
              envOwn.find? (keyOfAddr rtB addr) =
                some (.defnInfo cvOwn valOwn (hintOfTag lcOwn.hintTag)) ∧
              cvOwn.name = keyOfAddr rtB addr ∧
              cvOwn.levelParams = levelParamsRange wd.lvls) ∨
           (hasLetFO tyPre = false ∧ hasLetFO valPre = false ∧
              envOwn.find? (keyOfAddr rtB addr) =
                some (.defnInfo ⟨keyOfAddr rtB addr, levelParamsRange wd.lvls, tyPre⟩
                  valPre (hintOfTag lcOwn.hintTag))))

/-- **Constructive F42 + BLAKE3 Discharge of `CrossEnvKernelEvalAgree`**:
on any canonical pre-annotated partition with no loaded BLAKE3 collision,
`CrossEnvKernelEvalAgree` is PROVED constructively (ZERO evaluation oracle and ZERO
non-hashed channel-consistency hypotheses — `ConstCoherent` is hint-blind via `k1b_defn_hint_coherent`)! -/
theorem crossEnvKernelEvalAgree_of_canonical
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hNoCol : ¬ PartitionLoadedCollision pBind bindRef b shards)
    (hCanon : PartitionCanonicalPreAnnot pBind b shards) :
    CrossEnvKernelEvalAgree pBind b shards := by
  intro rtB stB dsB evB preB resB execs hBindW hF2
  obtain ⟨hLen, hGet⟩ := forall₂_getElem hF2
  have hAuthB : ConstTrieAuthBoth pBind.index stB.consts := bindingLeafWitness_constTrieAuthBoth hBindW
  dsimp only [CrossEnvKernelEvalAgreeExec]
  intro i allowNativePrims planned steps hplan acc0 acc1 cis hrec hNoBasis ci hci
  cases hrec with
  | @assumed addr emitted emitted' _ _ _ hmem his hstep hacc' =>
    have hCisNe : cis ≠ [] := by intro h; rw [h] at hci; exact nomatch hci
    obtain ⟨lc, wd, stOwn, envOwn, lcOwn, tyPre, valPre,
      hlk, hInfo, hKind, hOwnBef, hlkOwn, hNotTOOwn, hBlobsEq,
      ⟨hTyp, hVal⟩, hF42OrPre⟩ :=
      hCanon rtB stB dsB evB preB resB execs hBindW hF2 i allowNativePrims planned steps hplan
        addr emitted emitted' acc0 cis hmem his hstep hCisNe hNoBasis
    have hiS : i.1 < shards.length := hLen.symm ▸ i.2
    have hPrepI := hGet i.1 hiS i.2
    have hSiMem : shards[i.1]'hiS ∈ shards := List.getElem_mem hiS
    have hPiMem : (shards[i.1]'hiS).params ∈ pBind :: shards.map (·.params) :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hSiMem, rfl⟩)
    have hOkI : ParamsByteListOk (shards[i.1]'hiS).params :=
      (hPart.shardsValid _ hSiMem).1
    have hOwnAuth :
        ∃ pOwn, pOwn ∈ pBind :: shards.map (·.params) ∧ ParamsByteListOk pOwn ∧
          ConstTrieAuthBoth pOwn.index stOwn.consts := by
      rcases hOwnBef with ⟨rfl, rfl⟩ | ⟨j, hj, _, rfl, rfl⟩
      · exact ⟨pBind, List.mem_cons_self, hPart.bindOk, hAuthB⟩
      · have hjS : j < shards.length := hLen.symm ▸ hj
        have hPrepJ := hGet j hjS hj
        have hSjMem : shards[j]'hjS ∈ shards := List.getElem_mem hjS
        exact ⟨(shards[j]'hjS).params,
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hSjMem, rfl⟩),
          (hPart.shardsValid _ hSjMem).1,
          hPrepJ.2.1⟩
    obtain ⟨pOwn, hpOwnMem, hOkOwn, hAuthOwn⟩ := hOwnAuth
    have hCEq : lc.c = lcOwn.c :=
      constTrieLookup_c_eq_of_noCollision hNoCol hPiMem hpOwnMem hOkI hOkOwn
        hPrepI.2.1 hAuthOwn hlk hlkOwn
        (fun d hd => by rw [hInfo] at hd; cases hd; exact hKind) hNotTOOwn
    have hCisEq : cis =
        [.defnInfo ⟨keyOfAddr rtB addr, levelParamsRange wd.lvls, zetaElimIfHasLet tyPre⟩
          (zetaElimIfHasLet valPre) (hintOfTag lc.hintTag)] := by
      unfold stepAssumedAt at hstep
      rw [hlk] at hstep; dsimp only at hstep
      cases hbad : (addrIsInertRole rtB addr || wConstIsUnsafe lc.c) with
      | true => rw [hbad] at hstep; exact nomatch hstep
      | false =>
        rw [hbad] at hstep; dsimp only at hstep
        rw [hInfo] at hstep; dsimp only at hstep
        cases hb : buildAssumedSingletonCis rtB b2m16PureAddr64 (execs[i.1]'i.2).1 addr lc acc0.trie acc0.natOps with
        | none => rw [hb] at hstep; exact nomatch hstep
        | some cis0 =>
          rw [hb] at hstep; dsimp only at hstep
          cases hni : anyCiNeverInstalled cis0 with
          | true => rw [hni] at hstep; exact nomatch hstep
          | false =>
            rw [hni] at hstep
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
            unfold buildAssumedSingletonCis at hb; dsimp only at hb
            rw [hInfo] at hb; dsimp only at hb
            cases hres : keyListContainsFO reservedBasisNames (keyOfAddr rtB addr) with
            | true => simp only [hres, ↓reduceIte] at hb; exact nomatch hb
            | false =>
              simp only [hres, Bool.false_eq_true, ↓reduceIte] at hb
              cases hidx : indexedFind? acc0.trie 0 (keyOfAddr rtB addr) with
              | some _ =>
                rw [hidx] at hb; obtain rfl := Option.some.inj hb; exact absurd rfl hCisNe
              | none =>
                rw [hidx] at hb; dsimp only at hb
                rw [hKind] at hb; dsimp only at hb
                rw [hTyp, hVal] at hb
                have hFinT : finalizeAssumedExpr acc0.trie (.okPre tyPre) acc0.natOps =
                    some (zetaElimIfHasLet tyPre) := by
                  unfold finalizeAssumedExpr zetaElimIfHasLet; dsimp only; cases hasLetFO tyPre <;> rfl
                have hFinV : finalizeAssumedExpr acc0.trie (.okPre valPre) acc0.natOps =
                    some (zetaElimIfHasLet valPre) := by
                  unfold finalizeAssumedExpr zetaElimIfHasLet; dsimp only; cases hasLetFO valPre <;> rfl
                rw [hFinT] at hb; dsimp only at hb
                rw [hFinV] at hb
                exact (Option.some.inj hb).symm
    rw [hCisEq] at hci
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
    subst hci
    right
    rcases hF42OrPre with ⟨postTrie, cvOwn, valOwn, hBindNe, hF42, hPostFind, hEnvFind, hCvN, hCvL⟩ | ⟨hNoLetT, hNoLetV, hEnvFind⟩
    · have hTypOwn :
          let selfKey := keyOfAddr rtB addr
          let conv : ConvCtx :=
            { refsTree := buildIdxDigestTree lcOwn.c.refs
              refKeysTree := buildRefKeysTree rtB lcOwn.c.refs
              recurKeysTree := idxKeyInsert .empty 0 selfKey
              univsTree := buildIdxLevelTree (mapWUnivs lcOwn.c.univs)
              blobs := stOwn.blobs }
          let rctx := mkRootConvCtx conv lcOwn.c.binders lcOwn.c.sharing
          convertRootSlotCtx rctx 0 wd.typ = .okPre tyPre := by
        dsimp only
        rw [← hCEq, hBlobsEq]
        exact hTyp
      have hValOwn :
          let selfKey := keyOfAddr rtB addr
          let conv : ConvCtx :=
            { refsTree := buildIdxDigestTree lcOwn.c.refs
              refKeysTree := buildRefKeysTree rtB lcOwn.c.refs
              recurKeysTree := idxKeyInsert .empty 0 selfKey
              univsTree := buildIdxLevelTree (mapWUnivs lcOwn.c.univs)
              blobs := stOwn.blobs }
          let rctx := mkRootConvCtx conv lcOwn.c.binders lcOwn.c.sharing
          convertRootSlotCtx rctx 1 wd.value = .okPre valPre := by
        dsimp only
        rw [← hCEq, hBlobsEq]
        exact hVal
      obtain ⟨hTyEq, hValEq⟩ := checkOwnedPreSlotsAt_defn_eq hF42 hlkOwn
        (by rw [← hCEq]; exact hBindNe) (by rw [← hCEq]; exact hInfo)
        hPostFind hTypOwn hValOwn
      refine ⟨stOwn, envOwn, .defnInfo cvOwn valOwn (hintOfTag lcOwn.hintTag), hOwnBef, hEnvFind, ?_⟩
      have hCvEq : cvOwn = ⟨keyOfAddr rtB addr, levelParamsRange wd.lvls, zetaElimIfHasLet tyPre⟩ := by
        cases cvOwn with
        | mk nm lp ty =>
          simp only at hCvN hCvL hTyEq
          rw [hCvN, hCvL, hTyEq]
      rw [hCvEq, hValEq]
      exact k1b_defn_hint_coherent _ _ _ _
    · have hZT : zetaElimIfHasLet tyPre = tyPre := by unfold zetaElimIfHasLet; rw [hNoLetT]
      have hZV : zetaElimIfHasLet valPre = valPre := by unfold zetaElimIfHasLet; rw [hNoLetV]
      refine ⟨stOwn, envOwn,
        .defnInfo ⟨keyOfAddr rtB addr, levelParamsRange wd.lvls, tyPre⟩ valPre (hintOfTag lcOwn.hintTag),
        hOwnBef, hEnvFind, ?_⟩
      rw [hZT, hZV]
      exact k1b_defn_hint_coherent _ _ _ _

/-! ### 8.6.4 Inductive Constructive Discharge of `PartitionMove1DAG` & `PartitionMove1Closed` -/

/-- Purely syntactic `EnvAgree` preservation for `installBasisListFinal`. -/
private theorem installBasisListFinal_envAgree {trie : FinalTrie .anon} (hinv : FinalTrieInv trie) :
    ∀ (xs : List (ConstantInfo .anon)) {limit limit1 : Nat} {env env1 : Env .anon},
      EnvAgree trie limit env →
      installBasisListFinal trie (limit, env) xs = .ok (limit1, env1) →
      limit ≤ limit1 ∧ EnvAgree trie limit1 env1
  | [], _, _, _, _, hag, h => by
    unfold installBasisListFinal at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨Nat.le_refl _, hag⟩
  | ci :: rest, limit, limit1, env, env1, hag, h => by
    unfold installBasisListFinal installBasisDeclFinal at h; dsimp only at h
    cases hfr : (indexedFind? trie limit ci.name).isNone with
    | false => simp only [hfr, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
    | true =>
      simp only [hfr, ↓reduceIte] at h
      cases hs : slotAdvance? trie limit ci with
      | none => rw [hs] at h; exact nomatch h
      | some l1 =>
        rw [hs] at h; dsimp only at h
        obtain ⟨hl1, hag1⟩ := hag.step_slot hinv hs
        obtain ⟨hl2, hag2⟩ := installBasisListFinal_envAgree hinv rest hag1 h
        exact ⟨Nat.le_trans (by omega) hl2, hag2⟩

/-- Purely syntactic `trie` + `prim` + `EnvAgree` preservation for `checkDeclTrieFinal`
(zero `FinalCapsMatch`, zero `RecCtorsResolved`, zero `PrimEnableValidND`, zero `SetTheory`!). -/
private theorem checkBasisDeclFinal_trie_prim_agree {ctx ctx1 : FinalEnv .anon}
    {limit limit1 : Nat} {env env1 : Env .anon} {bk : BasisKind}
    (hinv : FinalTrieInv ctx.trie) (hag : EnvAgree ctx.trie limit env)
    (h : checkBasisDeclFinal (ctx, limit, env) bk = .ok (ctx1, limit1, env1)) :
    ctx1.trie = ctx.trie ∧ ctx1.prim = ctx.prim ∧ limit ≤ limit1 ∧ EnvAgree ctx.trie limit1 env1 := by
  unfold checkBasisDeclFinal at h; dsimp only at h
  cases hq : basisKindIsQuotFO bk with
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : installBasisListFinal ctx.trie (limit, env) bk.declsA with
    | error _ => rw [hi] at h; exact nomatch h
    | ok pr =>
      obtain ⟨l1, e1⟩ := pr
      rw [hi] at h
      have hinj := SilentM.ok.inj h
      have hc1 : refreshFinalEnvCaps ctx l1 = ctx1 := congrArg Prod.fst hinj
      have hl1 : l1 = limit1 := congrArg (fun p => p.2.1) hinj
      have he1 : e1 = env1 := congrArg (fun p => p.2.2) hinj
      subst hc1; subst hl1; subst he1
      obtain ⟨hle1, hag1⟩ := installBasisListFinal_envAgree hinv bk.declsA hag hi
      exact ⟨refreshFinalEnvCaps_trie ctx l1, refreshFinalEnvCaps_prim ctx l1, hle1, hag1⟩
  | true =>
    simp only [hq, ↓reduceIte] at h
    cases heq : optIsEqAFO (indexedFind? ctx.trie limit eqName) with
    | false => simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
    | true =>
      simp only [heq, ↓reduceIte] at h
      cases hi : installBasisListFinal ctx.trie (limit, env) bk.declsA with
      | error _ => rw [hi] at h; exact nomatch h
      | ok pr =>
        obtain ⟨l1, e1⟩ := pr
        rw [hi] at h
        have hinj := SilentM.ok.inj h
        have hc1 : refreshFinalEnvCaps ctx l1 = ctx1 := congrArg Prod.fst hinj
        have hl1 : l1 = limit1 := congrArg (fun p => p.2.1) hinj
        have he1 : e1 = env1 := congrArg (fun p => p.2.2) hinj
        subst hc1; subst hl1; subst he1
        obtain ⟨hle1, hag1⟩ := installBasisListFinal_envAgree hinv bk.declsA hag hi
        exact ⟨refreshFinalEnvCaps_trie ctx l1, refreshFinalEnvCaps_prim ctx l1, hle1, hag1⟩

/-- Purely syntactic `trie` + `prim` + `EnvAgree` preservation for `checkDeclTrieFinal`
(zero `FinalCapsMatch`, zero `RecCtorsResolved`, zero `PrimEnableValidND`, zero `SetTheory`!). -/
private theorem checkDeclTrieFinal_trie_prim_agree {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {env env1 : Env .anon} {d : Declaration .anon}
    (hinv : FinalTrieInv ctx.trie)
    (hag : EnvAgree ctx.trie limit env)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx1, limit1, env1)) :
    ctx1.trie = ctx.trie ∧ ctx1.prim = ctx.prim ∧ limit ≤ limit1 ∧ EnvAgree ctx.trie limit1 env1 := by
  unfold checkDeclTrieFinal at hchk
  cases hanc : declAnchorOkFO d with
  | false => simp only [hanc, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
  | true =>
    simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    cases d with
    | defnDecl cv value hint =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hcv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => rw [hcv] at hchk; exact nomatch hchk
      | ok cvA =>
        rw [hcv] at hchk; dsimp only at hchk
        cases hdv : checkDefnValFinal fuel pre ctx limit env cvA value hint with
        | error _ => rw [hdv] at hchk; exact nomatch hchk
        | ok res =>
          obtain ⟨c0, l0, e0, v0⟩ := res
          rw [hdv] at hchk; dsimp only at hchk
          have hOutEq : (c0, l0, e0) = (ctx1, limit1, env1) := by
            split at hchk; · exact nomatch hchk
            split at hchk
            · cases hce : checkDivModEvidenceFinal fuel pre ev ctx limit l0 cvA.name v0 with
              | error _ => rw [hce] at hchk; exact nomatch hchk
              | ok _ => rw [hce] at hchk; exact SilentM.ok.inj hchk
            · exact SilentM.ok.inj hchk
          have hcE : c0 = ctx1 := congrArg Prod.fst hOutEq
          have hlE : l0 = limit1 := congrArg (fun p => p.2.1) hOutEq
          have heE : e0 = env1 := congrArg (fun p => p.2.2) hOutEq
          subst hcE; subst hlE; subst heE
          unfold checkDefnValFinal at hdv
          split at hdv; · exact nomatch hdv
          split at hdv; · exact nomatch hdv
          split at hdv; · exact nomatch hdv
          cases han : annotateFinal fuel ctx pre 0 value with
          | error _ => rw [han] at hdv; exact nomatch hdv
          | ok val' =>
            rw [han] at hdv; dsimp only at hdv
            split at hdv; · exact nomatch hdv
            cases hinf : inferFinal fuel ctx 0 val' with
            | error _ => rw [hinf] at hdv; exact nomatch hdv
            | ok vty =>
              rw [hinf] at hdv; dsimp only at hdv
              cases hdeq : isDefEqFinal fuel ctx 0 vty cvA.type with
              | error _ => rw [hdeq] at hdv; exact nomatch hdv
              | ok okB =>
                rw [hdeq] at hdv; dsimp only at hdv
                cases okB with
                | false => exact nomatch hdv
                | true =>
                  dsimp only at hdv
                  cases hsl : slotAdvance? ctx.trie limit (.defnInfo cvA val' hint) with
                  | none => rw [hsl] at hdv; exact nomatch hdv
                  | some l' =>
                    rw [hsl] at hdv
                    have hinj := SilentM.ok.inj hdv
                    have hc1 : refreshFinalEnvCaps ctx l' = c0 := congrArg Prod.fst hinj
                    have hl1 : l' = l0 := congrArg (fun p => p.2.1) hinj
                    have he1 : (⟨.defnInfo cvA val' hint :: env.consts⟩ : Env .anon) = e0 :=
                      congrArg (fun p => p.2.2.1) hinj
                    subst hc1; subst hl1; subst he1
                    obtain ⟨hlEq, hag1⟩ := hag.step_slot hinv hsl
                    exact ⟨refreshFinalEnvCaps_trie ctx l', refreshFinalEnvCaps_prim ctx l', by omega, hag1⟩
    | thmDecl cv value =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hcv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => rw [hcv] at hchk; exact nomatch hchk
      | ok cvA =>
        rw [hcv] at hchk; dsimp only at hchk
        unfold checkThmValFinal at hchk
        cases hinfT : inferFinal fuel ctx 0 cvA.type with
        | error _ => rw [hinfT] at hchk; exact nomatch hchk
        | ok sty =>
          rw [hinfT] at hchk; dsimp only at hchk
          cases hens : ensureSortFinal fuel ctx 0 sty with
          | error _ => rw [hens] at hchk; exact nomatch hchk
          | ok u =>
            rw [hens] at hchk; dsimp only at hchk
            split at hchk; · exact nomatch hchk
            split at hchk; · exact nomatch hchk
            split at hchk; · exact nomatch hchk
            split at hchk; · exact nomatch hchk
            cases han : annotateFinal fuel ctx pre 0 value with
            | error _ => rw [han] at hchk; exact nomatch hchk
            | ok val' =>
              rw [han] at hchk; dsimp only at hchk
              split at hchk; · exact nomatch hchk
              cases hinfV : inferFinal fuel ctx 0 val' with
              | error _ => rw [hinfV] at hchk; exact nomatch hchk
              | ok vty =>
                rw [hinfV] at hchk; dsimp only at hchk
                cases hdeq : isDefEqFinal fuel ctx 0 vty cvA.type with
                | error _ => rw [hdeq] at hchk; exact nomatch hchk
                | ok okB =>
                  rw [hdeq] at hchk; dsimp only at hchk
                  cases okB with
                  | false => exact nomatch hchk
                  | true =>
                    dsimp only at hchk
                    cases hsl : slotAdvance? ctx.trie limit (.thmInfo cvA val') with
                    | none => rw [hsl] at hchk; exact nomatch hchk
                    | some l' =>
                      rw [hsl] at hchk
                      have hinj := SilentM.ok.inj hchk
                      have hc1 : refreshFinalEnvCaps ctx l' = ctx1 := congrArg Prod.fst hinj
                      have hl1 : l' = limit1 := congrArg (fun p => p.2.1) hinj
                      have he1 : (⟨.thmInfo cvA val' :: env.consts⟩ : Env .anon) = env1 :=
                        congrArg (fun p => p.2.2) hinj
                      subst hc1; subst hl1; subst he1
                      obtain ⟨hlEq, hag1⟩ := hag.step_slot hinv hsl
                      exact ⟨refreshFinalEnvCaps_trie ctx l', refreshFinalEnvCaps_prim ctx l', by omega, hag1⟩
    | opaqueDecl cv value =>
      dsimp only at hchk
      split at hchk
      · split at hchk; swap; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        split at hchk; · exact nomatch hchk
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at hchk; exact nomatch hchk
        | ok _ =>
          rw [hcv] at hchk
          have hinj := SilentM.ok.inj hchk
          have hc1 : ctx = ctx1 := congrArg Prod.fst hinj
          have hl1 : limit = limit1 := congrArg (fun p => p.2.1) hinj
          have he1 : env = env1 := congrArg (fun p => p.2.2) hinj
          subst hc1; subst hl1; subst he1
          exact ⟨rfl, rfl, Nat.le_refl _, hag⟩
      · split at hchk; · exact nomatch hchk
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at hchk; exact nomatch hchk
        | ok cvA =>
          rw [hcv] at hchk; dsimp only at hchk
          unfold checkOpaqueValFinal at hchk
          split at hchk; · exact nomatch hchk
          split at hchk; · exact nomatch hchk
          split at hchk; · exact nomatch hchk
          cases han : annotateFinal fuel ctx pre 0 value with
          | error _ => rw [han] at hchk; exact nomatch hchk
          | ok val' =>
            rw [han] at hchk; dsimp only at hchk
            split at hchk; · exact nomatch hchk
            cases hinfV : inferFinal fuel ctx 0 val' with
            | error _ => rw [hinfV] at hchk; exact nomatch hchk
            | ok vty =>
              rw [hinfV] at hchk; dsimp only at hchk
              cases hdeq : isDefEqFinal fuel ctx 0 vty cvA.type with
              | error _ => rw [hdeq] at hchk; exact nomatch hchk
              | ok okB =>
                rw [hdeq] at hchk; dsimp only at hchk
                cases okB with
                | false => exact nomatch hchk
                | true =>
                  dsimp only at hchk
                  cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
                  | none => rw [hsl] at hchk; exact nomatch hchk
                  | some l' =>
                    rw [hsl] at hchk
                    have hinj := SilentM.ok.inj hchk
                    have hc1 : refreshFinalEnvCaps ctx l' = ctx1 := congrArg Prod.fst hinj
                    have hl1 : l' = limit1 := congrArg (fun p => p.2.1) hinj
                    have he1 : (⟨.axiomInfo cvA :: env.consts⟩ : Env .anon) = env1 :=
                      congrArg (fun p => p.2.2) hinj
                    subst hc1; subst hl1; subst he1
                    obtain ⟨hlEq, hag1⟩ := hag.step_slot hinv hsl
                    exact ⟨refreshFinalEnvCaps_trie ctx l', refreshFinalEnvCaps_prim ctx l', by omega, hag1⟩
    | axiomDecl cv =>
      dsimp only at hchk
      have hSame : SilentM.ok (ctx, limit, env) = (SilentM.ok (ctx1, limit1, env1) : SilentM .anon _) →
          ctx1.trie = ctx.trie ∧ ctx1.prim = ctx.prim ∧ limit ≤ limit1 ∧ EnvAgree ctx.trie limit1 env1 := by
        intro hEq
        have hinj := SilentM.ok.inj hEq
        have hc1 : ctx = ctx1 := congrArg Prod.fst hinj
        have hl1 : limit = limit1 := congrArg (fun p => p.2.1) hinj
        have he1 : env = env1 := congrArg (fun p => p.2.2) hinj
        subst hc1; subst hl1; subst he1
        exact ⟨rfl, rfl, Nat.le_refl _, hag⟩
      split at hchk
      · split at hchk
        · exact hSame hchk
        · exact nomatch hchk
      · split at hchk
        · split at hchk
          · split at hchk; · exact nomatch hchk
            split at hchk
            · cases hcv : checkConstantValFinal fuel pre ctx limit cv with
              | error _ => rw [hcv] at hchk; exact nomatch hchk
              | ok _ => rw [hcv] at hchk; exact hSame hchk
            · split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              exact hSame hchk
          · exact nomatch hchk
        · split at hchk; · exact nomatch hchk
          cases hcv : checkConstantValFinal fuel pre ctx limit cv with
          | error _ => rw [hcv] at hchk; exact nomatch hchk
          | ok cvA =>
            rw [hcv] at hchk; dsimp only at hchk
            split at hchk
            · cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
              | none => rw [hsl] at hchk; exact nomatch hchk
              | some l' =>
                rw [hsl] at hchk
                have hinj := SilentM.ok.inj hchk
                have hc1 : refreshFinalEnvCaps ctx l' = ctx1 := congrArg Prod.fst hinj
                have hl1 : l' = limit1 := congrArg (fun p => p.2.1) hinj
                have he1 : (⟨.axiomInfo cvA :: env.consts⟩ : Env .anon) = env1 :=
                  congrArg (fun p => p.2.2) hinj
                subst hc1; subst hl1; subst he1
                obtain ⟨hlEq, hag1⟩ := hag.step_slot hinv hsl
                exact ⟨refreshFinalEnvCaps_trie ctx l', refreshFinalEnvCaps_prim ctx l', by omega, hag1⟩
            · split at hchk; · exact nomatch hchk
              split at hchk
              · exact hSame hchk
              · exact nomatch hchk
    | basisDecl bk =>
      exact checkBasisDeclFinal_trie_prim_agree hinv hag hchk
    | quotDecl k cv =>
      dsimp only at hchk
      split at hchk
      · cases k with
        | type =>
          exact checkBasisDeclFinal_trie_prim_agree hinv hag hchk
        | ctor | lift | ind | sound =>
          have hinj := SilentM.ok.inj hchk
          have hc1 : ctx = ctx1 := congrArg Prod.fst hinj
          have hl1 : limit = limit1 := congrArg (fun p => p.2.1) hinj
          have he1 : env = env1 := congrArg (fun p => p.2.2) hinj
          subst hc1; subst hl1; subst he1
          exact ⟨rfl, rfl, Nat.le_refl _, hag⟩
      · exact nomatch hchk
    | indDecl block nP =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hpin : basisPinHitFO block with
      | some bk =>
        rw [hpin] at hchk
        exact checkBasisDeclFinal_trie_prim_agree hinv hag hchk
      | none =>
        rw [hpin] at hchk; dsimp only at hchk
        split at hchk
        · have hFinish : ∀ (envP : Env .anon),
              (∃ ad, envP = ⟨ad ++ env.consts⟩) →
              (if constantInfoListEqFO (envP.consts.drop (envP.consts.length - env.consts.length)) env.consts then
                 if !addedNoBackAuxIdx ctx.trie limit (envP.consts.take (envP.consts.length - env.consts.length)) ||
                     (ctx.prim.any && constListTouchesPrimOpFO ctx.prim (envP.consts.take (envP.consts.length - env.consts.length))) then
                   SilentM.error ()
                 else
                   match slotAdvanceRev? ctx.trie limit (envP.consts.take (envP.consts.length - env.consts.length)) with
                   | some l1 =>
                     if addedRecCtorsOkIdx ctx.trie l1 (envP.consts.take (envP.consts.length - env.consts.length)) then
                       SilentM.ok (refreshFinalEnvCaps ctx l1, l1, envP)
                     else SilentM.error ()
                   | none => SilentM.error ()
               else SilentM.error ()) = (SilentM.ok (ctx1, limit1, env1) : SilentM .anon _) →
              ctx1.trie = ctx.trie ∧ ctx1.prim = ctx.prim ∧ limit ≤ limit1 ∧ EnvAgree ctx.trie limit1 env1 := by
            intro envP ⟨ad, hEqP⟩ hc
            split at hc; swap; · exact nomatch hc
            split at hc; · exact nomatch hc
            cases hs : slotAdvanceRev? ctx.trie limit (envP.consts.take (envP.consts.length - env.consts.length)) with
            | none => rw [hs] at hc; exact nomatch hc
            | some l1 =>
              rw [hs] at hc
              cases hrc : addedRecCtorsOkIdx ctx.trie l1 (envP.consts.take (envP.consts.length - env.consts.length)) with
              | false => simp only [hrc, Bool.false_eq_true, ↓reduceIte] at hc; exact nomatch hc
              | true =>
                simp only [hrc, ↓reduceIte] at hc
                have hinj := SilentM.ok.inj hc
                have hc1 : refreshFinalEnvCaps ctx l1 = ctx1 := congrArg Prod.fst hinj
                have hl1 : l1 = limit1 := congrArg (fun p => p.2.1) hinj
                have he1 : envP = env1 := congrArg (fun p => p.2.2) hinj
                subst hc1; subst hl1; subst he1
                have hTakeEq : envP.consts.take (envP.consts.length - env.consts.length) = ad := by
                  rw [hEqP]; exact addedSlice_append env ad
                rw [hTakeEq] at hs
                have hag1 : EnvAgree ctx.trie l1 envP := by
                  have hA := hag.step_slots_rev hinv hs
                  rwa [← hEqP] at hA
                exact ⟨refreshFinalEnvCaps_trie ctx l1, refreshFinalEnvCaps_prim ctx l1,
                  slotAdvanceList?_le hs, hag1⟩
          cases hbp : blockParts?FO nP block with
          | none =>
            rw [hbp] at hchk; exact nomatch hchk
          | some p₀ =>
            rw [hbp] at hchk; dsimp only at hchk
            cases hres : checkBlockFast env block p₀ ctx.natOps with
            | error _ => rw [hres] at hchk; exact nomatch hchk
            | ok envP =>
              rw [hres] at hchk
              obtain ⟨ad, hadEq, _, _, _⟩ := checkBlockFast_added_props hbp hres
              exact hFinish envP ⟨ad, hadEq⟩ hchk
        · exact nomatch hchk

/-- Purely syntactic `trie` + `prim` + `EnvAgree` + `installIdempSpec` preservation for
`advanceAssumedListFinal` (zero `FinalCapsMatch`, zero `RecCtorsResolved`). -/
private theorem advanceAssumedListFinal_trie_prim_agree
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {env env1 : Env .anon}
    {cis : List (ConstantInfo .anon)}
    (hinv : FinalTrieInv ctx.trie)
    (hag : EnvAgree ctx.trie limit env)
    (hadv : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx1, limit1, env1)) :
    ctx1.trie = ctx.trie ∧ ctx1.prim = ctx.prim ∧ limit ≤ limit1 ∧
    EnvAgree ctx.trie limit1 env1 ∧ env1 = installIdempSpec env cis := by
  have hLoop : ∀ (xs : List (ConstantInfo .anon)) {l0 l l' : Nat} {e e' : Env .anon},
      EnvAgree ctx.trie l e →
      advanceAssumedIdempLoop ctx.trie l0 l e xs = some (l', e') →
      l ≤ l' ∧ EnvAgree ctx.trie l' e' ∧ e' = installIdempSpec e xs := by
    intro xs
    induction xs with
    | nil =>
      intro l0 l l' e e' hag0 hl
      unfold advanceAssumedIdempLoop at hl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl)
      exact ⟨Nat.le_refl _, hag0, rfl⟩
    | cons ci rest ih =>
      intro l0 l l' e e' hag0 hl
      unfold advanceAssumedIdempLoop at hl
      unfold installIdempSpec
      cases hf : indexedFind? ctx.trie l ci.name with
      | some c =>
        rw [hf] at hl; dsimp only at hl
        have heFind : e.find? ci.name = some c := (hag0 ci.name).symm.trans hf
        rw [heFind]
        exact ih hag0 hl
      | none =>
        rw [hf] at hl; dsimp only at hl
        have heFind : e.find? ci.name = none := (hag0 ci.name).symm.trans hf
        rw [heFind]
        split at hl; swap; · exact nomatch hl
        cases hs : slotAdvance? ctx.trie l ci with
        | none => rw [hs] at hl; exact nomatch hl
        | some l1 =>
          rw [hs] at hl; dsimp only at hl
          obtain ⟨hl1, hag1⟩ := hag0.step_slot hinv hs
          obtain ⟨hle2, hag2, heq2⟩ := ih hag1 hl
          exact ⟨Nat.le_trans (by omega) hle2, hag2, heq2⟩
  have hPrim := advanceAssumedListFinal_prim hadv
  unfold advanceAssumedListFinal at hadv; dsimp only at hadv
  cases hl : advanceAssumedIdempLoop ctx.trie limit limit env cis with
  | none => rw [hl] at hadv; exact nomatch hadv
  | some pr =>
    obtain ⟨l1, e1⟩ := pr
    rw [hl] at hadv; dsimp only at hadv
    split at hadv; swap; · exact nomatch hadv
    have hinj := Option.some.inj hadv
    have hlE : l1 = limit1 := congrArg (fun p => p.2.1) hinj
    have heE : e1 = env1 := congrArg (fun p => p.2.2) hinj
    have hcE : (let ctx1' := refreshFinalEnvCaps ctx l1
        if !ctx.prim.natAssumed && listHasNatOpRoleFO cis then disableNatOpsFinalEnv ctx1' else ctx1') = ctx1 :=
      congrArg Prod.fst hinj
    subst hlE; subst heE
    obtain ⟨hle1, hag1, heq1⟩ := hLoop cis hag hl
    have ht1 : ctx1.trie = ctx.trie := by
      rw [← hcE]
      have hRt : (refreshFinalEnvCaps ctx l1).trie = ctx.trie := refreshFinalEnvCaps_trie ctx l1
      have hDis : ∀ c : FinalEnv .anon, (disableNatOpsFinalEnv c).trie = c.trie := fun c => by
        unfold disableNatOpsFinalEnv
        cases c.caps with
        | basic _ _ b => cases b <;> rfl
        | withPrim _ _ _ _ _ _ _ b => cases b <;> rfl
      split
      · dsimp only; rw [hDis]; exact hRt
      · exact hRt
    exact ⟨ht1, hPrim, hle1, hag1, heq1⟩

/-- Every `checkDeclsTrieFinalLoop` run preserves `EnvAgree`, `AuxOwnedByInd`, and
`BasisClosed` (100% universe-free, purely syntactic, zero `SetTheory`!). -/
private theorem checkDeclsTrieFinalLoop_universeFree_invariants {fuel : Nat} {pre : Bool}
    {ev : Evidences .anon} :
    ∀ (ds : List (Declaration .anon)) {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {env env' : Env .anon},
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit env →
      AuxOwnedByInd env →
      BasisClosed env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧
      EnvAgree ctx'.trie limit' env' ∧
      AuxOwnedByInd env' ∧
      BasisClosed env'
  | [], ctx, ctx', limit, limit', env, env', _, hag, hAux, hBas, h => by
    unfold checkDeclsTrieFinalLoop at h
    have ht := SilentM.ok.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : env = env' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, hag, hAux, hBas⟩
  | d :: rest, ctx, ctx', limit, limit', env, env', hinv, hag, hAux, hBas, h => by
    unfold checkDeclsTrieFinalLoop at h
    cases h1 : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d with
    | error _ => rw [h1] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      rw [h1] at h
      obtain ⟨ht1, _, _, hag1⟩ := checkDeclTrieFinal_trie_prim_agree hinv hag h1
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      obtain ⟨hAux1, hBas1⟩ := checkDeclTrieFinal_self_auxOwned_basisClosed hag hAux hBas h1
      obtain ⟨htR, hagR, hAuxR, hBasR⟩ :=
        checkDeclsTrieFinalLoop_universeFree_invariants rest hinv1 (ht1.symm ▸ hag1) hAux1 hBas1 h
      exact ⟨htR.trans ht1, hagR, hAuxR, hBasR⟩

/-- **Universe-free `BindingLeafWitness` structural invariants (`bindingLeaf_universeFree_invariants`)**:
extracts `AuxOwnedByInd resB.2`, `BasisClosed resB.2`, and `∀ k, finalFind? resB.1.trie k = resB.2.find? k`
directly from `BindingLeafWitness` with ZERO `[SetTheory V]`! -/
theorem bindingLeaf_universeFree_invariants
    {pB : VerifyParams} {b : Address} {rtB : WRoleTable} {stB : LoadedEnv}
    {dsB : List (Declaration .anon)} {evB : Evidences .anon} {preB : Bool}
    {resB : FinalEnv .anon × Env .anon}
    (hBindW : BindingLeafWitness pB b rtB stB dsB evB preB resB) :
    AuxOwnedByInd resB.2 ∧
    BasisClosed resB.2 ∧
    (∀ k, finalFind? resB.1.trie k = resB.2.find? k) := by
  rcases resB with ⟨ctxB, envB⟩
  obtain ⟨_, _, _, _, hrun, _, _⟩ := hBindW
  unfold runCertifiedKernelTrie at hrun
  cases hp : planDeclsFinalFrom preB KeyTrie.empty Env.empty dsB with
  | none => rw [hp] at hrun; exact nomatch hrun
  | some planned =>
    rw [hp] at hrun; dsimp only at hrun
    cases hchk : checkDeclsTrieFinalWithFinal claimKernelFuel preB evB planned dsB with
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
      cases hloop : checkDeclsTrieFinalLoop claimKernelFuel preB evB
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) dsB with
      | error _ => simp only [hloop] at hchk; exact nomatch hchk
      | ok stEnd =>
        obtain ⟨ctxEnd, limitEnd, envEnd⟩ := stEnd
        simp only [hloop] at hchk
        by_cases hlen : Nat.beq limitEnd planned.length = true
        · simp only [hlen, ↓reduceIte] at hchk
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
          have hLimEq : limitEnd = planned.length := (natBeq_eq_true limitEnd planned.length).mp hlen
          have hinv0 : FinalTrieInv (mkFinalTrie planned) := mkFinalTrie_inv planned
          have hag0 : EnvAgree (mkFinalTrie planned) 0 Env.empty := mkFinalTrie_agree planned
          obtain ⟨htEq, hagEnd, hAuxEnd, hBasEnd⟩ :=
            checkDeclsTrieFinalLoop_universeFree_invariants dsB hinv0 hag0
              auxOwnedByInd_empty basisClosed_empty hloop
          have hFindEq : ∀ k, finalFind? ctxEnd.trie k = envEnd.find? k := fun k => by
            rw [htEq] at hagEnd; rw [htEq]; exact finalFind?_eq_env_find?_of_bound hagEnd hLimEq k
          exact ⟨hAuxEnd, hBasEnd, hFindEq⟩
        · simp only [hlen] at hchk; exact nomatch hchk

/-- Intra-shard key origin invariant: every key present in the current glued environment `X_cur`
came either from the pre-shard glued environment `X_start` or from the shard's leaf env `envLeaf`. -/
private def IntraShardOrigin (X_start envLeaf X_cur : Env .anon) : Prop :=
  ∀ k, (X_cur.find? k).isSome = true →
    (X_start.find? k).isSome = true ∨ (envLeaf.find? k).isSome = true

private theorem intraShardOrigin_init (X_start : Env .anon) :
    IntraShardOrigin X_start Env.empty X_start :=
  fun _ h => Or.inl h

private theorem intraShardOrigin_mono_leaf {X_start envLeaf env1 X_cur : Env .anon}
    (hOrig : IntraShardOrigin X_start envLeaf X_cur)
    (hLeaf : ∀ k, (envLeaf.find? k).isSome = true → (env1.find? k).isSome = true) :
    IntraShardOrigin X_start env1 X_cur := fun k hk => by
  rcases hOrig k hk with h0 | hL
  · exact Or.inl h0
  · exact Or.inr (hLeaf k hL)

private theorem intraShardOrigin_append {X_start envLeaf X_cur : Env .anon}
    {added : List (ConstantInfo .anon)}
    (hOrig : IntraShardOrigin X_start envLeaf X_cur) :
    IntraShardOrigin X_start ⟨added ++ envLeaf.consts⟩ ⟨added ++ X_cur.consts⟩ := by
  intro k hk
  have hSplit : ∀ (ys : List (ConstantInfo .anon)) (e : Env .anon),
      ((⟨ys ++ e.consts⟩ : Env .anon).find? k).isSome = true →
      (∃ c ∈ ys, c.name = k) ∨ (e.find? k).isSome = true := by
    intro ys e hy
    induction ys with
    | nil => exact Or.inr hy
    | cons y yr ihy =>
      rw [List.cons_append, Env.find?_cons] at hy
      split at hy
      · rename_i hEq; exact Or.inl ⟨y, List.mem_cons_self, hEq⟩
      · rcases ihy hy with ⟨c, hc, hcn⟩ | hR
        · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc, hcn⟩
        · exact Or.inr hR
  rcases hSplit added X_cur hk with ⟨c, hc, hcn⟩ | hOld
  · right
    have hS := env_find?_append_isSome_of_mem (X := envLeaf) hc
    rwa [hcn] at hS
  · rcases hOrig k hOld with h0 | hL
    · exact Or.inl h0
    · right
      by_cases hIn : ∃ c ∈ added, c.name = k
      · obtain ⟨c, hc, hcn⟩ := hIn
        have hS := env_find?_append_isSome_of_mem (X := envLeaf) hc
        rwa [hcn] at hS
      · rw [env_find?_append_eq_right (fun c hc hEq => hIn ⟨c, hc, hEq⟩)]
        exact hL

private theorem installIdempSpec_find?_mem_or_old :
    ∀ (env : Env .anon) (cis : List (ConstantInfo .anon)) {k : Key .anon} {c : ConstantInfo .anon},
      (installIdempSpec env cis).find? k = some c →
      env.find? k = some c ∨ (c ∈ cis ∧ c.name = k)
  | _, [], _, _, h => Or.inl h
  | env, ci :: rest, k, c, h => by
    unfold installIdempSpec at h
    cases hf : env.find? ci.name with
    | some _ =>
      rw [hf] at h; dsimp only at h
      rcases installIdempSpec_find?_mem_or_old env rest h with h0 | ⟨hm, hn⟩
      · exact Or.inl h0
      · exact Or.inr ⟨List.mem_cons_of_mem _ hm, hn⟩
    | none =>
      rw [hf] at h; dsimp only at h
      rcases installIdempSpec_find?_mem_or_old ⟨ci :: env.consts⟩ rest h with h1 | ⟨hm, hn⟩
      · rw [Env.find?_cons] at h1
        split at h1
        · rename_i hEq
          obtain rfl := Option.some.inj h1
          exact Or.inr ⟨List.mem_cons_self, hEq⟩
        · exact Or.inl h1
      · exact Or.inr ⟨List.mem_cons_of_mem _ hm, hn⟩

private theorem constCoherent_projInfo_of_right {c : ConstantInfo .anon} {tbl : ProjTable .anon}
    (h : ConstCoherent c (.projInfo tbl)) :
    ∃ tbl', c = .projInfo tbl' ∧ tbl'.structName = tbl.structName := by
  unfold ConstCoherent ConstantInfo.canonCoherent at h
  cases c with
  | projInfo tbl' =>
    dsimp only at h
    have hInj := ConstantInfo.projInfo.inj h
    have hEq : tbl'.structName = tbl.structName := by
      have hs := congrArg ProjTable.structName hInj
      unfold ProjTable.canonNonPropGuards at hs
      split at hs <;> split at hs <;> exact hs
    exact ⟨tbl', rfl, hEq⟩
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
    exact nomatch h

/-- Constructive discharge of `AssumedBatchCoherentMove1` at one synchronized assumed step
(`ExecStepSync.assumed`), wiring:
- `basisKind_declsA_coherentAssumed` + `BasisClosed` for all basis families,
- `CrossEnvKernelEvalAgreeExec` + `OwnerLeafBefore` + `ConstCoherent.trans` for non-basis constants,
- automatic `tablesMatch` via `IntraShardOrigin` + `ShardDagClosedAt`,
- automatic `noBackTable` via `AuxOwnedByInd.onlyProj`,
- `stepAssumedAt_projHeads` unconditionally for `projHeads`,
- `natOpGuard_ext` + `natOpGuard_of_envExtCoherent_deps` unconditionally for `natOpsWhenAssumed`! -/
private theorem assumedBatchCoherentMove1_of_step
    {rtB : WRoleTable} {stB : LoadedEnv} {envB : Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    {i : Fin execs.length} {ev : Evidences .anon} {X_start X : Env .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {envLeaf env1 : Env .anon}
    {acc0 acc1 : PlanAcc} {cis : List (ConstantInfo .anon)}
    (hOwnCoh : ∀ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn → EnvExtCoherent envOwn X)
    (hStartOrig : ∀ k, (X_start.find? k).isSome = true →
      ∃ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn ∧ (envOwn.find? k).isSome = true)
    (hIntra : IntraShardOrigin X_start envLeaf X)
    (hExtB : EnvExt envB X)
    (hAux : AuxOwnedByInd X)
    (hBas : BasisClosed X)
    (hx : EnvExtCoherent envLeaf X)
    (hNatB : ctx.prim.natAssumed = true →
      ∀ k, (k ∈ natOpNames ∨ k ∈ natDivModNames) → natOpGuard envB k = true)
    (hSync : ExecStepSync rtB b2m16PureAddr64 (execs[i.1]'i.2).1 ev (.assumed cis)
      (ctx, limit, envLeaf) (ctx1, limit1, env1) acc0 acc1)
    (hDagStep :
      (∀ c ∈ cis, ConstResolvesIn (installIdempSpec acc0.env cis) c) ∧
      (∀ c ∈ cis, ∀ tbl, c = .projInfo tbl → acc0.env.find? tbl.structName = none) ∧
      (∀ c ∈ cis, ∃ stOwn envOwn,
        OwnerLeafBefore stB envB execs i.1 stOwn envOwn ∧
        (envOwn.find? c.name).isSome = true) ∧
      (∀ c ∈ cis, ∀ cv caps, c = .indInfo cv caps →
        ∀ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn →
          (envOwn.find? (projTableName cv.name)).isSome = true →
          ((installIdempSpec acc0.env cis).find? (projTableName cv.name)).isSome = true) ∧
      (acc0.natAssumed = true →
        ∀ c ∈ cis, (c.name ∈ natOpNames ∨ c.name ∈ natDivModNames) →
          natOpStored (installIdempSpec acc0.env cis) c.name = true →
          let e1 := installIdempSpec acc0.env cis
          (e1.find? natName).isSome = true ∧
          (e1.find? natZeroName).isSome = true ∧
          (e1.find? natSuccName).isSome = true ∧
          (∀ n ∈ natOpDeps c.name, (e1.find? n).isSome = true) ∧
          ((c.name = natBeqName ∨ c.name = natBleName ∨ c.name ∈ natDivModNames) →
            (e1.find? boolTrueName).isSome = true ∧ (e1.find? boolFalseName).isSome = true)))
    (hAgreeStep :
      (∀ bk : BasisKind, cis ≠ bk.declsA) →
      ∀ ci ∈ cis,
        (∃ bk : BasisKind, ci ∈ (bk.declsA (md := .anon))) ∨
        ∃ stOwn envOwn cOwn,
          OwnerLeafBefore stB envB execs i.1 stOwn envOwn ∧
          envOwn.find? ci.name = some cOwn ∧
          ConstCoherent ci cOwn) :
    AssumedBatchCoherentMove1 envLeaf X ctx.prim cis := by
  cases hSync with
  | @assumed _ _ _ _ _ _ _ _ _ hrec hadv hinv hEnvEq hNatEq hNatAsm =>
    subst hEnvEq
    obtain ⟨hRes, hNoBackProj, hProv, hPtSync, hNatDeps⟩ := hDagStep
    have hProjH : ∀ c ∈ cis, ∀ tbl, c = .projInfo tbl →
        ((installIdempSpec acc0.env cis).find? tbl.structName).isSome = true ∧
        ((installIdempSpec acc0.env cis).find? tbl.ctor).isSome = true ∧
        (tbl.off ≤ 1 ∨ ∀ j, j < tbl.numFields →
          ((installIdempSpec acc0.env cis).find? (projChainKey tbl.structName j)).isSome = true) := by
      cases hrec with
      | assumed _ _ hstep _ => exact stepAssumedAt_projHeads acc0.env hstep
    have hOwnerInX : ∀ c ∈ cis, (X.find? c.name).isSome = true := by
      intro c hc
      obtain ⟨stOwn, envOwn, hBef, hSome⟩ := hProv c hc
      cases hf : envOwn.find? c.name with
      | none => rw [hf] at hSome; exact nomatch hSome
      | some cOwn =>
        obtain ⟨cX, hcX, _⟩ := (hOwnCoh stOwn envOwn hBef).find hf
        rw [hcX]; rfl
    have hBasisInX : ∀ (bk : BasisKind) (c0 : ConstantInfo .anon),
        c0 ∈ (bk.declsA (md := .anon)) → (X.find? c0.name).isSome = true →
        ∀ c ∈ (bk.declsA (md := .anon)), X.find? c.name = some c := by
      intro bk c0 hc0 hSome
      rcases hBas.allOrNone bk with hIn | hOut
      · exact hIn
      · rw [hOut c0 hc0] at hSome; exact nomatch hSome
    have hCoh : CoherentAssumed acc0.env X cis := by
      by_cases hIsBas : ∃ bk : BasisKind, cis = bk.declsA
      · obtain ⟨bk, rfl⟩ := hIsBas
        have hNonEmpty : ∃ c0, c0 ∈ (bk.declsA (md := .anon)) := by
          cases bk <;> exact ⟨_, List.mem_cons_self⟩
        obtain ⟨c0, hc0⟩ := hNonEmpty
        exact basisKind_declsA_coherentAssumed bk hx (hBasisInX bk c0 hc0 (hOwnerInX c0 hc0))
          (hBas.noProjTable bk)
      · have hNotBas : ∀ bk : BasisKind, cis ≠ bk.declsA := fun bk hEq => hIsBas ⟨bk, hEq⟩
        have hCoherent : ∀ ci ∈ cis, ∃ cX, X.find? ci.name = some cX ∧ ConstCoherent ci cX := by
          intro ci hci
          rcases hAgreeStep hNotBas ci hci with ⟨bk, hbkMem⟩ | ⟨stOwn, envOwn, cOwn, hBef, hfOwn, hCohOwn⟩
          · exact ⟨ci, hBasisInX bk ci hbkMem (hOwnerInX ci hci) ci hbkMem, ConstCoherent.refl ci⟩
          · obtain ⟨cX, hcX, hCohX⟩ := (hOwnCoh stOwn envOwn hBef).find hfOwn
            exact ⟨cX, hcX, hCohOwn.trans hCohX⟩
        refine ⟨hCoherent, ?_, ?_⟩
        · intro ci hci cv caps hEq
          subst hEq
          cases hXpt : X.find? (projTableName cv.name) with
          | none =>
            have hLeafNone : acc0.env.find? (projTableName cv.name) = none :=
              hx.find?_eq_none_of hXpt
            have hInstNone : (installIdempSpec acc0.env cis).find? (projTableName cv.name) = none := by
              rw [installIdempSpec_find_eq_of_not_added]
              · exact hLeafNone
              · intro c hc hcn
                have hSX := hOwnerInX c hc
                rw [hcn, hXpt] at hSX; exact nomatch hSX
            rw [hInstNone]
          | some cX =>
            cases hLpt : acc0.env.find? (projTableName cv.name) with
            | some c0 =>
              have hInstSome : (installIdempSpec acc0.env cis).find? (projTableName cv.name) = some c0 :=
                installIdempSpec_find_mono acc0.env cis hLpt
              rw [hInstSome]
              obtain ⟨cX', hcX', hCoh0⟩ := hx.find hLpt
              rw [hXpt] at hcX'; obtain rfl := Option.some.inj hcX'
              exact congrArg some hCoh0
            | none =>
              have hStartSome : (X_start.find? (projTableName cv.name)).isSome = true := by
                rcases hIntra (projTableName cv.name) (by rw [hXpt]; rfl) with h0 | hL
                · exact h0
                · rw [hLpt] at hL; exact nomatch hL
              obtain ⟨stOwn, envOwn, hBef, hOwnPt⟩ := hStartOrig (projTableName cv.name) hStartSome
              have hInstSome := hPtSync (.indInfo cv caps) hci cv caps rfl stOwn envOwn hBef hOwnPt
              cases hIf : (installIdempSpec acc0.env cis).find? (projTableName cv.name) with
              | none => rw [hIf] at hInstSome; exact nomatch hInstSome
              | some cA =>
                rcases installIdempSpec_find?_mem_or_old acc0.env cis hIf with hOld | ⟨hcAMem, hcAName⟩
                · rw [hLpt] at hOld; exact nomatch hOld
                · obtain ⟨cX', hcX', hCohA⟩ := hCoherent cA hcAMem
                  rw [hcAName, hXpt] at hcX'; obtain rfl := Option.some.inj hcX'
                  exact congrArg some hCohA
        · intro ci hci T cv caps hLeafT hciName
          obtain ⟨cX, hcX, hCohCi⟩ := hCoherent ci hci
          rw [hciName] at hcX
          obtain ⟨tblX, rfl⟩ := hAux.onlyProj T cX hcX
          obtain ⟨tbl, rfl, _⟩ := constCoherent_projInfo_of_right hCohCi
          have hNone := hNoBackProj (.projInfo tbl) hci tbl rfl
          have hTEq : tbl.structName = T := projTableName_inj hciName
          rw [hTEq, hLeafT] at hNone
          exact nomatch hNone
    refine ⟨hCoh, hRes, hProjH, ?_⟩
    intro hPrimNat c hc hName hStored
    have hAccNat : acc0.natAssumed = true := hNatAsm.symm.trans hPrimNat
    obtain ⟨hNat, hZ, hS, hDeps, hBool⟩ := hNatDeps hAccNat c hc hName hStored
    have hGuardX : natOpGuard X c.name = true :=
      natOpGuard_ext hExtB (hNatB hPrimNat c.name hName)
    have hExt1 : EnvExtCoherent (installIdempSpec acc0.env cis) X :=
      installIdempSpec_preserves_envExtCoherent hx hCoh
    exact natOpGuard_of_envExtCoherent_deps hExt1 hGuardX ⟨hNat, hZ, hS⟩ hDeps hBool

private theorem declNonBasisFreshIn_iff (X_start : Env .anon) (d : Declaration .anon) :
    ((∀ cv val hint, d = .defnDecl cv val hint → X_start.find? cv.name = none) ∧
     (∀ cv val, d = .thmDecl cv val → X_start.find? cv.name = none) ∧
     (∀ cv val, d = .opaqueDecl cv val → X_start.find? cv.name = none) ∧
     (∀ cv, d = .axiomDecl cv → X_start.find? cv.name = none) ∧
     (∀ block nP, d = .indDecl block nP → basisPinHit block = none → ∀ ci ∈ block, X_start.find? ci.name = none)) ↔
    DeclNonBasisFreshIn X_start d := by
  cases d <;> simp [DeclNonBasisFreshIn]

/-- Constructive discharge of `DeclsMove1Covered` for an owned declaration loop, maintaining
`trie`, `prim`, `EnvAgree`, `EnvExt`, `EnvExtCoherent`, `IntraShardOrigin`, `AuxOwnedByInd`,
and `BasisClosed` via `nonBasis_fresh_preserves_invariants`. -/
private theorem declsMove1Covered_of_loop
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {X_start : Env .anon} :
    ∀ (ds : List (Declaration .anon))
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {envLeaf envLeaf' X : Env .anon},
      FinalTrieInv ctx.trie →
      EnvAgree ctx.trie limit envLeaf →
      EnvExt X_start X →
      EnvExtCoherent envLeaf X →
      IntraShardOrigin X_start envLeaf X →
      AuxOwnedByInd X →
      BasisClosed X →
      (∀ d ∈ ds, DeclNonBasisFreshIn X_start d) →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, envLeaf) ds = .ok (ctx', limit', envLeaf') →
      ∃ X',
        DeclsMove1Covered fuel pre ev ctx limit envLeaf X ds X' ∧
        ctx'.trie = ctx.trie ∧
        ctx'.prim = ctx.prim ∧
        limit ≤ limit' ∧
        EnvAgree ctx.trie limit' envLeaf' ∧
        EnvExt X X' ∧
        EnvExtCoherent envLeaf' X' ∧
        IntraShardOrigin X_start envLeaf' X' ∧
        AuxOwnedByInd X' ∧
        BasisClosed X'
  | [], ctx, ctx', limit, limit', envLeaf, envLeaf', X,
      _, hag, _, hx, hIntra, hAux, hBas, _, hloop => by
    unfold checkDeclsTrieFinalLoop at hloop
    have ht := SilentM.ok.inj hloop
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : envLeaf = envLeaf' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨X, .nil ctx limit envLeaf X, rfl, rfl, Nat.le_refl _, hag, EnvExt.refl X, hx, hIntra, hAux, hBas⟩
  | d :: rest, ctx, ctx', limit, limit', envLeaf, envLeaf', X,
      hinv, hag, hExtS, hx, hIntra, hAux, hBas, hFreshAll, hloop => by
    unfold checkDeclsTrieFinalLoop at hloop
    cases hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d with
    | error _ => rw [hchk] at hloop; exact nomatch hloop
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      rw [hchk] at hloop
      obtain ⟨ht1, hp1, hle1, hag1⟩ := checkDeclTrieFinal_trie_prim_agree hinv hag hchk
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
      have hLeafMono : ∀ k, (envLeaf.find? k).isSome = true → (env1.find? k).isSome = true := by
        intro k hk
        cases hf : envLeaf.find? k with
        | none => rw [hf] at hk; exact nomatch hk
        | some c =>
          rw [envAgree_mono_find hag hag1 hle1 hf]; rfl
      have hFreshX :
          env1 ≠ envLeaf →
          (∀ cv val hint, d = .defnDecl cv val hint → X.find? cv.name = none) ∧
          (∀ cv val, d = .thmDecl cv val → X.find? cv.name = none) ∧
          (∀ cv val, d = .opaqueDecl cv val → X.find? cv.name = none) ∧
          (∀ cv, d = .axiomDecl cv → X.find? cv.name = none) ∧
          (∀ block nP, d = .indDecl block nP → basisPinHit block = none → ∀ ci ∈ block, X.find? ci.name = none) := by
        intro hNe
        have hKeyNone : ∀ k, X_start.find? k = none → envLeaf.find? k = none → X.find? k = none := by
          intro k h0 hL
          cases hf : X.find? k with
          | none => rfl
          | some _ =>
            rcases hIntra k (by rw [hf]; rfl) with hS | hLe
            · rw [h0] at hS; exact nomatch hS
            · rw [hL] at hLe; exact nomatch hLe
        have hStartD := (declNonBasisFreshIn_iff X_start d).mpr (hFreshAll d List.mem_cons_self)
        rcases checkDeclTrieFinal_added_characterization hag hchk with
          ⟨rfl⟩
          | ⟨bk, _, hDecl⟩
          | ⟨cv, _, _, _, _, _, hFrL, _, _, hDecl⟩
          | ⟨block, nP, rfl, hNoPin, _, hFrL, _, _⟩
        · exact absurd rfl hNe
        · refine ⟨(fun _ _ _ h => by rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact nomatch h),
                  (fun _ _ h => by rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact nomatch h),
                  (fun _ _ h => by rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact nomatch h),
                  (fun _ h => by rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ <;> exact nomatch h),
                  (fun b n h hnp => by
                    rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨b', n', rfl, hpin⟩
                    · exact nomatch h
                    · exact nomatch h
                    · cases h; rw [hpin] at hnp; exact nomatch hnp)⟩
        · refine ⟨(fun cv' val hint h => by
                    rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h
                    exact hKeyNone cv.name (hStartD.1 cv val hint rfl) hFrL),
                  (fun cv' val h => by
                    rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h
                    exact hKeyNone cv.name (hStartD.2.1 cv val rfl) hFrL),
                  (fun cv' val h => by
                    rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h
                    exact hKeyNone cv.name (hStartD.2.2.1 cv val rfl) hFrL),
                  (fun cv' h => by
                    rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h
                    exact hKeyNone cv.name (hStartD.2.2.2.1 cv rfl) hFrL),
                  (fun _ _ h _ => by rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> exact nomatch h)⟩
        · refine ⟨(fun _ _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h),
                  (fun b n h _ ci hci => by
                    cases h; exact hKeyNone ci.name (hStartD.2.2.2.2 block nP rfl hNoPin ci hci) (hFrL ci hci))⟩
      have hRestFresh : ∀ d' ∈ rest, DeclNonBasisFreshIn X_start d' :=
        fun d' hd' => hFreshAll d' (List.mem_cons_of_mem _ hd')
      have hEnv1Slice : env1 = ⟨addedSlice envLeaf env1 ++ envLeaf.consts⟩ := by
        rcases checkDeclTrieFinal_added_characterization hag hchk with
          ⟨rfl⟩ | ⟨bk', hEnv, _⟩ | ⟨_, ci, hEnv, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, hEnv, _, _, _⟩
        · rw [addedSlice_self]; rfl
        · rw [hEnv, addedSlice_append]
        · rw [hEnv]; rw [show addedSlice envLeaf ⟨ci :: envLeaf.consts⟩ = [ci] from addedSlice_append envLeaf [ci]]; rfl
        · exact hEnv
      rcases nonBasis_fresh_preserves_invariants hag hx hAux hBas hchk hFreshX with
        ⟨hEq1, hCoh1⟩ | ⟨bk, _, hCoh1⟩ | ⟨hFr1, hExt1, hCoh1, hAux1, hBas1⟩
      · have hx1 : EnvExtCoherent env1 X := hEq1 ▸ hx
        have hIntra1 : IntraShardOrigin X_start env1 X := intraShardOrigin_mono_leaf hIntra hLeafMono
        obtain ⟨X2, hCovR, htR, hpR, hleR, hagR, hExtR, hxR, hIntraR, hAuxR, hBasR⟩ :=
          declsMove1Covered_of_loop rest hinv1 hag1' hExtS hx1 hIntra1 hAux hBas hRestFresh hloop
        exact ⟨X2, .consIdemp hchk hCoh1 hCovR, htR.trans ht1, hpR.trans hp1,
          Nat.le_trans hle1 hleR, ht1 ▸ hagR, hExtR, hxR, hIntraR, hAuxR, hBasR⟩
      · have hx1 : EnvExtCoherent env1 X := hEnv1Slice ▸ hx.append_coherent hCoh1
        have hIntra1 : IntraShardOrigin X_start env1 X := intraShardOrigin_mono_leaf hIntra hLeafMono
        obtain ⟨X2, hCovR, htR, hpR, hleR, hagR, hExtR, hxR, hIntraR, hAuxR, hBasR⟩ :=
          declsMove1Covered_of_loop rest hinv1 hag1' hExtS hx1 hIntra1 hAux hBas hRestFresh hloop
        exact ⟨X2, .consIdemp hchk hCoh1 hCovR, htR.trans ht1, hpR.trans hp1,
          Nat.le_trans hle1 hleR, ht1 ▸ hagR, hExtR, hxR, hIntraR, hAuxR, hBasR⟩
      · have hIntra1 : IntraShardOrigin X_start env1 ⟨addedSlice envLeaf env1 ++ X.consts⟩ := by
          have h0 := intraShardOrigin_append (added := addedSlice envLeaf env1) hIntra
          rwa [← hEnv1Slice] at h0
        obtain ⟨X2, hCovR, htR, hpR, hleR, hagR, hExtR, hxR, hIntraR, hAuxR, hBasR⟩ :=
          declsMove1Covered_of_loop rest hinv1 hag1' (hExtS.trans hExt1) hCoh1 hIntra1 hAux1 hBas1 hRestFresh hloop
        exact ⟨X2, .consFresh hchk hFr1 hCovR, htR.trans ht1, hpR.trans hp1,
          Nat.le_trans hle1 hleR, ht1 ▸ hagR, hExt1.trans hExtR, hxR, hIntraR, hAuxR, hBasR⟩

/-- Constructive discharge of `StepsMove1Covered` across a synchronized `ExecPlanSync` chain. -/
private theorem stepsMove1Covered_of_sync
    {rtB : WRoleTable} {stB : LoadedEnv} {envB : Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    {i : Fin execs.length} {ev : Evidences .anon} {stepsAll : List InterleavedStep}
    {X_start : Env .anon}
    (hOwnCoh0 : ∀ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn → EnvExtCoherent envOwn X_start)
    (hStartOrig : ∀ k, (X_start.find? k).isSome = true →
      ∃ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn ∧ (envOwn.find? k).isSome = true)
    (hExtB0 : EnvExt envB X_start)
    (hOwnedFresh : ∀ ds effPre, InterleavedStep.owned ds effPre ∈ stepsAll → ∀ d ∈ ds, DeclNonBasisFreshIn X_start d)
    (hDagStep : ∀ acc0 acc1 cis,
      StepPlanRecord rtB b2m16PureAddr64 (execs[i.1]'i.2).1 (.assumed cis) acc0 acc1 →
      (∀ c ∈ cis, ConstResolvesIn (installIdempSpec acc0.env cis) c) ∧
      (∀ c ∈ cis, ∀ tbl, c = .projInfo tbl → acc0.env.find? tbl.structName = none) ∧
      (∀ c ∈ cis, ∃ stOwn envOwn,
        OwnerLeafBefore stB envB execs i.1 stOwn envOwn ∧
        (envOwn.find? c.name).isSome = true) ∧
      (∀ c ∈ cis, ∀ cv caps, c = .indInfo cv caps →
        ∀ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn →
          (envOwn.find? (projTableName cv.name)).isSome = true →
          ((installIdempSpec acc0.env cis).find? (projTableName cv.name)).isSome = true) ∧
      (acc0.natAssumed = true →
        ∀ c ∈ cis, (c.name ∈ natOpNames ∨ c.name ∈ natDivModNames) →
          natOpStored (installIdempSpec acc0.env cis) c.name = true →
          let e1 := installIdempSpec acc0.env cis
          (e1.find? natName).isSome = true ∧
          (e1.find? natZeroName).isSome = true ∧
          (e1.find? natSuccName).isSome = true ∧
          (∀ n ∈ natOpDeps c.name, (e1.find? n).isSome = true) ∧
          ((c.name = natBeqName ∨ c.name = natBleName ∨ c.name ∈ natDivModNames) →
            (e1.find? boolTrueName).isSome = true ∧ (e1.find? boolFalseName).isSome = true)))
    (hAgreeStep : ∀ acc0 acc1 cis,
      StepPlanRecord rtB b2m16PureAddr64 (execs[i.1]'i.2).1 (.assumed cis) acc0 acc1 →
      (∀ bk : BasisKind, cis ≠ bk.declsA) →
      ∀ ci ∈ cis,
        (∃ bk : BasisKind, ci ∈ (bk.declsA (md := .anon))) ∨
        ∃ stOwn envOwn cOwn,
          OwnerLeafBefore stB envB execs i.1 stOwn envOwn ∧
          envOwn.find? ci.name = some cOwn ∧
          ConstCoherent ci cOwn) :
    ∀ {steps : List InterleavedStep}
      {s0 sEnd : FinalEnv .anon × Nat × Env .anon} {acc0 accEnd : PlanAcc} {X : Env .anon},
      (∀ stp ∈ steps, stp ∈ stepsAll) →
      FinalTrieInv s0.1.trie →
      EnvAgree s0.1.trie s0.2.1 s0.2.2 →
      (s0.1.prim.natAssumed = true →
        ∀ k, (k ∈ natOpNames ∨ k ∈ natDivModNames) → natOpGuard envB k = true) →
      EnvExt X_start X →
      EnvExtCoherent s0.2.2 X →
      IntraShardOrigin X_start s0.2.2 X →
      AuxOwnedByInd X →
      BasisClosed X →
      ExecPlanSync rtB b2m16PureAddr64 (execs[i.1]'i.2).1 ev steps s0 sEnd acc0 accEnd →
      ∃ X',
        StepsMove1Covered ev s0.1 s0.2.1 s0.2.2 X steps X' ∧
        EnvExt X X' ∧
        EnvExtCoherent sEnd.2.2 X' ∧
        IntraShardOrigin X_start sEnd.2.2 X' ∧
        AuxOwnedByInd X' ∧
        BasisClosed X' := by
  intro steps s0 sEnd acc0 accEnd X hSub hinv hag hNatB hExtS hx hIntra hAux hBas hSync
  induction hSync generalizing X with
  | nil s acc =>
    exact ⟨X, .nil s.1 s.2.1 s.2.2 X, EnvExt.refl X, hx, hIntra, hAux, hBas⟩
  | @cons step rest s0 s1 s2 acc0 acc1 acc2 hHead hTail ih =>
    rcases s0 with ⟨ctx, limit, envLeaf⟩
    rcases s1 with ⟨ctx1, limit1, env1⟩
    have hSubTail : ∀ stp ∈ rest, stp ∈ stepsAll := fun stp h => hSub stp (List.mem_cons_of_mem _ h)
    cases hHead with
    | @assumed _ _ _ _ _ _ _ _ cis hrec hadv haccInv hEnvEq hNatEq hNatAsm =>
      have hOwnCohX : ∀ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn → EnvExtCoherent envOwn X :=
        fun stOwn envOwn hBef => (hOwnCoh0 stOwn envOwn hBef).trans (EnvExtCoherent.of_envExt hExtS)
      have hBatch : AssumedBatchCoherentMove1 envLeaf X ctx.prim cis :=
        assumedBatchCoherentMove1_of_step (ev := ev) hOwnCohX hStartOrig hIntra (hExtB0.trans hExtS) hAux hBas hx
          hNatB (.assumed hrec hadv haccInv hEnvEq hNatEq hNatAsm)
          (hDagStep acc0 acc1 cis hrec) (hAgreeStep acc0 acc1 cis hrec)
      obtain ⟨ht1, hp1, hle1, hag1, henv1⟩ :=
        advanceAssumedListFinal_trie_prim_agree hinv hag hadv
      have hx1 : EnvExtCoherent env1 X :=
        henv1 ▸ installIdempSpec_preserves_envExtCoherent hx hBatch.coh
      have hIntra1 : IntraShardOrigin X_start env1 X :=
        intraShardOrigin_mono_leaf hIntra (fun k hk => by
          cases hf : envLeaf.find? k with
          | none => rw [hf] at hk; exact nomatch hk
          | some c => rw [envAgree_mono_find hag hag1 hle1 hf]; rfl)
      obtain ⟨X2, hCovR, hExtR, hxR, hIntraR, hAuxR, hBasR⟩ :=
        ih hSubTail (ht1 ▸ hinv) (ht1.symm ▸ hag1) (fun hT => hNatB (hp1 ▸ hT)) hExtS hx1 hIntra1 hAux hBas
      exact ⟨X2, .assumed hadv hBatch hCovR, hExtR, hxR, hIntraR, hAuxR, hBasR⟩
    | @owned _ _ _ _ _ _ _ _ ds effPre hrec hchk _ _ _ _ _ =>
      have hOwnDs : ∀ d ∈ ds, DeclNonBasisFreshIn X_start d :=
        hOwnedFresh ds effPre (hSub (.owned ds effPre) List.mem_cons_self)
      obtain ⟨X1, hDsCov, ht1, hp1, _, hag1, hExt1, hx1, hIntra1, hAux1, hBas1⟩ :=
        declsMove1Covered_of_loop ds hinv hag hExtS hx hIntra hAux hBas hOwnDs hchk
      obtain ⟨X2, hCovR, hExtR, hxR, hIntraR, hAuxR, hBasR⟩ :=
        ih hSubTail (ht1 ▸ hinv) (ht1.symm ▸ hag1) (fun hT => hNatB (hp1 ▸ hT))
          (hExtS.trans hExt1) hx1 hIntra1 hAux1 hBas1
      exact ⟨X2, .owned hchk hDsCov hCovR, hExt1.trans hExtR, hxR, hIntraR, hAuxR, hBasR⟩

/-- Inductive DAG gluing state maintained across prefixes of `execs` (100% universe-free!). -/
private structure GluedDagInv (rtB : WRoleTable) (stB : LoadedEnv) (envB : Env .anon)
    (prefixExecs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon)))
    (X : Env .anon) : Prop where
  dag : PartitionMove1DAG rtB envB prefixExecs X
  ext0 : EnvExt envB X
  prevCoh : ∀ ex ∈ prefixExecs, EnvExtCoherent ex.2.2.2 X
  origin : ∀ k, (X.find? k).isSome = true →
    (envB.find? k).isSome = true ∨ ∃ ex ∈ prefixExecs, (ex.2.2.2.find? k).isSome = true
  auxOwned : AuxOwnedByInd X
  basisClosed : BasisClosed X

private theorem partitionMove1DAG_append {rtB : WRoleTable} {X₀ X₁ X₂ : Env .anon}
    {xs ys : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    (h1 : PartitionMove1DAG rtB X₀ xs X₁) (h2 : PartitionMove1DAG rtB X₁ ys X₂) :
    PartitionMove1DAG rtB X₀ (xs ++ ys) X₂ := by
  induction h1 with
  | nil _ => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

/-- Core universe-free constructive DAG discharge returning both `PartitionMove1DAG` and the
exact key-origin characterization of `X_fin` (`origin`). -/
private theorem partitionMove1DAG_of_dagClosed_with_origin
    {rtB : WRoleTable} {stB : LoadedEnv} {envB : Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    (hAux0 : AuxOwnedByInd envB)
    (hBas0 : BasisClosed envB)
    (hDag : ExecDagClosed rtB stB envB execs)
    (hAgree : CrossEnvKernelEvalAgreeExec rtB stB envB execs) :
    ∃ X_fin,
      PartitionMove1DAG rtB envB execs X_fin ∧
      (∀ k, (X_fin.find? k).isSome = true →
        (envB.find? k).isSome = true ∨ ∃ ex ∈ execs, (ex.2.2.2.find? k).isSome = true) := by
  have hPrefix : ∀ (n : Nat), n ≤ execs.length →
      ∃ X, GluedDagInv rtB stB envB (execs.take n) X := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨envB, .nil envB, EnvExt.refl envB, (fun _ hm => nomatch hm),
        fun _ h => Or.inl h, hAux0, hBas0⟩
    | succ k ih =>
      intro hle
      have hkLt : k < execs.length := Nat.lt_of_succ_le hle
      obtain ⟨X, hInv⟩ := ih (Nat.le_of_lt hkLt)
      let ex := execs[k]'hkLt
      have hTakeSucc : execs.take (k + 1) = execs.take k ++ [ex] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hkLt]; simp [ex]
      have hOwnCoh : ∀ stOwn envOwn, OwnerLeafBefore stB envB execs k stOwn envOwn → EnvExtCoherent envOwn X := by
        intro stOwn envOwn hBef
        rcases hBef with ⟨rfl, rfl⟩ | ⟨j, hj, hjk, rfl, rfl⟩
        · exact EnvExtCoherent.of_envExt hInv.ext0
        · have hjMem : execs[j]'hj ∈ execs.take k := by
            have hGetTake : (execs.take k)[j]'(by rw [List.length_take]; exact Nat.lt_min.mpr ⟨hjk, hj⟩) = execs[j]'hj :=
              List.getElem_take
            rw [← hGetTake]
            exact List.getElem_mem _
          exact hInv.prevCoh _ hjMem
      have hStartOrig : ∀ key, (X.find? key).isSome = true →
          ∃ stOwn envOwn, OwnerLeafBefore stB envB execs k stOwn envOwn ∧ (envOwn.find? key).isSome = true := by
        intro key hSome
        rcases hInv.origin key hSome with hB | ⟨exPrev, hPrevMem, hPrevSome⟩
        · exact ⟨stB, envB, Or.inl ⟨rfl, rfl⟩, hB⟩
        · obtain ⟨j, hjTake, hjEq⟩ := List.mem_iff_getElem.mp hPrevMem
          have hjk : j < k := by rw [List.length_take] at hjTake; exact (Nat.lt_min.mp hjTake).1
          have hjLen : j < execs.length := by rw [List.length_take] at hjTake; exact (Nat.lt_min.mp hjTake).2
          have hEqEx : execs[j]'hjLen = exPrev := by
            rw [← hjEq]; exact (List.getElem_take (xs := execs) (i := j) (j := k) (h := hjTake)).symm
          exact ⟨exPrev.1, exPrev.2.2.2,
            Or.inr ⟨j, hjLen, hjk, congrArg Prod.fst hEqEx.symm, congrArg (fun p => p.2.2.2) hEqEx.symm⟩,
            hPrevSome⟩
      have hXFreshOfOwner : ∀ d,
          (∀ stOwn envOwn, OwnerLeafBefore stB envB execs k stOwn envOwn → DeclNonBasisFreshIn envOwn d) →
          DeclNonBasisFreshIn X d := by
        intro d hAll
        have hKeyNone : ∀ key,
            (∀ stOwn envOwn, OwnerLeafBefore stB envB execs k stOwn envOwn → envOwn.find? key = none) →
            X.find? key = none := by
          intro key hNoneAll
          cases hf : X.find? key with
          | none => rfl
          | some _ =>
            obtain ⟨stOwn, envOwn, hBef, hS⟩ := hStartOrig key (by rw [hf]; rfl)
            rw [hNoneAll stOwn envOwn hBef] at hS; exact nomatch hS
        cases d with
        | defnDecl cv val hint => exact hKeyNone cv.name (fun s e h => hAll s e h)
        | thmDecl cv val => exact hKeyNone cv.name (fun s e h => hAll s e h)
        | opaqueDecl cv val => exact hKeyNone cv.name (fun s e h => hAll s e h)
        | axiomDecl cv => exact hKeyNone cv.name (fun s e h => hAll s e h)
        | indDecl block nP =>
          intro hNoPin ci hci
          exact hKeyNone ci.name (fun s e h => hAll s e h hNoPin ci hci)
        | basisDecl _ | quotDecl _ _ => trivial
      have hStepEx : ∃ X1,
          ShardMove1Step rtB ex.1 ex.2.1 ex.2.2 X X1 ∧
          EnvExt X X1 ∧
          EnvExtCoherent ex.2.2.2 X1 ∧
          IntraShardOrigin X ex.2.2.2 X1 ∧
          AuxOwnedByInd X1 ∧
          BasisClosed X1 := by
        rcases hDag ⟨k, hkLt⟩ with
          ⟨ds, ev, preOk, hbuild, hrun, hseeds, hOwnDisj⟩ |
          ⟨allowNativePrims, planned, steps, hplan, hrun, hseeds, hNatOk, hOwnDisj, hAsmDag⟩
        · have hrun0 := hrun
          unfold runCertifiedKernelTrie at hrun0
          cases hplan : planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds with
          | none => rw [hplan] at hrun0; exact nomatch hrun0
          | some planned =>
            rw [hplan] at hrun0; dsimp only at hrun0
            cases hchk : checkDeclsTrieFinalWithFinal claimKernelFuel preOk ev planned ds with
            | error _ => rw [hchk] at hrun0; exact nomatch hrun0
            | ok res0 =>
              rw [hchk] at hrun0
              have hResEq : res0 = ex.2.2 := Option.some.inj hrun0
              unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hchk
              dsimp only at hchk
              rw [addedRecCtorsOkIdx_empty_false_pg] at hchk
              simp only [Bool.false_eq_true, ↓reduceIte] at hchk
              have hmkEq : mkFinalTrieFrom (Env.empty (md := .anon)) planned = mkFinalTrie planned := rfl
              have hlen0 : (Env.empty (md := .anon)).consts.length = 0 := rfl
              have hnat0 : (!listHasNatOpRoleFO (Env.empty (md := .anon)).consts) = true := rfl
              have hctx0 : mkFinalEnvWith true (mkFinalTrie planned) 0 = mkFinalEnv (mkFinalTrie planned) 0 := rfl
              rw [hmkEq, hlen0, Nat.zero_add, hnat0, hctx0] at hchk
              cases hloop : checkDeclsTrieFinalLoop claimKernelFuel preOk ev
                  (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
              | error _ => simp only [hloop] at hchk; exact nomatch hchk
              | ok stEnd =>
                obtain ⟨ctx', limit', env'⟩ := stEnd
                simp only [hloop] at hchk
                by_cases hlim : Nat.beq limit' planned.length = true
                · simp only [hlim, ↓reduceIte] at hchk
                  have hPairEq : (ctx', env') = ex.2.2 := (SilentM.ok.inj hchk).trans hResEq
                  have hEnvEq : env' = ex.2.2.2 := congrArg Prod.snd hPairEq
                  have hDsFresh : ∀ d ∈ ds, DeclNonBasisFreshIn X d := fun d hd =>
                    hXFreshOfOwner d (hOwnDisj d hd)
                  obtain ⟨X1, hCov, _, _, _, _, hExt1, hx1, hIntra1, hAux1, hBas1⟩ :=
                    declsMove1Covered_of_loop ds
                      (mkFinalTrie_inv planned) (mkFinalTrie_agree planned)
                      (EnvExt.refl X) (EnvExtCoherent.of_envExt (envExt_empty X))
                      (intraShardOrigin_init X) hInv.auxOwned hInv.basisClosed hDsFresh hloop
                  exact ⟨X1, .selfContained ds ev preOk planned hbuild hplan hrun hseeds hCov,
                    hExt1, hEnvEq ▸ hx1, hEnvEq ▸ hIntra1, hAux1, hBas1⟩
                · simp only [hlim] at hchk; exact nomatch hchk
        · cases allowNativePrims with
          | false =>
            have hrun0 := hrun
            unfold runInterleavedWith at hrun0; dsimp only at hrun0
            rw [hplan] at hrun0; dsimp only at hrun0
            cases hexec : execInterleavedFinalLoop (resolveEvEntries rtB b2m16PureAddr64 ex.1 rtB.evidence).1
                (mkFinalEnvWithPrim PrimEnable.none (mkFinalTrie planned) 0, 0, Env.empty) steps with
            | none => rw [hexec] at hrun0; exact nomatch hrun0
            | some stEnd =>
              obtain ⟨ctx', limit', env'⟩ := stEnd
              rw [hexec] at hrun0; dsimp only at hrun0
              cases hlim : Nat.beq limit' planned.length with
              | false => rw [hlim] at hrun0; exact nomatch hrun0
              | true =>
                rw [hlim] at hrun0
                have hPairEq : (ctx', env') = ex.2.2 := Option.some.inj hrun0
                have hEnvEq : env' = ex.2.2.2 := congrArg Prod.snd hPairEq
                obtain ⟨accFin, _, hSync⟩ := execInterleavedFinalLoop_planChain_sync hplan hexec
                have hOwnedFresh : ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
                    ∀ d ∈ ds, DeclNonBasisFreshIn X d := fun ds effPre hMem d hd =>
                  hXFreshOfOwner d (hOwnDisj ds effPre hMem d hd)
                obtain ⟨X1, hCov, hExt1, hx1, hIntra1, hAux1, hBas1⟩ :=
                  stepsMove1Covered_of_sync (i := ⟨k, hkLt⟩)
                    hOwnCoh hStartOrig hInv.ext0 hOwnedFresh hAsmDag
                    (hAgree ⟨k, hkLt⟩ false planned steps hplan)
                    (fun _ hm => hm)
                    (mkFinalTrie_inv planned) (mkFinalTrie_agree planned)
                    (fun hT => by unfold mkFinalEnvWithPrim FinalEnv.prim at hT; exact nomatch hT)
                    (EnvExt.refl X) (EnvExtCoherent.of_envExt (envExt_empty X))
                    (intraShardOrigin_init X) hInv.auxOwned hInv.basisClosed hSync
                exact ⟨X1, .compositional false planned steps hplan hrun hseeds hCov,
                  hExt1, hEnvEq ▸ hx1, hEnvEq ▸ hIntra1, hAux1, hBas1⟩
          | true =>
            have hrun0 := hrun
            unfold runInterleavedWith at hrun0; dsimp only at hrun0
            rw [hplan] at hrun0; dsimp only at hrun0
            cases hexec : execInterleavedFinalLoop (resolveEvEntries rtB b2m16PureAddr64 ex.1 rtB.evidence).1
                (mkFinalEnvWithPrim (primEnableForPlan (mkFinalTrie planned) steps) (mkFinalTrie planned) 0, 0, Env.empty) steps with
            | none => rw [hexec] at hrun0; exact nomatch hrun0
            | some stEnd =>
              obtain ⟨ctx', limit', env'⟩ := stEnd
              rw [hexec] at hrun0; dsimp only at hrun0
              cases hlim : Nat.beq limit' planned.length with
              | false => rw [hlim] at hrun0; exact nomatch hrun0
              | true =>
                rw [hlim] at hrun0
                have hPairEq : (ctx', env') = ex.2.2 := Option.some.inj hrun0
                have hEnvEq : env' = ex.2.2.2 := congrArg Prod.snd hPairEq
                obtain ⟨accFin, _, hSync⟩ := execInterleavedFinalLoop_planChain_sync hplan hexec
                have hOwnedFresh : ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
                    ∀ d ∈ ds, DeclNonBasisFreshIn X d := fun ds effPre hMem d hd =>
                  hXFreshOfOwner d (hOwnDisj ds effPre hMem d hd)
                obtain ⟨X1, hCov, hExt1, hx1, hIntra1, hAux1, hBas1⟩ :=
                  stepsMove1Covered_of_sync (i := ⟨k, hkLt⟩)
                    hOwnCoh hStartOrig hInv.ext0 hOwnedFresh hAsmDag
                    (hAgree ⟨k, hkLt⟩ true planned steps hplan)
                    (fun _ hm => hm)
                    (mkFinalTrie_inv planned) (mkFinalTrie_agree planned)
                    (fun _ => hNatOk rfl) (EnvExt.refl X) (EnvExtCoherent.of_envExt (envExt_empty X))
                    (intraShardOrigin_init X) hInv.auxOwned hInv.basisClosed hSync
                exact ⟨X1, .compositional true planned steps hplan hrun hseeds hCov,
                  hExt1, hEnvEq ▸ hx1, hEnvEq ▸ hIntra1, hAux1, hBas1⟩
      obtain ⟨X1, hStep1, hXX1, hxEx1, hIntra1, hAux1, hBas1⟩ := hStepEx
      refine ⟨X1, ?_⟩
      rw [hTakeSucc]
      refine ⟨partitionMove1DAG_append hInv.dag (.cons hStep1 (.nil X1)),
              hInv.ext0.trans hXX1, ?_, ?_, hAux1, hBas1⟩
      · intro ex' hex'
        rcases List.mem_append.mp hex' with hOld | hNew
        · exact (hInv.prevCoh ex' hOld).trans (EnvExtCoherent.of_envExt hXX1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hNew
          subst hNew; exact hxEx1
      · intro key hkSome
        rcases hIntra1 key hkSome with hOldX | hNewEx
        · rcases hInv.origin key hOldX with hB | ⟨exPrev, hPrevMem, hPrevSome⟩
          · exact Or.inl hB
          · exact Or.inr ⟨exPrev, List.mem_append_left _ hPrevMem, hPrevSome⟩
        · exact Or.inr ⟨ex, List.mem_append_right _ List.mem_cons_self, hNewEx⟩
  have hFinal := hPrefix execs.length (Nat.le_refl _)
  rw [List.take_length] at hFinal
  obtain ⟨X_fin, hInvFin⟩ := hFinal
  exact ⟨X_fin, hInvFin.dag, hInvFin.origin⟩

/-- **Core Universe-Free Constructive DAG Discharge (`partitionMove1DAG_of_dagClosed`)**:
constructively builds `∃ X_fin, PartitionMove1DAG rtB envB execs X_fin` directly from:
- `AuxOwnedByInd envB` and `BasisClosed envB`,
- concrete non-circular `ExecDagClosed`, and
- isolated `CrossEnvKernelEvalAgreeExec`.
ZERO `[SetTheory V]`, ZERO `PartitionMove1Closed`, ZERO `PartitionOrderedCoherent`! -/
theorem partitionMove1DAG_of_dagClosed
    {rtB : WRoleTable} {stB : LoadedEnv} {envB : Env .anon}
    {execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon))}
    (hAux0 : AuxOwnedByInd envB)
    (hBas0 : BasisClosed envB)
    (hDag : ExecDagClosed rtB stB envB execs)
    (hAgree : CrossEnvKernelEvalAgreeExec rtB stB envB execs) :
    ∃ X_fin, PartitionMove1DAG rtB envB execs X_fin :=
  let ⟨X_fin, hDAG, _⟩ := partitionMove1DAG_of_dagClosed_with_origin hAux0 hBas0 hDag hAgree
  ⟨X_fin, hDAG⟩

/-- **Move 1 Constructive Discharge of `PartitionMove1Closed` (`partitionMove1Closed_of_verifiedPartition`)**:
DERIVES `PartitionMove1Closed pBind b shards` directly from concrete non-circular
`PartitionDagClosed` + isolated `CrossEnvKernelEvalAgree` (ZERO external `PartitionMove1Closed`,
ZERO `PartitionOrderedCoherent`, ZERO `[SetTheory V]`)! -/
theorem partitionMove1Closed_of_verifiedPartition
    {pBind : VerifyParams} {b : Address} {shards : List ShardLeafInput}
    (hDag : PartitionDagClosed pBind b shards)
    (hAgree : CrossEnvKernelEvalAgree pBind b shards) :
    PartitionMove1Closed pBind b shards := by
  intro rtB stB dsB evB preB resB execs hBindW hF2
  obtain ⟨hAux0, hBas0, _⟩ := bindingLeaf_universeFree_invariants hBindW
  exact partitionMove1DAG_of_dagClosed hAux0 hBas0
    (hDag rtB stB dsB evB preB resB execs hBindW hF2)
    (hAgree rtB stB dsB evB preB resB execs hBindW hF2)

/-- **Zero-`CrossEnvKernelEvalAgree` Canonical Pre-Annotated Discharge of `PartitionMove1Closed`
(`partitionMove1Closed_of_verifiedPartition_canonical`)**:
DERIVES `PartitionMove1Closed pBind b shards` directly from `VerifiedPartition` +
`¬ PartitionLoadedCollision` + `PartitionDagClosed` + `PartitionCanonicalPreAnnot`,
discharging `CrossEnvKernelEvalAgree` constructively via F42! -/
theorem partitionMove1Closed_of_verifiedPartition_canonical
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hNoCol : ¬ PartitionLoadedCollision pBind bindRef b shards)
    (hDag : PartitionDagClosed pBind b shards)
    (hCanon : PartitionCanonicalPreAnnot pBind b shards) :
    PartitionMove1Closed pBind b shards :=
  partitionMove1Closed_of_verifiedPartition hDag
    (crossEnvKernelEvalAgree_of_canonical hPart hNoCol hCanon)

/-! ### 8.6.5 Discharged Move 1 Headline Theorems (ZERO `PartitionMove1Closed` / `PartitionOrderedCoherent`!) -/

/-- **Discharged Move 1 Sharded Gluing Theorem (`gluePartition_move1_of_verifiedPartition`)**:
takes ZERO `PartitionMove1Closed` and ZERO `PartitionOrderedCoherent` hypotheses — derives the
full glued `EnvModelT V .verified X_final`, `Consistent X_final`, `PrimEnableValidND`, and per-seed
provenance directly from `VerifiedPartition` + `PartitionDagClosed` + `CrossEnvKernelEvalAgree`! -/
theorem gluePartition_move1_of_verifiedPartition (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hDag : PartitionDagClosed pBind b shards)
    (hAgree : CrossEnvKernelEvalAgree pBind b shards) :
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
          SeedSingletonByteTied rtB (leafSts j) (shards[j.1]'j.2).params X_final a) :=
  gluePartition_move1_sound V hPart (partitionMove1Closed_of_verifiedPartition hDag hAgree)

/-- **Discharged Move 1 `CompiledPartitionCoherence` (`compiledPartitionCoherence_move1_of_verifiedPartition`)**:
takes ZERO `PartitionMove1Closed` / `PartitionOrderedCoherent`! -/
theorem compiledPartitionCoherence_move1_of_verifiedPartition (V0 : Type w) [SetTheory V0]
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
    (hDag : ∀ (pB : VerifyParams) (bindingBytes : ByteArray) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      VerifiedPartition pB bindingBytes b shards →
      PartitionDagClosed pB b shards)
    (hAgree : ∀ (pB : VerifyParams) (bindingBytes : ByteArray) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      VerifiedPartition pB bindingBytes b shards →
      CrossEnvKernelEvalAgree pB b shards) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u} Verdict b assumed V entries :=
  compiledPartitionCoherence_move1_of_partitionGlue V0 hbSize hToParams hRoleSpecBind hSeedsAlign hCidx
    (fun pB bindingBytes shards hMap hPart =>
      partitionMove1Closed_of_verifiedPartition (hDag pB bindingBytes shards hMap hPart)
        (hAgree pB bindingBytes shards hMap hPart))

/-- **Discharged `VSet.{u}` Move 1 `CompiledPartitionCoherence` (`compiledPartitionCoherence_move1_VSet_of_verifiedPartition`)**. -/
theorem compiledPartitionCoherence_move1_VSet_of_verifiedPartition
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{w})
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
    (hDag : ∀ (pB : VerifyParams) (bindingBytes : ByteArray) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      VerifiedPartition pB bindingBytes b shards →
      PartitionDagClosed pB b shards)
    (hAgree : ∀ (pB : VerifyParams) (bindingBytes : ByteArray) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      VerifiedPartition pB bindingBytes b shards →
      CrossEnvKernelEvalAgree pB b shards) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u} Verdict b assumed V entries := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{w} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact compiledPartitionCoherence_move1_of_verifiedPartition.{w + 1, u} Ix.Kernel.VSet.{w}
    hbSize hToParams hRoleSpecBind hSeedsAlign hCidx hDag hAgree

/-- **Discharged `VSet.{u}` `no-False` Headline Theorem (`gluePartition_move1_VSet_of_verifiedPartition`)**:
ZERO `PartitionMove1Closed`, ZERO `PartitionOrderedCoherent`, ZERO `[SetTheory V]`! -/
theorem gluePartition_move1_VSet_of_verifiedPartition
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hDag : PartitionDagClosed pBind b shards)
    (hAgree : CrossEnvKernelEvalAgree pBind b shards) :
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
                  cv.type ≠ .const falseName [])) :=
  gluePartition_move1_VSet_no_False hΩ hPart (partitionMove1Closed_of_verifiedPartition hDag hAgree)

/-- **Canonical Pre-Annotated `VSet.{u}` `no-False` Headline Theorem (`gluePartition_move1_VSet_canonical`)**:
ZERO `PartitionMove1Closed`, ZERO `PartitionOrderedCoherent`, ZERO `CrossEnvKernelEvalAgree`,
and ZERO `[SetTheory V]`! Discharges the entire Move 1 gluing theorem from `VerifiedPartition` +
`PartitionDagClosed` + `PartitionCanonicalPreAnnot` (with explicit
`PartitionLoadedCollision` disjunct)! -/
theorem gluePartition_move1_VSet_canonical
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hDag : PartitionDagClosed pBind b shards)
    (hCanon : PartitionCanonicalPreAnnot pBind b shards) :
    PartitionLoadedCollision pBind bindRef b shards ∨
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
  by_cases hCol : PartitionLoadedCollision pBind bindRef b shards
  · exact Or.inl hCol
  · have hClosed := partitionMove1Closed_of_verifiedPartition_canonical hPart hCol hDag hCanon
    rcases gluePartition_move1_VSet_no_False hΩ hPart hClosed with hActCol | hRest
    · exact Or.inl (actuallyHashedCollision_imp_partitionLoadedCollision hActCol)
    · exact Or.inr hRest

/-! ### 8.6.6 Positive Non-Vacuity Control (2-Shard Constructive Discharge) & Axiom Fences -/

/-- **Positive Non-Vacuity Control for Constructive Move 1 Discharge
(`partitionMove1DAG_of_dagClosed_two_shard_witness`)**:
proves that the concrete 2-shard compositional partition `(witnessStDefn, witnessStAssumedAndOwned)`
satisfies the concrete non-circular `ExecDagClosed` and `CrossEnvKernelEvalAgreeExec` predicates
and AUTOMATICALLY produces `PartitionMove1DAG` + `EnvModelT VSet.{u} .verified` + `Consistent`
via `partitionMove1DAG_of_dagClosed_with_origin` — WITHOUT hand-constructing ANY
`AssumedBatchCoherentMove1`, `OwnedDeclFreshMove1`, `DeclsMove1Covered`, `StepsMove1Covered`,
or `ShardMove1Step`! -/
theorem partitionMove1DAG_of_dagClosed_two_shard_witness
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    ∃ (res1 res2 : FinalEnv .anon × Env .anon) (X_fin : Env .anon),
      PartitionMove1DAG default Env.empty
        [(witnessStDefn, [witnessAddr1], res1),
         (witnessStAssumedAndOwned, [witnessAddr4], res2)]
        X_fin ∧
      EnvModelT Ix.Kernel.VSet.{u} .verified X_fin ∧
      Ix.Kernel.Consistent X_fin ∧
      SeedStoredInEnv default b2m16PureAddr64 witnessStDefn X_fin witnessAddr1 ∧
      SeedStoredInEnv default b2m16PureAddr64 witnessStAssumedAndOwned X_fin witnessAddr4 := by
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
  let execs : List (LoadedEnv × List Addr64 × (FinalEnv .anon × Env .anon)) :=
    [(witnessStDefn, [witnessAddr1], res1), (witnessStAssumedAndOwned, [witnessAddr4], res2)]
  have hSortEq : ∀ (rctx : RootConvCtx) (rootIdx uIdx : Nat) (u : Ix.Kernel.Level),
      lookupBinderTree rctx.rootTree rootIdx 0 = none →
      idxLevelLookup rctx.actx.conv.univsTree uIdx = some u →
      convertRootSlotCtx rctx rootIdx (.sort uIdx) = .okPre (.sort u) := by
    intro rctx rootIdx uIdx u hnb hu
    have hfw : wExprDepthFuel = (wExprDepthFuel - 8) + 8 := rfl
    unfold convertRootSlotCtx
    rw [hnb, hfw]
    dsimp only [convPlainSlotFuel, convPlainSlotColdFuel]
    rw [hu]
  have hStepAssumed2 : ∀ acc0 acc1 cis,
      StepPlanRecord default b2m16PureAddr64 witnessStAssumedAndOwned (.assumed cis) acc0 acc1 →
      cis = [witnessCi1] ∨ cis = [] := by
    intro acc0 acc1 cis hrec
    cases hrec with
    | @assumed addr emitted emitted' _ _ _ hmem his hstep _ =>
      have hOrd : addr = witnessAddr1 ∨ addr = witnessAddr4 := by
        simpa [witnessStAssumedAndOwned] using hmem
      rcases hOrd with rfl | rfl
      · unfold stepAssumedAt buildAssumedSingletonCis at hstep
        rw [show constTrieLookup witnessStAssumedAndOwned.consts witnessAddr1 =
          some { addr := witnessAddr1, c := witnessWConst1, hintTag := 0 } from rfl] at hstep
        dsimp only [witnessWConst1] at hstep
        rw [show keyOfAddr default witnessAddr1 = witnessKey1 from rfl] at hstep
        cases hidx : indexedFind? acc0.trie 0 witnessKey1 with
        | some _ =>
          rw [hidx] at hstep; dsimp only at hstep
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
          exact Or.inr rfl
        | none =>
          rw [hidx] at hstep; dsimp only at hstep
          rw [hSortEq _ 0 1 (.succ .zero) rfl rfl] at hstep
          rw [hSortEq _ 1 0 .zero rfl rfl] at hstep
          dsimp only [finalizeAssumedExpr, hasLetFO] at hstep
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
          exact Or.inl rfl
      · change isAssumedStepNode b2m16PureAddr64 witnessStAssumedAndOwned witnessAddr4 = true at his
        rw [show isAssumedStepNode b2m16PureAddr64 witnessStAssumedAndOwned witnessAddr4 = false from rfl] at his
        exact nomatch his
  have hDag : ExecDagClosed default default Env.empty execs := by
    intro i
    rcases i with ⟨val, hv⟩
    cases val with
    | zero =>
      right
      refine ⟨false, [witnessCi1], [.owned [witnessDecl1] true], plan_witnessDefn, hrun1, rfl,
        (fun h => nomatch h), ?_, ?_⟩
      · intro ds effPre hMem d hd stOwn envOwn hBef
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        cases hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd
        rcases hBef with ⟨_, rfl⟩ | ⟨j, _, hj0, _, _⟩
        · rfl
        · exact nomatch hj0
      · intro acc0 acc1 cis hrec
        cases hrec with
        | @assumed addr _ _ _ _ _ hmem his _ _ =>
          dsimp only [execs, List.getElem_cons_zero] at hmem his
          have ha : addr = witnessAddr1 := by simpa [witnessStDefn] using hmem
          subst ha
          rw [show isAssumedStepNode b2m16PureAddr64 witnessStDefn witnessAddr1 = false from rfl] at his
          exact nomatch his
    | succ m =>
      cases m with
      | zero =>
        right
        refine ⟨false, [witnessCi1, witnessCi4], [.assumed [witnessCi1], .owned [witnessDecl4] true],
          plan_witnessAssumedAndOwned, hrun2, rfl, (fun h => nomatch h), ?_, ?_⟩
        · intro ds effPre hMem d hd stOwn envOwn hBef
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with h0 | h1
          · cases h0
          · cases h1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            subst hd
            rcases hBef with ⟨_, rfl⟩ | ⟨j, hj, hj1, _, rfl⟩
            · rfl
            · dsimp only at hj1
              have hj0 : j = 0 := by omega
              subst hj0
              change (⟨[witnessCi1]⟩ : Env .anon).find? witnessKey4 = none
              rfl
        · intro acc0 acc1 cis hrec
          rcases hStepAssumed2 acc0 acc1 cis hrec with rfl | rfl
          · refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro c hc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              subst hc
              exact ⟨rfl, fun _ _ _ h => (by cases h; rfl), fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
            · intro c hc tbl hEq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              subst hc; exact nomatch hEq
            · intro c hc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              subst hc
              exact ⟨witnessStDefn, ⟨[witnessCi1]⟩, Or.inr ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl⟩, rfl⟩
            · intro c hc _ _ hEq
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              subst hc; exact nomatch hEq
            · intro _ c hc hName
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              subst hc
              rcases hName with h1 | h2
              · simp [natOpNames, witnessCi1, witnessKey1, ConstantInfo.name, ConstantInfo.toConstantVal] at h1
              · simp [natDivModNames, witnessCi1, witnessKey1, ConstantInfo.name, ConstantInfo.toConstantVal] at h2
          · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
                   (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
      | succ m' =>
        simp only [execs, List.length_cons, List.length_nil] at hv
        omega
  have hAgree : CrossEnvKernelEvalAgreeExec default default Env.empty execs := by
    dsimp only [CrossEnvKernelEvalAgreeExec]
    intro i b0 planned steps hp acc0 acc1 cis hrec _ ci hci
    rcases i with ⟨val, hv⟩
    cases val with
    | zero =>
      cases hrec with
      | @assumed addr _ _ _ _ _ hmem his _ _ =>
        dsimp only [execs, List.getElem_cons_zero] at hmem his
        have ha : addr = witnessAddr1 := by simpa [witnessStDefn] using hmem
        subst ha
        rw [show isAssumedStepNode b2m16PureAddr64 witnessStDefn witnessAddr1 = false from rfl] at his
        exact nomatch his
    | succ m =>
      cases m with
      | zero =>
        rcases hStepAssumed2 acc0 acc1 cis hrec with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
          subst hci
          exact Or.inr ⟨witnessStDefn, ⟨[witnessCi1]⟩, witnessCi1,
            Or.inr ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl⟩, rfl, ConstCoherent.refl _⟩
        · exact nomatch hci
      | succ m' =>
        simp only [execs, List.length_cons, List.length_nil] at hv
        omega
  obtain ⟨X_fin, hDAG, hOrigFin⟩ :=
    partitionMove1DAG_of_dagClosed_with_origin auxOwnedByInd_empty basisClosed_empty hDag hAgree
  have hNoRoleFin : ∀ r : Role, (X_fin.find? (.role r)).isSome = false := by
    intro r
    cases hf : X_fin.find? (.role r) with
    | none => rfl
    | some _ =>
      rcases hOrigFin (.role r) (by rw [hf]; rfl) with h0 | ⟨ex, hex, hS⟩
      · exact nomatch h0
      · simp only [execs, List.mem_cons, List.not_mem_nil, or_false] at hex
        rcases hex with rfl | rfl
        · change ((⟨[witnessCi1]⟩ : Env .anon).find? (.role r)).isSome = true at hS
          simp [Env.find?, witnessCi1, witnessKey1, ConstantInfo.name, ConstantInfo.toConstantVal] at hS
        · change ((⟨[witnessCi4, witnessCi1]⟩ : Env .anon).find? (.role r)).isSome = true at hS
          simp [Env.find?, witnessCi4, witnessCi1, witnessKey4, witnessKey1, ConstantInfo.name, ConstantInfo.toConstantVal] at hS
  have hPrimOfNoRole : ∀ Y : Env .anon, (∀ r : Role, (Y.find? (.role r)).isSome = false) →
      ∀ p : PrimEnable, PrimEnableValidND p Y := by
    intro Y hNR p
    have hNRE : ∀ r : Role, (Y.eraseThmVals.find? (.role r)).isSome = false := by
      intro r
      cases hf : Y.eraseThmVals.find? (.role r) with
      | none => rfl
      | some c =>
        have hY : (Y.find? (.role r)).isSome = true := by
          rw [Env.find?_eraseThmVals] at hf
          cases hf0 : Y.find? (.role r) with
          | none => rw [hf0] at hf; exact nomatch hf
          | some _ => rfl
        rw [hNR r] at hY; exact nomatch hY
    exact ⟨fun _ =>
      { intNeg := fun _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        intNatAbs := fun _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        intAdd := fun _ _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        intSub := fun _ _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        intMul := fun _ _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        intEdiv := fun _ _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        intEmod := fun _ _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        intPow := fun _ _ _ _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        intBmod := fun _ _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        intBdiv := fun _ _ _ hf => by rw [hNRE] at hf; exact nomatch hf },
      fun _ =>
      { bitVecToNat := fun _ _ _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        bitVecUlt := fun _ _ _ _ _ hf => by rw [hNRE] at hf; exact nomatch hf },
      fun _ =>
      { charUtf8Size := fun _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        strUtf8ByteSize := fun _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        strBack := fun _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        strToByteArrayEmpty := fun _ hf => by rw [hNRE] at hf; exact nomatch hf
        strDecEqRefl := fun _ _ hf => by rw [hNRE] at hf; exact nomatch hf
        strAppend := fun _ _ _ hf => by rw [hNRE] at hf; exact nomatch hf }⟩
  dsimp only [execs] at hDAG
  cases hDAG with
  | @cons _ X1 _ _ _ _ _ hStep1 hRest =>
    cases hRest with
    | @cons _ _ _ _ _ _ _ hStep2 hNil =>
      cases hNil with
      | nil _ =>
        have hDAG' : PartitionMove1DAG default Env.empty execs X_fin :=
          .cons hStep1 (.cons hStep2 (.nil X_fin))
        have hNR0 : ∀ r : Role, ((Env.empty (md := .anon)).find? (.role r)).isSome = false := fun _ => rfl
        obtain ⟨_, hM1, hnpf1, _, hS1, _, _⟩ :=
          shardMove1Step_advance Ix.Kernel.VSet.{u} (EnvModelTU.empty (V := Ix.Kernel.VSet.{u}))
            NoProjFnNames.empty (hPrimOfNoRole Env.empty hNR0) hStep1
        -- `X1` extends to `X_fin` via `hStep2`? Extract `X1`'s no-role property from `hStep2`'s `EnvExt X1 X_fin`?
        -- Even simpler: `hStep1` has `allowNativePrims = false`, so `X1` has `EnvExt X1 X_fin` once we check `hNoRoleX1`!
        have hNoRoleX1 : ∀ r : Role, (X1.find? (.role r)).isSome = false := by
          intro r
          cases hf : X1.find? (.role r) with
          | none => rfl
          | some c =>
            -- Every key in `X1` came from `Env.empty` or `res1.2` (`[witnessCi1]`)!
            have hX1In : (X_fin.find? (.role r)).isSome = true := by
              have hDeclsMono : ∀ {fuel0 : Nat} {pre0 : Bool} {ev0 : Evidences .anon}
                  {ctx0 : FinalEnv .anon} {lim0 : Nat} {eL0 Xa Xb : Env .anon}
                  {ds0 : List (Declaration .anon)},
                  DeclsMove1Covered fuel0 pre0 ev0 ctx0 lim0 eL0 Xa ds0 Xb →
                  (Xa.find? (.role r)).isSome = true → (Xb.find? (.role r)).isSome = true := by
                intro fuel0 pre0 ev0 ctx0 lim0 eL0 Xa Xb ds0 hD
                induction hD with
                | nil _ _ _ _ => exact id
                | consIdemp _ _ _ ihD => exact ihD
                | @consFresh _ _ _ _ eA eB Xa' _ _ _ _ _ _ ihD =>
                  intro hA
                  apply ihD
                  by_cases hIn : ∃ x ∈ addedSlice eA eB, x.name = .role r
                  · obtain ⟨x, hx, hxn⟩ := hIn
                    have hS := env_find?_append_isSome_of_mem (X := Xa') hx
                    rwa [hxn] at hS
                  · rw [env_find?_append_eq_right (fun x hx hEq => hIn ⟨x, hx, hEq⟩)]
                    exact hA
              have hStepsMono : ∀ {ev0 : Evidences .anon} {ctx0 : FinalEnv .anon} {lim0 : Nat}
                  {eL0 Xa Xb : Env .anon} {stps : List InterleavedStep},
                  StepsMove1Covered ev0 ctx0 lim0 eL0 Xa stps Xb →
                  (Xa.find? (.role r)).isSome = true → (Xb.find? (.role r)).isSome = true := by
                intro ev0 ctx0 lim0 eL0 Xa Xb stps hC
                induction hC with
                | nil _ _ _ _ => exact id
                | assumed _ _ _ ih => exact ih
                | owned _ hDs _ ih => exact fun hA => ih (hDeclsMono hDs hA)
              cases hStep2 with
              | selfContained _ _ _ _ _ _ _ _ hDs => exact hDeclsMono hDs (by rw [hf]; rfl)
              | compositional _ _ _ _ _ _ hC => exact hStepsMono hC (by rw [hf]; rfl)
            rw [hNoRoleFin r] at hX1In; exact nomatch hX1In
        obtain ⟨hX12, hM2, _, _, hS2, _, _⟩ :=
          shardMove1Step_advance Ix.Kernel.VSet.{u} hM1 hnpf1 (hPrimOfNoRole X1 hNoRoleX1) hStep2
        have hM2T : EnvModelT Ix.Kernel.VSet.{u} .verified X_fin := hM2.toT
        have hCons2 : Ix.Kernel.Consistent X_fin := by
          obtain ⟨⟨mp, _⟩, _⟩ := hM2T
          exact fun c hc hty => no_constant_of_False mp c hc hty
        exact ⟨res1, res2, X_fin, hDAG', hM2T, hCons2,
          (hS1 witnessAddr1 List.mem_cons_self).weaken hX12,
          hS2 witnessAddr4 List.mem_cons_self⟩


end IxCCAiur.IxVM.PartitionGlue
