import IxCCAiur.IxVM.ConditionalSound
import IxCCAiur.IxVM.PrimEqnsBridge
import IxCCAiur.IxVM.WireLift
import IxCCAiur.IxVM.Soundness
import IxCK.Kernel.Model.PartitionCoherence
import IxCCAiur.IxVM.CompositionalPrim
import IxCK.Kernel.SetTheory.FiniteChain
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Audit.Axioms
import Ix.Cert.Aggr.CompiledLeaf

/-! # Real Closed-Ordered-Partition Gluing for `IxCCAiur.IxVM.verify` (`S2`, `A1`, `A3`, `A4`, `A5`, `S7-4`)

Constructive multi-leaf gluing over a verified `Binding` leaf and a topologically ordered list of
verified `Check` / `CheckEnv` leaves (supporting both self-contained `runCertifiedKernelTrie` and
compositional `runInterleavedWith` shards) accepted by `IxCCAiur.IxVM.verify`:

1. **Strictly Verifier-Hashed Run-Scoped BLAKE3 Collisions (`§1`, closing `A4`):**
   - `leafClaimRoleHashedBytes` & `partitionRunHashedBytes`: ONLY the byte arrays that
     `verifyClaimStore` / `loadRoleTableStore` actually authenticate via `blake3PureWords`
     (`p.claim` and, when loaded, `p.index.readRole (digestWordsOfAddress b)`). Never includes
     `advice`, `trees`, `hints`, `consts`, `blobs`, or unread `roles` entries.
   - `ActuallyHashedCollision`: refines `Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision` directly
     over `partitionRunHashedBytes` vs `bindRef :: shards.map Prod.snd`, with explicit anti-padding
     invariance theorems (`actuallyHashedCollision_pad_{advice,trees,consts,blobs,hints}_irrel`)
     and implication into legacy `HashedCollision (partitionHashedBytes ...)`.
2. **Collector Provenance, Collector-Pinned Witnesses, & Seed-to-Byte Tie (`§2`, closing `N1`, `A3d-1`, `A3`):**
   - `BindingLeafWitness` (`N1` fix): pins `stB` directly via `collectStoreFuel ... = some stB`,
     making `(rtB, stB, dsB, evB, preB, resB)` uniquely determined by `(pB, b)`
     (`bindingLeafWitness_unique`), and derives unconditional `Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals`
     + `∀ X, EnvExt resB.2 X → ∀ p, PrimEnableValidND p X ∧ PrimEnableValid p X`
     (`bindingLeafWitness_primEqnEnv`).
   - `ShardCollectorExec` & `ShardPreparedAt` (`A3d-1` fix): pins ALL 9 fields of `st : LoadedEnv`,
     `seeds`, the execution mode (`selfContained` vs `compositional`), and the exact native-prim
     flag `validatorAllowsNativePrims hdr.validator` deterministically to `prepareCheckStore` /
     `prepareCheckEnvStore` (`shardPreparedAt_unique`).
   - `ConstTrieAuthBoth`, `collectStoreFuel_owned_seed_provenance`,
     `promoteAssumedModeledLoopStore_owned_seed_provenance`, and `SeedSingletonByteTied`:
     tie every owned singleton seed's stored `ConstantInfo` in `X_final` back to the authenticated
     wire bytes `raw`.
3. **Universe-Free Execution-Coupled Gluing Chain (`§3–§4`, closing `A1`, `N4`, `N5`, `B1d-2`, `B2`):**
   - `ShardGluesFrom` & `ShardExecChain`: couple concrete `ShardExec` runs directly to
     `DeclsGlueFrom` / `InterleavedStepsGlue` on the actual accumulated environment sequence
     `resB.2 = X₀ → X₁ → ... → Xₙ` (keeping the public signature of `PartitionOrderedCoherent`
     backwards-compatible with `IxVMCertChain.lean`).
   - `gluePartition_actually_hashed_byte_tied` (`N4` + `B2`): exposes content-tied bound `rtB`,
     `BindingLeafWitness`, `PrimEqnEnv resB.2.eraseThmVals`, `∀ p, PrimEnableValidND p X_final ∧ PrimEnableValid p X_final`,
     collector-pinned `ShardPreparedAt` per shard, `SeedStoredInEnv`, and `SeedSingletonByteTied`.
   - `gluePartition_no_False_seed` (`N5`): pins `rtB` (bound & content-tied to `b`) and every
     `leafSts j` via `BindingLeafWitness` & `ShardPreparedAt`.
   - `partitionScheduleFrom_const_origin` & `gluePartition_no_assumed_only_const_in_glued` (`B1d-2`):
     proves that `PartitionStep.assumed` never modifies `X`, so every constant in `X_final.consts`
     originates either in `resB.2.consts` or in a checked owned `checkDeclTrieFinal` step (never
     smuggled solely via an unchecked assumed `.axio`).
   - Backwards-compatible wrappers `gluePartition_schedule_and_model` & `gluePartition_discharges_coherence`.
4. **Synthetic 2-Shard Non-Vacuity Positive Control & Execution-Coupled `CompiledPartitionCoherence` Bridge (`§5`, closing `N3`):**
   - `partitionGluesChain_inhabited_two_shard`: synthetic 2-shard compositional positive control on
     `witnessStDefn` + `witnessStAssumedAndOwned` under `default` role table and `PrimEnable.none`
     (demonstrating `ShardExecChain` non-vacuity; NOT a full `VerifiedPartition` / native-prim shard).
   - `RoleTableRefinesSpec`, `seedStoredAt_of_seedStoredInEnv`, and
     `compiledPartitionCoherence_of_partitionGlue` (`N3` fix): constructs
     `Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u}` directly from execution-coupled
     `PartitionOrderedCoherent` on the actual unpacked `VerifiedPartition` (no false universal
     step-local `hStepCoh` over arbitrary `env_k`, and `hCidx` scoped to verified shard `p`s).
5. **Honest Scope Notes (`N8`, `B1d-2`, `B2`):**
   - `ClaimVerify.stepAssumedAt` does not itself cross-check assumed `.axio` entries against the
     shard's axioms tree; `gluePartition_no_assumed_only_const_in_glued` proves only that no
     assumed-only constant can enter `X_final` in a closed partition satisfying `PartitionOrderedCoherent`.
   - For partial compositional leaves whose `envLeaf` omits `envB`'s certificate theorems (e.g.
     `Int.pow` equation witnesses in `envB ⊆ X`), eliminating `AssumedBatchCoherent.primValid`
     requires generalizing `IxCK/Kernel/Verify/{CoreFast,CoreFinal,CoreFastThmBlind}` outside this module.
6. **Axiom Hygiene Fences (`§6`):**
   - Whole-module `#guard_module_axioms IxCCAiur.IxVM.ConditionalSound` plus
     `#guard_msgs #print axioms` on every headline theorem (`[propext, Classical.choice, Quot.sound]`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IxCCAiur.IxVM.PartitionGlue

open Ix
open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.WireLift IxCCAiur.IxVM.ConditionalSound

universe w u

/-! ## Section 1: Strictly Verifier-Hashed & Run-Scoped BLAKE3 Collisions (`A4`) -/

/-- `IxCC.Ixon.Address.blake3Pure` and `Address.blake3Pure` produce identical raw hash bytes. -/
theorem ixcc_blake3Pure_hash_eq (ba : ByteArray) :
    (IxCC.Ixon.Address.blake3Pure ba).hash = (Address.blake3Pure ba).hash :=
  rfl

/-- `IxCCAiur.IxVM.blake3PureWords` coincides with `WireLift.digestWordsOfAddress` of
`Address.blake3Pure` on the decoded `ByteArray`. -/
theorem blake3PureWords_eq_digestWordsOfAddress (bs : ByteList) :
    blake3PureWords bs = digestWordsOfAddress (Address.blake3Pure (byteArrayOfByteList bs)) := by
  rw [blake3PureWords_eq_ixcc]
  unfold digestWordsOfAddress byteListOfAddress
  rw [ixcc_blake3Pure_hash_eq]

/-- Matching `blake3PureWords bs` against a 32-byte `Address` yields exact
`Address.blake3Pure` equality on `byteArrayOfByteList bs`. -/
theorem addressBlake3_eq_of_blake3PureWords_eq {bs : ByteList} {a : Address}
    (hsz : a.hash.size = 32)
    (heq : blake3PureWords bs = digestWordsOfAddress a) :
    Address.blake3Pure (byteArrayOfByteList bs) = a := by
  rw [blake3PureWords_eq_digestWordsOfAddress] at heq
  let b : Address := Address.blake3Pure (byteArrayOfByteList bs)
  have hszB : b.hash.size = 32 := (Blake3.Pure.hash (byteArrayOfByteList bs)).property
  have h1 : addressOfDigestWords (digestWordsOfAddress b) =
      addressOfDigestWords (digestWordsOfAddress a) :=
    congrArg addressOfDigestWords heq
  rw [addressOfDigestWords_ofAddress hszB, addressOfDigestWords_ofAddress hsz] at h1
  exact h1

/-- Equal `blake3PureWords` digests imply equal `Address.blake3Pure` digests on the decoded
`ByteArray`s. -/
theorem addressBlake3_eq_of_blake3PureWords_eq_words {bs₁ bs₂ : ByteList}
    (heq : blake3PureWords bs₁ = blake3PureWords bs₂) :
    Address.blake3Pure (byteArrayOfByteList bs₁) =
      Address.blake3Pure (byteArrayOfByteList bs₂) := by
  rw [blake3PureWords_eq_digestWordsOfAddress bs₂] at heq
  exact addressBlake3_eq_of_blake3PureWords_eq (Blake3.Pure.hash (byteArrayOfByteList bs₂)).property heq

/-- Every byte string carried by `p : VerifyParams` consists of valid bytes (`< 256`).
Automatically satisfied by every `VerifyParams` decoded from `ByteArray` / `List UInt8`. -/
def ParamsByteListOk (p : VerifyParams) : Prop :=
  ByteListOk p.claim ∧
  (∀ kv ∈ p.consts, ByteListOk kv.2) ∧
  (∀ kv ∈ p.blobs, ByteListOk kv.2) ∧
  (∀ kv ∈ p.roles, ByteListOk kv.2) ∧
  (∀ kv ∈ p.trees, ByteListOk kv.2) ∧
  (∀ kv ∈ p.advice, ByteListOk kv.2)

/-- Finite list of all byte arrays supplied by a single prover `VerifyParams`
(retained for backwards compatibility with `IxVMCertChain.suppliedBlobBytes`). -/
def paramsHashedBytes (p : VerifyParams) : List ByteArray :=
  byteArrayOfByteList p.claim ::
    (p.consts.map (fun kv => byteArrayOfByteList kv.2) ++
     p.blobs.map (fun kv => byteArrayOfByteList kv.2) ++
     p.roles.map (fun kv => byteArrayOfByteList kv.2) ++
     p.trees.map (fun kv => byteArrayOfByteList kv.2) ++
     p.advice.map (fun kv => byteArrayOfByteList kv.2))

theorem mem_paramsHashedBytes_claim (p : VerifyParams) :
    byteArrayOfByteList p.claim ∈ paramsHashedBytes p :=
  List.mem_cons_self

theorem mem_paramsHashedBytes_consts {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : (k, bs) ∈ p.consts) : byteArrayOfByteList bs ∈ paramsHashedBytes p := by
  unfold paramsHashedBytes
  apply List.mem_cons_of_mem
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(k, bs), h, rfl⟩)))

theorem mem_paramsHashedBytes_blobs {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : (k, bs) ∈ p.blobs) : byteArrayOfByteList bs ∈ paramsHashedBytes p := by
  unfold paramsHashedBytes
  apply List.mem_cons_of_mem
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(k, bs), h, rfl⟩)))

theorem mem_paramsHashedBytes_roles {p : VerifyParams} {k : DigestWords} {bs : ByteList}
    (h : (k, bs) ∈ p.roles) : byteArrayOfByteList bs ∈ paramsHashedBytes p := by
  unfold paramsHashedBytes
  apply List.mem_cons_of_mem
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨(k, bs), h, rfl⟩))

/-- Legacy finite pool of all byte arrays supplied by a partition's `VerifyParams` plus consumer
reference claims (retained for backwards compatibility with `IxVMCertChain`). Prefer
`ActuallyHashedCollision` / `partitionRunHashedBytes` for padding-immune security statements. -/
def partitionHashedBytes (pBind : VerifyParams) (bindRef : ByteArray)
    (shards : List (VerifyParams × ByteArray)) : List ByteArray :=
  bindRef :: (paramsHashedBytes pBind ++ shards.flatMap (fun pr => pr.2 :: paramsHashedBytes pr.1))

theorem mem_partitionHashedBytes_bindRef (pBind : VerifyParams) (bindRef : ByteArray)
    (shards : List (VerifyParams × ByteArray)) :
    bindRef ∈ partitionHashedBytes pBind bindRef shards :=
  List.mem_cons_self

theorem mem_partitionHashedBytes_bindParam {pBind : VerifyParams} {bindRef : ByteArray}
    {shards : List (VerifyParams × ByteArray)} {ba : ByteArray}
    (h : ba ∈ paramsHashedBytes pBind) :
    ba ∈ partitionHashedBytes pBind bindRef shards :=
  List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl h))

theorem mem_partitionHashedBytes_shardRef {pBind : VerifyParams} {bindRef : ByteArray}
    {shards : List (VerifyParams × ByteArray)} {pr : VerifyParams × ByteArray}
    (h : pr ∈ shards) :
    pr.2 ∈ partitionHashedBytes pBind bindRef shards := by
  unfold partitionHashedBytes
  apply List.mem_cons_of_mem
  rw [List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨pr, h, List.mem_cons_self⟩)

theorem mem_partitionHashedBytes_shardParam {pBind : VerifyParams} {bindRef : ByteArray}
    {shards : List (VerifyParams × ByteArray)} {pr : VerifyParams × ByteArray} {ba : ByteArray}
    (h : pr ∈ shards) (hba : ba ∈ paramsHashedBytes pr.1) :
    ba ∈ partitionHashedBytes pBind bindRef shards := by
  unfold partitionHashedBytes
  apply List.mem_cons_of_mem
  rw [List.mem_append]
  exact Or.inr (List.mem_flatMap.mpr ⟨pr, h, List.mem_cons_of_mem _ hba⟩)

/-- **Run-scoped BLAKE3 collision predicate (`A3-F1`)**: two distinct byte arrays inside the
concrete finite pool `pool` hash to the exact same `Address.blake3Pure` digest. -/
def HashedCollision (pool : List ByteArray) : Prop :=
  ∃ a ∈ pool, ∃ b ∈ pool, a ≠ b ∧ Address.blake3Pure a = Address.blake3Pure b

theorem HashedCollision.mono {pool₁ pool₂ : List ByteArray}
    (hsub : ∀ x ∈ pool₁, x ∈ pool₂) (h : HashedCollision pool₁) :
    HashedCollision pool₂ := by
  obtain ⟨a, ha, b, hb, hne, heq⟩ := h
  exact ⟨a, hsub a ha, b, hsub b hb, hne, heq⟩

/-- **Strictly verifier-hashed byte arrays for one leaf `(p, b)` (`A4`)**:
contains ONLY `p.claim` (hashed by `Store.readClaim`) and, when authenticated at
`digestWordsOfAddress b`, the role-table bytes (hashed by `Store.readRole` inside
`loadRoleTableStore`). NEVER includes `p.advice`, `p.trees`, `p.hints`, `p.consts`, `p.blobs`,
or unread entries in `p.roles`! -/
def leafClaimRoleHashedBytes (p : VerifyParams) (b : Address) : List ByteArray :=
  match p.index.readRole (digestWordsOfAddress b) with
  | some bs => [byteArrayOfByteList p.claim, byteArrayOfByteList bs]
  | none => [byteArrayOfByteList p.claim]

theorem mem_leafClaimRoleHashedBytes_claim (p : VerifyParams) (b : Address) :
    byteArrayOfByteList p.claim ∈ leafClaimRoleHashedBytes p b := by
  unfold leafClaimRoleHashedBytes
  cases p.index.readRole (digestWordsOfAddress b) <;> exact List.mem_cons_self

theorem mem_leafClaimRoleHashedBytes_role {p : VerifyParams} {b : Address} {bs : ByteList}
    (h : p.index.readRole (digestWordsOfAddress b) = some bs) :
    byteArrayOfByteList bs ∈ leafClaimRoleHashedBytes p b := by
  unfold leafClaimRoleHashedBytes
  rw [h]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem leafClaimRoleHashedBytes_subset_paramsHashedBytes (p : VerifyParams) (b : Address) :
    ∀ ba ∈ leafClaimRoleHashedBytes p b, ba ∈ paramsHashedBytes p := by
  intro ba hba
  unfold leafClaimRoleHashedBytes at hba
  cases hr : p.index.readRole (digestWordsOfAddress b) with
  | none =>
    rw [hr] at hba
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hba
    subst hba
    exact mem_paramsHashedBytes_claim p
  | some bs =>
    rw [hr] at hba
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hba
    rcases hba with rfl | rfl
    · exact mem_paramsHashedBytes_claim p
    · exact mem_paramsHashedBytes_roles (index_roles_mem (readAuth_sound hr).1)

/-- Finite list of strictly verifier-hashed claim & role-table byte arrays across the binding
leaf and every shard leaf at binding address `b`. -/
def partitionRunHashedBytes (pBind : VerifyParams) (b : Address)
    (shardParams : List VerifyParams) : List ByteArray :=
  leafClaimRoleHashedBytes pBind b ++
    shardParams.flatMap (fun p => leafClaimRoleHashedBytes p b)

theorem mem_partitionRunHashedBytes_bind {pBind : VerifyParams} {b : Address}
    {shardParams : List VerifyParams} {ba : ByteArray}
    (h : ba ∈ leafClaimRoleHashedBytes pBind b) :
    ba ∈ partitionRunHashedBytes pBind b shardParams :=
  List.mem_append_left _ h

theorem mem_partitionRunHashedBytes_shard {pBind : VerifyParams} {b : Address}
    {shardParams : List VerifyParams} {p : VerifyParams} {ba : ByteArray}
    (hp : p ∈ shardParams) (h : ba ∈ leafClaimRoleHashedBytes p b) :
    ba ∈ partitionRunHashedBytes pBind b shardParams :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, h⟩)

/-- **Strictly Verifier-Hashed Run-Scoped BLAKE3 Collision (`A4`)**:
directly refines `Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision` over ONLY the byte arrays
(`partitionRunHashedBytes`) that `verifyClaimStore` and `loadRoleTableStore` actually hashed
via `blake3PureWords`, against consumer reference claims `bindRef :: shards.map Prod.snd`.
100% immune to witness-padding in `advice`, `trees`, `hints`, `consts`, `blobs`, or unread
`roles` entries! -/
abbrev ActuallyHashedCollision (pBind : VerifyParams) (bindRef : ByteArray) (b : Address)
    (shards : List (VerifyParams × ByteArray)) : Prop :=
  Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision
    (partitionRunHashedBytes pBind b (shards.map Prod.fst))
    (bindRef :: shards.map Prod.snd)

/-- Every `ActuallyHashedCollision` implies the wider legacy `HashedCollision (partitionHashedBytes ...)`. -/
theorem actuallyHashedCollision_imp_hashedCollision {pBind : VerifyParams} {bindRef : ByteArray}
    {b : Address} {shards : List (VerifyParams × ByteArray)}
    (h : ActuallyHashedCollision pBind bindRef b shards) :
    HashedCollision (partitionHashedBytes pBind bindRef shards) := by
  have hSubRun : ∀ ba ∈ partitionRunHashedBytes pBind b (shards.map Prod.fst),
      ba ∈ partitionHashedBytes pBind bindRef shards := by
    intro ba hba
    rcases List.mem_append.mp hba with hB | hS
    · exact mem_partitionHashedBytes_bindParam
        (leafClaimRoleHashedBytes_subset_paramsHashedBytes pBind b ba hB)
    · obtain ⟨p, hpMap, hbaP⟩ := List.mem_flatMap.mp hS
      obtain ⟨pr, hprMem, rfl⟩ := List.mem_map.mp hpMap
      exact mem_partitionHashedBytes_shardParam hprMem
        (leafClaimRoleHashedBytes_subset_paramsHashedBytes pr.1 b ba hbaP)
  have hSubRef : ∀ ba ∈ (bindRef :: shards.map Prod.snd),
      ba ∈ partitionHashedBytes pBind bindRef shards := by
    intro ba hba
    rcases List.mem_cons.mp hba with rfl | hS
    · exact mem_partitionHashedBytes_bindRef pBind ba shards
    · obtain ⟨pr, hprMem, rfl⟩ := List.mem_map.mp hS
      exact mem_partitionHashedBytes_shardRef hprMem
  obtain ⟨x, hx, y, hy, hne, heq⟩ := h
  refine ⟨x, hSubRun x hx, y, ?_, hne, heq⟩
  rcases List.mem_append.mp hy with hy1 | hy2
  · exact hSubRun y hy1
  · exact hSubRef y hy2

/-- **Anti-padding invariance (`A4`)**: arbitrary adversarial blobs injected into `pBind.advice`
(which `verify` NEVER BLAKE3-hashes!) have ZERO effect on `ActuallyHashedCollision`. -/
theorem actuallyHashedCollision_pad_advice_irrel (pBind : VerifyParams) (bindRef : ByteArray)
    (b : Address) (shards : List (VerifyParams × ByteArray))
    (adv' : List (DigestWords × ByteList)) :
    ActuallyHashedCollision { pBind with advice := adv' } bindRef b shards ↔
      ActuallyHashedCollision pBind bindRef b shards :=
  Iff.rfl

/-- **Anti-padding invariance (`A4`)**: arbitrary blobs injected into `pBind.trees` have ZERO
effect on `ActuallyHashedCollision`. -/
theorem actuallyHashedCollision_pad_trees_irrel (pBind : VerifyParams) (bindRef : ByteArray)
    (b : Address) (shards : List (VerifyParams × ByteArray))
    (trees' : List (DigestWords × ByteList)) :
    ActuallyHashedCollision { pBind with trees := trees' } bindRef b shards ↔
      ActuallyHashedCollision pBind bindRef b shards :=
  Iff.rfl

/-- **Anti-padding invariance (`A4`)**: arbitrary blobs injected into `pBind.consts` have ZERO
effect on `ActuallyHashedCollision`. -/
theorem actuallyHashedCollision_pad_consts_irrel (pBind : VerifyParams) (bindRef : ByteArray)
    (b : Address) (shards : List (VerifyParams × ByteArray))
    (consts' : List (DigestWords × ByteList)) :
    ActuallyHashedCollision { pBind with consts := consts' } bindRef b shards ↔
      ActuallyHashedCollision pBind bindRef b shards :=
  Iff.rfl

/-- **Anti-padding invariance (`A4`)**: arbitrary blobs injected into `pBind.blobs` have ZERO
effect on `ActuallyHashedCollision`. -/
theorem actuallyHashedCollision_pad_blobs_irrel (pBind : VerifyParams) (bindRef : ByteArray)
    (b : Address) (shards : List (VerifyParams × ByteArray))
    (blobs' : List (DigestWords × ByteList)) :
    ActuallyHashedCollision { pBind with blobs := blobs' } bindRef b shards ↔
      ActuallyHashedCollision pBind bindRef b shards :=
  Iff.rfl

/-- **Anti-padding invariance (`A4`)**: arbitrary entries injected into `pBind.hints` have ZERO
effect on `ActuallyHashedCollision`. -/
theorem actuallyHashedCollision_pad_hints_irrel (pBind : VerifyParams) (bindRef : ByteArray)
    (b : Address) (shards : List (VerifyParams × ByteArray))
    (hints' : List (DigestWords × Nat)) :
    ActuallyHashedCollision { pBind with hints := hints' } bindRef b shards ↔
      ActuallyHashedCollision pBind bindRef b shards :=
  Iff.rfl

/-- Strictly verifier-hashed claim agreement: if `p.claim` hashes to `Address.blake3Pure refBytes`
with `byteArrayOfByteList p.claim ∈ hashed` and `refBytes ∈ refs`, then either
`p.claim = byteListOfByteArray refBytes` or `CompiledLeaf.RunHashedCollision hashed refs`. -/
theorem claim_eq_or_runHashedCollision {hashed refs : List ByteArray} {p : VerifyParams}
    {refBytes : ByteArray}
    (hok : ByteListOk p.claim)
    (hpMem : byteArrayOfByteList p.claim ∈ hashed)
    (hrMem : refBytes ∈ refs)
    (hhash : blake3PureWords p.claim = digestWordsOfAddress (Address.blake3Pure refBytes)) :
    p.claim = byteListOfByteArray refBytes ∨
      Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashed refs := by
  by_cases hEq : byteArrayOfByteList p.claim = refBytes
  · left
    rw [← byteListOfByteArray_ofByteList hok, hEq]
  · right
    exact ⟨byteArrayOfByteList p.claim, hpMem, refBytes, List.mem_append_right hashed hrMem, hEq,
      addressBlake3_eq_of_blake3PureWords_eq (Blake3.Pure.hash refBytes).property hhash⟩

/-- Unpack the authenticated raw role-table bytes from `loadRoleTableStore p.index addr = some rt`. -/
theorem loadRoleTableStore_bytes {p : VerifyParams} {addr : DigestWords} {rt : WRoleTable}
    (hok : ParamsByteListOk p)
    (h : loadRoleTableStore p.index addr = some rt) :
    ∃ bs : ByteList,
      p.index.readRole addr = some bs ∧
      ByteListOk bs ∧
      blake3PureWords bs = addr ∧
      parseWRoleTableExact bs = some rt ∧
      checkWRoleTable rt = true := by
  unfold loadRoleTableStore Store.readRole at h
  cases hr : Store.readAuth p.index.roles addr with
  | none => rw [hr] at h; exact nomatch h
  | some bs =>
    rw [hr] at h; dsimp only at h
    obtain ⟨hlk, hh⟩ := readAuth_sound hr
    have hmem : (addr, bs) ∈ p.roles := index_roles_mem hlk
    have hokBs : ByteListOk bs := hok.2.2.2.1 (addr, bs) hmem
    cases hp : parseWRoleTableExact bs with
    | none => rw [hp] at h; exact nomatch h
    | some rt0 =>
      rw [hp] at h; dsimp only at h
      cases hc : checkWRoleTable rt0 with
      | false => rw [hc] at h; exact nomatch h
      | true =>
        rw [hc] at h; dsimp only at h
        obtain rfl := Option.some.inj h
        exact ⟨bs, hr, hokBs, hh, hp, hc⟩

/-- **Strictly verifier-hashed role-table agreement (`A4`)**: if two leaves authenticate role
tables at the same binding address `b`, and both leaves' `leafClaimRoleHashedBytes` lie in
`hashed`, then EITHER `rt₁ = rt₂` OR `CompiledLeaf.RunHashedCollision hashed refs`! -/
theorem roleTable_eq_or_runHashedCollision {hashed refs : List ByteArray}
    {p₁ p₂ : VerifyParams} {b : Address} {rt₁ rt₂ : WRoleTable}
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (hsub₁ : ∀ ba ∈ leafClaimRoleHashedBytes p₁ b, ba ∈ hashed)
    (hsub₂ : ∀ ba ∈ leafClaimRoleHashedBytes p₂ b, ba ∈ hashed)
    (h1 : loadRoleTableStore p₁.index (digestWordsOfAddress b) = some rt₁)
    (h2 : loadRoleTableStore p₂.index (digestWordsOfAddress b) = some rt₂) :
    rt₁ = rt₂ ∨ Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashed refs := by
  obtain ⟨bs₁, hr1, hokBs1, hh1, hp1, _⟩ := loadRoleTableStore_bytes hok₁ h1
  obtain ⟨bs₂, hr2, hokBs2, hh2, hp2, _⟩ := loadRoleTableStore_bytes hok₂ h2
  by_cases hbaEq : byteArrayOfByteList bs₁ = byteArrayOfByteList bs₂
  · left
    have hbsEq : bs₁ = bs₂ := by
      rw [← byteListOfByteArray_ofByteList hokBs1, hbaEq, byteListOfByteArray_ofByteList hokBs2]
    subst hbsEq
    exact Option.some.inj (hp1.symm.trans hp2)
  · right
    exact ⟨byteArrayOfByteList bs₁, hsub₁ _ (mem_leafClaimRoleHashedBytes_role hr1),
      byteArrayOfByteList bs₂, List.mem_append_left refs (hsub₂ _ (mem_leafClaimRoleHashedBytes_role hr2)),
      hbaEq, addressBlake3_eq_of_blake3PureWords_eq_words (hh1.trans hh2.symm)⟩

/-- If `p.claim` hashes to `Address.blake3Pure refBytes` and both byte arrays lie in `pool`,
then either `p.claim = byteListOfByteArray refBytes` or `HashedCollision pool`. -/
theorem claim_eq_or_hashedCollision {pool : List ByteArray} {p : VerifyParams}
    {refBytes : ByteArray}
    (hok : ByteListOk p.claim)
    (hpMem : byteArrayOfByteList p.claim ∈ pool)
    (hrMem : refBytes ∈ pool)
    (hhash : blake3PureWords p.claim = digestWordsOfAddress (Address.blake3Pure refBytes)) :
    p.claim = byteListOfByteArray refBytes ∨ HashedCollision pool := by
  by_cases hEq : byteArrayOfByteList p.claim = refBytes
  · left
    rw [← byteListOfByteArray_ofByteList hok, hEq]
  · right
    exact ⟨byteArrayOfByteList p.claim, hpMem, refBytes, hrMem, hEq,
      addressBlake3_eq_of_blake3PureWords_eq (Blake3.Pure.hash refBytes).property hhash⟩

/-- Role-table authentication agreement over legacy `HashedCollision pool`. -/
theorem roleTable_eq_or_hashedCollision {pool : List ByteArray}
    {p₁ p₂ : VerifyParams} {addr : DigestWords} {rt₁ rt₂ : WRoleTable}
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (hsub₁ : ∀ ba ∈ paramsHashedBytes p₁, ba ∈ pool)
    (hsub₂ : ∀ ba ∈ paramsHashedBytes p₂, ba ∈ pool)
    (h1 : loadRoleTableStore p₁.index addr = some rt₁)
    (h2 : loadRoleTableStore p₂.index addr = some rt₂) :
    rt₁ = rt₂ ∨ HashedCollision pool := by
  obtain ⟨bs₁, hr1, hokBs1, hh1, hp1, _⟩ := loadRoleTableStore_bytes hok₁ h1
  obtain ⟨bs₂, hr2, hokBs2, hh2, hp2, _⟩ := loadRoleTableStore_bytes hok₂ h2
  by_cases hbaEq : byteArrayOfByteList bs₁ = byteArrayOfByteList bs₂
  · left
    have hbsEq : bs₁ = bs₂ := by
      rw [← byteListOfByteArray_ofByteList hokBs1, hbaEq, byteListOfByteArray_ofByteList hokBs2]
    subst hbsEq
    exact Option.some.inj (hp1.symm.trans hp2)
  · right
    exact ⟨byteArrayOfByteList bs₁, hsub₁ _ (mem_paramsHashedBytes_roles (index_roles_mem (readAuth_sound hr1).1)),
      byteArrayOfByteList bs₂, hsub₂ _ (mem_paramsHashedBytes_roles (index_roles_mem (readAuth_sound hr2).1)),
      hbaEq, addressBlake3_eq_of_blake3PureWords_eq_words (hh1.trans hh2.symm)⟩

/-- Authenticated constant-byte agreement across leaves: either the exact same `ByteList` was
loaded at `addr` or `HashedCollision pool`. -/
theorem constBytes_eq_or_hashedCollision {pool : List ByteArray}
    {p₁ p₂ : VerifyParams} {addr : DigestWords} {bs₁ bs₂ : ByteList}
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (hsub₁ : ∀ ba ∈ paramsHashedBytes p₁, ba ∈ pool)
    (hsub₂ : ∀ ba ∈ paramsHashedBytes p₂, ba ∈ pool)
    (h1 : p₁.index.readConst addr = some bs₁)
    (h2 : p₂.index.readConst addr = some bs₂) :
    bs₁ = bs₂ ∨ HashedCollision pool := by
  obtain ⟨hlk1, hh1⟩ := readAuth_sound h1
  obtain ⟨hlk2, hh2⟩ := readAuth_sound h2
  have hmem1 : (addr, bs₁) ∈ p₁.consts := index_consts_mem hlk1
  have hmem2 : (addr, bs₂) ∈ p₂.consts := index_consts_mem hlk2
  have hokBs1 : ByteListOk bs₁ := hok₁.2.1 (addr, bs₁) hmem1
  have hokBs2 : ByteListOk bs₂ := hok₂.2.1 (addr, bs₂) hmem2
  by_cases hbaEq : byteArrayOfByteList bs₁ = byteArrayOfByteList bs₂
  · left
    rw [← byteListOfByteArray_ofByteList hokBs1, hbaEq, byteListOfByteArray_ofByteList hokBs2]
  · right
    exact ⟨byteArrayOfByteList bs₁, hsub₁ _ (mem_paramsHashedBytes_consts hmem1),
      byteArrayOfByteList bs₂, hsub₂ _ (mem_paramsHashedBytes_consts hmem2),
      hbaEq, addressBlake3_eq_of_blake3PureWords_eq_words (hh1.trans hh2.symm)⟩

/-- Authenticated blob-byte agreement across leaves: either the exact same `ByteList` was
loaded at `addr` or `HashedCollision pool`. -/
theorem blobBytes_eq_or_hashedCollision {pool : List ByteArray}
    {p₁ p₂ : VerifyParams} {addr : DigestWords} {bs₁ bs₂ : ByteList}
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (hsub₁ : ∀ ba ∈ paramsHashedBytes p₁, ba ∈ pool)
    (hsub₂ : ∀ ba ∈ paramsHashedBytes p₂, ba ∈ pool)
    (h1 : p₁.index.readBlob addr = some bs₁)
    (h2 : p₂.index.readBlob addr = some bs₂) :
    bs₁ = bs₂ ∨ HashedCollision pool := by
  obtain ⟨hlk1, hh1⟩ := readAuth_sound h1
  obtain ⟨hlk2, hh2⟩ := readAuth_sound h2
  have hmem1 : (addr, bs₁) ∈ p₁.blobs := index_blobs_mem hlk1
  have hmem2 : (addr, bs₂) ∈ p₂.blobs := index_blobs_mem hlk2
  have hokBs1 : ByteListOk bs₁ := hok₁.2.2.1 (addr, bs₁) hmem1
  have hokBs2 : ByteListOk bs₂ := hok₂.2.2.1 (addr, bs₂) hmem2
  by_cases hbaEq : byteArrayOfByteList bs₁ = byteArrayOfByteList bs₂
  · left
    rw [← byteListOfByteArray_ofByteList hokBs1, hbaEq, byteListOfByteArray_ofByteList hokBs2]
  · right
    exact ⟨byteArrayOfByteList bs₁, hsub₁ _ (mem_paramsHashedBytes_blobs hmem1),
      byteArrayOfByteList bs₂, hsub₂ _ (mem_paramsHashedBytes_blobs hmem2),
      hbaEq, addressBlake3_eq_of_blake3PureWords_eq_words (hh1.trans hh2.symm)⟩

/-! ## Section 2: Collector Provenance, Owned-Seed Full Wire Parse & `verify = 1` Unpacking (`A3`) -/

private theorem digestWordsEq_refl (a : DigestWords) : digestWordsEq a a = true := by
  cases a
  unfold digestWordsEq
  simp [Nat.beq_refl]

private theorem digestWordsEq_false_of_ne {a b : DigestWords} (hne : a ≠ b) :
    digestWordsEq a b = false := by
  cases h : digestWordsEq a b with
  | false => rfl
  | true => exact absurd (digestWordsEq_eq_true h) hne

/-! ### 2.1 `ConstTrie` and `AddrNatTrie` Lookup/Insert Lemmas -/

private theorem constBucketLookup_insert_mem (k k' : DigestWords) (v' : LoadedConst) :
    ∀ (es : ConstBucket) {v : LoadedConst},
      constBucketLookup k (constBucketInsert k' v' es) = some v →
      (k = k' ∧ v = v') ∨ constBucketLookup k es = some v
  | .nil, _, h => by
    unfold constBucketInsert constBucketLookup at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | .cons ek ev rest, _, h => by
    unfold constBucketInsert at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold constBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
      | false =>
        rw [h2] at h
        exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold constBucketLookup at h ⊢
      cases h2 : digestWordsEq ek k with
      | true => rw [h2] at h; exact Or.inr h
      | false => rw [h2] at h; exact constBucketLookup_insert_mem k k' v' rest h

private def constTrieDescendRem (rk : RadixKey) : Nat → ConstTrie → ConstTrie
  | 0, t => t
  | rem + 1, t =>
    match t with
    | .branch c0 c1 c2 c3 =>
      match radixKeyQuadAtRem rk rem with
      | .q0 => constTrieDescendRem rk rem c0
      | .q1 => constTrieDescendRem rk rem c1
      | .q2 => constTrieDescendRem rk rem c2
      | .q3 => constTrieDescendRem rk rem c3
    | _ => t

private theorem constTriePick_eq (c : Nat) (t : ConstTrie) :
    constTriePick c t =
      match t with
      | .branch c0 c1 c2 c3 =>
        match quadOfCrumb c with
        | .q0 => c0 | .q1 => c1 | .q2 => c2 | .q3 => c3
      | _ => t := by
  cases t with
  | empty | leaf _ _ | bucket _ => rfl
  | branch _ _ _ _ =>
    match c with
    | 0 | 1 | 2 | _ + 3 => rfl

private theorem constTrieDescendRem_nonBranch (rk : RadixKey) :
    ∀ (rem : Nat) (t : ConstTrie),
      (match t with | .branch .. => False | _ => True) →
      constTrieDescendRem rk rem t = t
  | 0, _, _ => rfl
  | _ + 1, .empty, _ | _ + 1, .leaf _ _, _ | _ + 1, .bucket _, _ => rfl
  | _ + 1, .branch .., h => False.elim h

private theorem constTriePick_step (rk : RadixKey) (rem c : Nat) (t : ConstTrie)
    (hc : radixKeyQuadAtRem rk rem = quadOfCrumb c) :
    constTrieDescendRem rk (rem + 1) t = constTrieDescendRem rk rem (constTriePick c t) := by
  cases t with
  | empty | leaf _ _ | bucket _ =>
    simp only [constTriePick, constTrieDescendRem]
    exact (constTrieDescendRem_nonBranch rk rem _ trivial).symm
  | branch c0 c1 c2 c3 =>
    simp only [constTrieDescendRem, hc, constTriePick_eq]
    cases quadOfCrumb c <;> rfl

private theorem constTrieLookupAux_eq_descendRem (k : DigestWords) (t : ConstTrie) :
    constTrieLookupAux k.w0 t = constTrieDescendRem (mkRadixKey k) 8 t := by
  rw [constTriePick_step _ 7 _ _ rfl,
      constTriePick_step _ 6 _ _ rfl,
      constTriePick_step _ 5 _ _ rfl,
      constTriePick_step _ 4 _ _ rfl]
  unfold constTrieLookupAux
  dsimp only
  cases ht4 : constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c3
      (constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c2
        (constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c1
          (constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c0 t))) with
  | empty | leaf _ _ | bucket _ =>
    exact (constTrieDescendRem_nonBranch _ 4 _ trivial).symm
  | branch a0 a1 a2 a3 =>
    rw [constTriePick_step _ 3 _ _ rfl,
        constTriePick_step _ 2 _ _ rfl,
        constTriePick_step _ 1 _ _ rfl,
        constTriePick_step _ 0 _ _ rfl]
    rfl

private theorem constTrieLookup_eq_descendRem (t : ConstTrie) (k : DigestWords) :
    constTrieLookup t k = constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) 8 t) k := by
  cases t with
  | empty => rfl
  | leaf _ _ => rfl
  | bucket _ => rfl
  | branch _ _ _ _ =>
    unfold constTrieLookup
    rw [constTrieLookupAux_eq_descendRem]

private theorem constTrieSplitLeaf_mem
    (k k' ek : DigestWords) (v' ev : LoadedConst) :
    ∀ (rem : Nat) {v : LoadedConst},
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieSplitLeaf (mkRadixKey k') (mkRadixKey ek) v' ev (.leaf k' v') (.leaf ek ev) rem)) k = some v →
      (k = k' ∧ v = v') ∨ constTrieLookupLeaf (.leaf ek ev) k = some v
  | 0, _, h => by
    simp only [constTrieSplitLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf, constBucketLookup] at h
    cases h1 : digestWordsEq k' k with
    | true => rw [h1] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true h1).symm, rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true => rw [h2] at h; cases h; exact Or.inr (by simp only [constTrieLookupLeaf, h2])
  | rem + 1, _, h => by
    unfold constTrieSplitLeaf at h; dsimp only at h
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases heq : radixKeyQuadAtRem (mkRadixKey ek) rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [hq', heq, constTrieDescendRem, hq] at h
    all_goals
      first
      | exact constTrieSplitLeaf_mem k k' ek v' ev rem h
      | (rw [constTrieDescendRem_nonBranch _ rem (.leaf ek ev) trivial] at h; exact Or.inr h)
      | (rw [constTrieDescendRem_nonBranch _ rem .empty trivial] at h; exact nomatch h)
      | (rw [constTrieDescendRem_nonBranch _ rem (.leaf k' v') trivial] at h;
         simp only [constTrieLookupLeaf] at h;
         cases h1 : digestWordsEq k' k with
         | false => rw [h1] at h; exact nomatch h
         | true => rw [h1] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true h1).symm, rfl⟩)

private theorem constTrieDescendRem_insertAux_mem
    (k k' : DigestWords) (v' : LoadedConst) :
    ∀ (rem : Nat) (t : ConstTrie) {v : LoadedConst},
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieInsertAux (mkRadixKey k') v' rem t)) k = some v →
      (k = k' ∧ v = v') ∨ constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem t) k = some v
  | 0, .empty, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf] at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | 0, .leaf ek ev, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem] at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; simp only [constTrieLookupLeaf] at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; simp only [constTrieLookupLeaf, constBucketLookup] at h
      cases h2 : digestWordsEq k' k with
      | true => rw [h2] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true h2).symm, rfl⟩
      | false =>
        rw [h2] at h; dsimp only at h
        cases h3 : digestWordsEq ek k with
        | false => rw [h3] at h; exact nomatch h
        | true => rw [h3] at h; cases h; exact Or.inr (by simp only [constTrieDescendRem, constTrieLookupLeaf, h3])
  | 0, .bucket es, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf] at h
    simp only [constTrieDescendRem, constTrieLookupLeaf]
    exact constBucketLookup_insert_mem k k' v' es h
  | 0, .branch _ _ _ _, _, h => Or.inr h
  | rem + 1, .empty, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey] at h
    rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf k' v') trivial] at h
    simp only [constTrieLookupLeaf] at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | rem + 1, .leaf ek ev, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey] at h
    cases h1 : digestWordsEq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek v') trivial] at h
      simp only [constTrieLookupLeaf] at h
      cases h2 : digestWordsEq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(digestWordsEq_eq_true h2).symm.trans (digestWordsEq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek ev) trivial]
      exact constTrieSplitLeaf_mem k k' ek v' ev (rem + 1) h
  | rem + 1, .bucket es, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey] at h
    rw [constTrieDescendRem_nonBranch _ (rem + 1) _ trivial] at h
    rw [constTrieDescendRem_nonBranch _ (rem + 1) _ trivial]
    simp only [constTrieLookupLeaf] at h ⊢
    exact constBucketLookup_insert_mem k k' v' es h
  | rem + 1, .branch c0 c1 c2 c3, _, h => by
    unfold constTrieInsertAux at h; dsimp only at h
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [hq', constTrieDescendRem, hq] at h ⊢
    all_goals
      first
      | exact constTrieDescendRem_insertAux_mem k k' v' rem _ h
      | exact Or.inr h

theorem constTrieLookup_insert_mem (t : ConstTrie) (k k' : DigestWords) (v' : LoadedConst)
    {v : LoadedConst}
    (h : constTrieLookup (constTrieInsert t k' v') k = some v) :
    (k = k' ∧ v = v') ∨ constTrieLookup t k = some v := by
  cases t with
  | empty =>
    unfold constTrieInsert constTrieLookup constTrieLookupLeaf at h; dsimp only at h
    cases heq : digestWordsEq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(digestWordsEq_eq_true heq).symm, rfl⟩
  | leaf ek ev =>
    rw [constTrieLookup_eq_descendRem] at h ⊢
    exact constTrieDescendRem_insertAux_mem k k' v' 8 (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [constTrieLookup_eq_descendRem] at h ⊢
    exact constTrieDescendRem_insertAux_mem k k' v' 8 (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [constTrieLookup_eq_descendRem] at h ⊢
    exact constTrieDescendRem_insertAux_mem k k' v' 8 (.bucket es) h

private def ConstTrieDepthLe (n : Nat) : ConstTrie → Prop
  | .empty => True
  | .leaf _ _ => True
  | .bucket _ => True
  | .branch c0 c1 c2 c3 =>
      match n with
      | 0 => False
      | m + 1 =>
          ConstTrieDepthLe m c0 ∧ ConstTrieDepthLe m c1 ∧ ConstTrieDepthLe m c2 ∧ ConstTrieDepthLe m c3

private theorem constTrieSplitLeaf_depthLe (rk erk : RadixKey) (v ev : LoadedConst)
    {leafNew leafOld : ConstTrie}
    (hNew : ∀ n, ConstTrieDepthLe n leafNew) (hOld : ∀ n, ConstTrieDepthLe n leafOld) :
    ∀ (rem : Nat), ConstTrieDepthLe rem (constTrieSplitLeaf rk erk v ev leafNew leafOld rem)
  | 0 => by
    unfold constTrieSplitLeaf
    cases rk with
    | dummy => exact hOld 0
    | mk _ _ _ _ _ _ _ =>
      cases erk with
      | dummy => exact hNew 0
      | mk _ _ _ _ _ _ _ => trivial
  | rem + 1 => by
    unfold constTrieSplitLeaf; dsimp only
    cases radixKeyQuadAtRem rk rem <;> cases radixKeyQuadAtRem erk rem <;>
      dsimp only [ConstTrieDepthLe] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | exact constTrieSplitLeaf_depthLe rk erk v ev hNew hOld rem
      | exact hNew rem
      | exact hOld rem
      | (cases rem <;> trivial)

private theorem constTrieInsertAux_depthLe (k : DigestWords) (v : LoadedConst) :
    ∀ (rem : Nat) (t : ConstTrie),
      ConstTrieDepthLe rem t → ConstTrieDepthLe rem (constTrieInsertAux (mkRadixKey k) v rem t)
  | 0, .empty, _ => trivial
  | 0, .leaf ek ev, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    cases digestWordsEq ek k <;> trivial
  | 0, .bucket _, _ => trivial
  | 0, .branch _ _ _ _, h => h
  | rem + 1, .empty, _ => trivial
  | rem + 1, .leaf ek ev, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    cases digestWordsEq ek k with
    | true => trivial
    | false =>
      exact constTrieSplitLeaf_depthLe (mkRadixKey k) (mkRadixKey ek) v ev
        (fun n => by cases n <;> trivial) (fun n => by cases n <;> trivial) (rem + 1)
  | rem + 1, .bucket _, _ => trivial
  | rem + 1, .branch c0 c1 c2 c3, ⟨h0, h1, h2, h3⟩ => by
    unfold constTrieInsertAux; dsimp only
    cases radixKeyQuadAtRem (mkRadixKey k) rem <;> dsimp only [ConstTrieDepthLe]
    · exact ⟨constTrieInsertAux_depthLe k v rem c0 h0, h1, h2, h3⟩
    · exact ⟨h0, constTrieInsertAux_depthLe k v rem c1 h1, h2, h3⟩
    · exact ⟨h0, h1, constTrieInsertAux_depthLe k v rem c2 h2, h3⟩
    · exact ⟨h0, h1, h2, constTrieInsertAux_depthLe k v rem c3 h3⟩

private theorem constTrieInsert_depthLe {t : ConstTrie} (hd : ConstTrieDepthLe 8 t)
    (k : DigestWords) (v : LoadedConst) :
    ConstTrieDepthLe 8 (constTrieInsert t k v) := by
  unfold constTrieInsert
  cases t with
  | empty => trivial
  | leaf _ _ | branch _ _ _ _ | bucket _ =>
    exact constTrieInsertAux_depthLe k v 8 _ hd

private theorem constBucketLookup_insert_self (k : DigestWords) (v : LoadedConst) :
    ∀ (es : ConstBucket), constBucketLookup k (constBucketInsert k v es) = some v
  | .nil => by unfold constBucketInsert constBucketLookup; rw [digestWordsEq_refl]
  | .cons ek ev rest => by
    unfold constBucketInsert
    cases h : digestWordsEq ek k with
    | true => unfold constBucketLookup; rw [h]
    | false => unfold constBucketLookup; rw [h]; exact constBucketLookup_insert_self k v rest

private theorem constBucketLookup_insert_ne {k k' : DigestWords} (hne : k ≠ k') (v : LoadedConst) :
    ∀ (es : ConstBucket),
      constBucketLookup k (constBucketInsert k' v es) = constBucketLookup k es
  | .nil => by
    unfold constBucketInsert constBucketLookup
    rw [digestWordsEq_false_of_ne hne.symm]
    rfl
  | .cons ek ev rest => by
    unfold constBucketInsert
    cases h1 : digestWordsEq ek k' with
    | true =>
      have hek : ek = k' := digestWordsEq_eq_true h1
      subst hek
      unfold constBucketLookup
      rw [digestWordsEq_false_of_ne hne.symm]
    | false =>
      unfold constBucketLookup
      cases h2 : digestWordsEq ek k with
      | true => rfl
      | false => exact constBucketLookup_insert_ne hne v rest

private theorem constTrieSplitLeaf_self (k ek : DigestWords) (v ev : LoadedConst) :
    ∀ (rem : Nat),
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieSplitLeaf (mkRadixKey k) (mkRadixKey ek) v ev (.leaf k v) (.leaf ek ev) rem)) k = some v
  | 0 => by
    simp only [constTrieSplitLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf, constBucketLookup,
      digestWordsEq_refl]
  | rem + 1 => by
    unfold constTrieSplitLeaf; dsimp only
    cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      cases heq : radixKeyQuadAtRem (mkRadixKey ek) rem <;>
      simp only [constTrieDescendRem, hq]
    all_goals
      first
      | exact constTrieSplitLeaf_self k ek v ev rem
      | (rw [constTrieDescendRem_nonBranch _ rem (.leaf k v) trivial];
         simp only [constTrieLookupLeaf, digestWordsEq_refl])

private theorem constTrieSplitLeaf_ne {k k' : DigestWords} (hne : k ≠ k') (ek : DigestWords)
    (v ev : LoadedConst) :
    ∀ (rem : Nat),
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieSplitLeaf (mkRadixKey k') (mkRadixKey ek) v ev (.leaf k' v) (.leaf ek ev) rem)) k =
      constTrieLookupLeaf (.leaf ek ev) k
  | 0 => by
    simp only [constTrieSplitLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf, constBucketLookup]
    rw [digestWordsEq_false_of_ne hne.symm]
  | rem + 1 => by
    unfold constTrieSplitLeaf; dsimp only
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases heq : radixKeyQuadAtRem (mkRadixKey ek) rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [constTrieDescendRem, hq]
    all_goals
      first
      | exact constTrieSplitLeaf_ne hne ek v ev rem
      | (rw [constTrieDescendRem_nonBranch _ rem (.leaf ek ev) trivial])
      | (first
         | rw [constTrieDescendRem_nonBranch _ rem .empty trivial]
         | rw [constTrieDescendRem_nonBranch _ rem (.leaf k' v) trivial];
         simp only [constTrieLookupLeaf];
         try rw [digestWordsEq_false_of_ne hne.symm];
         cases hekk : digestWordsEq ek k with
         | false => rfl
         | true =>
           have hEq : ek = k := digestWordsEq_eq_true hekk
           subst hEq; rw [hq] at heq; cases heq)

private theorem constTrieDescendRem_insertAux_self (k : DigestWords) (v : LoadedConst) :
    ∀ (rem : Nat) (t : ConstTrie),
      ConstTrieDepthLe rem t →
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieInsertAux (mkRadixKey k) v rem t)) k = some v
  | 0, .empty, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf,
      digestWordsEq_refl]
  | 0, .leaf ek ev, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem]
    cases h1 : digestWordsEq ek k with
    | true => simp only [constTrieLookupLeaf, h1]
    | false => simp only [constTrieLookupLeaf, constBucketLookup, digestWordsEq_refl]
  | 0, .bucket es, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf]
    exact constBucketLookup_insert_self k v es
  | 0, .branch _ _ _ _, h => False.elim h
  | rem + 1, .empty, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf k v) trivial]
    simp only [constTrieLookupLeaf, digestWordsEq_refl]
  | rem + 1, .leaf ek ev, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    cases h1 : digestWordsEq ek k with
    | true =>
      rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek v) trivial]
      simp only [constTrieLookupLeaf, h1]
    | false =>
      exact constTrieSplitLeaf_self k ek v ev (rem + 1)
  | rem + 1, .bucket es, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    rw [constTrieDescendRem_nonBranch _ (rem + 1) _ trivial]
    simp only [constTrieLookupLeaf]
    exact constBucketLookup_insert_self k v es
  | rem + 1, .branch c0 c1 c2 c3, ⟨h0, h1, h2, h3⟩ => by
    unfold constTrieInsertAux; dsimp only
    cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;> simp only [constTrieDescendRem, hq]
    · exact constTrieDescendRem_insertAux_self k v rem c0 h0
    · exact constTrieDescendRem_insertAux_self k v rem c1 h1
    · exact constTrieDescendRem_insertAux_self k v rem c2 h2
    · exact constTrieDescendRem_insertAux_self k v rem c3 h3

private theorem constTrieDescendRem_insertAux_ne {k k' : DigestWords} (hne : k ≠ k')
    (v : LoadedConst) :
    ∀ (rem : Nat) (t : ConstTrie),
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieInsertAux (mkRadixKey k') v rem t)) k =
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem t) k
  | 0, .empty => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf]
    rw [digestWordsEq_false_of_ne hne.symm]
  | 0, .leaf ek ev => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem]
    cases h1 : digestWordsEq ek k' with
    | true =>
      have hek : ek = k' := digestWordsEq_eq_true h1
      subst hek
      simp only [constTrieLookupLeaf, digestWordsEq_false_of_ne hne.symm]
    | false =>
      simp only [constTrieLookupLeaf, constBucketLookup, digestWordsEq_false_of_ne hne.symm]
  | 0, .bucket es => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf]
    exact constBucketLookup_insert_ne hne v es
  | 0, .branch _ _ _ _ => rfl
  | rem + 1, .empty => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf k' v) trivial]
    rw [constTrieDescendRem_nonBranch _ (rem + 1) .empty trivial]
    simp only [constTrieLookupLeaf, digestWordsEq_false_of_ne hne.symm]
  | rem + 1, .leaf ek ev => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek ev) trivial]
    cases h1 : digestWordsEq ek k' with
    | true =>
      have hek : ek = k' := digestWordsEq_eq_true h1
      subst hek
      rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek v) trivial]
      simp only [constTrieLookupLeaf, digestWordsEq_false_of_ne hne.symm]
    | false =>
      exact constTrieSplitLeaf_ne hne ek v ev (rem + 1)
  | rem + 1, .bucket es => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    rw [constTrieDescendRem_nonBranch _ (rem + 1) _ trivial]
    rw [constTrieDescendRem_nonBranch _ (rem + 1) _ trivial]
    simp only [constTrieLookupLeaf]
    exact constBucketLookup_insert_ne hne v es
  | rem + 1, .branch c0 c1 c2 c3 => by
    unfold constTrieInsertAux; dsimp only
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [constTrieDescendRem, hq]
    all_goals exact constTrieDescendRem_insertAux_ne hne v rem _

private theorem constTrieLookup_insert_self {t : ConstTrie} (hd : ConstTrieDepthLe 8 t)
    (k : DigestWords) (v : LoadedConst) :
    constTrieLookup (constTrieInsert t k v) k = some v := by
  unfold constTrieInsert
  cases t with
  | empty => dsimp only; unfold constTrieLookup constTrieLookupLeaf; dsimp only; rw [digestWordsEq_refl]
  | leaf ek ev =>
    rw [constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_self k v 8 (.leaf ek ev) hd
  | branch c0 c1 c2 c3 =>
    rw [constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_self k v 8 (.branch c0 c1 c2 c3) hd
  | bucket es =>
    rw [constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_self k v 8 (.bucket es) hd

private theorem constTrieLookup_insert_ne (t : ConstTrie) {k k' : DigestWords} (hne : k ≠ k')
    (v : LoadedConst) :
    constTrieLookup (constTrieInsert t k' v) k = constTrieLookup t k := by
  unfold constTrieInsert
  cases t with
  | empty =>
    dsimp only; unfold constTrieLookup constTrieLookupLeaf; dsimp only
    rw [digestWordsEq_false_of_ne hne.symm]
  | leaf ek ev =>
    rw [constTrieLookup_eq_descendRem, constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_ne hne v 8 (.leaf ek ev)
  | branch c0 c1 c2 c3 =>
    rw [constTrieLookup_eq_descendRem, constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_ne hne v 8 (.branch c0 c1 c2 c3)
  | bucket es =>
    rw [constTrieLookup_eq_descendRem, constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_ne hne v 8 (.bucket es)

/-- Depth invariant for `AddrNatTrie` (always ≤ 8 for any trie built from `.empty` via
`addrSetInsert`), ensuring `addrNatInsert` never hits the `rem = 0, .branch` no-op arm. -/
private def AddrTrieDepthLe (n : Nat) : AddrNatTrie → Prop
  | .empty => True
  | .leaf _ _ => True
  | .bucket _ => True
  | .branch c0 c1 c2 c3 =>
      match n with
      | 0 => False
      | m + 1 =>
          AddrTrieDepthLe m c0 ∧ AddrTrieDepthLe m c1 ∧ AddrTrieDepthLe m c2 ∧ AddrTrieDepthLe m c3

private theorem addrNatSplitLeaf_depthLe (rk erk : RadixKey) (v ev : Nat)
    {leafNew leafOld : AddrNatTrie}
    (hNew : ∀ n, AddrTrieDepthLe n leafNew) (hOld : ∀ n, AddrTrieDepthLe n leafOld) :
    ∀ (rem : Nat), AddrTrieDepthLe rem (addrNatSplitLeaf rk erk v ev leafNew leafOld rem)
  | 0 => by
    unfold addrNatSplitLeaf
    cases rk with
    | dummy => exact hOld 0
    | mk _ _ _ _ _ _ _ =>
      cases erk with
      | dummy => exact hNew 0
      | mk _ _ _ _ _ _ _ => trivial
  | rem + 1 => by
    unfold addrNatSplitLeaf; dsimp only
    cases radixKeyQuadAtRem rk rem <;> cases radixKeyQuadAtRem erk rem <;>
      dsimp only [AddrTrieDepthLe] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | exact addrNatSplitLeaf_depthLe rk erk v ev hNew hOld rem
      | exact hNew rem
      | exact hOld rem
      | (cases rem <;> trivial)

private theorem addrNatInsertAux_depthLe (k : DigestWords) (v : Nat) :
    ∀ (rem : Nat) (t : AddrNatTrie),
      AddrTrieDepthLe rem t → AddrTrieDepthLe rem (addrNatInsertAux (mkRadixKey k) v rem t)
  | 0, .empty, _ => trivial
  | 0, .leaf ek ev, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    cases digestWordsEq ek k <;> trivial
  | 0, .bucket _, _ => trivial
  | 0, .branch _ _ _ _, h => h
  | rem + 1, .empty, _ => trivial
  | rem + 1, .leaf ek ev, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    cases digestWordsEq ek k with
    | true => trivial
    | false =>
      exact addrNatSplitLeaf_depthLe (mkRadixKey k) (mkRadixKey ek) v ev
        (fun n => by cases n <;> trivial) (fun n => by cases n <;> trivial) (rem + 1)
  | rem + 1, .bucket _, _ => trivial
  | rem + 1, .branch c0 c1 c2 c3, ⟨h0, h1, h2, h3⟩ => by
    unfold addrNatInsertAux; dsimp only
    cases radixKeyQuadAtRem (mkRadixKey k) rem <;> dsimp only [AddrTrieDepthLe]
    · exact ⟨addrNatInsertAux_depthLe k v rem c0 h0, h1, h2, h3⟩
    · exact ⟨h0, addrNatInsertAux_depthLe k v rem c1 h1, h2, h3⟩
    · exact ⟨h0, h1, addrNatInsertAux_depthLe k v rem c2 h2, h3⟩
    · exact ⟨h0, h1, h2, addrNatInsertAux_depthLe k v rem c3 h3⟩

private theorem addrSetInsert_depthLe {t : AddrNatTrie} (h : AddrTrieDepthLe 8 t) (k : DigestWords) :
    AddrTrieDepthLe 8 (addrSetInsert t k) := by
  unfold addrSetInsert addrNatInsert
  cases t with
  | empty => trivial
  | leaf _ _ | branch _ _ _ _ | bucket _ =>
    exact addrNatInsertAux_depthLe k 1 8 _ h

private theorem addrNatBucketLookup_insert_self (k : DigestWords) (v : Nat) :
    ∀ (es : AddrNatBucket), addrNatBucketLookup k (addrNatBucketInsert k v es) = v
  | .nil => by unfold addrNatBucketInsert addrNatBucketLookup; rw [digestWordsEq_refl]
  | .cons ek ev rest => by
    unfold addrNatBucketInsert
    cases h : digestWordsEq ek k with
    | true => unfold addrNatBucketLookup; rw [h]
    | false =>
      unfold addrNatBucketLookup; rw [h]
      exact addrNatBucketLookup_insert_self k v rest

private theorem addrNatBucketLookup_insert_ne {k k' : DigestWords} (hne : k ≠ k') (v : Nat) :
    ∀ (es : AddrNatBucket),
      addrNatBucketLookup k (addrNatBucketInsert k' v es) = addrNatBucketLookup k es
  | .nil => by
    unfold addrNatBucketInsert addrNatBucketLookup
    rw [digestWordsEq_false_of_ne hne.symm]
    rfl
  | .cons ek ev rest => by
    unfold addrNatBucketInsert
    cases h1 : digestWordsEq ek k' with
    | true =>
      have hek : ek = k' := digestWordsEq_eq_true h1
      subst hek
      unfold addrNatBucketLookup
      rw [digestWordsEq_false_of_ne hne.symm]
    | false =>
      unfold addrNatBucketLookup
      cases h2 : digestWordsEq ek k with
      | true => rfl
      | false => exact addrNatBucketLookup_insert_ne hne v rest

private def addrNatDescendRem (rk : RadixKey) : Nat → AddrNatTrie → AddrNatTrie
  | 0, t => t
  | rem + 1, t =>
    match t with
    | .branch c0 c1 c2 c3 =>
      match radixKeyQuadAtRem rk rem with
      | .q0 => addrNatDescendRem rk rem c0
      | .q1 => addrNatDescendRem rk rem c1
      | .q2 => addrNatDescendRem rk rem c2
      | .q3 => addrNatDescendRem rk rem c3
    | _ => t

private theorem addrNatPick_eq (c : Nat) (t : AddrNatTrie) :
    addrNatPick c t =
      match t with
      | .branch c0 c1 c2 c3 =>
        match quadOfCrumb c with
        | .q0 => c0 | .q1 => c1 | .q2 => c2 | .q3 => c3
      | _ => t := by
  cases t with
  | empty | leaf _ _ | bucket _ => rfl
  | branch _ _ _ _ =>
    match c with
    | 0 | 1 | 2 | _ + 3 => rfl

private theorem addrNatDescendRem_nonBranch (rk : RadixKey) :
    ∀ (rem : Nat) (t : AddrNatTrie),
      (match t with | .branch .. => False | _ => True) →
      addrNatDescendRem rk rem t = t
  | 0, _, _ => rfl
  | _ + 1, .empty, _ | _ + 1, .leaf _ _, _ | _ + 1, .bucket _, _ => rfl
  | _ + 1, .branch .., h => False.elim h

private theorem addrNatPick_step (rk : RadixKey) (rem c : Nat) (t : AddrNatTrie)
    (hc : radixKeyQuadAtRem rk rem = quadOfCrumb c) :
    addrNatDescendRem rk (rem + 1) t = addrNatDescendRem rk rem (addrNatPick c t) := by
  cases t with
  | empty | leaf _ _ | bucket _ =>
    simp only [addrNatPick, addrNatDescendRem]
    exact (addrNatDescendRem_nonBranch rk rem _ trivial).symm
  | branch c0 c1 c2 c3 =>
    simp only [addrNatDescendRem, hc, addrNatPick_eq]
    cases quadOfCrumb c <;> rfl

private theorem addrNatLookupAux_eq_descendRem (k : DigestWords) (t : AddrNatTrie) :
    addrNatLookupAux k.w0 t = addrNatDescendRem (mkRadixKey k) 8 t := by
  rw [addrNatPick_step _ 7 _ _ rfl,
      addrNatPick_step _ 6 _ _ rfl,
      addrNatPick_step _ 5 _ _ rfl,
      addrNatPick_step _ 4 _ _ rfl]
  unfold addrNatLookupAux
  dsimp only
  cases ht4 : addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c3
      (addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c2
        (addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c1
          (addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.w0)).c0 t))) with
  | empty | leaf _ _ | bucket _ =>
    exact (addrNatDescendRem_nonBranch _ 4 _ trivial).symm
  | branch a0 a1 a2 a3 =>
    rw [addrNatPick_step _ 3 _ _ rfl,
        addrNatPick_step _ 2 _ _ rfl,
        addrNatPick_step _ 1 _ _ rfl,
        addrNatPick_step _ 0 _ _ rfl]
    rfl

private theorem addrNatLookup_eq_descendRem (t : AddrNatTrie) (k : DigestWords) :
    addrNatLookup t k = addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) 8 t) k := by
  cases t with
  | empty => rfl
  | leaf _ _ => rfl
  | bucket _ => rfl
  | branch _ _ _ _ =>
    unfold addrNatLookup
    rw [addrNatLookupAux_eq_descendRem]

private theorem addrNatSplitLeaf_self (k ek : DigestWords) (v ev : Nat) :
    ∀ (rem : Nat),
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem
        (addrNatSplitLeaf (mkRadixKey k) (mkRadixKey ek) v ev (.leaf k v) (.leaf ek ev) rem)) k = v
  | 0 => by
    simp only [addrNatSplitLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf, addrNatBucketLookup,
      digestWordsEq_refl]
  | rem + 1 => by
    unfold addrNatSplitLeaf; dsimp only
    cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      cases heq : radixKeyQuadAtRem (mkRadixKey ek) rem <;>
      simp only [addrNatDescendRem, hq]
    all_goals
      first
      | exact addrNatSplitLeaf_self k ek v ev rem
      | (rw [addrNatDescendRem_nonBranch _ rem (.leaf k v) trivial];
         simp only [addrNatLookupLeaf, digestWordsEq_refl])

private theorem addrNatSplitLeaf_ne {k k' : DigestWords} (hne : k ≠ k') (ek : DigestWords)
    (v ev : Nat) :
    ∀ (rem : Nat),
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem
        (addrNatSplitLeaf (mkRadixKey k') (mkRadixKey ek) v ev (.leaf k' v) (.leaf ek ev) rem)) k =
      addrNatLookupLeaf (.leaf ek ev) k
  | 0 => by
    simp only [addrNatSplitLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf, addrNatBucketLookup]
    rw [digestWordsEq_false_of_ne hne.symm]
  | rem + 1 => by
    unfold addrNatSplitLeaf; dsimp only
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases heq : radixKeyQuadAtRem (mkRadixKey ek) rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [addrNatDescendRem, hq]
    all_goals
      first
      | exact addrNatSplitLeaf_ne hne ek v ev rem
      | (rw [addrNatDescendRem_nonBranch _ rem (.leaf ek ev) trivial])
      | (first
         | rw [addrNatDescendRem_nonBranch _ rem .empty trivial]
         | rw [addrNatDescendRem_nonBranch _ rem (.leaf k' v) trivial];
         simp only [addrNatLookupLeaf];
         try rw [digestWordsEq_false_of_ne hne.symm];
         cases hekk : digestWordsEq ek k with
         | false => rfl
         | true =>
           have hEq : ek = k := digestWordsEq_eq_true hekk
           subst hEq; rw [hq] at heq; cases heq)

private theorem addrNatDescendRem_insertAux_self (k : DigestWords) (v : Nat) :
    ∀ (rem : Nat) (t : AddrNatTrie),
      AddrTrieDepthLe rem t →
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem
        (addrNatInsertAux (mkRadixKey k) v rem t)) k = v
  | 0, .empty, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf,
      digestWordsEq_refl]
  | 0, .leaf ek ev, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem]
    cases h1 : digestWordsEq ek k with
    | true => simp only [addrNatLookupLeaf, h1]
    | false => simp only [addrNatLookupLeaf, addrNatBucketLookup, digestWordsEq_refl]
  | 0, .bucket es, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf]
    exact addrNatBucketLookup_insert_self k v es
  | 0, .branch _ _ _ _, h => False.elim h
  | rem + 1, .empty, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf k v) trivial]
    simp only [addrNatLookupLeaf, digestWordsEq_refl]
  | rem + 1, .leaf ek ev, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    cases h1 : digestWordsEq ek k with
    | true =>
      rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf ek v) trivial]
      simp only [addrNatLookupLeaf, h1]
    | false =>
      exact addrNatSplitLeaf_self k ek v ev (rem + 1)
  | rem + 1, .bucket es, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    rw [addrNatDescendRem_nonBranch _ (rem + 1) _ trivial]
    simp only [addrNatLookupLeaf]
    exact addrNatBucketLookup_insert_self k v es
  | rem + 1, .branch c0 c1 c2 c3, ⟨h0, h1, h2, h3⟩ => by
    unfold addrNatInsertAux; dsimp only
    cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;> simp only [addrNatDescendRem, hq]
    · exact addrNatDescendRem_insertAux_self k v rem c0 h0
    · exact addrNatDescendRem_insertAux_self k v rem c1 h1
    · exact addrNatDescendRem_insertAux_self k v rem c2 h2
    · exact addrNatDescendRem_insertAux_self k v rem c3 h3

private theorem addrNatDescendRem_insertAux_ne {k k' : DigestWords} (hne : k ≠ k') (v : Nat) :
    ∀ (rem : Nat) (t : AddrNatTrie),
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem
        (addrNatInsertAux (mkRadixKey k') v rem t)) k =
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem t) k
  | 0, .empty => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf]
    rw [digestWordsEq_false_of_ne hne.symm]
  | 0, .leaf ek ev => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem]
    cases h1 : digestWordsEq ek k' with
    | true =>
      have hek : ek = k' := digestWordsEq_eq_true h1
      subst hek
      simp only [addrNatLookupLeaf, digestWordsEq_false_of_ne hne.symm]
    | false =>
      simp only [addrNatLookupLeaf, addrNatBucketLookup, digestWordsEq_false_of_ne hne.symm]
  | 0, .bucket es => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf]
    exact addrNatBucketLookup_insert_ne hne v es
  | 0, .branch _ _ _ _ => rfl
  | rem + 1, .empty => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf k' v) trivial]
    rw [addrNatDescendRem_nonBranch _ (rem + 1) .empty trivial]
    simp only [addrNatLookupLeaf, digestWordsEq_false_of_ne hne.symm]
  | rem + 1, .leaf ek ev => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf ek ev) trivial]
    cases h1 : digestWordsEq ek k' with
    | true =>
      have hek : ek = k' := digestWordsEq_eq_true h1
      subst hek
      rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf ek v) trivial]
      simp only [addrNatLookupLeaf, digestWordsEq_false_of_ne hne.symm]
    | false =>
      exact addrNatSplitLeaf_ne hne ek v ev (rem + 1)
  | rem + 1, .bucket es => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    rw [addrNatDescendRem_nonBranch _ (rem + 1) _ trivial]
    rw [addrNatDescendRem_nonBranch _ (rem + 1) _ trivial]
    simp only [addrNatLookupLeaf]
    exact addrNatBucketLookup_insert_ne hne v es
  | rem + 1, .branch c0 c1 c2 c3 => by
    unfold addrNatInsertAux; dsimp only
    cases hq' : radixKeyQuadAtRem (mkRadixKey k') rem <;>
      cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      simp only [addrNatDescendRem, hq]
    all_goals exact addrNatDescendRem_insertAux_ne hne v rem _

private theorem addrSetContains_insert_self {t : AddrNatTrie} (hd : AddrTrieDepthLe 8 t)
    (k : DigestWords) :
    addrSetContains (addrSetInsert t k) k = true := by
  unfold addrSetContains addrSetInsert addrNatInsert
  cases t with
  | empty => dsimp only; unfold addrNatLookup addrNatLookupLeaf; dsimp only; rw [digestWordsEq_refl]; rfl
  | leaf ek ev =>
    rw [addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_self k 1 8 (.leaf ek ev) hd]
    rfl
  | branch c0 c1 c2 c3 =>
    rw [addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_self k 1 8 (.branch c0 c1 c2 c3) hd]
    rfl
  | bucket es =>
    rw [addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_self k 1 8 (.bucket es) hd]
    rfl

private theorem addrSetContains_insert_ne (t : AddrNatTrie) {k k' : DigestWords} (hne : k ≠ k') :
    addrSetContains (addrSetInsert t k') k = addrSetContains t k := by
  unfold addrSetContains addrSetInsert addrNatInsert
  cases t with
  | empty =>
    dsimp only; unfold addrNatLookup addrNatLookupLeaf; dsimp only
    rw [digestWordsEq_false_of_ne hne.symm]
  | leaf ek ev =>
    rw [addrNatLookup_eq_descendRem, addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_ne hne 1 8 (.leaf ek ev)]
  | branch c0 c1 c2 c3 =>
    rw [addrNatLookup_eq_descendRem, addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_ne hne 1 8 (.branch c0 c1 c2 c3)]
  | bucket es =>
    rw [addrNatLookup_eq_descendRem, addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_ne hne 1 8 (.bucket es)]

private theorem addrSetContains_insert_mono {t : AddrNatTrie} (hd : AddrTrieDepthLe 8 t)
    {k k' : DigestWords} (h : addrSetContains t k = true) :
    addrSetContains (addrSetInsert t k') k = true := by
  by_cases heq : k = k'
  · subst heq; exact addrSetContains_insert_self hd k
  · rw [addrSetContains_insert_ne t heq]; exact h

private theorem addrSetContains_insert_mem {t : AddrNatTrie} {k k' : DigestWords}
    (h : addrSetContains (addrSetInsert t k') k = true) :
    k = k' ∨ addrSetContains t k = true := by
  by_cases heq : k = k'
  · exact Or.inl heq
  · rw [addrSetContains_insert_ne t heq] at h
    exact Or.inr h

private theorem parseRoleEvItems_evSet_spec :
    ∀ (n : Nat) (evSet : AddrNatTrie) (s : ByteList),
      AddrTrieDepthLe 8 evSet →
      (parseRoleEvItems evSet n s).ok = true →
      AddrTrieDepthLe 8 (parseRoleEvItems evSet n s).evSet ∧
      ∀ addr, addrSetContains (parseRoleEvItems evSet n s).evSet addr =
        (evItemsContainAddr addr (parseRoleEvItems evSet n s).vals || addrSetContains evSet addr)
  | 0, evSet, s, hd, _ => by
    refine ⟨hd, fun addr => ?_⟩
    simp [parseRoleEvItems, evItemsContainAddr]
  | n + 1, evSet, s, hd, hok => by
    unfold parseRoleEvItems at hok ⊢
    dsimp only at hok ⊢
    cases hTagOk : (parseU8 s).ok with
    | false => rw [hTagOk] at hok; cases hok
    | true =>
      rw [hTagOk] at hok; dsimp only at hok ⊢
      rcases hTagV : (parseU8 s).val with _ | _ | _
      · rw [hTagV] at hok
        cases hRestOk : (parseRoleEvItems evSet n (parseU8 s).rest).ok with
        | false => rw [hRestOk] at hok; cases hok
        | true =>
          rw [hRestOk] at hok; dsimp only at hok ⊢
          obtain ⟨hd', heq⟩ := parseRoleEvItems_evSet_spec n evSet (parseU8 s).rest hd hRestOk
          exact ⟨hd', fun addr => by simpa [evItemsContainAddr] using heq addr⟩
      · rw [hTagV] at hok; simp only [Nat.zero_add] at hok ⊢
        cases hAOk : (parseAddrWords (parseU8 s).rest).ok with
        | false => rw [hAOk] at hok; cases hok
        | true =>
          rw [hAOk] at hok; dsimp only at hok ⊢
          cases hRestOk : (parseRoleEvItems (addrSetInsert evSet (parseAddrWords (parseU8 s).rest).addr) n
              (parseAddrWords (parseU8 s).rest).rest).ok with
          | false => rw [hRestOk] at hok; cases hok
          | true =>
            rw [hRestOk] at hok; dsimp only at hok ⊢
            have hd1 : AddrTrieDepthLe 8 (addrSetInsert evSet (parseAddrWords (parseU8 s).rest).addr) :=
              addrSetInsert_depthLe hd (parseAddrWords (parseU8 s).rest).addr
            obtain ⟨hd', heq⟩ := parseRoleEvItems_evSet_spec n
              (addrSetInsert evSet (parseAddrWords (parseU8 s).rest).addr)
              (parseAddrWords (parseU8 s).rest).rest hd1 hRestOk
            refine ⟨hd', fun addr => ?_⟩
            rw [heq addr]
            dsimp only [evItemsContainAddr]
            cases hdeq : digestWordsEq addr (parseAddrWords (parseU8 s).rest).addr with
            | true =>
              have hEqA : addr = (parseAddrWords (parseU8 s).rest).addr := digestWordsEq_eq_true hdeq
              rw [hEqA]
              simp [addrSetContains_insert_self hd]
            | false =>
              have hNeA : addr ≠ (parseAddrWords (parseU8 s).rest).addr := fun h => by
                rw [h, digestWordsEq_refl] at hdeq; cases hdeq
              simp [addrSetContains_insert_ne evSet hNeA]
      · rw [hTagV] at hok; cases hok

private theorem parseRoleEvEntries_evSet_spec :
    ∀ (n : Nat) (evSet : AddrNatTrie) (s : ByteList),
      AddrTrieDepthLe 8 evSet →
      (parseRoleEvEntries evSet n s).ok = true →
      AddrTrieDepthLe 8 (parseRoleEvEntries evSet n s).evSet ∧
      ∀ addr, addrSetContains (parseRoleEvEntries evSet n s).evSet addr =
        (evEntriesContainAddr addr (parseRoleEvEntries evSet n s).vals || addrSetContains evSet addr)
  | 0, evSet, s, hd, _ => by
    refine ⟨hd, fun addr => ?_⟩
    simp [parseRoleEvEntries, evEntriesContainAddr]
  | n + 1, evSet, s, hd, hok => by
    unfold parseRoleEvEntries at hok ⊢
    dsimp only at hok ⊢
    cases hR : ((parseU8 s).ok && Nat.blt (parseU8 s).val 108) with
    | false => rw [hR] at hok; cases hok
    | true =>
      rw [hR] at hok; dsimp only at hok ⊢
      cases hK : (parseU8 (parseU8 s).rest).ok with
      | false => rw [hK] at hok; cases hok
      | true =>
        rw [hK] at hok; dsimp only at hok ⊢
        cases hIOk : (parseRoleEvItems evSet (parseU8 (parseU8 s).rest).val
            (parseU8 (parseU8 s).rest).rest).ok with
        | false => rw [hIOk] at hok; cases hok
        | true =>
          rw [hIOk] at hok; dsimp only at hok ⊢
          obtain ⟨hd1, heq1⟩ := parseRoleEvItems_evSet_spec _ evSet _ hd hIOk
          cases hROk : (parseRoleEvEntries
              (parseRoleEvItems evSet (parseU8 (parseU8 s).rest).val (parseU8 (parseU8 s).rest).rest).evSet
              n
              (parseRoleEvItems evSet (parseU8 (parseU8 s).rest).val (parseU8 (parseU8 s).rest).rest).rest).ok with
          | false => rw [hROk] at hok; cases hok
          | true =>
            rw [hROk] at hok; dsimp only at hok ⊢
            obtain ⟨hd2, heq2⟩ := parseRoleEvEntries_evSet_spec n _ _ hd1 hROk
            refine ⟨hd2, fun addr => ?_⟩
            rw [heq2 addr, heq1 addr]
            dsimp only [evEntriesContainAddr]
            cases evItemsContainAddr addr
                (parseRoleEvItems evSet (parseU8 (parseU8 s).rest).val (parseU8 (parseU8 s).rest).rest).vals <;>
              cases evEntriesContainAddr addr
                (parseRoleEvEntries
                  (parseRoleEvItems evSet (parseU8 (parseU8 s).rest).val (parseU8 (parseU8 s).rest).rest).evSet
                  n
                  (parseRoleEvItems evSet (parseU8 (parseU8 s).rest).val (parseU8 (parseU8 s).rest).rest).rest).vals <;>
              cases addrSetContains evSet addr <;> rfl

/-- Exact equivalence between O(1) `isEvProofAddr rt addr` (`rt.evProofSet` `AddrNatTrie` lookup)
and the O(N) list scan `evEntriesContainAddr addr rt.evidence` for every parsed `WRoleTable`. -/
theorem parseWRoleTableExact_isEvProofAddr_eq {raw : ByteList} {rt : WRoleTable}
    (hp : parseWRoleTableExact raw = some rt) (addr : DigestWords) :
    isEvProofAddr rt addr = evEntriesContainAddr addr rt.evidence := by
  unfold parseWRoleTableExact at hp
  cases raw with
  | nil => exact nomatch hp
  | cons b0 r0 =>
    cases r0 with
    | nil => exact nomatch hp
    | cons b1 r1 =>
      cases r1 with
      | nil => exact nomatch hp
      | cons ver r2 =>
        cases r2 with
        | nil => exact nomatch hp
        | cons n rest0 =>
          dsimp only at hp
          cases hMag : (Nat.beq b0 0xE8 && Nat.beq b1 0x03) with
          | false => rw [hMag] at hp; exact nomatch hp
          | true =>
            rw [hMag] at hp; dsimp only at hp
            cases hBok : (parseRoleBindings n rest0).ok with
            | false => rw [hBok] at hp; exact nomatch hp
            | true =>
              rw [hBok] at hp; dsimp only at hp
              cases hRest : (parseRoleBindings n rest0).rest with
              | nil => rw [hRest] at hp; exact nomatch hp
              | cons m rest1 =>
                rw [hRest] at hp; dsimp only at hp
                cases hEvOk : (parseRoleEvEntries .empty m rest1).ok with
                | false => rw [hEvOk] at hp; exact nomatch hp
                | true =>
                  rw [hEvOk] at hp; dsimp only at hp
                  cases hEvRest : (parseRoleEvEntries .empty m rest1).rest with
                  | cons _ _ => rw [hEvRest] at hp; exact nomatch hp
                  | nil =>
                    rw [hEvRest] at hp; dsimp only at hp
                    cases hAsc : (strictAscBindings 0 (parseRoleBindings n rest0).vals &&
                        strictAscEvEntries 0 (parseRoleEvEntries .empty m rest1).vals) with
                    | false => rw [hAsc] at hp; exact nomatch hp
                    | true =>
                      rw [hAsc] at hp; dsimp only at hp
                      cases hp
                      have hspec := (parseRoleEvEntries_evSet_spec m .empty rest1 trivial hEvOk).2 addr
                      have hempty : addrSetContains .empty addr = false := rfl
                      unfold isEvProofAddr
                      simpa [hempty] using hspec

/-! ### 2.2 Parameterized Collector Constant-Authentication Provenance (`A3`) -/

/-- Parameterized `ConstTrie` provenance: every `(addr, lc)` stored in `consts` came from an
authenticated `s.readConst addr = some raw` decoded by either full `parseWConstantWithRefs`, OR
(only when `P addr` holds) `parseWConstantAssumedWithRefs`. -/
def ConstTrieAuthPred (s : Store) (P : DigestWords → Prop) (consts : ConstTrie) : Prop :=
  ∀ addr lc, constTrieLookup consts addr = some lc →
    ∃ raw pc, s.readConst addr = some raw ∧ lc.c = pc.c ∧
      (parseWConstantWithRefs raw = some pc ∨
        (P addr ∧ parseWConstantAssumedWithRefs raw = some pc))

/-- Unconditional `ConstTrie` authentication provenance across all collector modes (`A3`). -/
abbrev ConstTrieAuthBoth (s : Store) (consts : ConstTrie) : Prop :=
  ConstTrieAuthPred s (fun _ => True) consts

theorem ConstTrieAuthPred.weaken {s : Store} {P Q : DigestWords → Prop} {consts : ConstTrie}
    (himp : ∀ a, P a → Q a) (h : ConstTrieAuthPred s P consts) :
    ConstTrieAuthPred s Q consts := by
  intro addr lc hlk
  obtain ⟨raw, pc, hrc, hc, hp⟩ := h addr lc hlk
  rcases hp with h1 | ⟨hP, h2⟩
  · exact ⟨raw, pc, hrc, hc, Or.inl h1⟩
  · exact ⟨raw, pc, hrc, hc, Or.inr ⟨himp addr hP, h2⟩⟩

/-- Whenever `parseWConstantAssumedWithRefs` returns a constant that is NOT a `.thm`/`.opaq`
definition (in particular any `.muts`, `.axio`, `.quot`, `.recr`, projection, or `.defn` with
`d.kind = .defn`), it delegated directly to `parseWConstantWithRefs`! -/
theorem parseWConstantAssumedWithRefs_of_not_thmOpaq {raw : ByteList} {pc : ParsedWConst}
    (h : parseWConstantAssumedWithRefs raw = some pc)
    (hNotTO : ∀ d, pc.c.info = .defn d → d.kind = .defn) :
    parseWConstantWithRefs raw = some pc := by
  unfold parseWConstantAssumedWithRefs at h
  dsimp only at h
  cases hhdr : ((parseTagN4 raw).ok && Nat.beq (parseTagN4 raw).hi32 0 &&
      Nat.beq (parseTagN4 raw).flag 13 && Nat.beq (parseTagN4 raw).lo32 0) with
  | false => rw [hhdr] at h; exact h
  | true =>
    rw [hhdr] at h; dsimp only at h
    cases hfl : (parseU8 (parseTagN4 raw).rest).ok with
    | false => rw [hfl] at h; exact nomatch h
    | true =>
      rw [hfl] at h; dsimp only at h
      cases hok : (Nat.ble (splitQuad (splitTag4 (parseU8 (parseTagN4 raw).rest).val).r).q 2 &&
          Nat.ble (quadVal (splitQuad (splitTag4 (parseU8 (parseTagN4 raw).rest).val).r).r) 2 &&
          validDefAssertsCode (splitTag4 (parseU8 (parseTagN4 raw).rest).val).q) with
      | false => rw [hok] at h; exact nomatch h
      | true =>
        rw [hok] at h; dsimp only at h
        cases hkc : (splitQuad (splitTag4 (parseU8 (parseTagN4 raw).rest).val).r).q with
        | zero => rw [hkc] at h; exact h
        | succ k =>
          rw [hkc] at h
          cases k with
          | zero =>
            repeat (first
              | contradiction
              | (have hEq := Option.some.inj h; rw [← hEq] at hNotTO; exact nomatch (hNotTO _ rfl))
              | split at h)
          | succ _ =>
            repeat (first
              | contradiction
              | (have hEq := Option.some.inj h; rw [← hEq] at hNotTO; exact nomatch (hNotTO _ rfl))
              | split at h)

theorem parseWConstantAssumedWithRefs_of_muts {raw : ByteList} {pc : ParsedWConst}
    {ms : List WMutConst}
    (h : parseWConstantAssumedWithRefs raw = some pc)
    (hmuts : pc.c.info = .muts ms) :
    parseWConstantWithRefs raw = some pc :=
  parseWConstantAssumedWithRefs_of_not_thmOpaq h (fun _ hd => by rw [hmuts] at hd; exact nomatch hd)

private theorem constTrieAuthPred_recordLoadedConst {s : Store} {P : DigestWords → Prop}
    {st : LoadedEnv} {lc : LoadedConst}
    (hauth : ConstTrieAuthPred s P st.consts)
    (hlc : ∃ raw pc, s.readConst lc.addr = some raw ∧ lc.c = pc.c ∧
      (parseWConstantWithRefs raw = some pc ∨ (P lc.addr ∧ parseWConstantAssumedWithRefs raw = some pc))) :
    ConstTrieAuthPred s P (recordLoadedConst lc st).consts := by
  unfold recordLoadedConst
  cases hcur : constTrieLookup st.consts lc.addr with
  | some _ => exact hauth
  | none =>
    intro addr lc' hlk
    rcases constTrieLookup_insert_mem st.consts addr lc.addr lc hlk with ⟨rfl, rfl⟩ | hOld
    · exact hlc
    · exact hauth addr lc' hOld

private theorem recordLoadedConst_order_eq (lc : LoadedConst) (st : LoadedEnv) :
    (recordLoadedConst lc st).order = st.order ∧
    (recordLoadedConst lc st).orderSet = st.orderSet ∧
    (recordLoadedConst lc st).assumedSet = st.assumedSet := by
  unfold recordLoadedConst
  cases constTrieLookup st.consts lc.addr <;> exact ⟨rfl, rfl, rfl⟩

private theorem recordLoadedConst_depthLe (lc : LoadedConst) {st : LoadedEnv}
    (hd : ConstTrieDepthLe 8 st.consts) :
    ConstTrieDepthLe 8 (recordLoadedConst lc st).consts := by
  unfold recordLoadedConst
  cases constTrieLookup st.consts lc.addr with
  | some _ => exact hd
  | none => exact constTrieInsert_depthLe hd lc.addr lc

private theorem recordLoadedConst_lookup_mono (lc : LoadedConst) {st : LoadedEnv}
    {a : DigestWords} (h : (constTrieLookup st.consts a).isSome = true) :
    (constTrieLookup (recordLoadedConst lc st).consts a).isSome = true := by
  unfold recordLoadedConst
  cases hcur : constTrieLookup st.consts lc.addr with
  | some _ => exact h
  | none =>
    have hne : a ≠ lc.addr := fun heq => by subst heq; rw [hcur] at h; exact nomatch h
    rw [constTrieLookup_insert_ne st.consts hne lc]
    exact h

private theorem recordLoadedConst_lookup_self (lc : LoadedConst) {st : LoadedEnv}
    (hd : ConstTrieDepthLe 8 st.consts) :
    (constTrieLookup (recordLoadedConst lc st).consts lc.addr).isSome = true := by
  unfold recordLoadedConst
  cases hcur : constTrieLookup st.consts lc.addr with
  | some _ => rw [hcur]; rfl
  | none => rw [constTrieLookup_insert_self hd lc.addr lc]; rfl

/-- `target` is already loaded in `consts` AND parsed by full `parseWConstantWithRefs`, while
every other entry in `consts` is authenticated by `ConstTrieAuthBoth`. Once established, this
invariant is preserved by EVERY `recordLoadedConst` across ALL collector/promotion loops regardless
of how `asmSet` grows! -/
private def TargetPinnedFull (s : Store) (target : DigestWords) (consts : ConstTrie) : Prop :=
  ConstTrieAuthPred s (fun a => a ≠ target) consts ∧
  (constTrieLookup consts target).isSome = true

private theorem targetPinnedFull_recordLoadedConst {s : Store} {target : DigestWords}
    {st : LoadedEnv} {lc : LoadedConst}
    (hPin : TargetPinnedFull s target st.consts)
    (hSelfBoth : ∃ raw pc, s.readConst lc.addr = some raw ∧ lc.c = pc.c ∧
      (parseWConstantWithRefs raw = some pc ∨ (True ∧ parseWConstantAssumedWithRefs raw = some pc))) :
    TargetPinnedFull s target (recordLoadedConst lc st).consts := by
  unfold recordLoadedConst
  cases hcur : constTrieLookup st.consts lc.addr with
  | some _ => exact hPin
  | none =>
    have hne : lc.addr ≠ target := fun heq => by
      subst heq; have h2 := hPin.2; rw [hcur] at h2; exact nomatch h2
    refine ⟨fun addr lc' hlk => ?_, ?_⟩
    · rcases constTrieLookup_insert_mem st.consts addr lc.addr lc hlk with ⟨rfl, rfl⟩ | hOld
      · obtain ⟨raw, pc, hrc, hc, hp⟩ := hSelfBoth
        rcases hp with h1 | ⟨_, h2⟩
        · exact ⟨raw, pc, hrc, hc, Or.inl h1⟩
        · exact ⟨raw, pc, hrc, hc, Or.inr ⟨hne, h2⟩⟩
      · exact hPin.1 addr lc' hOld
    · rw [constTrieLookup_insert_ne st.consts hne.symm lc]
      exact hPin.2

private theorem targetPinnedFull_not_absent {s : Store} {target : DigestWords} {consts : ConstTrie}
    (hPin : TargetPinnedFull s target consts) :
    s.absent target = false := by
  cases hlk : constTrieLookup consts target with
  | none => have h2 := hPin.2; rw [hlk] at h2; exact nomatch h2
  | some lc =>
    obtain ⟨raw, _, hrc, _, _⟩ := hPin.1 target lc hlk
    unfold Store.absent
    rw [(readAuth_sound hrc).1]
    rfl

private theorem listAppendOwnedSetItem_mem (xs ys : List OwnedSetItem) (w : OwnedSetItem) :
    w ∈ listAppendOwnedSetItem xs ys ↔ w ∈ xs ∨ w ∈ ys := by
  induction xs with
  | nil => simp [listAppendOwnedSetItem]
  | cons _ rest ih => simp only [listAppendOwnedSetItem, List.mem_cons, ih, or_assoc]

private theorem mkOwnedSetItems_enter_mem (cs : Bool) {xs : List DigestWords} {a : DigestWords}
    (h : a ∈ xs) : OwnedSetItem.enter a cs ∈ mkOwnedSetItems cs xs := by
  induction xs with
  | nil => exact nomatch h
  | cons _ rest ih =>
    rcases List.mem_cons.mp h with rfl | hRest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hRest)

private theorem listAppendWorkItem_mem (xs ys : List WorkItem) (w : WorkItem) :
    w ∈ listAppendWorkItem xs ys ↔ w ∈ xs ∨ w ∈ ys := by
  induction xs with
  | nil => simp [listAppendWorkItem]
  | cons x rest ih => simp only [listAppendWorkItem, List.mem_cons, ih, or_assoc]

private theorem mkWorkItems_no_exit (enf : Bool) (xs : List DigestWords) (a : DigestWords) (b : Bool) :
    WorkItem.exit a b ∉ mkWorkItems enf xs := by
  induction xs with
  | nil => intro h; exact nomatch h
  | cons _ rest ih =>
    intro h
    rcases List.mem_cons.mp h with hEq | hRest
    · exact nomatch hEq
    · exact ih hRest

private theorem mkAssumedWorkItems_no_exit (xs : List DigestWords) (a : DigestWords) (b : Bool) :
    WorkItem.exit a b ∉ mkAssumedWorkItems xs := by
  induction xs with
  | nil => intro h; exact nomatch h
  | cons _ rest ih =>
    intro h
    rcases List.mem_cons.mp h with hEq | hRest
    · exact nomatch hEq
    · exact ih hRest

private theorem mkWorkItems_enter_mem (enf : Bool) {xs : List DigestWords} {a : DigestWords}
    (h : a ∈ xs) : WorkItem.enter a enf false ∈ mkWorkItems enf xs := by
  induction xs with
  | nil => exact nomatch h
  | cons _ rest ih =>
    rcases List.mem_cons.mp h with rfl | hRest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hRest)

private theorem listRevAppendDigestWords_mem (xs acc : List DigestWords) (a : DigestWords) :
    a ∈ listRevAppendDigestWords xs acc ↔ a ∈ xs ∨ a ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listRevAppendDigestWords]
  | cons x rest ih =>
    simp only [listRevAppendDigestWords, ih, List.mem_cons]
    tauto

private theorem listReverseDigestWords_mem (xs : List DigestWords) (a : DigestWords) :
    a ∈ listReverseDigestWords xs ↔ a ∈ xs := by
  unfold listReverseDigestWords
  rw [listRevAppendDigestWords_mem]
  simp

private theorem loadOneEvConstStore_authPred {s : Store} {rt : WRoleTable} {addr : DigestWords}
    {st : LoadedEnv} {P : DigestWords → Prop}
    (hP : ConstTrieAuthPred s P st.consts) :
    let r := loadOneEvConstStore s rt addr st
    ConstTrieAuthPred s P r.st.consts ∧
    r.st.order = st.order ∧ r.st.orderSet = st.orderSet ∧ r.st.assumedSet = st.assumedSet := by
  unfold loadOneEvConstStore
  dsimp only
  split
  · exact ⟨hP, rfl, rfl, rfl⟩
  · rename_i pc ac hload
    have hMainSelf : ac = true ∨ ∃ cBytes, s.readConst addr = some cBytes ∧ parseWConstantWithRefs cBytes = some pc := by
      cases hlk : constTrieLookup st.consts addr with
      | some _ => rw [hlk] at hload; cases hload; exact Or.inl rfl
      | none =>
        rw [hlk] at hload; dsimp only at hload
        cases hrc : s.readConst addr with
        | none => rw [hrc] at hload; exact nomatch hload
        | some cBytes =>
          rw [hrc] at hload; dsimp only at hload
          cases hp : parseWConstantWithRefs cBytes with
          | none => rw [hp] at hload; exact nomatch hload
          | some pc0 => rw [hp] at hload; cases hload; exact Or.inr ⟨cBytes, rfl, hp⟩
    cases wConstIsUnsafe pc.c with
    | true => exact ⟨hP, rfl, rfl, rfl⟩
    | false =>
      dsimp only
      cases resolveRefAddrsTree _ _ with
      | none => exact ⟨hP, rfl, rfl, rfl⟩
      | some _ =>
        dsimp only
        cases resolveRefAddrsTree _ _ with
        | none => exact ⟨hP, rfl, rfl, rfl⟩
        | some _ =>
          dsimp only
          cases loadBlobsStore s _ st.blobs with
          | none => exact ⟨hP, rfl, rfl, rfl⟩
          | some blobs' =>
            dsimp only
            cases ac
            · dsimp only
              rcases hMainSelf with htf | ⟨cBytes, hrc, hp⟩
              · exact nomatch htf
              · have hSt1 : ∀ (ht : Nat) (ur : WConstRefs) (re : Bool),
                    let st1 := recordLoadedConst
                      { addr := addr, c := pc.c, hintTag := ht,
                        usedRefs := ur, refsExact := re }
                      { st with blobs := blobs' }
                    ConstTrieAuthPred s P st1.consts ∧
                    st1.order = st.order ∧ st1.orderSet = st.orderSet ∧ st1.assumedSet = st.assumedSet := by
                  intro ht ur re
                  have hord := recordLoadedConst_order_eq
                    { addr := addr, c := pc.c, hintTag := ht,
                      usedRefs := ur, refsExact := re }
                    { st with blobs := blobs' }
                  exact ⟨constTrieAuthPred_recordLoadedConst hP ⟨cBytes, pc, hrc, rfl, Or.inl hp⟩,
                    hord.1, hord.2.1, hord.2.2⟩
                cases pc.c.info with
                | dPrj _ blk =>
                  dsimp only
                  split
                  · exact hSt1 _ _ _
                  · rename_i bpc blkCached hblk
                    have hBlkSelf : blkCached = true ∨
                        ∃ blkBytes, s.readConst blk = some blkBytes ∧ parseWConstantWithRefs blkBytes = some bpc := by
                      cases hlkB : constTrieLookup _ blk with
                      | some _ => rw [hlkB] at hblk; cases hblk; exact Or.inl rfl
                      | none =>
                        rw [hlkB] at hblk; dsimp only at hblk
                        cases hrcB : s.readConst blk with
                        | none => rw [hrcB] at hblk; exact nomatch hblk
                        | some blkBytes =>
                          rw [hrcB] at hblk; dsimp only at hblk
                          cases hpB : parseWConstantWithRefs blkBytes with
                          | none => rw [hpB] at hblk; exact nomatch hblk
                          | some bpc0 => rw [hpB] at hblk; cases hblk; exact Or.inr ⟨blkBytes, rfl, hpB⟩
                    cases wConstIsUnsafe bpc.c with
                    | true => exact hSt1 _ _ _
                    | false =>
                      dsimp only
                      cases resolveRefAddrsTree _ _ with
                      | none => exact hSt1 _ _ _
                      | some _ =>
                        dsimp only
                        cases resolveRefAddrsTree _ _ with
                        | none => exact hSt1 _ _ _
                        | some _ =>
                          dsimp only
                          cases loadBlobsStore s _ _ with
                          | none => exact hSt1 _ _ _
                          | some blobs2 =>
                            dsimp only
                            cases blkCached with
                            | true => dsimp only; exact hSt1 _ _ _
                            | false =>
                              dsimp only
                              rcases hBlkSelf with htf | ⟨blkBytes, hrcB, hpB⟩
                              · exact nomatch htf
                              · have hSt2 : ∀ (ht : Nat) (ur1 ur2 : WConstRefs) (re1 re2 : Bool),
                                    let st1 := recordLoadedConst
                                      { addr := addr, c := pc.c, hintTag := ht,
                                        usedRefs := ur1, refsExact := re1 }
                                      { st with blobs := blobs' }
                                    let st2 := recordLoadedConst
                                      { addr := blk, c := bpc.c, hintTag := 0,
                                        usedRefs := ur2, refsExact := re2 }
                                      { st1 with blobs := blobs2 }
                                    ConstTrieAuthPred s P st2.consts ∧
                                    st2.order = st.order ∧ st2.orderSet = st.orderSet ∧ st2.assumedSet = st.assumedSet := by
                                  intro ht ur1 ur2 re1 re2
                                  have h1 := hSt1 ht ur1 re1
                                  have hord2 := recordLoadedConst_order_eq
                                    { addr := blk, c := bpc.c, hintTag := 0,
                                      usedRefs := ur2, refsExact := re2 }
                                    { recordLoadedConst
                                        { addr := addr, c := pc.c, hintTag := ht,
                                          usedRefs := ur1, refsExact := re1 }
                                        { st with blobs := blobs' } with blobs := blobs2 }
                                  exact ⟨constTrieAuthPred_recordLoadedConst h1.1 ⟨blkBytes, bpc, hrcB, rfl, Or.inl hpB⟩,
                                    hord2.1.trans h1.2.1, hord2.2.1.trans h1.2.2.1, hord2.2.2.trans h1.2.2.2⟩
                                exact hSt2 _ _ _ _ _
                | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | muts _ =>
                  dsimp only
                  exact hSt1 _ _ _
            · dsimp only
              cases pc.c.info with
              | dPrj _ blk =>
                dsimp only
                split
                · exact ⟨hP, rfl, rfl, rfl⟩
                · rename_i bpc blkCached hblk
                  have hBlkSelf : blkCached = true ∨
                      ∃ blkBytes, s.readConst blk = some blkBytes ∧ parseWConstantWithRefs blkBytes = some bpc := by
                    cases hlkB : constTrieLookup st.consts blk with
                    | some _ => rw [hlkB] at hblk; cases hblk; exact Or.inl rfl
                    | none =>
                      rw [hlkB] at hblk; dsimp only at hblk
                      cases hrcB : s.readConst blk with
                      | none => rw [hrcB] at hblk; exact nomatch hblk
                      | some blkBytes =>
                        rw [hrcB] at hblk; dsimp only at hblk
                        cases hpB : parseWConstantWithRefs blkBytes with
                        | none => rw [hpB] at hblk; exact nomatch hblk
                        | some bpc0 => rw [hpB] at hblk; cases hblk; exact Or.inr ⟨blkBytes, rfl, hpB⟩
                  cases wConstIsUnsafe bpc.c with
                  | true => exact ⟨hP, rfl, rfl, rfl⟩
                  | false =>
                    dsimp only
                    cases resolveRefAddrsTree _ _ with
                    | none => exact ⟨hP, rfl, rfl, rfl⟩
                    | some _ =>
                      dsimp only
                      cases resolveRefAddrsTree _ _ with
                      | none => exact ⟨hP, rfl, rfl, rfl⟩
                      | some _ =>
                        dsimp only
                        cases loadBlobsStore s _ _ with
                        | none => exact ⟨hP, rfl, rfl, rfl⟩
                        | some blobs2 =>
                          dsimp only
                          cases blkCached with
                          | true => exact ⟨hP, rfl, rfl, rfl⟩
                          | false =>
                            dsimp only
                            rcases hBlkSelf with htf | ⟨blkBytes, hrcB, hpB⟩
                            · exact nomatch htf
                            · have hSt2 : ∀ (ur2 : WConstRefs) (re2 : Bool),
                                  let st2 := recordLoadedConst
                                    { addr := blk, c := bpc.c, hintTag := 0,
                                      usedRefs := ur2, refsExact := re2 }
                                    { st with blobs := blobs2 }
                                  ConstTrieAuthPred s P st2.consts ∧
                                  st2.order = st.order ∧ st2.orderSet = st.orderSet ∧ st2.assumedSet = st.assumedSet := by
                                intro ur2 re2
                                have hord2 := recordLoadedConst_order_eq
                                  { addr := blk, c := bpc.c, hintTag := 0,
                                    usedRefs := ur2, refsExact := re2 }
                                  { st with blobs := blobs2 }
                                exact ⟨constTrieAuthPred_recordLoadedConst hP ⟨blkBytes, bpc, hrcB, rfl, Or.inl hpB⟩,
                                  hord2.1, hord2.2.1, hord2.2.2⟩
                              exact hSt2 _ _
              | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | muts _ =>
                exact ⟨hP, rfl, rfl, rfl⟩

private theorem loadEvProofsStore_authPred {s : Store} {rt : WRoleTable} {P : DigestWords → Prop} :
    ∀ (ps : List DigestWords) (st : LoadedEnv),
      ConstTrieAuthPred s P st.consts →
      let r := loadEvProofsStore s rt ps st
      ConstTrieAuthPred s P r.st.consts ∧
      r.st.order = st.order ∧ r.st.orderSet = st.orderSet ∧ r.st.assumedSet = st.assumedSet
  | [], _, hP => ⟨hP, rfl, rfl, rfl⟩
  | p :: rest, st, hP => by
    unfold loadEvProofsStore; dsimp only
    obtain ⟨hP1, ho1, hos1, ha1⟩ := loadOneEvConstStore_authPred (s := s) (rt := rt) (addr := p) hP
    cases (loadOneEvConstStore s rt p st).ok with
    | false => exact ⟨hP, rfl, rfl, rfl⟩
    | true =>
      dsimp only
      obtain ⟨hP2, ho2, hos2, ha2⟩ := loadEvProofsStore_authPred rest (loadOneEvConstStore s rt p st).st hP1
      cases (loadEvProofsStore s rt rest (loadOneEvConstStore s rt p st).st).ok with
      | false => exact ⟨hP, rfl, rfl, rfl⟩
      | true => exact ⟨hP2, ho2.trans ho1, hos2.trans hos1, ha2.trans ha1⟩

private theorem loadModelAdviceStore_authPred {s : Store} {rt : WRoleTable} {blk : DigestWords}
    {st : LoadedEnv} {asmSet : AddrNatTrie} {P : DigestWords → Prop}
    (hP : ConstTrieAuthPred s P st.consts) :
    let r := loadModelAdviceStore s rt blk st asmSet
    ConstTrieAuthPred s P r.st.consts ∧
    r.st.order = st.order ∧ r.st.orderSet = st.orderSet ∧ r.st.assumedSet = st.assumedSet ∧
    (∀ a b, WorkItem.exit a b ∉ r.nextWork) := by
  unfold loadModelAdviceStore; dsimp only
  have hNoExitNil : ∀ a b, WorkItem.exit a b ∉ ([] : List WorkItem) := fun _ _ h => nomatch h
  cases constTrieLookup st.consts blk with
  | none => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
  | some lc =>
    dsimp only
    cases lc.c.info with
    | muts ms =>
      dsimp only
      rcases hmod : blockIsModeled blake3PureWords st blk lc.c ms with _ | (_ | _)
      · exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
      · exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
      · dsimp only
        cases wMutConstsNoDefn ms && !mutsHasRecr ms with
        | false => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
        | true =>
        dsimp only
        cases s.readAdvice blk with
        | none => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
        | some payloadBytes =>
          cases payloadBytes with
          | nil => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
          | cons b0 brest =>
            dsimp only
            cases (parseModelPayloadHead (.cons b0 brest)).ok with
            | false => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
            | true =>
              dsimp only
              let recBlock := (parseModelPayloadHead (.cons b0 brest)).recBlock
              split
              · exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
              · rename_i recC st1 recDeps hrl
                have hRec : ConstTrieAuthPred s P st1.consts ∧
                    st1.order = st.order ∧ st1.orderSet = st.orderSet ∧ st1.assumedSet = st.assumedSet := by
                  cases hlkR : constTrieLookup st.consts recBlock with
                  | some _ =>
                    rw [hlkR] at hrl; dsimp only at hrl
                    cases hres : resolveRefAddrsTree _ _ with
                    | none => rw [hres] at hrl; exact nomatch hrl
                    | some _ => rw [hres] at hrl; cases hrl; exact ⟨hP, rfl, rfl, rfl⟩
                  | none =>
                    rw [hlkR] at hrl; dsimp only at hrl
                    cases hrcR : s.readConst recBlock with
                    | none => rw [hrcR] at hrl; exact nomatch hrl
                    | some recBytes =>
                      rw [hrcR] at hrl; dsimp only at hrl
                      cases hpR : parseWConstantWithRefs recBytes with
                      | none => rw [hpR] at hrl; exact nomatch hrl
                      | some recPC =>
                        rw [hpR] at hrl; dsimp only at hrl
                        cases huns : wConstIsUnsafe recPC.c with
                        | true => rw [huns] at hrl; exact nomatch hrl
                        | false =>
                          rw [huns] at hrl; dsimp only at hrl
                          cases h1 : resolveRefAddrsTree _ _ with
                          | none => rw [h1] at hrl; exact nomatch hrl
                          | some _ =>
                            rw [h1] at hrl; dsimp only at hrl
                            cases h2 : resolveRefAddrsTree _ _ with
                            | none => rw [h2] at hrl; exact nomatch hrl
                            | some _ =>
                              rw [h2] at hrl; dsimp only at hrl
                              cases h3 : loadBlobsStore s _ st.blobs with
                              | none => rw [h3] at hrl; exact nomatch hrl
                              | some blobs' =>
                                rw [h3] at hrl; cases hrl
                                have hord := recordLoadedConst_order_eq
                                  { addr := recBlock, c := recPC.c, hintTag := 0,
                                    usedRefs := recPC.usedRefs, refsExact := true }
                                  { st with blobs := blobs' }
                                exact ⟨constTrieAuthPred_recordLoadedConst hP ⟨recBytes, recPC, hrcR, rfl, Or.inl hpR⟩,
                                  hord.1, hord.2.1, hord.2.2⟩
                obtain ⟨hP1, ho1, hos1, ha1⟩ := hRec
                cases resolveRefAddrsTree (buildIdxDigestTree lc.c.refs) (constUsedRefsOf lc) with
                | none => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
                | some _ =>
                  dsimp only
                  split
                  · exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
                  · cases verifyModelWitnessesStore s rt blk _ st1.consts _ true with
                  | none => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
                  | some _ =>
                    dsimp only
                    split
                    · exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
                    · cases findFirstIndc 0 ms with
                | none => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
                | some _ =>
                  dsimp only
                  cases collectRecBlockMeta rt blake3PureWords recBlock _ recC with
                  | none => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
                  | some _ =>
                    dsimp only
                    cases (parseModelPayloadTail _ _ _ _ _).ok with
                    | false => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
                    | true =>
                      dsimp only
                      cases insertSimpleModels _ _ _ _ st1.modelKeys _ _ with
                      | none => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
                      | some mk1 =>
                        dsimp only
                        cases insertSimpleModels _ _ _ _ mk1 _ _ with
                        | none => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
                        | some mk2 =>
                          dsimp only
                          cases insertRecAndIotaModels _ _ _ _ mk2 _ _ _ _ with
                          | none => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
                          | some mk3 =>
                            dsimp only
                            cases insertProjModelsIfPresent _ _ _ _ lc.c mk3 _ ms _ with
                            | none => exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩
                            | some _ =>
                              refine ⟨hP1, ho1, hos1, ha1, fun a b hmem => ?_⟩
                              rcases (listAppendWorkItem_mem _ _ _).mp hmem with hL | hR
                              · exact mkWorkItems_no_exit false _ a b hL
                              · exact mkWorkItems_no_exit false _ a b hR
    | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      exact ⟨hP, rfl, rfl, rfl, hNoExitNil⟩

private theorem loadBlockCachedStore_authPred {s : Store} {st : LoadedEnv} {blk : DigestWords}
    {P : DigestWords → Prop} {c : WConstant} {st' : LoadedEnv}
    (hP : ConstTrieAuthPred s P st.consts)
    (h : loadBlockCachedStore s st blk = some (c, st')) :
    ConstTrieAuthPred s P st'.consts ∧
    st'.order = st.order ∧ st'.orderSet = st.orderSet ∧ st'.assumedSet = st.assumedSet := by
  unfold loadBlockCachedStore at h
  cases hlk : constTrieLookup st.consts blk with
  | some _ => rw [hlk] at h; cases h; exact ⟨hP, rfl, rfl, rfl⟩
  | none =>
    rw [hlk] at h; dsimp only at h
    cases hrc : s.readConst blk with
    | none => rw [hrc] at h; exact nomatch h
    | some blkBytes =>
      rw [hrc] at h; dsimp only at h
      cases hp : parseWConstantWithRefs blkBytes with
      | none => rw [hp] at h; exact nomatch h
      | some pc =>
        rw [hp] at h; cases h
        have hord := recordLoadedConst_order_eq
          { addr := blk, c := pc.c, hintTag := 0, usedRefs := pc.usedRefs, refsExact := pc.refsExact } st
        exact ⟨constTrieAuthPred_recordLoadedConst hP ⟨blkBytes, pc, hrc, rfl, Or.inl hp⟩,
          hord.1, hord.2.1, hord.2.2⟩

private theorem preloadBlockRefsStore_authPred {s : Store} {P : DigestWords → Prop} :
    ∀ (addrs : List DigestWords) {st st' : LoadedEnv},
      ConstTrieAuthPred s P st.consts →
      preloadBlockRefsStore s st addrs = some st' →
      ConstTrieAuthPred s P st'.consts ∧
      st'.order = st.order ∧ st'.orderSet = st.orderSet ∧ st'.assumedSet = st.assumedSet
  | [], st, st', hP, h => by
    unfold preloadBlockRefsStore at h; cases h; exact ⟨hP, rfl, rfl, rfl⟩
  | a :: rest, st, st', hP, h => by
    unfold preloadBlockRefsStore at h
    cases hlk : constTrieLookup st.consts a with
    | some _ =>
      rw [hlk] at h
      exact preloadBlockRefsStore_authPred rest hP h
    | none =>
      rw [hlk] at h; dsimp only at h
      cases hlb : loadBlockCachedStore s st a with
      | none => rw [hlb] at h; exact nomatch h
      | some p =>
        obtain ⟨c, st1⟩ := p
        rw [hlb] at h; dsimp only at h
        obtain ⟨hP1, ho1, hos1, ha1⟩ := loadBlockCachedStore_authPred hP hlb
        obtain ⟨hP2, ho2, hos2, ha2⟩ := preloadBlockRefsStore_authPred rest hP1 h
        exact ⟨hP2, ho2.trans ho1, hos2.trans hos1, ha2.trans ha1⟩

private theorem loadOneEvConstStore_mono (s : Store) (rt : WRoleTable) (addr : DigestWords)
    (st : LoadedEnv) :
    (ConstTrieDepthLe 8 st.consts → ConstTrieDepthLe 8 (loadOneEvConstStore s rt addr st).st.consts) ∧
    (∀ a, (constTrieLookup st.consts a).isSome = true →
      (constTrieLookup (loadOneEvConstStore s rt addr st).st.consts a).isSome = true) := by
  have hrec : ∀ (lc : LoadedConst) (s0 : LoadedEnv),
      (ConstTrieDepthLe 8 s0.consts → ConstTrieDepthLe 8 (recordLoadedConst lc s0).consts) ∧
      (∀ a, (constTrieLookup s0.consts a).isSome = true →
        (constTrieLookup (recordLoadedConst lc s0).consts a).isSome = true) := fun lc s0 =>
    ⟨recordLoadedConst_depthLe lc, fun _ h => recordLoadedConst_lookup_mono lc h⟩
  unfold loadOneEvConstStore; dsimp only
  split
  · exact ⟨id, fun _ => id⟩
  · rename_i pc ac _
    cases wConstIsUnsafe pc.c with
    | true => exact ⟨id, fun _ => id⟩
    | false =>
      dsimp only
      cases resolveRefAddrsTree _ _ with
      | none => exact ⟨id, fun _ => id⟩
      | some _ =>
        dsimp only
        cases resolveRefAddrsTree _ _ with
        | none => exact ⟨id, fun _ => id⟩
        | some _ =>
          dsimp only
          cases loadBlobsStore s _ st.blobs with
          | none => exact ⟨id, fun _ => id⟩
          | some blobs' =>
            dsimp only
            cases ac <;> dsimp only
            · cases pc.c.info with
              | dPrj _ blk =>
                dsimp only
                split
                · exact hrec _ { st with blobs := blobs' }
                · rename_i bpc blkCached _
                  cases wConstIsUnsafe bpc.c with
                  | true => exact hrec _ { st with blobs := blobs' }
                  | false =>
                    dsimp only
                    cases resolveRefAddrsTree _ _ with
                    | none => exact hrec _ { st with blobs := blobs' }
                    | some _ =>
                      dsimp only
                      cases resolveRefAddrsTree _ _ with
                      | none => exact hrec _ { st with blobs := blobs' }
                      | some _ =>
                        dsimp only
                        cases loadBlobsStore s _ _ with
                        | none => exact hrec _ { st with blobs := blobs' }
                        | some blobs2 =>
                          dsimp only
                          cases blkCached
                          · exact ⟨fun hd => recordLoadedConst_depthLe _ ((hrec _ { st with blobs := blobs' }).1 hd),
                              fun a ha => recordLoadedConst_lookup_mono _ ((hrec _ { st with blobs := blobs' }).2 a ha)⟩
                          · exact hrec _ { st with blobs := blobs' }
              | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | muts _ =>
                exact hrec _ { st with blobs := blobs' }
            · cases pc.c.info with
              | dPrj _ blk =>
                dsimp only
                split
                · exact ⟨id, fun _ => id⟩
                · rename_i bpc blkCached _
                  cases wConstIsUnsafe bpc.c with
                  | true => exact ⟨id, fun _ => id⟩
                  | false =>
                    dsimp only
                    cases resolveRefAddrsTree _ _ with
                    | none => exact ⟨id, fun _ => id⟩
                    | some _ =>
                      dsimp only
                      cases resolveRefAddrsTree _ _ with
                      | none => exact ⟨id, fun _ => id⟩
                      | some _ =>
                        dsimp only
                        cases loadBlobsStore s _ _ with
                        | none => exact ⟨id, fun _ => id⟩
                        | some blobs2 =>
                          dsimp only
                          cases blkCached
                          · exact ⟨fun hd => recordLoadedConst_depthLe _ hd,
                              fun a ha => recordLoadedConst_lookup_mono _ ha⟩
                          · exact ⟨id, fun _ => id⟩
              | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | muts _ =>
                exact ⟨id, fun _ => id⟩

private theorem loadEvProofsStore_mono (s : Store) (rt : WRoleTable) :
    ∀ (ps : List DigestWords) (st : LoadedEnv),
      (ConstTrieDepthLe 8 st.consts → ConstTrieDepthLe 8 (loadEvProofsStore s rt ps st).st.consts) ∧
      (∀ a, (constTrieLookup st.consts a).isSome = true →
        (constTrieLookup (loadEvProofsStore s rt ps st).st.consts a).isSome = true)
  | [], _ => ⟨id, fun _ => id⟩
  | p :: rest, st => by
    unfold loadEvProofsStore; dsimp only
    have h1 := loadOneEvConstStore_mono s rt p st
    cases (loadOneEvConstStore s rt p st).ok with
    | false => exact ⟨id, fun _ => id⟩
    | true =>
      dsimp only
      have h2 := loadEvProofsStore_mono s rt rest (loadOneEvConstStore s rt p st).st
      cases (loadEvProofsStore s rt rest (loadOneEvConstStore s rt p st).st).ok with
      | false => exact ⟨id, fun _ => id⟩
      | true => exact ⟨fun hd => h2.1 (h1.1 hd), fun a ha => h2.2 a (h1.2 a ha)⟩

private theorem loadModelAdviceStore_mono (s : Store) (rt : WRoleTable) (blk : DigestWords)
    (st : LoadedEnv) (asmSet : AddrNatTrie) :
    (ConstTrieDepthLe 8 st.consts → ConstTrieDepthLe 8 (loadModelAdviceStore s rt blk st asmSet).st.consts) ∧
    (∀ a, (constTrieLookup st.consts a).isSome = true →
      (constTrieLookup (loadModelAdviceStore s rt blk st asmSet).st.consts a).isSome = true) := by
  unfold loadModelAdviceStore; dsimp only
  cases constTrieLookup st.consts blk with
  | none => exact ⟨id, fun _ => id⟩
  | some lc =>
    dsimp only
    cases lc.c.info with
    | muts ms =>
      dsimp only
      rcases hmod : blockIsModeled blake3PureWords st blk lc.c ms with _ | (_ | _)
      · exact ⟨id, fun _ => id⟩
      · exact ⟨id, fun _ => id⟩
      · dsimp only
        cases wMutConstsNoDefn ms && !mutsHasRecr ms with
        | false => exact ⟨id, fun _ => id⟩
        | true =>
        dsimp only
        cases s.readAdvice blk with
        | none => exact ⟨id, fun _ => id⟩
        | some payloadBytes =>
          cases payloadBytes with
          | nil => exact ⟨id, fun _ => id⟩
          | cons b0 brest =>
            dsimp only
            cases (parseModelPayloadHead (.cons b0 brest)).ok with
            | false => exact ⟨id, fun _ => id⟩
            | true =>
              dsimp only
              let recBlock := (parseModelPayloadHead (.cons b0 brest)).recBlock
              split
              · exact ⟨id, fun _ => id⟩
              · rename_i recC st1 recDeps hrl
                have hR : (ConstTrieDepthLe 8 st.consts → ConstTrieDepthLe 8 st1.consts) ∧
                    (∀ a, (constTrieLookup st.consts a).isSome = true →
                      (constTrieLookup st1.consts a).isSome = true) := by
                  cases hlkR : constTrieLookup st.consts recBlock with
                  | some _ =>
                    rw [hlkR] at hrl; dsimp only at hrl
                    cases hres : resolveRefAddrsTree _ _ with
                    | none => rw [hres] at hrl; exact nomatch hrl
                    | some _ => rw [hres] at hrl; cases hrl; exact ⟨id, fun _ => id⟩
                  | none =>
                    rw [hlkR] at hrl; dsimp only at hrl
                    cases hrcR : s.readConst recBlock with
                    | none => rw [hrcR] at hrl; exact nomatch hrl
                    | some recBytes =>
                      rw [hrcR] at hrl; dsimp only at hrl
                      cases hpR : parseWConstantWithRefs recBytes with
                      | none => rw [hpR] at hrl; exact nomatch hrl
                      | some recPC =>
                        rw [hpR] at hrl; dsimp only at hrl
                        cases hu : wConstIsUnsafe recPC.c with
                        | true => rw [hu] at hrl; exact nomatch hrl
                        | false =>
                          rw [hu] at hrl; dsimp only at hrl
                          cases h1 : resolveRefAddrsTree _ _ with
                          | none => rw [h1] at hrl; exact nomatch hrl
                          | some _ =>
                            rw [h1] at hrl; dsimp only at hrl
                            cases h2 : resolveRefAddrsTree _ _ with
                            | none => rw [h2] at hrl; exact nomatch hrl
                            | some _ =>
                              rw [h2] at hrl; dsimp only at hrl
                              cases h3 : loadBlobsStore s _ st.blobs with
                              | none => rw [h3] at hrl; exact nomatch hrl
                              | some blobs' =>
                                rw [h3] at hrl; cases hrl
                                exact ⟨fun hd => recordLoadedConst_depthLe _ hd,
                                  fun a ha => recordLoadedConst_lookup_mono _ ha⟩
                cases resolveRefAddrsTree (buildIdxDigestTree lc.c.refs) (constUsedRefsOf lc) with
                | none => exact ⟨id, fun _ => id⟩
                | some _ =>
                  dsimp only
                  split
                  · exact ⟨id, fun _ => id⟩
                  · cases verifyModelWitnessesStore s rt blk _ st1.consts _ true with
                  | none => exact ⟨id, fun _ => id⟩
                  | some _ =>
                    dsimp only
                    split
                    · exact ⟨id, fun _ => id⟩
                    · cases findFirstIndc 0 ms with
                | none => exact ⟨id, fun _ => id⟩
                | some _ =>
                  dsimp only
                  cases collectRecBlockMeta rt blake3PureWords recBlock _ recC with
                  | none => exact ⟨id, fun _ => id⟩
                  | some _ =>
                    dsimp only
                    cases (parseModelPayloadTail _ _ _ _ _).ok with
                    | false => exact ⟨id, fun _ => id⟩
                    | true =>
                      dsimp only
                      cases insertSimpleModels _ _ _ _ st1.modelKeys _ _ with
                      | none => exact ⟨id, fun _ => id⟩
                      | some mk1 =>
                        dsimp only
                        cases insertSimpleModels _ _ _ _ mk1 _ _ with
                        | none => exact ⟨id, fun _ => id⟩
                        | some mk2 =>
                          dsimp only
                          cases insertRecAndIotaModels _ _ _ _ mk2 _ _ _ _ with
                          | none => exact ⟨id, fun _ => id⟩
                          | some mk3 =>
                            dsimp only
                            cases insertProjModelsIfPresent _ _ _ _ lc.c mk3 _ ms _ with
                            | none => exact ⟨id, fun _ => id⟩
                            | some _ => exact hR
    | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      exact ⟨id, fun _ => id⟩

private theorem preloadIndRefsStore_target {s : Store} {rt : WRoleTable} {asmSet : AddrNatTrie}
    {target : DigestWords} :
    ∀ (xs : List DigestWords) (st st' : LoadedEnv),
      ConstTrieAuthPred s (fun a => a ≠ target) st.consts →
      ConstTrieDepthLe 8 st.consts →
      (addrSetContains asmSet target = false ∨ (constTrieLookup st.consts target).isSome = true) →
      preloadIndRefsStore s rt asmSet xs st = some st' →
      ConstTrieAuthPred s (fun a => a ≠ target) st'.consts ∧
      ConstTrieDepthLe 8 st'.consts ∧
      (∀ a, (constTrieLookup st.consts a).isSome = true →
        (constTrieLookup st'.consts a).isSome = true)
  | [], _, _, hP, hd, _, h => by cases h; exact ⟨hP, hd, fun _ => id⟩
  | a :: rest, st, st', hP, hd, hCan, h => by
    unfold preloadIndRefsStore at h
    cases hcond : (addrSetContains asmSet a && !addrSetContains st.adviceSet a) with
    | false => rw [hcond] at h; exact preloadIndRefsStore_target rest st st' hP hd hCan h
    | true =>
      rw [hcond] at h; dsimp only at h
      have hAsm : addrSetContains asmSet a = true := ((Bool.and_eq_true _ _).mp hcond).1
      cases hlk : constTrieLookup st.consts a with
      | some _ => rw [hlk] at h; exact preloadIndRefsStore_target rest st st' hP hd hCan h
      | none =>
        rw [hlk] at h; dsimp only at h
        have hne : a ≠ target := fun heq => by
          subst heq
          rcases hCan with hNA | hSome
          · rw [hNA] at hAsm; exact nomatch hAsm
          · rw [hlk] at hSome; exact nomatch hSome
        cases hrc : s.readConst a with
        | none => rw [hrc] at h; exact nomatch h
        | some cBytes =>
          rw [hrc] at h; dsimp only at h
          cases hev : isEvProofAddr rt a with
          | true =>
            rw [hev] at h; dsimp only at h
            cases hp : parseWConstantWithRefs cBytes with
            | none => rw [hp] at h; exact nomatch h
            | some pc =>
              rw [hp] at h; dsimp only at h
              let lc : LoadedConst :=
                { addr := a, c := pc.c, hintTag := constHintTagStore s a pc.c.info,
                  usedRefs := pc.usedRefs, refsExact := pc.refsExact }
              have hP1 := constTrieAuthPred_recordLoadedConst (lc := lc) hP ⟨cBytes, pc, hrc, rfl, Or.inl hp⟩
              have hd1 := recordLoadedConst_depthLe lc hd
              have hCan1 : addrSetContains asmSet target = false ∨
                  (constTrieLookup (recordLoadedConst lc st).consts target).isSome = true :=
                hCan.imp_right (recordLoadedConst_lookup_mono lc)
              obtain ⟨hP', hd', hM'⟩ := preloadIndRefsStore_target rest _ st' hP1 hd1 hCan1 h
              exact ⟨hP', hd', fun x hx => hM' x (recordLoadedConst_lookup_mono lc hx)⟩
          | false =>
            rw [hev] at h; dsimp only at h
            cases hp : parseWConstantAssumedWithRefs cBytes with
            | none => rw [hp] at h; exact nomatch h
            | some pc =>
              rw [hp] at h; dsimp only at h
              let lc : LoadedConst :=
                { addr := a, c := pc.c, hintTag := constHintTagStore s a pc.c.info,
                  usedRefs := pc.usedRefs, refsExact := pc.refsExact }
              have hP1 := constTrieAuthPred_recordLoadedConst (lc := lc) hP ⟨cBytes, pc, hrc, rfl, Or.inr ⟨hne, hp⟩⟩
              have hd1 := recordLoadedConst_depthLe lc hd
              have hCan1 : addrSetContains asmSet target = false ∨
                  (constTrieLookup (recordLoadedConst lc st).consts target).isSome = true :=
                hCan.imp_right (recordLoadedConst_lookup_mono lc)
              obtain ⟨hP', hd', hM'⟩ := preloadIndRefsStore_target rest _ st' hP1 hd1 hCan1 h
              exact ⟨hP', hd', fun x hx => hM' x (recordLoadedConst_lookup_mono lc hx)⟩

private theorem collectOwnedSetEnvStoreFuel_target {s : Store} {rt : WRoleTable}
    {strictOwned : Bool} {asmSet origOwnedSet : AddrNatTrie} {target : DigestWords} :
    ∀ (fuel : Nat) (todo : List OwnedSetItem) (ownedSet : AddrNatTrie) (st : LoadedEnv)
      {ownedOut : AddrNatTrie} {stOut : LoadedEnv},
      ConstTrieAuthPred s (fun a => a ≠ target) st.consts →
      ConstTrieDepthLe 8 st.consts →
      AddrTrieDepthLe 8 ownedSet →
      (addrSetContains asmSet target = false ∨ (constTrieLookup st.consts target).isSome = true) →
      ((constTrieLookup st.consts target).isSome = true ∨
        (addrSetContains asmSet target = false ∧
         (∃ cs, OwnedSetItem.enter target cs ∈ todo) ∧
         (addrSetContains ownedSet target = true → (constTrieLookup st.consts target).isSome = true))) →
      collectOwnedSetEnvStoreFuel s rt strictOwned asmSet origOwnedSet fuel todo ownedSet st =
        some (ownedOut, stOut) →
      TargetPinnedFull s target stOut.consts ∧ ConstTrieDepthLe 8 stOut.consts
  | 0, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | _ + 1, [], _, _, _, _, hP, hdC, _, _, hTrack, h => by
    cases h
    rcases hTrack with hSome | ⟨_, ⟨_, hMem⟩, _⟩
    · exact ⟨⟨hP, hSome⟩, hdC⟩
    · exact nomatch hMem
  | fuel + 1, item :: todo, ownedSet, st, _, _, hP, hdC, hdO, hCan, hTrack, h => by
    unfold collectOwnedSetEnvStoreFuel at h
    cases item with
    | checkModel addr =>
      dsimp only at h
      have hmA := loadModelAdviceStore_authPred (s := s) (rt := rt) (blk := addr) (asmSet := asmSet) hP
      have hmM := loadModelAdviceStore_mono s rt addr st asmSet
      cases hok : (loadModelAdviceStore s rt addr st asmSet).ok with
      | false => rw [hok] at h; exact nomatch h
      | true =>
        rw [hok] at h; dsimp only at h
        let r := loadModelAdviceStore s rt addr st asmSet
        have hCan' : addrSetContains asmSet target = false ∨ (constTrieLookup r.st.consts target).isSome = true :=
          hCan.imp_right (hmM.2 target)
        have hTrack' : (constTrieLookup r.st.consts target).isSome = true ∨
            (addrSetContains asmSet target = false ∧
              (∃ cs, OwnedSetItem.enter target cs ∈
                listAppendOwnedSetItem (mkOwnedSetItems false (workItemEnterAddrs r.nextWork)) todo) ∧
              (addrSetContains ownedSet target = true → (constTrieLookup r.st.consts target).isSome = true)) := by
          rcases hTrack with hSome | ⟨hNA, ⟨cs, hMem⟩, hImp⟩
          · exact Or.inl (hmM.2 target hSome)
          · rcases List.mem_cons.mp hMem with hEq | hRest
            · exact nomatch hEq
            · exact Or.inr ⟨hNA, ⟨cs, (listAppendOwnedSetItem_mem _ _ _).mpr (Or.inr hRest)⟩,
                fun ho => hmM.2 target (hImp ho)⟩
        exact collectOwnedSetEnvStoreFuel_target fuel _ ownedSet r.st hmA.1 (hmM.1 hdC) hdO hCan' hTrack' h
    | enter addr checkStrict =>
      dsimp only at h
      split at h
      · exact nomatch h
      · cases hskip : (addrSetContains ownedSet addr || (addrSetContains asmSet addr && !addrSetContains st.adviceSet addr)) with
        | true =>
          rw [hskip] at h; dsimp only at h
          have hTrack' : (constTrieLookup st.consts target).isSome = true ∨
              (addrSetContains asmSet target = false ∧
                (∃ cs, OwnedSetItem.enter target cs ∈ todo) ∧
                (addrSetContains ownedSet target = true → (constTrieLookup st.consts target).isSome = true)) := by
            rcases hTrack with hSome | ⟨hNA, ⟨cs, hMem⟩, hImp⟩
            · exact Or.inl hSome
            · rcases List.mem_cons.mp hMem with hEq | hRest
              · injection hEq with ha _; subst ha
                rcases (Bool.or_eq_true _ _).mp hskip with hOwn | hAsmAdv
                · exact Or.inl (hImp hOwn)
                · have hA := ((Bool.and_eq_true _ _).mp hAsmAdv).1
                  rw [hNA] at hA; exact nomatch hA
              · exact Or.inr ⟨hNA, ⟨cs, hRest⟩, hImp⟩
          exact collectOwnedSetEnvStoreFuel_target fuel todo ownedSet st hP hdC hdO hCan hTrack' h
        | false =>
          rw [hskip] at h; dsimp only at h
          split at h
          · exact nomatch h
          · rename_i pc ac hld
            have hMainSelf : (ac = true ∧ (constTrieLookup st.consts addr).isSome = true) ∨
                (ac = false ∧ ∃ cBytes, s.readConst addr = some cBytes ∧ parseWConstantWithRefs cBytes = some pc) := by
              cases hlk : constTrieLookup st.consts addr with
              | some _ => rw [hlk] at hld; cases hld; exact Or.inl ⟨rfl, rfl⟩
              | none =>
                rw [hlk] at hld; dsimp only at hld
                cases hrc : s.readConst addr with
                | none => rw [hrc] at hld; exact nomatch hld
                | some cBytes =>
                  rw [hrc] at hld; dsimp only at hld
                  cases hp : parseWConstantWithRefs cBytes with
                  | none => rw [hp] at hld; exact nomatch hld
                  | some pc0 => rw [hp] at hld; cases hld; exact Or.inr ⟨rfl, cBytes, rfl, hp⟩
            cases huns : wConstIsUnsafe pc.c with
            | true => rw [huns] at h; exact nomatch h
            | false =>
              rw [huns] at h; dsimp only at h
              cases h1 : resolveRefAddrsTree _ _ with
              | none => rw [h1] at h; exact nomatch h
              | some cDeps =>
                rw [h1] at h; dsimp only at h
                cases h2 : resolveRefAddrsTree _ _ with
                | none => rw [h2] at h; exact nomatch h
                | some bDeps =>
                  rw [h2] at h; dsimp only at h
                  cases h3 : loadBlobsStore s bDeps st.blobs with
                  | none => rw [h3] at h; exact nomatch h
                  | some blobs' =>
                    rw [h3] at h; dsimp only at h
                    have hStep : ∀ (st1 : LoadedEnv),
                        ConstTrieAuthPred s (fun a => a ≠ target) st1.consts →
                        ConstTrieDepthLe 8 st1.consts →
                        (constTrieLookup st1.consts addr).isSome = true →
                        (∀ x, (constTrieLookup st.consts x).isSome = true →
                          (constTrieLookup st1.consts x).isSome = true) →
                        ∀ (st2 : LoadedEnv),
                          (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) st1).st = st2 ∨
                          preloadIndRefsStore s rt asmSet cDeps
                            (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) st1).st = some st2 →
                        ConstTrieAuthPred s (fun a => a ≠ target) st2.consts ∧
                        ConstTrieDepthLe 8 st2.consts ∧
                        (constTrieLookup st2.consts addr).isSome = true ∧
                        (∀ x, (constTrieLookup st.consts x).isSome = true →
                          (constTrieLookup st2.consts x).isSome = true) := by
                      intro st1 hP1 hdC1 hAddr1 hMono1 st2 hOr
                      have hEvA := loadEvProofsStore_authPred (s := s) (rt := rt) (evProofAddrsForDivMod rt addr) st1 hP1
                      have hEvM := loadEvProofsStore_mono s rt (evProofAddrsForDivMod rt addr) st1
                      rcases hOr with rfl | hPre
                      · exact ⟨hEvA.1, hEvM.1 hdC1, hEvM.2 addr hAddr1, fun x hx => hEvM.2 x (hMono1 x hx)⟩
                      · have hCanEv : addrSetContains asmSet target = false ∨
                            (constTrieLookup (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) st1).st.consts target).isSome = true :=
                          hCan.imp_right (fun hs => hEvM.2 target (hMono1 target hs))
                        obtain ⟨hP2, hd2, hM2⟩ := preloadIndRefsStore_target cDeps _ st2 hEvA.1 (hEvM.1 hdC1) hCanEv hPre
                        exact ⟨hP2, hd2, hM2 addr (hEvM.2 addr hAddr1), fun x hx => hM2 x (hEvM.2 x (hMono1 x hx))⟩
                    split at h
                    · exact nomatch h
                    · split at h
                      · exact nomatch h
                      · rename_i st2 hPre2
                        have hSt2 : ConstTrieAuthPred s (fun a => a ≠ target) st2.consts ∧
                            ConstTrieDepthLe 8 st2.consts ∧
                            (constTrieLookup st2.consts addr).isSome = true ∧
                            (∀ x, (constTrieLookup st.consts x).isSome = true →
                              (constTrieLookup st2.consts x).isSome = true) := by
                          rcases hMainSelf with ⟨rfl, hSome⟩ | ⟨rfl, cBytes, hrc, hp⟩
                          · dsimp only at hPre2
                            split at hPre2
                            · cases hPre2
                              exact hStep { st with blobs := blobs' } hP hdC hSome (fun _ => id) _ (Or.inl rfl)
                            · exact hStep { st with blobs := blobs' } hP hdC hSome (fun _ => id) st2 (Or.inr hPre2)
                          · dsimp only at hPre2
                            cases hre : pc.refsExact with
                            | true =>
                              rw [hre] at hPre2; dsimp only at hPre2
                              let lc1 : LoadedConst :=
                                { addr := addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                                  usedRefs := pc.usedRefs, refsExact := true }
                              let st1 := recordLoadedConst lc1 { st with blobs := blobs' }
                              have hP1 : ConstTrieAuthPred s (fun a => a ≠ target) st1.consts :=
                                constTrieAuthPred_recordLoadedConst (lc := lc1) (st := { st with blobs := blobs' })
                                  hP ⟨cBytes, pc, hrc, rfl, Or.inl hp⟩
                              split at hPre2
                              · cases hPre2
                                exact hStep st1 hP1 (recordLoadedConst_depthLe lc1 hdC)
                                  (recordLoadedConst_lookup_self lc1 hdC)
                                  (fun _ hx => recordLoadedConst_lookup_mono lc1 (st := { st with blobs := blobs' }) hx)
                                  _ (Or.inl rfl)
                              · exact hStep st1 hP1 (recordLoadedConst_depthLe lc1 hdC)
                                  (recordLoadedConst_lookup_self lc1 hdC)
                                  (fun _ hx => recordLoadedConst_lookup_mono lc1 (st := { st with blobs := blobs' }) hx)
                                  st2 (Or.inr hPre2)
                            | false =>
                              rw [hre] at hPre2; dsimp only at hPre2
                              let lc1 : LoadedConst :=
                                { addr := addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                                  usedRefs := usedRefIdxsOfWConst pc.c, refsExact := true }
                              let st1 := recordLoadedConst lc1 { st with blobs := blobs' }
                              have hP1 : ConstTrieAuthPred s (fun a => a ≠ target) st1.consts :=
                                constTrieAuthPred_recordLoadedConst (lc := lc1) (st := { st with blobs := blobs' })
                                  hP ⟨cBytes, pc, hrc, rfl, Or.inl hp⟩
                              split at hPre2
                              · cases hPre2
                                exact hStep st1 hP1 (recordLoadedConst_depthLe lc1 hdC)
                                  (recordLoadedConst_lookup_self lc1 hdC)
                                  (fun _ hx => recordLoadedConst_lookup_mono lc1 (st := { st with blobs := blobs' }) hx)
                                  _ (Or.inl rfl)
                              · exact hStep st1 hP1 (recordLoadedConst_depthLe lc1 hdC)
                                  (recordLoadedConst_lookup_self lc1 hdC)
                                  (fun _ hx => recordLoadedConst_lookup_mono lc1 (st := { st with blobs := blobs' }) hx)
                                  st2 (Or.inr hPre2)
                        obtain ⟨hP2, hdC2, hAddr2, hMono2⟩ := hSt2
                        have hCan2 : addrSetContains asmSet target = false ∨
                            (constTrieLookup st2.consts target).isSome = true :=
                          hCan.imp_right (hMono2 target)
                        refine collectOwnedSetEnvStoreFuel_target fuel _ (addrSetInsert ownedSet addr) st2
                          hP2 hdC2 (addrSetInsert_depthLe hdO addr) hCan2 ?_ h
                        by_cases hat : target = addr
                        · subst hat; exact Or.inl hAddr2
                        · rcases hTrack with hSome | ⟨hNA, ⟨cs, hMem⟩, hImp⟩
                          · exact Or.inl (hMono2 target hSome)
                          · rcases List.mem_cons.mp hMem with hEq | hRest
                            · injection hEq with ha _; exact absurd ha hat
                            · refine Or.inr ⟨hNA, ⟨cs, ?_⟩, fun ho => ?_⟩
                              · rw [listAppendOwnedSetItem_mem]; right
                                rw [listAppendOwnedSetItem_mem]; right
                                rw [listAppendOwnedSetItem_mem]; right
                                rw [listAppendOwnedSetItem_mem]; right
                                split
                                · exact List.mem_cons_of_mem _ hRest
                                · exact hRest
                              · rw [addrSetContains_insert_ne ownedSet hat] at ho
                                exact hMono2 target (hImp ho)

private theorem cacheAssumedSelf_authPred {s : Store} {P : DigestWords → Prop}
    {ac : Bool} {addr : DigestWords} {c : WConstant} {st : LoadedEnv}
    (hP : ConstTrieAuthPred s P st.consts)
    (hSelf : ∃ raw pc, s.readConst addr = some raw ∧ c = pc.c ∧
      (parseWConstantWithRefs raw = some pc ∨ (P addr ∧ parseWConstantAssumedWithRefs raw = some pc))) :
    ConstTrieAuthPred s P (cacheAssumedSelf ac addr c st).consts ∧
    (cacheAssumedSelf ac addr c st).order = st.order ∧
    (cacheAssumedSelf ac addr c st).orderSet = st.orderSet ∧
    (cacheAssumedSelf ac addr c st).assumedSet = st.assumedSet := by
  unfold cacheAssumedSelf
  cases ac with
  | true => exact ⟨hP, rfl, rfl, rfl⟩
  | false =>
    have hord := recordLoadedConst_order_eq { addr, c, hintTag := 0 } st
    exact ⟨constTrieAuthPred_recordLoadedConst hP hSelf, hord.1, hord.2.1, hord.2.2⟩

private theorem finishAssumedRefsStore_invs {s : Store} {rt : WRoleTable} {P : DigestWords → Prop}
    {addr : DigestWords} {c : WConstant} {ac : Bool} {refInfo : WConstRefs}
    {refs ownerDeps : List DigestWords} {st : LoadedEnv} {todo : List WorkItem}
    {usedShare : Option IdxBoolTree}
    (hP : ConstTrieAuthPred s P st.consts)
    (hSelf : ∃ raw pc, s.readConst addr = some raw ∧ c = pc.c ∧
      (parseWConstantWithRefs raw = some pc ∨ (P addr ∧ parseWConstantAssumedWithRefs raw = some pc))) :
    let r := finishAssumedRefsStore s rt addr c ac refInfo refs ownerDeps st todo usedShare
    ConstTrieAuthPred s P r.st.consts ∧
    r.st.order = st.order ∧ r.st.orderSet = st.orderSet ∧ r.st.assumedSet = st.assumedSet ∧
    (r.ok = true →
      WorkItem.exit addr true ∈ r.nextTodo ∧
      (∀ w ∈ todo, w ∈ r.nextTodo) ∧
      (∀ a b, WorkItem.exit a b ∈ r.nextTodo → (a = addr ∧ b = true) ∨ WorkItem.exit a b ∈ todo)) := by
  unfold finishAssumedRefsStore; dsimp only
  cases resolveRefAddrsTree _ _ with
  | none => exact ⟨hP, rfl, rfl, rfl, fun h => nomatch h⟩
  | some cDeps =>
    dsimp only
    cases resolveRefAddrsTree _ _ with
    | none => exact ⟨hP, rfl, rfl, rfl, fun h => nomatch h⟩
    | some bDeps =>
      dsimp only
      cases loadBlobsStore s bDeps st.blobs with
      | none => exact ⟨hP, rfl, rfl, rfl, fun h => nomatch h⟩
      | some blobs' =>
        dsimp only
        have hSt1 : ConstTrieAuthPred s P (match ac with
            | true =>
              match usedShare with
              | none => { st with blobs := blobs' }
              | some _ => recordLoadedConst { addr, c, hintTag := 0, usedShare } { st with blobs := blobs' }
            | false =>
              recordLoadedConst { addr, c, hintTag := constHintTagStore s addr c.info, usedShare }
                { st with blobs := blobs' }).consts ∧
            (match ac with
            | true =>
              match usedShare with
              | none => { st with blobs := blobs' }
              | some _ => recordLoadedConst { addr, c, hintTag := 0, usedShare } { st with blobs := blobs' }
            | false =>
              recordLoadedConst { addr, c, hintTag := constHintTagStore s addr c.info, usedShare }
                { st with blobs := blobs' }).order = st.order ∧
            (match ac with
            | true =>
              match usedShare with
              | none => { st with blobs := blobs' }
              | some _ => recordLoadedConst { addr, c, hintTag := 0, usedShare } { st with blobs := blobs' }
            | false =>
              recordLoadedConst { addr, c, hintTag := constHintTagStore s addr c.info, usedShare }
                { st with blobs := blobs' }).orderSet = st.orderSet ∧
            (match ac with
            | true =>
              match usedShare with
              | none => { st with blobs := blobs' }
              | some _ => recordLoadedConst { addr, c, hintTag := 0, usedShare } { st with blobs := blobs' }
            | false =>
              recordLoadedConst { addr, c, hintTag := constHintTagStore s addr c.info, usedShare }
                { st with blobs := blobs' }).assumedSet = st.assumedSet := by
          cases ac with
          | true =>
            cases usedShare with
            | none => exact ⟨hP, rfl, rfl, rfl⟩
            | some us =>
              have hord := recordLoadedConst_order_eq { addr, c, hintTag := 0, usedShare := some us } { st with blobs := blobs' }
              exact ⟨constTrieAuthPred_recordLoadedConst hP hSelf, hord.1, hord.2.1, hord.2.2⟩
          | false =>
            have hord := recordLoadedConst_order_eq
              { addr, c, hintTag := constHintTagStore s addr c.info, usedShare } { st with blobs := blobs' }
            exact ⟨constTrieAuthPred_recordLoadedConst hP hSelf, hord.1, hord.2.1, hord.2.2⟩
        refine ⟨hSt1.1, hSt1.2.1, hSt1.2.2.1, hSt1.2.2.2, fun _ => ⟨?_, ?_, ?_⟩⟩
        · rw [listAppendWorkItem_mem]; right; rw [listAppendWorkItem_mem]; right
          rw [listAppendWorkItem_mem]; right; exact List.mem_cons_self
        · intro w hw
          rw [listAppendWorkItem_mem]; right; rw [listAppendWorkItem_mem]; right
          rw [listAppendWorkItem_mem]; right; exact List.mem_cons_of_mem _ hw
        · intro a b hm
          rcases (listAppendWorkItem_mem _ _ _).mp hm with h1 | hm
          · exact False.elim (mkAssumedWorkItems_no_exit _ a b h1)
          · rcases (listAppendWorkItem_mem _ _ _).mp hm with h2 | hm
            · exact False.elim (mkAssumedWorkItems_no_exit _ a b h2)
            · rcases (listAppendWorkItem_mem _ _ _).mp hm with h3 | hm
              · exact False.elim (mkAssumedWorkItems_no_exit _ a b h3)
              · rcases List.mem_cons.mp hm with hEq | hTodo
                · injection hEq with ha hb; exact Or.inl ⟨ha, hb⟩
                · exact Or.inr hTodo

private theorem blockIsModeledWithPreloadStore_authPred {s : Store} {st st' : LoadedEnv}
    {blk : DigestWords} {b : Bool} {P : DigestWords → Prop}
    (hP : ConstTrieAuthPred s P st.consts)
    (h : blockIsModeledWithPreloadStore s st blk = some (b, st')) :
    ConstTrieAuthPred s P st'.consts ∧
    st'.order = st.order ∧ st'.orderSet = st.orderSet ∧ st'.assumedSet = st.assumedSet := by
  unfold blockIsModeledWithPreloadStore at h
  cases hlk : constTrieLookup st.consts blk with
  | none => rw [hlk] at h; exact nomatch h
  | some lc =>
    rw [hlk] at h; dsimp only at h
    cases hinfo : lc.c.info with
    | muts ms =>
      rw [hinfo] at h; dsimp only at h
      cases hi : mutsHasIndc ms with
      | false => rw [hi] at h; cases h; exact ⟨hP, rfl, rfl, rfl⟩
      | true =>
        rw [hi] at h; dsimp only at h
        cases h2 : Nat.ble 2 (mutsIndcCount ms) with
        | true => rw [h2] at h; cases h; exact ⟨hP, rfl, rfl, rfl⟩
        | false =>
          rw [h2] at h; dsimp only at h
          cases h1 : Nat.beq (mutsIndcCount ms) 1 with
          | false => rw [h1] at h; cases h; exact ⟨hP, rfl, rfl, rfl⟩
          | true =>
            rw [h1] at h; dsimp only at h
            cases hcr : collectNestedContainerRefs blake3PureWords blk lc.c ms with
            | none => rw [hcr] at h; exact nomatch h
            | some candRefs =>
              rw [hcr] at h; dsimp only at h
              cases hpre : preloadBlockRefsStore s st candRefs with
              | none => rw [hpre] at h; exact nomatch h
              | some st1 =>
                rw [hpre] at h; dsimp only at h
                cases hbm : blockIsModeled blake3PureWords st1 blk lc.c ms with
                | none => rw [hbm] at h; exact nomatch h
                | some b0 =>
                  rw [hbm] at h; cases h
                  exact preloadBlockRefsStore_authPred candRefs hP hpre
    | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
      rw [hinfo] at h; cases h; exact ⟨hP, rfl, rfl, rfl⟩

private theorem collectAssumedNodeStore_invs {s : Store} {rt : WRoleTable} {ownedSet : AddrNatTrie}
    {P : DigestWords → Prop} {addr : DigestWords} {pc : ParsedWConst} {ac : Bool}
    {st : LoadedEnv} {todo : List WorkItem}
    (hP : ConstTrieAuthPred s P st.consts)
    (hSelf : ∃ raw pc', s.readConst addr = some raw ∧ pc.c = pc'.c ∧
      (parseWConstantWithRefs raw = some pc' ∨ (P addr ∧ parseWConstantAssumedWithRefs raw = some pc')))
    (hok : (collectAssumedNodeStore s rt ownedSet addr pc ac st todo).ok = true) :
    let r := collectAssumedNodeStore s rt ownedSet addr pc ac st todo
    ConstTrieAuthPred s P r.st.consts ∧
    r.st.order = st.order ∧ r.st.orderSet = st.orderSet ∧ r.st.assumedSet = st.assumedSet ∧
    WorkItem.exit addr true ∈ r.nextTodo ∧
    (∀ w ∈ todo, w ∈ r.nextTodo) ∧
    (∀ a b, WorkItem.exit a b ∈ r.nextTodo → (a = addr ∧ b = true) ∨ WorkItem.exit a b ∈ todo) := by
  unfold collectAssumedNodeStore at hok ⊢
  dsimp only at hok ⊢
  cases hbad : (addrIsInertRole rt addr || wConstIsUnsafe pc.c) with
  | true => rw [hbad] at hok; exact nomatch hok
  | false =>
    rw [hbad] at hok; dsimp only at hok ⊢
    have hCache := cacheAssumedSelf_authPred (ac := ac) (addr := addr) (c := pc.c) hP hSelf
    have hEnterExit : ∀ (bAddr : DigestWords),
        WorkItem.exit addr true ∈ (WorkItem.enter bAddr false true :: WorkItem.exit addr true :: todo) ∧
        (∀ w ∈ todo, w ∈ (WorkItem.enter bAddr false true :: WorkItem.exit addr true :: todo)) ∧
        (∀ a b, WorkItem.exit a b ∈ (WorkItem.enter bAddr false true :: WorkItem.exit addr true :: todo) →
          (a = addr ∧ b = true) ∨ WorkItem.exit a b ∈ todo) := fun bAddr =>
      ⟨List.mem_cons_of_mem _ List.mem_cons_self,
       fun w hw => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw),
       fun a b hm => by
         rcases List.mem_cons.mp hm with h1 | hm
         · exact nomatch h1
         · rcases List.mem_cons.mp hm with h2 | h3
           · injection h2 with ha hb; exact Or.inl ⟨ha, hb⟩
           · exact Or.inr h3⟩
    have hAsmExit : ∀ (ds : List DigestWords),
        WorkItem.exit addr true ∈ listAppendWorkItem (mkAssumedWorkItems ds) (WorkItem.exit addr true :: todo) ∧
        (∀ w ∈ todo, w ∈ listAppendWorkItem (mkAssumedWorkItems ds) (WorkItem.exit addr true :: todo)) ∧
        (∀ a b, WorkItem.exit a b ∈ listAppendWorkItem (mkAssumedWorkItems ds) (WorkItem.exit addr true :: todo) →
          (a = addr ∧ b = true) ∨ WorkItem.exit a b ∈ todo) := fun ds =>
      ⟨(listAppendWorkItem_mem _ _ _).mpr (Or.inr List.mem_cons_self),
       fun w hw => (listAppendWorkItem_mem _ _ _).mpr (Or.inr (List.mem_cons_of_mem _ hw)),
       fun a b hm => by
         rcases (listAppendWorkItem_mem _ _ _).mp hm with h1 | hm
         · exact False.elim (mkAssumedWorkItems_no_exit ds a b h1)
         · rcases List.mem_cons.mp hm with h2 | h3
           · injection h2 with ha hb; exact Or.inl ⟨ha, hb⟩
           · exact Or.inr h3⟩
    cases hinfo : pc.c.info with
    | quot q =>
      rw [hinfo] at hok; dsimp only at hok ⊢
      cases hqp : verifyAssumedQuotPin rt addr pc.c q with
      | false => rw [hqp] at hok; exact nomatch hok
      | true =>
        rw [hqp] at hok; dsimp only at hok ⊢
        exact ⟨hCache.1, hCache.2.1, hCache.2.2.1, hCache.2.2.2, hAsmExit _⟩
    | axio a =>
      rw [hinfo] at hok; dsimp only at hok ⊢
      cases hq : isQuotSoundKey (keyOfAddr rt addr) with
      | true =>
        rw [hq] at hok; dsimp only at hok ⊢
        cases hqp : verifyAssumedQuotSoundPin rt addr pc.c a with
        | false => rw [hqp] at hok; exact nomatch hok
        | true =>
          rw [hqp] at hok; dsimp only at hok ⊢
          exact ⟨hCache.1, hCache.2.1, hCache.2.2.1, hCache.2.2.2, hAsmExit _⟩
      | false =>
        rw [hq] at hok; dsimp only at hok ⊢
        have hf := finishAssumedRefsStore_invs (s := s) (rt := rt) (addr := addr) (c := pc.c)
          (ac := ac) (refInfo := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfAssumedWConst pc.c)
          (refs := pc.c.refs) (ownerDeps := []) (todo := todo) (usedShare := none) hP hSelf
        exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2 hok⟩
    | iPrj _ blk =>
      rw [hinfo] at hok; dsimp only at hok ⊢
      cases hb : basisKindOfRoleAddr? rt addr with
      | none =>
        rw [hb] at hok; dsimp only at hok ⊢
        exact ⟨hCache.1, hCache.2.1, hCache.2.2.1, hCache.2.2.2, hEnterExit blk⟩
      | some bk =>
        rw [hb] at hok; dsimp only at hok ⊢
        cases hlb : loadBlockCachedStore s st blk with
        | none => rw [hlb] at hok; exact nomatch hok
        | some p0 =>
          obtain ⟨blkC, st0⟩ := p0
          rw [hlb] at hok; dsimp only at hok ⊢
          obtain ⟨hP0, ho0, hos0, ha0⟩ := loadBlockCachedStore_authPred hP hlb
          have hCache0 := cacheAssumedSelf_authPred (ac := ac) (addr := addr) (c := pc.c) hP0 hSelf
          split at hok
          · exact nomatch hok
          · split
            · exact absurd ‹_› ‹_›
            · exact ⟨hCache0.1, hCache0.2.1.trans ho0, hCache0.2.2.1.trans hos0, hCache0.2.2.2.trans ha0, hEnterExit blk⟩
    | cPrj _ _ blk =>
      rw [hinfo] at hok; dsimp only at hok ⊢
      cases hb : basisKindOfRoleAddr? rt addr with
      | none =>
        rw [hb] at hok; dsimp only at hok ⊢
        exact ⟨hCache.1, hCache.2.1, hCache.2.2.1, hCache.2.2.2, hEnterExit blk⟩
      | some bk =>
        rw [hb] at hok; dsimp only at hok ⊢
        cases hlb : loadBlockCachedStore s st blk with
        | none => rw [hlb] at hok; exact nomatch hok
        | some p0 =>
          obtain ⟨blkC, st0⟩ := p0
          rw [hlb] at hok; dsimp only at hok ⊢
          obtain ⟨hP0, ho0, hos0, ha0⟩ := loadBlockCachedStore_authPred hP hlb
          have hCache0 := cacheAssumedSelf_authPred (ac := ac) (addr := addr) (c := pc.c) hP0 hSelf
          split at hok
          · exact nomatch hok
          · split
            · exact absurd ‹_› ‹_›
            · exact ⟨hCache0.1, hCache0.2.1.trans ho0, hCache0.2.2.1.trans hos0, hCache0.2.2.2.trans ha0, hEnterExit blk⟩
    | rPrj idx blk =>
      rw [hinfo] at hok; dsimp only at hok ⊢
      cases hb : basisKindOfRoleAddr? rt addr with
      | some bk =>
        rw [hb] at hok; dsimp only at hok ⊢
        cases hlb : loadBlockCachedStore s st blk with
        | none => rw [hlb] at hok; exact nomatch hok
        | some p0 =>
          obtain ⟨blkC, st0⟩ := p0
          rw [hlb] at hok; dsimp only at hok ⊢
          obtain ⟨hP0, ho0, hos0, ha0⟩ := loadBlockCachedStore_authPred hP hlb
          have hCache0 := cacheAssumedSelf_authPred (ac := ac) (addr := addr) (c := pc.c) hP0 hSelf
          split at hok
          · exact nomatch hok
          · split
            · exact absurd ‹_› ‹_›
            · exact ⟨hCache0.1, hCache0.2.1.trans ho0, hCache0.2.2.1.trans hos0, hCache0.2.2.2.trans ha0, hEnterExit blk⟩
      | none =>
        rw [hb] at hok; dsimp only at hok ⊢
        cases hlb : loadBlockCachedStore s st blk with
        | none => rw [hlb] at hok; exact nomatch hok
        | some p0 =>
          obtain ⟨blkC, st0⟩ := p0
          rw [hlb] at hok; dsimp only at hok ⊢
          obtain ⟨hP0, ho0, hos0, ha0⟩ := loadBlockCachedStore_authPred hP hlb
          cases hu : wConstIsUnsafe blkC with
          | true => rw [hu] at hok; exact nomatch hok
          | false =>
            rw [hu] at hok; dsimp only at hok ⊢
            have hCache0 := cacheAssumedSelf_authPred (ac := ac) (addr := addr) (c := pc.c) hP0 hSelf
            cases hbi : blkC.info with
            | muts ms =>
              rw [hbi] at hok; dsimp only at hok ⊢
              cases hnd : (!wMutConstsNoDefn ms) with
              | true => rw [hnd] at hok; exact nomatch hok
              | false =>
                rw [hnd] at hok; simp only [Bool.false_eq_true, ite_false] at hok ⊢
                cases hi : mutsHasIndc ms with
                | false =>
                  rw [hi] at hok; dsimp only at hok ⊢
                  exact ⟨hCache0.1, hCache0.2.1.trans ho0, hCache0.2.2.1.trans hos0, hCache0.2.2.2.trans ha0, hEnterExit blk⟩
                | true =>
                  rw [hi] at hok; dsimp only at hok ⊢
                  cases h1 : (!Nat.beq (mutsIndcCount ms) 1) with
                  | true => rw [h1] at hok; exact nomatch hok
                  | false =>
                    rw [h1] at hok; simp only [Bool.false_eq_true, ite_false] at hok ⊢
                    cases hbm : blockIsModeledWithPreloadStore s st0 blk with
                    | none => rw [hbm] at hok; exact nomatch hok
                    | some p1 =>
                      obtain ⟨isM, st1⟩ := p1
                      rw [hbm] at hok
                      cases isM with
                      | true => exact nomatch hok
                      | false =>
                        dsimp only at hok ⊢
                        obtain ⟨hP1, ho1, hos1, ha1⟩ := blockIsModeledWithPreloadStore_authPred hP0 hbm
                        cases hn : nthMutConst? idx ms with
                        | none => rw [hn] at hok; exact nomatch hok
                        | some mc =>
                          rw [hn] at hok
                          cases mc with
                          | recr r =>
                            dsimp only at hok ⊢
                            have hf := finishAssumedRefsStore_invs (s := s) (rt := rt) (addr := addr) (c := pc.c)
                              (ac := ac) (refInfo := (collectWRecFollowShare (buildRawWExprTree blkC.sharing)
                                { refs := emptyWConstRefs, visitedShare := .empty } r).refs)
                              (refs := blkC.refs) (ownerDeps := [blk]) (st := st1) (todo := todo)
                              (usedShare := some (collectWRecFollowShare (buildRawWExprTree blkC.sharing)
                                { refs := emptyWConstRefs, visitedShare := .empty } r).visitedShare) hP1 hSelf
                            exact ⟨hf.1, (hf.2.1.trans ho1).trans ho0, (hf.2.2.1.trans hos1).trans hos0,
                              (hf.2.2.2.1.trans ha1).trans ha0, hf.2.2.2.2 hok⟩
                          | indc _ | defn _ => exact nomatch hok
            | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
              rw [hbi] at hok; dsimp only at hok ⊢
              exact ⟨hCache0.1, hCache0.2.1.trans ho0, hCache0.2.2.1.trans hos0, hCache0.2.2.2.trans ha0, hEnterExit blk⟩
    | dPrj idx blk =>
      rw [hinfo] at hok; dsimp only at hok ⊢
      cases hres : ((basisKindOfRoleAddr? rt addr).isSome || keyListContainsFO reservedBasisNames (keyOfAddr rt addr)) with
      | true => rw [hres] at hok; exact nomatch hok
      | false =>
        rw [hres] at hok; simp only [Bool.false_eq_true, ite_false] at hok ⊢
        cases hown : (addrSetContains ownedSet blk || addrSetContains st.adviceSet blk) with
        | true =>
          rw [hown] at hok; dsimp only at hok ⊢
          exact ⟨hCache.1, hCache.2.1, hCache.2.2.1, hCache.2.2.2, hEnterExit blk⟩
        | false =>
          rw [hown] at hok; dsimp only at hok ⊢
          cases hlb : loadBlockCachedStore s st blk with
          | none => rw [hlb] at hok; exact nomatch hok
          | some p0 =>
            obtain ⟨blkC, st0⟩ := p0
            rw [hlb] at hok; dsimp only at hok ⊢
            obtain ⟨hP0, ho0, hos0, ha0⟩ := loadBlockCachedStore_authPred hP hlb
            cases hu : wConstIsUnsafe blkC with
            | true => rw [hu] at hok; exact nomatch hok
            | false =>
              rw [hu] at hok; dsimp only at hok ⊢
              cases hbi : blkC.info with
              | muts ms =>
                rw [hbi] at hok; dsimp only at hok ⊢
                cases hbad : (mutsHasIndc ms || !wMutConstsAllDefn ms) with
                | true => rw [hbad] at hok; exact nomatch hok
                | false =>
                  rw [hbad] at hok; simp only [Bool.false_eq_true, ite_false] at hok ⊢
                  cases hn : nthMutConst? idx ms with
                  | none => rw [hn] at hok; exact nomatch hok
                  | some mc =>
                    rw [hn] at hok
                    cases mc with
                    | defn d =>
                      dsimp only at hok ⊢
                      cases h1 : resolveRefAddrsTree _ _ with
                      | none => rw [h1] at hok; exact nomatch hok
                      | some cDeps =>
                        rw [h1] at hok; dsimp only at hok ⊢
                        cases h2 : resolveRefAddrsTree _ _ with
                        | none => rw [h2] at hok; exact nomatch hok
                        | some bDeps =>
                          rw [h2] at hok; dsimp only at hok ⊢
                          cases h3 : loadBlobsStore s bDeps st0.blobs with
                          | none => rw [h3] at hok; exact nomatch hok
                          | some blobs' =>
                            rw [h3] at hok; dsimp only at hok ⊢
                            cases h4 : resolveRecurSiblingAddrs blake3PureWords blk idx ms _ with
                            | none => rw [h4] at hok; exact nomatch hok
                            | some recurDeps =>
                              rw [h4] at hok; dsimp only at hok ⊢
                              have hNext : ∀ (implDeps : List DigestWords),
                                  let nt := listAppendWorkItem (mkAssumedWorkItems cDeps)
                                    (listAppendWorkItem (mkAssumedWorkItems recurDeps)
                                      (listAppendWorkItem (mkAssumedWorkItems implDeps)
                                        (.exit addr true :: todo)))
                                  WorkItem.exit addr true ∈ nt ∧
                                  (∀ w ∈ todo, w ∈ nt) ∧
                                  (∀ a b, WorkItem.exit a b ∈ nt → (a = addr ∧ b = true) ∨ WorkItem.exit a b ∈ todo) := by
                                intro implDeps
                                refine ⟨?_, ?_, ?_⟩
                                · rw [listAppendWorkItem_mem]; right; rw [listAppendWorkItem_mem]; right
                                  rw [listAppendWorkItem_mem]; right; exact List.mem_cons_self
                                · intro w hw
                                  rw [listAppendWorkItem_mem]; right; rw [listAppendWorkItem_mem]; right
                                  rw [listAppendWorkItem_mem]; right; exact List.mem_cons_of_mem _ hw
                                · intro a b hm
                                  rcases (listAppendWorkItem_mem _ _ _).mp hm with h1 | hm
                                  · exact False.elim (mkAssumedWorkItems_no_exit _ a b h1)
                                  · rcases (listAppendWorkItem_mem _ _ _).mp hm with h2 | hm
                                    · exact False.elim (mkAssumedWorkItems_no_exit _ a b h2)
                                    · rcases (listAppendWorkItem_mem _ _ _).mp hm with h3 | hm
                                      · exact False.elim (mkAssumedWorkItems_no_exit _ a b h3)
                                      · rcases List.mem_cons.mp hm with hEq | hTodo
                                        · injection hEq with ha hb; exact Or.inl ⟨ha, hb⟩
                                        · exact Or.inr hTodo
                              cases d.kind with
                              | defn =>
                                have hord := recordLoadedConst_order_eq { addr, c := pc.c, hintTag := s.readHint addr } { st0 with blobs := blobs' }
                                exact ⟨constTrieAuthPred_recordLoadedConst hP0 hSelf,
                                  hord.1.trans ho0, hord.2.1.trans hos0, hord.2.2.trans ha0, hNext _⟩
                              | thm | opaq =>
                                cases ac with
                                | true => exact ⟨hP0, ho0, hos0, ha0, hNext _⟩
                                | false =>
                                  have hord := recordLoadedConst_order_eq { addr, c := pc.c, hintTag := 0 } { st0 with blobs := blobs' }
                                  exact ⟨constTrieAuthPred_recordLoadedConst hP0 hSelf,
                                    hord.1.trans ho0, hord.2.1.trans hos0, hord.2.2.trans ha0, hNext _⟩
                    | indc _ | recr _ => exact nomatch hok
              | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
                rw [hbi] at hok; exact nomatch hok
    | muts ms =>
      rw [hinfo] at hok; dsimp only at hok ⊢
      cases hi : mutsHasIndc ms with
      | false =>
        rw [hi] at hok; dsimp only at hok ⊢
        have hf := finishAssumedRefsStore_invs (s := s) (rt := rt) (addr := addr) (c := pc.c)
          (ac := ac) (refInfo := match mutsHasThmOrOpaq ms with
            | true => usedRefIdxsOfAssumedWConst pc.c
            | false => match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c)
          (refs := pc.c.refs) (ownerDeps := []) (todo := todo) (usedShare := none) hP hSelf
        exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2 hok⟩
      | true =>
        rw [hi] at hok; dsimp only at hok ⊢
        cases hnd : (!wMutConstsNoDefn ms) with
        | true => rw [hnd] at hok; exact nomatch hok
        | false =>
          rw [hnd] at hok; simp only [Bool.false_eq_true, ite_false] at hok ⊢
          cases hfi : findFirstIndc 0 ms with
        | none => rw [hfi] at hok; exact nomatch hok
        | some pF =>
          obtain ⟨firstPos, firstInd⟩ := pF
          rw [hfi] at hok; dsimp only at hok ⊢
          cases hbk : basisKindOfKey? (keyOfAddr rt (mutMemberProjAddr blake3PureWords addr firstPos (.indc firstInd))) with
          | some bk =>
            rw [hbk] at hok; dsimp only at hok ⊢
            cases hcb : isCanonicalBasisMutsBlock rt blake3PureWords bk addr pc.c ms with
            | false => rw [hcb] at hok; exact nomatch hok
            | true =>
              rw [hcb] at hok; dsimp only at hok ⊢
              refine ⟨hCache.1, hCache.2.1, hCache.2.2.1, hCache.2.2.2,
                List.mem_cons_self, fun w hw => List.mem_cons_of_mem _ hw, fun a b hm => ?_⟩
              rcases List.mem_cons.mp hm with hEq | hT
              · injection hEq with ha hb; exact Or.inl ⟨ha, hb⟩
              · exact Or.inr hT
          | none =>
            rw [hbk] at hok; dsimp only at hok ⊢
            cases h1 : Nat.beq (mutsIndcCount ms) 1 with
            | false =>
              rw [h1] at hok; dsimp only at hok ⊢
              have hf := finishAssumedRefsStore_invs (s := s) (rt := rt) (addr := addr) (c := pc.c)
                (ac := ac) (refInfo := (collectWIndMutsOnlyRefs (buildRawWExprTree pc.c.sharing)
                  { refs := emptyWConstRefs, visitedShare := .empty } ms).refs)
                (refs := pc.c.refs) (ownerDeps := []) (todo := todo)
                (usedShare := some (collectWIndMutsOnlyRefs (buildRawWExprTree pc.c.sharing)
                  { refs := emptyWConstRefs, visitedShare := .empty } ms).visitedShare) hP hSelf
              exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2 hok⟩
            | true =>
              rw [h1] at hok; dsimp only at hok ⊢
              cases hcr : collectNestedContainerRefs blake3PureWords addr pc.c ms with
              | none => rw [hcr] at hok; exact nomatch hok
              | some candRefs =>
                rw [hcr] at hok; dsimp only at hok ⊢
                cases hpre : preloadBlockRefsStore s st candRefs with
                | none => rw [hpre] at hok; exact nomatch hok
                | some stPre =>
                  rw [hpre] at hok; dsimp only at hok ⊢
                  obtain ⟨hPpre, hoPre, hosPre, haPre⟩ := preloadBlockRefsStore_authPred candRefs hP hpre
                  have hf := finishAssumedRefsStore_invs (s := s) (rt := rt) (addr := addr) (c := pc.c)
                    (ac := ac) (refInfo := (collectWIndMutsOnlyRefs (buildRawWExprTree pc.c.sharing)
                      { refs := emptyWConstRefs, visitedShare := .empty } ms).refs)
                    (refs := pc.c.refs) (ownerDeps := []) (st := stPre) (todo := todo)
                    (usedShare := some (collectWIndMutsOnlyRefs (buildRawWExprTree pc.c.sharing)
                      { refs := emptyWConstRefs, visitedShare := .empty } ms).visitedShare) hPpre hSelf
                  exact ⟨hf.1, hf.2.1.trans hoPre, hf.2.2.1.trans hosPre, hf.2.2.2.1.trans haPre, hf.2.2.2.2 hok⟩
    | defn d =>
      rw [hinfo] at hok; dsimp only at hok ⊢
      cases hk : d.kind with
      | thm | opaq =>
        rw [hk] at hok; dsimp only at hok ⊢
        cases hre : pc.refsExact with
        | true =>
          rw [hre] at hok; dsimp only at hok ⊢
          have hf := finishAssumedRefsStore_invs (s := s) (rt := rt) (addr := addr) (c := pc.c)
            (ac := ac) (refInfo := pc.usedRefs) (refs := pc.c.refs) (ownerDeps := []) (todo := todo)
            (usedShare := some .empty) hP hSelf
          exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2 hok⟩
        | false =>
          rw [hre] at hok; dsimp only at hok ⊢
          have hf := finishAssumedRefsStore_invs (s := s) (rt := rt) (addr := addr) (c := pc.c)
            (ac := ac) (refInfo := (collectWExprRefsFollowShareFuel (buildRawWExprTree pc.c.sharing)
              wExprDepthFuel { refs := emptyWConstRefs, visitedShare := .empty } d.typ).refs)
            (refs := pc.c.refs) (ownerDeps := []) (todo := todo)
            (usedShare := some (collectWExprRefsFollowShareFuel (buildRawWExprTree pc.c.sharing)
              wExprDepthFuel { refs := emptyWConstRefs, visitedShare := .empty } d.typ).visitedShare) hP hSelf
          exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2 hok⟩
      | defn =>
        rw [hk] at hok; dsimp only at hok ⊢
        have hf := finishAssumedRefsStore_invs (s := s) (rt := rt) (addr := addr) (c := pc.c)
          (ac := ac) (refInfo := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c)
          (refs := pc.c.refs) (ownerDeps := []) (todo := todo) (usedShare := none) hP hSelf
        exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2 hok⟩
    | recr r =>
      rw [hinfo] at hok; dsimp only at hok ⊢
      have hfin : (finishAssumedRefsStore s rt addr pc.c ac
          (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c)
          pc.c.refs [] st todo).ok = true →
          ConstTrieAuthPred s P (finishAssumedRefsStore s rt addr pc.c ac
            (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c)
            pc.c.refs [] st todo).st.consts ∧
          (finishAssumedRefsStore s rt addr pc.c ac
            (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c)
            pc.c.refs [] st todo).st.order = st.order ∧
          (finishAssumedRefsStore s rt addr pc.c ac
            (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c)
            pc.c.refs [] st todo).st.orderSet = st.orderSet ∧
          (finishAssumedRefsStore s rt addr pc.c ac
            (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c)
            pc.c.refs [] st todo).st.assumedSet = st.assumedSet ∧
          WorkItem.exit addr true ∈ (finishAssumedRefsStore s rt addr pc.c ac
            (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c)
            pc.c.refs [] st todo).nextTodo ∧
          (∀ w ∈ todo, w ∈ (finishAssumedRefsStore s rt addr pc.c ac
            (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c)
            pc.c.refs [] st todo).nextTodo) ∧
          (∀ a b, WorkItem.exit a b ∈ (finishAssumedRefsStore s rt addr pc.c ac
            (match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c)
            pc.c.refs [] st todo).nextTodo → (a = addr ∧ b = true) ∨ WorkItem.exit a b ∈ todo) := fun hfOk => by
        have hf := finishAssumedRefsStore_invs (s := s) (rt := rt) (addr := addr) (c := pc.c)
          (ac := ac) (refInfo := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c)
          (refs := pc.c.refs) (ownerDeps := []) (todo := todo) (usedShare := none) hP hSelf
        exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2 hfOk⟩
      cases hbk : basisKindOfRoleAddr? rt addr with
      | none =>
        rw [hbk] at hok; dsimp only at hok ⊢
        exact hfin hok
      | some bk =>
        rw [hbk] at hok; dsimp only at hok ⊢
        cases hpin : verifyBasisStandaloneRecPin rt bk addr pc.c r with
        | false => rw [hpin] at hok; exact nomatch hok
        | true =>
          rw [hpin] at hok; dsimp only at hok ⊢
          exact hfin hok

private theorem collectOwnedNodeStore_invs {s : Store} {rt : WRoleTable} {useAssumed : Bool}
    {asmSet ownedSet : AddrNatTrie} {P : DigestWords → Prop} {addr : DigestWords}
    {pc : ParsedWConst} {ac childEnforce : Bool} {st : LoadedEnv} {todo : List WorkItem}
    (hP : ConstTrieAuthPred s P st.consts)
    (hSelf : ∃ raw pc', s.readConst addr = some raw ∧ pc.c = pc'.c ∧
      (parseWConstantWithRefs raw = some pc' ∨ (P addr ∧ parseWConstantAssumedWithRefs raw = some pc')))
    (hok : (collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc ac childEnforce st todo).ok = true) :
    let r := collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc ac childEnforce st todo
    ConstTrieAuthPred s P r.st.consts ∧
    r.st.order = st.order ∧ r.st.orderSet = st.orderSet ∧ r.st.assumedSet = st.assumedSet ∧
    WorkItem.exit addr false ∈ r.nextTodo ∧
    (∀ w ∈ todo, w ∈ r.nextTodo) ∧
    (∀ a b, WorkItem.exit a b ∈ r.nextTodo → (a = addr ∧ b = false) ∨ WorkItem.exit a b ∈ todo) := by
  unfold collectOwnedNodeStore at hok ⊢
  dsimp only at hok ⊢
  cases hu : wConstIsUnsafe pc.c with
  | true => rw [hu] at hok; exact nomatch hok
  | false =>
    rw [hu] at hok; dsimp only at hok ⊢
    cases h1 : resolveRefAddrsTree _ _ with
    | none => rw [h1] at hok; exact nomatch hok
    | some cDeps =>
      rw [h1] at hok; dsimp only at hok ⊢
      cases h2 : resolveRefAddrsTree _ _ with
      | none => rw [h2] at hok; exact nomatch hok
      | some bDeps =>
        rw [h2] at hok; dsimp only at hok ⊢
        cases h3 : loadBlobsStore s bDeps st.blobs with
        | none => rw [h3] at hok; exact nomatch hok
        | some blobs' =>
          rw [h3] at hok; dsimp only at hok ⊢
          have hWrap : ∀ (implDeps childDeps : List DigestWords) (tailTodo : List WorkItem),
              WorkItem.exit addr false ∈ tailTodo →
              (∀ w ∈ todo, w ∈ tailTodo) →
              (∀ a b, WorkItem.exit a b ∈ tailTodo → (a = addr ∧ b = false) ∨ WorkItem.exit a b ∈ todo) →
              let nt := listAppendWorkItem (mkWorkItems childEnforce (constOwnerDeps pc.c.info))
                (listAppendWorkItem (mkWorkItems childEnforce cDeps)
                  (listAppendWorkItem (mkWorkItems false implDeps)
                    (listAppendWorkItem (mkWorkItems false childDeps) tailTodo)))
              WorkItem.exit addr false ∈ nt ∧
              (∀ w ∈ todo, w ∈ nt) ∧
              (∀ a b, WorkItem.exit a b ∈ nt → (a = addr ∧ b = false) ∨ WorkItem.exit a b ∈ todo) := by
            intro implDeps childDeps tailTodo ht1 ht2 ht3
            refine ⟨?_, ?_, ?_⟩
            · rw [listAppendWorkItem_mem]; right; rw [listAppendWorkItem_mem]; right
              rw [listAppendWorkItem_mem]; right; rw [listAppendWorkItem_mem]; right; exact ht1
            · intro w hw
              rw [listAppendWorkItem_mem]; right; rw [listAppendWorkItem_mem]; right
              rw [listAppendWorkItem_mem]; right; rw [listAppendWorkItem_mem]; right; exact ht2 w hw
            · intro a b hm
              rcases (listAppendWorkItem_mem _ _ _).mp hm with h1 | hm
              · exact False.elim (mkWorkItems_no_exit _ _ a b h1)
              · rcases (listAppendWorkItem_mem _ _ _).mp hm with h2 | hm
                · exact False.elim (mkWorkItems_no_exit _ _ a b h2)
                · rcases (listAppendWorkItem_mem _ _ _).mp hm with h3 | hm
                  · exact False.elim (mkWorkItems_no_exit _ _ a b h3)
                  · rcases (listAppendWorkItem_mem _ _ _).mp hm with h4 | hm
                    · exact False.elim (mkWorkItems_no_exit _ _ a b h4)
                    · exact ht3 a b hm
          cases hac : ac with
          | true =>
            rw [hac] at hok; dsimp only at hok ⊢
            cases hevOk : (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) { st with blobs := blobs' }).ok with
            | false => rw [hevOk] at hok; exact nomatch hok
            | true =>
              dsimp only
              have hEv := loadEvProofsStore_authPred (s := s) (rt := rt) (evProofAddrsForDivMod rt addr)
                { st with blobs := blobs' } hP
              refine ⟨hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2, hWrap _ _ _ ?_ ?_ ?_⟩
              · split
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_self
              · intro w hw; split
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
                · exact List.mem_cons_of_mem _ hw
              · intro a b hm; split at hm
                · rcases List.mem_cons.mp hm with hC | hm
                  · exact nomatch hC
                  · rcases List.mem_cons.mp hm with hEq | hT
                    · injection hEq with ha hb; exact Or.inl ⟨ha, hb⟩
                    · exact Or.inr hT
                · rcases List.mem_cons.mp hm with hEq | hT
                  · injection hEq with ha hb; exact Or.inl ⟨ha, hb⟩
                  · exact Or.inr hT
          | false =>
            rw [hac] at hok; dsimp only at hok ⊢
            cases hre : pc.refsExact with
            | true =>
              rw [hre] at hok; dsimp only at hok ⊢
              have hord := recordLoadedConst_order_eq
                { addr := addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                  usedRefs := pc.usedRefs, refsExact := true }
                { st with blobs := blobs' }
              have hP1 := constTrieAuthPred_recordLoadedConst
                (lc :=
                  { addr := addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                    usedRefs := pc.usedRefs, refsExact := true })
                (st := { st with blobs := blobs' }) hP hSelf
              cases hevOk : (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr)
                  (recordLoadedConst
                    { addr := addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                      usedRefs := pc.usedRefs, refsExact := true }
                    { st with blobs := blobs' })).ok with
              | false => rw [hevOk] at hok; exact nomatch hok
              | true =>
                dsimp only
                have hEv := loadEvProofsStore_authPred (s := s) (rt := rt) (evProofAddrsForDivMod rt addr) _ hP1
                refine ⟨hEv.1, hEv.2.1.trans hord.1, hEv.2.2.1.trans hord.2.1, hEv.2.2.2.trans hord.2.2,
                  hWrap _ _ _ ?_ ?_ ?_⟩
                · split
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_self
                · intro w hw; split
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
                  · exact List.mem_cons_of_mem _ hw
                · intro a b hm; split at hm
                  · rcases List.mem_cons.mp hm with hC | hm
                    · exact nomatch hC
                    · rcases List.mem_cons.mp hm with hEq | hT
                      · injection hEq with ha hb; exact Or.inl ⟨ha, hb⟩
                      · exact Or.inr hT
                  · rcases List.mem_cons.mp hm with hEq | hT
                    · injection hEq with ha hb; exact Or.inl ⟨ha, hb⟩
                    · exact Or.inr hT
            | false =>
              rw [hre] at hok; dsimp only at hok ⊢
              have hord := recordLoadedConst_order_eq
                { addr := addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                  usedRefs := usedRefIdxsOfWConst pc.c, refsExact := true }
                { st with blobs := blobs' }
              have hP1 := constTrieAuthPred_recordLoadedConst
                (lc :=
                  { addr := addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                    usedRefs := usedRefIdxsOfWConst pc.c, refsExact := true })
                (st := { st with blobs := blobs' }) hP hSelf
              cases hevOk : (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr)
                  (recordLoadedConst
                    { addr := addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                      usedRefs := usedRefIdxsOfWConst pc.c, refsExact := true }
                    { st with blobs := blobs' })).ok with
              | false => rw [hevOk] at hok; exact nomatch hok
              | true =>
                dsimp only
                have hEv := loadEvProofsStore_authPred (s := s) (rt := rt) (evProofAddrsForDivMod rt addr) _ hP1
                refine ⟨hEv.1, hEv.2.1.trans hord.1, hEv.2.2.1.trans hord.2.1, hEv.2.2.2.trans hord.2.2,
                  hWrap _ _ _ ?_ ?_ ?_⟩
                · split
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_self
                · intro w hw; split
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
                  · exact List.mem_cons_of_mem _ hw
                · intro a b hm; split at hm
                  · rcases List.mem_cons.mp hm with hC | hm
                    · exact nomatch hC
                    · rcases List.mem_cons.mp hm with hEq | hT
                      · injection hEq with ha hb; exact Or.inl ⟨ha, hb⟩
                      · exact Or.inr hT
                  · rcases List.mem_cons.mp hm with hEq | hT
                    · injection hEq with ha hb; exact Or.inl ⟨ha, hb⟩
                    · exact Or.inr hT

/-- Exit-uniqueness invariant for a single target in `collectStoreFuel`. -/
private def TargetExitInv (target : DigestWords) (todo : List WorkItem) (visiting : AddrNatTrie) : Prop :=
  (∀ b, WorkItem.exit target b ∈ todo → addrSetContains visiting target = true) ∧
  ¬ (WorkItem.exit target false ∈ todo ∧ WorkItem.exit target true ∈ todo)

/-- Either `target` is full-parsed (`parseWConstantWithRefs`) in `st.consts`, OR `target` is
already marked assumed, OR `.exit target true` is queued while `target` is not yet in `orderSet`. -/
private def TargetFullOrAssumed (s : Store) (target : DigestWords)
    (todo : List WorkItem) (st : LoadedEnv) : Prop :=
  ConstTrieAuthPred s (fun a => a ≠ target) st.consts ∨
  addrSetContains st.assumedSet target = true ∨
  (WorkItem.exit target true ∈ todo ∧ addrSetContains st.orderSet target = false)

/-- Order-tracking invariant proving `target ∈ stFinal.order` whenever `s.absent target = false`. -/
private def TargetOrderTracked (target : DigestWords) (todo : List WorkItem)
    (visiting : AddrNatTrie) (st : LoadedEnv) : Prop :=
  (target ∈ st.order ∨ (∃ e f, WorkItem.enter target e f ∈ todo) ∨ (∃ b, WorkItem.exit target b ∈ todo)) ∧
  (addrSetContains st.orderSet target = true → target ∈ st.order) ∧
  (addrSetContains visiting target = true → target ∈ st.order ∨ ∃ b, WorkItem.exit target b ∈ todo)

private theorem collectStoreFuel_both_invs {s : Store} {rt : WRoleTable}
    {useAssumed strictOwned : Bool} {asmSet ownedSet : AddrNatTrie} {target : DigestWords} :
    ∀ (fuel : Nat) (todo : List WorkItem) (visiting : AddrNatTrie) (st st' : LoadedEnv),
      ConstTrieAuthBoth s st.consts →
      AddrTrieDepthLe 8 visiting →
      AddrTrieDepthLe 8 st.orderSet →
      AddrTrieDepthLe 8 st.assumedSet →
      TargetExitInv target todo visiting →
      TargetFullOrAssumed s target todo st →
      (s.absent target = false → TargetOrderTracked target todo visiting st) →
      collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel todo visiting st = some st' →
      ConstTrieAuthBoth s st'.consts ∧
      (addrSetContains st'.assumedSet target = false →
        ConstTrieAuthPred s (fun a => a ≠ target) st'.consts) ∧
      (s.absent target = false → target ∈ st'.order)
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | _ + 1, [], _, st, st', hB, _, _, _, _, hFA, hOrd, h => by
    cases h
    refine ⟨hB, fun hNotAsm => ?_, fun hNotAbs => ?_⟩
    · rcases hFA with hFull | hAsm | ⟨hEx, _⟩
      · exact hFull
      · rw [hNotAsm] at hAsm; exact nomatch hAsm
      · exact nomatch hEx
    · obtain ⟨hTr, _, _⟩ := hOrd hNotAbs
      rcases hTr with hIn | ⟨_, _, hEn⟩ | ⟨_, hEx⟩
      · exact (listReverseDigestWords_mem st.order target).mpr hIn
      · exact nomatch hEn
      · exact nomatch hEx
  | fuel + 1, item :: todo, visiting, st, st', hB, hdV, hdO, hdA, hExInv, hFA, hOrd, h => by
    unfold collectStoreFuel at h
    cases item with
    | exit addr isAssumed =>
      dsimp only at h
      have hExInv' : TargetExitInv target todo visiting :=
        ⟨fun b hm => hExInv.1 b (List.mem_cons_of_mem _ hm),
         fun ⟨h1, h2⟩ => hExInv.2 ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩⟩
      cases hOs : addrSetContains st.orderSet addr with
      | true =>
        rw [hOs] at h; dsimp only at h
        have hFA' : TargetFullOrAssumed s target todo st := by
          rcases hFA with h1 | h2 | ⟨hEx, hNotOs⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · rcases List.mem_cons.mp hEx with hEq | hRest
            · injection hEq with ha _; subst ha
              rw [hOs] at hNotOs; exact nomatch hNotOs
            · exact Or.inr (Or.inr ⟨hRest, hNotOs⟩)
        have hOrd' : s.absent target = false → TargetOrderTracked target todo visiting st := by
          intro hNotAbs
          obtain ⟨hTr, hOsImp, hVisImp⟩ := hOrd hNotAbs
          refine ⟨?_, hOsImp, ?_⟩
          · rcases hTr with hIn | ⟨e, f, hEn⟩ | ⟨b, hEx⟩
            · exact Or.inl hIn
            · rcases List.mem_cons.mp hEn with hEq | hRest
              · exact nomatch hEq
              · exact Or.inr (Or.inl ⟨e, f, hRest⟩)
            · rcases List.mem_cons.mp hEx with hEq | hRest
              · injection hEq with ha _; subst ha; exact Or.inl (hOsImp hOs)
              · exact Or.inr (Or.inr ⟨b, hRest⟩)
          · intro hv
            rcases hVisImp hv with hIn | ⟨b, hEx⟩
            · exact Or.inl hIn
            · rcases List.mem_cons.mp hEx with hEq | hRest
              · injection hEq with ha _; subst ha; exact Or.inl (hOsImp hOs)
              · exact Or.inr ⟨b, hRest⟩
        exact collectStoreFuel_both_invs fuel todo visiting st st' hB hdV hdO hdA hExInv' hFA' hOrd' h
      | false =>
        rw [hOs] at h; dsimp only at h
        let assumed' := match isAssumed with | true => addrSetInsert st.assumedSet addr | false => st.assumedSet
        have hdA' : AddrTrieDepthLe 8 assumed' := by
          cases isAssumed
          · exact hdA
          · exact addrSetInsert_depthLe hdA addr
        have hFA' : TargetFullOrAssumed s target todo
            { st with orderSet := addrSetInsert st.orderSet addr, order := addr :: st.order, assumedSet := assumed' } := by
          by_cases hat : target = addr
          · subst hat
            cases isAssumed with
            | true =>
              exact Or.inr (Or.inl (addrSetContains_insert_self hdA target))
            | false =>
              rcases hFA with h1 | h2 | ⟨hEx, _⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact False.elim (hExInv.2 ⟨List.mem_cons_self, hEx⟩)
          · rcases hFA with h1 | h2 | ⟨hEx, hNotOs⟩
            · exact Or.inl h1
            · refine Or.inr (Or.inl ?_)
              cases isAssumed with
              | false => exact h2
              | true => exact addrSetContains_insert_mono hdA h2
            · rcases List.mem_cons.mp hEx with hEq | hRest
              · injection hEq with ha _; exact absurd ha hat
              · exact Or.inr (Or.inr ⟨hRest, by rw [addrSetContains_insert_ne st.orderSet hat]; exact hNotOs⟩)
        have hOrd' : s.absent target = false → TargetOrderTracked target todo visiting
            { st with orderSet := addrSetInsert st.orderSet addr, order := addr :: st.order, assumedSet := assumed' } := by
          intro hNotAbs
          obtain ⟨hTr, hOsImp, hVisImp⟩ := hOrd hNotAbs
          by_cases hat : target = addr
          · subst hat
            exact ⟨Or.inl List.mem_cons_self, fun _ => List.mem_cons_self, fun _ => Or.inl List.mem_cons_self⟩
          · refine ⟨?_, ?_, ?_⟩
            · rcases hTr with hIn | ⟨e, f, hEn⟩ | ⟨b, hEx⟩
              · exact Or.inl (List.mem_cons_of_mem _ hIn)
              · rcases List.mem_cons.mp hEn with hEq | hRest
                · exact nomatch hEq
                · exact Or.inr (Or.inl ⟨e, f, hRest⟩)
              · rcases List.mem_cons.mp hEx with hEq | hRest
                · injection hEq with ha _; exact absurd ha hat
                · exact Or.inr (Or.inr ⟨b, hRest⟩)
            · intro hos
              rw [addrSetContains_insert_ne st.orderSet hat] at hos
              exact List.mem_cons_of_mem _ (hOsImp hos)
            · intro hv
              rcases hVisImp hv with hIn | ⟨b, hEx⟩
              · exact Or.inl (List.mem_cons_of_mem _ hIn)
              · rcases List.mem_cons.mp hEx with hEq | hRest
                · injection hEq with ha _; exact absurd ha hat
                · exact Or.inr ⟨b, hRest⟩
        exact collectStoreFuel_both_invs fuel todo visiting
          { st with orderSet := addrSetInsert st.orderSet addr, order := addr :: st.order, assumedSet := assumed' }
          st' hB hdV (addrSetInsert_depthLe hdO addr) hdA' hExInv' hFA' hOrd' h
    | checkModel addr =>
      dsimp only at h
      have hm := loadModelAdviceStore_authPred (s := s) (rt := rt) (blk := addr) (asmSet := asmSet) hB
      cases hok : (loadModelAdviceStore s rt addr st asmSet).ok with
      | false => rw [hok] at h; exact nomatch h
      | true =>
        rw [hok] at h; dsimp only at h
        let r := loadModelAdviceStore s rt addr st asmSet
        have hExInv' : TargetExitInv target (listAppendWorkItem r.nextWork todo) visiting :=
          ⟨fun b hm' => by
            rcases (listAppendWorkItem_mem _ _ _).mp hm' with hN | hT
            · exact False.elim (hm.2.2.2.2 target b hN)
            · exact hExInv.1 b (List.mem_cons_of_mem _ hT),
           fun ⟨h1, h2⟩ => by
            rcases (listAppendWorkItem_mem _ _ _).mp h1 with hN | h1'
            · exact hm.2.2.2.2 target false hN
            · rcases (listAppendWorkItem_mem _ _ _).mp h2 with hN | h2'
              · exact hm.2.2.2.2 target true hN
              · exact hExInv.2 ⟨List.mem_cons_of_mem _ h1', List.mem_cons_of_mem _ h2'⟩⟩
        have hFA' : TargetFullOrAssumed s target (listAppendWorkItem r.nextWork todo) r.st := by
          rcases hFA with h1 | h2 | ⟨hEx, hNotOs⟩
          · exact Or.inl (loadModelAdviceStore_authPred (s := s) (rt := rt) (blk := addr) (asmSet := asmSet) h1).1
          · exact Or.inr (Or.inl (hm.2.2.2.1.symm ▸ h2))
          · rcases List.mem_cons.mp hEx with hEq | hRest
            · exact nomatch hEq
            · exact Or.inr (Or.inr ⟨(listAppendWorkItem_mem _ _ _).mpr (Or.inr hRest), hm.2.2.1.symm ▸ hNotOs⟩)
        have hOrd' : s.absent target = false →
            TargetOrderTracked target (listAppendWorkItem r.nextWork todo) visiting r.st := by
          intro hNotAbs
          obtain ⟨hTr, hOsImp, hVisImp⟩ := hOrd hNotAbs
          unfold TargetOrderTracked
          rw [hm.2.1, hm.2.2.1]
          refine ⟨?_, hOsImp, ?_⟩
          · rcases hTr with hIn | ⟨e, f, hEn⟩ | ⟨b, hEx⟩
            · exact Or.inl hIn
            · rcases List.mem_cons.mp hEn with hEq | hRest
              · exact nomatch hEq
              · exact Or.inr (Or.inl ⟨e, f, (listAppendWorkItem_mem _ _ _).mpr (Or.inr hRest)⟩)
            · rcases List.mem_cons.mp hEx with hEq | hRest
              · exact nomatch hEq
              · exact Or.inr (Or.inr ⟨b, (listAppendWorkItem_mem _ _ _).mpr (Or.inr hRest)⟩)
          · intro hv
            rcases hVisImp hv with hIn | ⟨b, hEx⟩
            · exact Or.inl hIn
            · rcases List.mem_cons.mp hEx with hEq | hRest
              · exact nomatch hEq
              · exact Or.inr ⟨b, (listAppendWorkItem_mem _ _ _).mpr (Or.inr hRest)⟩
        exact collectStoreFuel_both_invs fuel _ visiting r.st st' hm.1 hdV
          (hm.2.2.1.symm ▸ hdO) (hm.2.2.2.1.symm ▸ hdA) hExInv' hFA' hOrd' h
    | enter addr enforceOwned fromAssumed =>
      dsimp only at h
      have hExInvDrop : TargetExitInv target todo visiting :=
        ⟨fun b hm => hExInv.1 b (List.mem_cons_of_mem _ hm),
         fun ⟨h1, h2⟩ => hExInv.2 ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩⟩
      have hFADrop : TargetFullOrAssumed s target todo st := by
        rcases hFA with h1 | h2 | ⟨hEx, hNotOs⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · rcases List.mem_cons.mp hEx with hEq | hRest
          · exact nomatch hEq
          · exact Or.inr (Or.inr ⟨hRest, hNotOs⟩)
      split at h
      · exact nomatch h
      · cases hSeen : (addrSetContains st.orderSet addr || addrSetContains visiting addr) with
        | true =>
          rw [hSeen] at h; dsimp only at h
          have hOrd' : s.absent target = false → TargetOrderTracked target todo visiting st := by
            intro hNotAbs
            obtain ⟨hTr, hOsImp, hVisImp⟩ := hOrd hNotAbs
            refine ⟨?_, hOsImp, ?_⟩
            · rcases hTr with hIn | ⟨e, f, hEn⟩ | ⟨b, hEx⟩
              · exact Or.inl hIn
              · rcases List.mem_cons.mp hEn with hEq | hRest
                · injection hEq with ha _ _; subst ha
                  rcases (Bool.or_eq_true _ _).mp hSeen with hOs | hVis
                  · exact Or.inl (hOsImp hOs)
                  · rcases hVisImp hVis with hIn' | ⟨b, hEx'⟩
                    · exact Or.inl hIn'
                    · rcases List.mem_cons.mp hEx' with hEq' | hRest'
                      · exact nomatch hEq'
                      · exact Or.inr (Or.inr ⟨b, hRest'⟩)
                · exact Or.inr (Or.inl ⟨e, f, hRest⟩)
              · rcases List.mem_cons.mp hEx with hEq | hRest
                · exact nomatch hEq
                · exact Or.inr (Or.inr ⟨b, hRest⟩)
            · intro hv
              rcases hVisImp hv with hIn | ⟨b, hEx⟩
              · exact Or.inl hIn
              · rcases List.mem_cons.mp hEx with hEq | hRest
                · exact nomatch hEq
                · exact Or.inr ⟨b, hRest⟩
          exact collectStoreFuel_both_invs fuel todo visiting st st' hB hdV hdO hdA hExInvDrop hFADrop hOrd' h
        | false =>
          rw [hSeen] at h; dsimp only at h
          have hNotOsAddr : addrSetContains st.orderSet addr = false := by
            cases h1 : addrSetContains st.orderSet addr with
            | false => rfl
            | true => rw [h1] at hSeen; exact nomatch hSeen
          have hNotVisAddr : addrSetContains visiting addr = false := by
            cases h1 : addrSetContains visiting addr with
            | false => rfl
            | true => rw [hNotOsAddr, h1] at hSeen; exact nomatch hSeen
          split at h
          · rename_i hAbs
            have hsAbs : s.absent addr = true := ((Bool.and_eq_true _ _).mp hAbs).2
            have hExInv' : TargetExitInv target todo (addrSetInsert visiting addr) :=
              ⟨fun b hm => addrSetContains_insert_mono hdV (hExInvDrop.1 b hm), hExInvDrop.2⟩
            have hOrd' : s.absent target = false →
                TargetOrderTracked target todo (addrSetInsert visiting addr) st := by
              intro hNotAbs
              have hne : target ≠ addr := fun heq => by subst heq; rw [hNotAbs] at hsAbs; exact nomatch hsAbs
              obtain ⟨hTr, hOsImp, hVisImp⟩ := hOrd hNotAbs
              refine ⟨?_, hOsImp, ?_⟩
              · rcases hTr with hIn | ⟨e, f, hEn⟩ | ⟨b, hEx⟩
                · exact Or.inl hIn
                · rcases List.mem_cons.mp hEn with hEq | hRest
                  · injection hEq with ha _ _; exact absurd ha hne
                  · exact Or.inr (Or.inl ⟨e, f, hRest⟩)
                · rcases List.mem_cons.mp hEx with hEq | hRest
                  · exact nomatch hEq
                  · exact Or.inr (Or.inr ⟨b, hRest⟩)
              · intro hv
                rw [addrSetContains_insert_ne visiting hne] at hv
                rcases hVisImp hv with hIn | ⟨b, hEx⟩
                · exact Or.inl hIn
                · rcases List.mem_cons.mp hEx with hEq | hRest
                  · exact nomatch hEq
                  · exact Or.inr ⟨b, hRest⟩
            exact collectStoreFuel_both_invs fuel todo (addrSetInsert visiting addr) st st'
              hB (addrSetInsert_depthLe hdV addr) hdO hdA hExInv' hFADrop hOrd' h
          · split at h
            · exact nomatch h
            · rename_i pc ac hLd
              have hSelfBoth : ∃ raw pc', s.readConst addr = some raw ∧ pc.c = pc'.c ∧
                  (parseWConstantWithRefs raw = some pc' ∨ (True ∧ parseWConstantAssumedWithRefs raw = some pc')) := by
                cases hlk : constTrieLookup st.consts addr with
                | some existing =>
                  rw [hlk] at hLd; cases hLd; exact hB addr existing hlk
                | none =>
                  rw [hlk] at hLd; dsimp only at hLd
                  cases hrc : s.readConst addr with
                  | none => rw [hrc] at hLd; exact nomatch hLd
                  | some cBytes =>
                    rw [hrc] at hLd; dsimp only at hLd
                    split at hLd
                    · exact nomatch hLd
                    · rename_i pc0 hParsed
                      cases hLd
                      split at hParsed
                      · cases hev : isEvProofAddr rt addr with
                        | true => rw [hev] at hParsed; exact ⟨cBytes, pc, rfl, rfl, Or.inl hParsed⟩
                        | false => rw [hev] at hParsed; exact ⟨cBytes, pc, rfl, rfl, Or.inr ⟨trivial, hParsed⟩⟩
                      · exact ⟨cBytes, pc, rfl, rfl, Or.inl hParsed⟩
              let visiting' := addrSetInsert visiting addr
              have hdV' : AddrTrieDepthLe 8 visiting' := addrSetInsert_depthLe hdV addr
              split at h
              · cases hStepOk : (collectAssumedNodeStore s rt ownedSet addr pc ac st todo).ok with
                | false => rw [hStepOk] at h; exact nomatch h
                | true =>
                  rw [hStepOk] at h; dsimp only at h
                  let step := collectAssumedNodeStore s rt ownedSet addr pc ac st todo
                  obtain ⟨hB', ho', hos', ha', hExIn, hTodoSub, hExOnly⟩ :=
                    collectAssumedNodeStore_invs hB hSelfBoth hStepOk
                  have hExInv' : TargetExitInv target step.nextTodo visiting' := by
                    refine ⟨fun b hm => ?_, fun ⟨h1, h2⟩ => ?_⟩
                    · rcases hExOnly target b hm with ⟨rfl, _⟩ | hOld
                      · exact addrSetContains_insert_self hdV target
                      · exact addrSetContains_insert_mono hdV (hExInvDrop.1 b hOld)
                    · rcases hExOnly target false h1 with ⟨_, hft⟩ | h1Old
                      · exact nomatch hft
                      · rcases hExOnly target true h2 with ⟨rfl, _⟩ | h2Old
                        · have hv := hExInvDrop.1 false h1Old
                          rw [hNotVisAddr] at hv; exact nomatch hv
                        · exact hExInvDrop.2 ⟨h1Old, h2Old⟩
                  have hFA' : TargetFullOrAssumed s target step.nextTodo step.st := by
                    rcases hFADrop with hF | hAsm | ⟨hEx, hNotOs⟩
                    · by_cases hat : addr = target
                      · subst hat
                        exact Or.inr (Or.inr ⟨hExIn, hos'.symm ▸ hNotOsAddr⟩)
                      · have hSF : ∃ raw pc', s.readConst addr = some raw ∧ pc.c = pc'.c ∧
                            (parseWConstantWithRefs raw = some pc' ∨
                              (addr ≠ target ∧ parseWConstantAssumedWithRefs raw = some pc')) := by
                          obtain ⟨raw, pc', hrc, hc, hp⟩ := hSelfBoth
                          rcases hp with h1 | ⟨_, h2⟩
                          · exact ⟨raw, pc', hrc, hc, Or.inl h1⟩
                          · exact ⟨raw, pc', hrc, hc, Or.inr ⟨hat, h2⟩⟩
                        exact Or.inl (collectAssumedNodeStore_invs hF hSF hStepOk).1
                    · exact Or.inr (Or.inl (ha'.symm ▸ hAsm))
                    · exact Or.inr (Or.inr ⟨hTodoSub _ hEx, hos'.symm ▸ hNotOs⟩)
                  have hOrd' : s.absent target = false →
                      TargetOrderTracked target step.nextTodo visiting' step.st := by
                    intro hNotAbs
                    obtain ⟨hTr, hOsImp, hVisImp⟩ := hOrd hNotAbs
                    unfold TargetOrderTracked
                    rw [ho', hos']
                    refine ⟨?_, hOsImp, ?_⟩
                    · rcases hTr with hIn | ⟨e, f, hEn⟩ | ⟨b, hEx⟩
                      · exact Or.inl hIn
                      · rcases List.mem_cons.mp hEn with hEq | hRest
                        · injection hEq with ha _ _; subst ha
                          exact Or.inr (Or.inr ⟨true, hExIn⟩)
                        · exact Or.inr (Or.inl ⟨e, f, hTodoSub _ hRest⟩)
                      · rcases List.mem_cons.mp hEx with hEq | hRest
                        · exact nomatch hEq
                        · exact Or.inr (Or.inr ⟨b, hTodoSub _ hRest⟩)
                    · intro hv
                      rcases addrSetContains_insert_mem hv with rfl | hvOld
                      · exact Or.inr ⟨true, hExIn⟩
                      · rcases hVisImp hvOld with hIn | ⟨b, hEx⟩
                        · exact Or.inl hIn
                        · rcases List.mem_cons.mp hEx with hEq | hRest
                          · exact nomatch hEq
                          · exact Or.inr ⟨b, hTodoSub _ hRest⟩
                  exact collectStoreFuel_both_invs fuel step.nextTodo visiting' step.st st'
                    hB' hdV' (hos'.symm ▸ hdO) (ha'.symm ▸ hdA) hExInv' hFA' hOrd' h
              · rename_i hIsAsm
                cases hStepOk : (collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc ac
                    (strictOwned && addrSetContains ownedSet addr) st todo).ok with
                | false => rw [hStepOk] at h; exact nomatch h
                | true =>
                  rw [hStepOk] at h; dsimp only at h
                  let step := collectOwnedNodeStore s rt useAssumed asmSet ownedSet addr pc ac
                    (strictOwned && addrSetContains ownedSet addr) st todo
                  obtain ⟨hB', ho', hos', ha', hExIn, hTodoSub, hExOnly⟩ :=
                    collectOwnedNodeStore_invs hB hSelfBoth hStepOk
                  have hExInv' : TargetExitInv target step.nextTodo visiting' := by
                    refine ⟨fun b hm => ?_, fun ⟨h1, h2⟩ => ?_⟩
                    · rcases hExOnly target b hm with ⟨rfl, _⟩ | hOld
                      · exact addrSetContains_insert_self hdV target
                      · exact addrSetContains_insert_mono hdV (hExInvDrop.1 b hOld)
                    · rcases hExOnly target true h2 with ⟨_, htf⟩ | h2Old
                      · exact nomatch htf
                      · rcases hExOnly target false h1 with ⟨rfl, _⟩ | h1Old
                        · have hv := hExInvDrop.1 true h2Old
                          rw [hNotVisAddr] at hv; exact nomatch hv
                        · exact hExInvDrop.2 ⟨h1Old, h2Old⟩
                  have hFA' : TargetFullOrAssumed s target step.nextTodo step.st := by
                    rcases hFADrop with hF | hAsm | ⟨hEx, hNotOs⟩
                    · have hSF : ∃ raw pc', s.readConst addr = some raw ∧ pc.c = pc'.c ∧
                          (parseWConstantWithRefs raw = some pc' ∨
                            (addr ≠ target ∧ parseWConstantAssumedWithRefs raw = some pc')) := by
                        by_cases hat : addr = target
                        · cases hlk : constTrieLookup st.consts addr with
                          | some existing =>
                            rw [hlk] at hLd; cases hLd; exact hF addr existing hlk
                          | none =>
                            rw [hlk] at hLd; dsimp only at hLd
                            cases hrc : s.readConst addr with
                            | none => rw [hrc] at hLd; exact nomatch hLd
                            | some cBytes =>
                              rw [hrc] at hLd; dsimp only at hLd
                              split at hLd
                              · exact nomatch hLd
                              · rename_i pc0 hParsed
                                cases hLd
                                split at hParsed
                                · rename_i hA0
                                  cases hev : isEvProofAddr rt addr with
                                  | true =>
                                    rw [hev] at hParsed
                                    exact ⟨cBytes, pc, rfl, rfl, Or.inl hParsed⟩
                                  | false =>
                                    rw [hev] at hParsed
                                    have hNotTO : ∀ d, pc.c.info = .defn d → d.kind = .defn := by
                                      intro d hDef
                                      rw [hA0] at hIsAsm
                                      dsimp only at hIsAsm
                                      rw [hDef] at hIsAsm
                                      dsimp only [ownerInAdvice] at hIsAsm
                                      exact nomatch hIsAsm
                                    exact ⟨cBytes, pc, rfl, rfl,
                                      Or.inl (parseWConstantAssumedWithRefs_of_not_thmOpaq hParsed hNotTO)⟩
                                · exact ⟨cBytes, pc, rfl, rfl, Or.inl hParsed⟩
                        · obtain ⟨raw, pc', hrc, hc, hp⟩ := hSelfBoth
                          rcases hp with h1 | ⟨_, h2⟩
                          · exact ⟨raw, pc', hrc, hc, Or.inl h1⟩
                          · exact ⟨raw, pc', hrc, hc, Or.inr ⟨hat, h2⟩⟩
                      exact Or.inl (collectOwnedNodeStore_invs hF hSF hStepOk).1
                    · exact Or.inr (Or.inl (ha'.symm ▸ hAsm))
                    · exact Or.inr (Or.inr ⟨hTodoSub _ hEx, hos'.symm ▸ hNotOs⟩)
                  have hOrd' : s.absent target = false →
                      TargetOrderTracked target step.nextTodo visiting' step.st := by
                    intro hNotAbs
                    obtain ⟨hTr, hOsImp, hVisImp⟩ := hOrd hNotAbs
                    unfold TargetOrderTracked
                    rw [ho', hos']
                    refine ⟨?_, hOsImp, ?_⟩
                    · rcases hTr with hIn | ⟨e, f, hEn⟩ | ⟨b, hEx⟩
                      · exact Or.inl hIn
                      · rcases List.mem_cons.mp hEn with hEq | hRest
                        · injection hEq with ha _ _; subst ha
                          exact Or.inr (Or.inr ⟨false, hExIn⟩)
                        · exact Or.inr (Or.inl ⟨e, f, hTodoSub _ hRest⟩)
                      · rcases List.mem_cons.mp hEx with hEq | hRest
                        · exact nomatch hEq
                        · exact Or.inr (Or.inr ⟨b, hTodoSub _ hRest⟩)
                    · intro hv
                      rcases addrSetContains_insert_mem hv with rfl | hvOld
                      · exact Or.inr ⟨false, hExIn⟩
                      · rcases hVisImp hvOld with hIn | ⟨b, hEx⟩
                        · exact Or.inl hIn
                        · rcases List.mem_cons.mp hEx with hEq | hRest
                          · exact nomatch hEq
                          · exact Or.inr ⟨b, hTodoSub _ hRest⟩
                  exact collectStoreFuel_both_invs fuel step.nextTodo visiting' step.st st'
                    hB' hdV' (hos'.symm ▸ hdO) (ha'.symm ▸ hdA) hExInv' hFA' hOrd' h

private theorem collectStoreFuel_from_empty_selfContained {s : Store} {rt : WRoleTable}
    {asmSet ownedSet : AddrNatTrie} {roots : List DigestWords} {fuel : Nat}
    {st' : LoadedEnv}
    (hNe : roots ≠ [])
    (hCol : collectStoreFuel s rt false false asmSet ownedSet fuel
      (mkWorkItems false roots) .empty default = some st') :
    ConstTrieAuthBoth s st'.consts ∧
    ∀ target ∈ roots,
      (addrSetContains st'.assumedSet target = false →
        ∀ lc, constTrieLookup st'.consts target = some lc →
          ∃ raw pc, s.readConst target = some raw ∧ lc.c = pc.c ∧
            parseWConstantWithRefs raw = some pc) ∧
      (s.absent target = false → target ∈ st'.order) := by
  have hAt : ∀ target, target ∈ roots →
      ConstTrieAuthBoth s st'.consts ∧
      (addrSetContains st'.assumedSet target = false →
        ∀ lc, constTrieLookup st'.consts target = some lc →
          ∃ raw pc, s.readConst target = some raw ∧ lc.c = pc.c ∧
            parseWConstantWithRefs raw = some pc) ∧
      (s.absent target = false → target ∈ st'.order) := by
    intro target htMem
    have hBoth0 : ConstTrieAuthBoth s (default : LoadedEnv).consts := fun _ _ h => nomatch h
    have hFull0 : ConstTrieAuthPred s (fun a => a ≠ target) (default : LoadedEnv).consts := fun _ _ h => nomatch h
    have hEx0 : TargetExitInv target (mkWorkItems false roots) .empty :=
      ⟨fun b hm => False.elim (mkWorkItems_no_exit false roots target b hm),
       fun ⟨h1, _⟩ => mkWorkItems_no_exit false roots target false h1⟩
    have hOrd0 : s.absent target = false →
        TargetOrderTracked target (mkWorkItems false roots) .empty default :=
      fun _ => ⟨Or.inr (Or.inl ⟨false, false, mkWorkItems_enter_mem false htMem⟩),
        (fun h => nomatch (show false = true from h)),
        (fun h => nomatch (show false = true from h))⟩
    obtain ⟨hB', hFull', hInOrd'⟩ := collectStoreFuel_both_invs fuel (mkWorkItems false roots)
      .empty default st' hBoth0 trivial trivial trivial hEx0 (Or.inl hFull0) hOrd0 hCol
    refine ⟨hB', fun hNotAsm lc hlk => ?_, hInOrd'⟩
    obtain ⟨raw, pc, hrc, hc, hp⟩ := hFull' hNotAsm target lc hlk
    rcases hp with h1 | ⟨hne, _⟩
    · exact ⟨raw, pc, hrc, hc, h1⟩
    · exact absurd rfl hne
  cases roots with
  | nil => exact absurd rfl hNe
  | cons r0 rest =>
    exact ⟨(hAt r0 List.mem_cons_self).1, fun target ht => (hAt target ht).2⟩

private theorem collectStoreFuel_from_pinned {s : Store} {rt : WRoleTable}
    {useAssumed strictOwned : Bool} {asmSet ownedSet : AddrNatTrie}
    {roots : List DigestWords} {fuel : Nat}
    {consts0 : ConstTrie} {blobs0 : BlobTrie} {recs0 : RecsTrie} {adv0 : AddrNatTrie}
    {st' : LoadedEnv}
    (hNe : roots ≠ [])
    (hPin : ∀ target ∈ roots, TargetPinnedFull s target consts0)
    (hCol : collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel
      (mkWorkItems strictOwned roots) .empty
      { (default : LoadedEnv) with consts := consts0, blobs := blobs0, recsByMajor := recs0, adviceSet := adv0 } =
      some st') :
    ConstTrieAuthBoth s st'.consts ∧
    ∀ target ∈ roots,
      (addrSetContains st'.assumedSet target = false →
        ∀ lc, constTrieLookup st'.consts target = some lc →
          ∃ raw pc, s.readConst target = some raw ∧ lc.c = pc.c ∧
            parseWConstantWithRefs raw = some pc) ∧
      target ∈ st'.order := by
  have hAt : ∀ target, target ∈ roots →
      ConstTrieAuthBoth s st'.consts ∧
      (addrSetContains st'.assumedSet target = false →
        ∀ lc, constTrieLookup st'.consts target = some lc →
          ∃ raw pc, s.readConst target = some raw ∧ lc.c = pc.c ∧
            parseWConstantWithRefs raw = some pc) ∧
      target ∈ st'.order := by
    intro target htMem
    have hP0 := hPin target htMem
    have hBoth0 : ConstTrieAuthBoth s consts0 := hP0.1.weaken (fun _ _ => trivial)
    have hEx0 : TargetExitInv target (mkWorkItems strictOwned roots) .empty :=
      ⟨fun b hm => False.elim (mkWorkItems_no_exit strictOwned roots target b hm),
       fun ⟨h1, _⟩ => mkWorkItems_no_exit strictOwned roots target false h1⟩
    let st0 : LoadedEnv :=
      { (default : LoadedEnv) with consts := consts0, blobs := blobs0, recsByMajor := recs0, adviceSet := adv0 }
    have hOrd0 : s.absent target = false →
        TargetOrderTracked target (mkWorkItems strictOwned roots) .empty st0 :=
      fun _ => ⟨Or.inr (Or.inl ⟨strictOwned, false, mkWorkItems_enter_mem strictOwned htMem⟩),
        (fun h => nomatch (show false = true from h)),
        (fun h => nomatch (show false = true from h))⟩
    obtain ⟨hB', hFull', hInOrd'⟩ := collectStoreFuel_both_invs fuel (mkWorkItems strictOwned roots)
      .empty st0 st' hBoth0 trivial trivial trivial hEx0 (Or.inl hP0.1) hOrd0 hCol
    refine ⟨hB', fun hNotAsm lc hlk => ?_, hInOrd' (targetPinnedFull_not_absent hP0)⟩
    obtain ⟨raw, pc, hrc, hc, hp⟩ := hFull' hNotAsm target lc hlk
    rcases hp with h1 | ⟨hne, _⟩
    · exact ⟨raw, pc, hrc, hc, h1⟩
    · exact absurd rfl hne
  cases roots with
  | nil => exact absurd rfl hNe
  | cons r0 rest =>
    exact ⟨(hAt r0 List.mem_cons_self).1, fun target ht => (hAt target ht).2⟩

private theorem promoteAssumedModeledLoopStore_invs {s : Store} {rt : WRoleTable}
    {strictOwned : Bool} {origOwnedSet : AddrNatTrie} {roots : List DigestWords} :
    ∀ (rem : Nat) (asmCur ownedCur extraAdvCur : AddrNatTrie) (stPreCur stCur stOut : LoadedEnv),
      roots ≠ [] →
      (∀ t ∈ roots, TargetPinnedFull s t stPreCur.consts) →
      ConstTrieDepthLe 8 stPreCur.consts →
      AddrTrieDepthLe 8 ownedCur →
      ConstTrieAuthBoth s stCur.consts →
      (∀ t ∈ roots,
        (addrSetContains stCur.assumedSet t = false →
          ∀ lc, constTrieLookup stCur.consts t = some lc →
            ∃ raw pc, s.readConst t = some raw ∧ lc.c = pc.c ∧
              parseWConstantWithRefs raw = some pc) ∧
        t ∈ stCur.order) →
      promoteAssumedModeledLoopStore s rt strictOwned origOwnedSet roots
        rem asmCur ownedCur extraAdvCur stPreCur stCur = some stOut →
      ConstTrieAuthBoth s stOut.consts ∧
      ∀ t ∈ roots,
        (addrSetContains stOut.assumedSet t = false →
          ∀ lc, constTrieLookup stOut.consts t = some lc →
            ∃ raw pc, s.readConst t = some raw ∧ lc.c = pc.c ∧
              parseWConstantWithRefs raw = some pc) ∧
        t ∈ stOut.order
  | 0, _, _, _, _, stCur, _, _, _, _, _, hB, hRoots, h => by
    unfold promoteAssumedModeledLoopStore at h
    cases hsc : findAssumedModeledMajorsStore s rt stCur stCur.order _ [] false with
    | none => rw [hsc] at h; exact nomatch h
    | some scan =>
      rw [hsc] at h; dsimp only at h
      cases hf : scan.2.2 with
      | true => rw [hf] at h; exact nomatch h
      | false => rw [hf] at h; cases h; exact ⟨hB, hRoots⟩
  | rem + 1, asmCur, ownedCur, extraAdvCur, stPreCur, stCur, stOut, hNe, hPin, hdPre, hdOwn, hB, hRoots, h => by
    unfold promoteAssumedModeledLoopStore at h
    rcases hsc : findAssumedModeledMajorsStore s rt stCur stCur.order extraAdvCur [] false with _ | scan
    · rw [hsc] at h; exact nomatch h
    · rw [hsc] at h; dsimp only at h
      cases hf : scan.2.2 with
      | false => rw [hf] at h; cases h; exact ⟨hB, hRoots⟩
      | true =>
        rw [hf] at h; dsimp only at h
        cases hv : verifyPromotedBlocksStore s rt asmCur stPreCur.consts scan.2.1 with
        | none => rw [hv] at h; exact nomatch h
        | some asmNext =>
          rw [hv] at h; dsimp only at h
          let stInitPre : LoadedEnv :=
            { (default : LoadedEnv) with
              consts := stPreCur.consts, blobs := stPreCur.blobs,
              recsByMajor := stPreCur.recsByMajor,
              adviceSet := addrSetInsertList stPreCur.adviceSet scan.2.1 }
          cases ho : collectOwnedSetEnvStoreFuel s rt false asmNext origOwnedSet claimWalkFuel
              (mkOwnedSetItems false scan.2.1)
              ownedCur stInitPre with
          | none => rw [ho] at h; exact nomatch h
          | some pOwned =>
            obtain ⟨ownedNext, stPreNext⟩ := pOwned
            rw [ho] at h; dsimp only at h
            have hPinNext : ∀ t ∈ roots, TargetPinnedFull s t stPreNext.consts := by
              intro t ht
              have hp := hPin t ht
              exact (collectOwnedSetEnvStoreFuel_target claimWalkFuel _ ownedCur stInitPre hp.1 hdPre hdOwn
                (Or.inr hp.2) (Or.inl hp.2) ho).1
            have hdPreNext : ConstTrieDepthLe 8 stPreNext.consts := by
              cases roots with
              | nil => exact absurd rfl hNe
              | cons r0 _ =>
                have hp := hPin r0 List.mem_cons_self
                exact (collectOwnedSetEnvStoreFuel_target claimWalkFuel _ ownedCur stInitPre hp.1 hdPre hdOwn
                  (Or.inr hp.2) (Or.inl hp.2) ho).2
            have hdOwnNext : AddrTrieDepthLe 8 ownedNext := by
              -- `collectOwnedSetEnvStoreFuel` only modifies `ownedSet` via `addrSetInsert`
              have hAux : ∀ (f : Nat) (td : List OwnedSetItem) (os : AddrNatTrie) (st0 : LoadedEnv)
                  {os' : AddrNatTrie} {st1 : LoadedEnv},
                  AddrTrieDepthLe 8 os →
                  collectOwnedSetEnvStoreFuel s rt false asmNext origOwnedSet f td os st0 = some (os', st1) →
                  AddrTrieDepthLe 8 os' := by
                intro f
                induction f with
                | zero => intro _ _ _ _ _ _ hc; exact nomatch hc
                | succ f ih =>
                  intro td os st0 os' st1 hdo hc
                  cases td with
                  | nil => cases hc; exact hdo
                  | cons it rest =>
                    unfold collectOwnedSetEnvStoreFuel at hc
                    cases it with
                    | checkModel _ =>
                      dsimp only at hc
                      cases hok : (loadModelAdviceStore _ _ _ _ _).ok with
                      | false => rw [hok] at hc; exact nomatch hc
                      | true => rw [hok] at hc; dsimp only at hc; exact ih _ os _ hdo hc
                    | enter addr _ =>
                      dsimp only at hc
                      split at hc
                      · exact nomatch hc
                      · cases hsk : (addrSetContains os addr || (addrSetContains asmNext addr && !addrSetContains st0.adviceSet addr)) with
                        | true => rw [hsk] at hc; exact ih rest os st0 hdo hc
                        | false =>
                          rw [hsk] at hc; dsimp only at hc
                          repeat (first
                            | contradiction
                            | exact ih _ (addrSetInsert os addr) _ (addrSetInsert_depthLe hdo addr) hc
                            | split at hc)
              exact hAux claimWalkFuel _ ownedCur stInitPre hdOwn ho
            cases hc : collectStoreFuel s rt true strictOwned asmNext ownedNext claimWalkFuel
                (mkWorkItems strictOwned roots) .empty
                { (default : LoadedEnv) with
                  consts := stPreNext.consts, blobs := stPreNext.blobs,
                  recsByMajor := stPreNext.recsByMajor, adviceSet := stPreNext.adviceSet } with
            | none => rw [hc] at h; exact nomatch h
            | some stNext =>
              rw [hc] at h; dsimp only at h
              obtain ⟨hBNext, hRootsNext⟩ := collectStoreFuel_from_pinned hNe hPinNext hc
              exact promoteAssumedModeledLoopStore_invs rem asmNext ownedNext _ stPreNext stNext stOut
                hNe hPinNext hdPreNext hdOwnNext hBNext hRootsNext h

private theorem anyDigestInSet_false_iff (set : AddrNatTrie) (xs : List DigestWords) :
    anyDigestInSet set xs = false ↔ ∀ a ∈ xs, addrSetContains set a = false := by
  induction xs with
  | nil => simp [anyDigestInSet]
  | cons x rest ih =>
    unfold anyDigestInSet
    cases h : addrSetContains set x with
    | true =>
      constructor
      · intro hf; exact nomatch hf
      · intro hall; have := hall x List.mem_cons_self; rw [h] at this; exact nomatch this
    | false =>
      rw [ih]
      constructor
      · intro hr a ha
        rcases List.mem_cons.mp ha with rfl | hR
        · exact h
        · exact hr a hR
      · intro hall a ha; exact hall a (List.mem_cons_of_mem _ ha)

/-! ### 2.3 Owned Singleton Declaration Emission (`A3`) -/

/-- Exact header agreement between a singleton constant decoded by `wSingletonToDeclPreWith`
(`d0`) and the declaration `d` emitted into `ds` / `steps`:
- `.defnDecl cv val hint`: allows `tryProjRewriteDefn` to rewrite the value while preserving `cv`
  (name, levelParams, and wire type) identically;
- `.thmDecl`, `.opaqueDecl`, `.axiomDecl`, etc.: exact declaration equality `d = d0`. -/
def SingletonDeclHeaderMatch (d0 d : Declaration .anon) : Prop :=
  match d0 with
  | .defnDecl cv _ hint => ∃ val', d = .defnDecl cv val' hint
  | _ => d = d0

private theorem listRevPrependDecl_mem (xs acc : List (Declaration .anon)) (d : Declaration .anon) :
    d ∈ listRevPrependDecl xs acc ↔ d ∈ xs ∨ d ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listRevPrependDecl]
  | cons x rest ih => simp only [listRevPrependDecl, ih, List.mem_cons]; tauto

private theorem listReverseDecl_mem (xs : List (Declaration .anon)) (d : Declaration .anon) :
    d ∈ listReverseDecl xs ↔ d ∈ xs := by
  unfold listReverseDecl
  rw [listRevPrependDecl_mem]
  simp

private theorem listReverseInterleavedStepAux_mem (xs acc : List InterleavedStep) (s : InterleavedStep) :
    s ∈ listReverseInterleavedStepAux xs acc ↔ s ∈ xs ∨ s ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listReverseInterleavedStepAux]
  | cons x rest ih => simp only [listReverseInterleavedStepAux, ih, List.mem_cons]; tauto

private theorem listReverseInterleavedStep_mem (xs : List InterleavedStep) (s : InterleavedStep) :
    s ∈ listReverseInterleavedStep xs ↔ s ∈ xs := by
  unfold listReverseInterleavedStep
  rw [listReverseInterleavedStepAux_mem]
  simp

private theorem buildDeclsFromLoaded_buildList_mono (rt : WRoleTable)
    (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) :
    ∀ (xs : List DigestWords) (em : AddrNatTrie) (revDs : List (Declaration .anon))
      (preOk punitAuto : Bool) (seen : KeyTrie .anon Bool)
      {ds : List (Declaration .anon)} {pre' : Bool},
      buildDeclsFromLoaded.buildList rt hashWordsFn st em revDs preOk punitAuto seen xs = some (ds, pre') →
      ∀ d ∈ revDs, d ∈ ds
  | [], _, revDs, _, _, _, _, _, h, d, hd => by
    unfold buildDeclsFromLoaded.buildList at h; cases h
    exact (listReverseDecl_mem revDs d).mpr hd
  | addr :: rest, em, revDs, preOk, punitAuto, seen, _, _, h, d, hd => by
    unfold buildDeclsFromLoaded.buildList at h
    cases hasm : addrSetContains st.assumedSet addr with
    | true =>
      rw [hasm] at h; exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest em revDs preOk punitAuto seen h d hd
    | false =>
      rw [hasm] at h; dsimp only at h
      cases hlk : constTrieLookup st.consts addr with
      | none => rw [hlk] at h; exact nomatch h
      | some lc =>
        rw [hlk] at h; dsimp only at h
        cases hinfo : lc.c.info with
        | defn wd =>
          rw [hinfo] at h; dsimp only at h
          cases hw : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hw] at h; exact nomatch h
          | some res =>
            rw [hw] at h; dsimp only at h
            cases hm : isModeledProjDefn st lc.c wd with
            | false =>
              rw [hm] at h
              exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d (List.mem_cons_of_mem _ hd)
            | true =>
              rw [hm] at h; dsimp only at h
              cases hd0 : res.1 with
              | defnDecl cv valE hint =>
                rw [hd0] at h; dsimp only at h
                cases hpl : planDeclsFinalLoop false { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                    (listReverseDecl revDs) with
                | none => rw [hpl] at h; exact nomatch h
                | some acc =>
                  rw [hpl] at h; dsimp only at h
                  cases hrw : tryProjRewriteDefn rt hashWordsFn st acc.trie lc.c wd cv valE with
                  | none =>
                    rw [hrw] at h
                    exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d (List.mem_cons_of_mem _ hd)
                  | some valR =>
                    rw [hrw] at h; dsimp only at h
                    cases hpu : (indexedFind? acc.trie 0 punitName).isNone with
                    | true =>
                      rw [hpu] at h
                      exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
                    | false =>
                      rw [hpu] at h
                      exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d (List.mem_cons_of_mem _ hd)
              | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | basisDecl _ | indDecl _ _ | quotDecl _ _ =>
                rw [hd0] at h
                exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d (List.mem_cons_of_mem _ hd)
        | axio _ | quot _ =>
          rw [hinfo] at h; dsimp only at h
          cases hw : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hw] at h; exact nomatch h
          | some _ =>
            rw [hw] at h
            exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d (List.mem_cons_of_mem _ hd)
        | recr r =>
          rw [hinfo] at h; dsimp only at h
          split at h
          · exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d hd
          · exact nomatch h
        | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
          rw [hinfo] at h
          exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d hd
        | muts ms =>
          rw [hinfo] at h; dsimp only at h
          cases hem : addrSetContains em addr with
          | true =>
            rw [hem] at h
            exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d hd
          | false =>
            rw [hem] at h; dsimp only at h
            cases hi : mutsHasIndc ms with
            | true =>
              rw [hi] at h; dsimp only at h
              split at h; · exact nomatch h
              split at h
              · split at h
                · exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d hd
                · exact nomatch h
              · split at h
                · exact nomatch h
                · split at h
                  · exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d (List.mem_cons_of_mem _ hd)
                  · split at h
                    · exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d (List.mem_cons_of_mem _ hd)
                    · exact nomatch h
            | false =>
              rw [hi] at h; dsimp only at h
              cases har : mutsAllRecr ms with
              | true =>
                rw [har] at h; dsimp only at h
                split at h
                · exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d hd
                · exact nomatch h
              | false =>
                rw [har] at h; dsimp only at h
                cases hcm : convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
                | none => rw [hcm] at h; exact nomatch h
                | some res =>
                  rw [hcm] at h; dsimp only at h
                  cases hmp : mutsHasModeledProjDefn st lc.c ms with
                  | false =>
                    rw [hmp] at h
                    exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d
                      ((listRevPrependDecl_mem _ revDs d).mpr (Or.inr hd))
                  | true =>
                    rw [hmp] at h; dsimp only at h
                    cases hpl : planDeclsFinalLoop false { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                        (listReverseDecl revDs) with
                    | none => rw [hpl] at h; exact nomatch h
                    | some acc =>
                      rw [hpl] at h; dsimp only at h
                      cases hrw2 : (rewriteMutsDefnDecls rt hashWordsFn st acc.trie lc.c ms res.1 res.2 false).2.2 with
                      | true =>
                        rw [hrw2] at h
                        exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d
                          ((listRevPrependDecl_mem _ _ d).mpr (Or.inr (List.mem_cons_of_mem _ hd)))
                      | false =>
                        rw [hrw2] at h
                        exact buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d
                          ((listRevPrependDecl_mem _ revDs d).mpr (Or.inr hd))

private theorem buildDeclsFromLoaded_buildList_emits_singleton (rt : WRoleTable)
    (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    {a : DigestWords} {lc : LoadedConst}
    (hNotAsm : addrSetContains st.assumedSet a = false)
    (hlkA : constTrieLookup st.consts a = some lc)
    (hSing : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) :
    ∀ (xs : List DigestWords) (em : AddrNatTrie) (revDs : List (Declaration .anon))
      (preOk punitAuto : Bool) (seen : KeyTrie .anon Bool)
      {ds : List (Declaration .anon)} {pre' : Bool},
      a ∈ xs →
      buildDeclsFromLoaded.buildList rt hashWordsFn st em revDs preOk punitAuto seen xs = some (ds, pre') →
      ∃ d0 p1 d,
        wSingletonToDeclPreWith rt st.modelKeys a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
        SingletonDeclHeaderMatch d0 d ∧ d ∈ ds
  | [], _, _, _, _, _, _, _, hm, _ => nomatch hm
  | addr :: rest, em, revDs, preOk, punitAuto, seen, _, _, hm, h => by
    rcases List.mem_cons.mp hm with rfl | hRest
    · unfold buildDeclsFromLoaded.buildList at h
      rw [hNotAsm, hlkA] at h; dsimp only at h
      rcases hSing with ⟨wd, hinfo⟩ | ⟨wa, hinfo⟩
      · rw [hinfo] at h; dsimp only at h
        cases hw : wSingletonToDeclPreWith rt st.modelKeys a lc.c (hintOfTag lc.hintTag) st.blobs with
        | none => rw [hw] at h; exact nomatch h
        | some res =>
          obtain ⟨d0, p1⟩ := res
          rw [hw] at h; dsimp only at h
          have hSelfMatch : SingletonDeclHeaderMatch d0 d0 := by
            cases d0 <;> simp [SingletonDeclHeaderMatch]
          cases hm : isModeledProjDefn st lc.c wd with
          | false =>
            rw [hm] at h; dsimp only at h
            exact ⟨d0, p1, d0, rfl, hSelfMatch,
              buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d0 List.mem_cons_self⟩
          | true =>
            rw [hm] at h; dsimp only at h
            cases hd0 : d0 with
            | defnDecl cv valE hint =>
              rw [hd0] at h; dsimp only at h
              cases hpl : planDeclsFinalLoop false { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                  (listReverseDecl revDs) with
              | none => rw [hpl] at h; exact nomatch h
              | some acc =>
                rw [hpl] at h; dsimp only at h
                cases hrw : tryProjRewriteDefn rt hashWordsFn st acc.trie lc.c wd cv valE with
                | none =>
                  rw [hrw] at h; dsimp only at h
                  exact ⟨.defnDecl cv valE hint, p1, .defnDecl cv valE hint, rfl, ⟨valE, rfl⟩,
                    buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h _ List.mem_cons_self⟩
                | some valR =>
                  rw [hrw] at h; dsimp only at h
                  cases hpu : (indexedFind? acc.trie 0 punitName).isNone with
                  | true =>
                    rw [hpu] at h; dsimp only at h
                    exact ⟨.defnDecl cv valE hint, p1, .defnDecl cv valR hint, rfl, ⟨valR, rfl⟩,
                      buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h _ List.mem_cons_self⟩
                  | false =>
                    rw [hpu] at h; dsimp only at h
                    exact ⟨.defnDecl cv valE hint, p1, .defnDecl cv valR hint, rfl, ⟨valR, rfl⟩,
                      buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h _ List.mem_cons_self⟩
            | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | basisDecl _ | indDecl _ _ | quotDecl _ _ =>
              rw [hd0] at h; dsimp only at h
              exact ⟨d0, p1, d0, by rw [hd0], hSelfMatch,
                buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d0 (by rw [hd0]; exact List.mem_cons_self)⟩
      · rw [hinfo] at h; dsimp only at h
        cases hw : wSingletonToDeclPreWith rt st.modelKeys a lc.c (hintOfTag lc.hintTag) st.blobs with
        | none => rw [hw] at h; exact nomatch h
        | some res =>
          obtain ⟨d0, p1⟩ := res
          rw [hw] at h; dsimp only at h
          have hSelfMatch : SingletonDeclHeaderMatch d0 d0 := by
            cases d0 <;> simp [SingletonDeclHeaderMatch]
          exact ⟨d0, p1, d0, rfl, hSelfMatch,
            buildDeclsFromLoaded_buildList_mono rt hashWordsFn st rest _ _ _ _ _ h d0 List.mem_cons_self⟩
    · unfold buildDeclsFromLoaded.buildList at h
      repeat (first
        | contradiction
        | exact buildDeclsFromLoaded_buildList_emits_singleton rt hashWordsFn st hNotAsm hlkA hSing
            rest _ _ _ _ _ hRest h
        | dsimp only at h
        | split at h)

/-- Any owned singleton seed (`a ∈ st.order`, `addrSetContains st.assumedSet a = false`,
`lc.c.info` is `.defn` or `.axio`) is emitted into `ds` by `buildDeclsFromLoaded` with its exact
`ConstantVal` header matching `wSingletonToDeclPreWith`! -/
theorem buildDeclsFromLoaded_emits_owned_singleton {rt : WRoleTable}
    {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    {a : DigestWords} {lc : LoadedConst}
    (hbuild : buildDeclsFromLoaded rt hashWordsFn st = some (ds, ev, preOk))
    (hOrd : a ∈ st.order)
    (hNotAsm : addrSetContains st.assumedSet a = false)
    (hlk : constTrieLookup st.consts a = some lc)
    (hSing : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) :
    ∃ d0 p1 d,
      wSingletonToDeclPreWith rt st.modelKeys a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
      SingletonDeclHeaderMatch d0 d ∧ d ∈ ds := by
  unfold buildDeclsFromLoaded at hbuild
  cases hbl : buildDeclsFromLoaded.buildList rt hashWordsFn st .empty [] true false KeyTrie.empty st.order with
  | none => rw [hbl] at hbuild; exact nomatch hbuild
  | some p =>
    obtain ⟨ds0, pre0⟩ := p
    rw [hbl] at hbuild; dsimp only at hbuild
    have hdsEq : ds = ds0 := by
      split at hbuild
      · cases hbuild; rfl
      · split at hbuild
        · exact nomatch hbuild
        · split at hbuild
          · cases hbuild; rfl
          · exact nomatch hbuild
    subst hdsEq
    exact buildDeclsFromLoaded_buildList_emits_singleton rt hashWordsFn st hNotAsm hlk hSing
      st.order .empty [] true false KeyTrie.empty hOrd hbl

private theorem planInterleavedLoop_mono (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (evPreOk : Bool) :
    ∀ (xs : List DigestWords) (em : AddrNatTrie) (acc : PlanAcc) (revSteps : List InterleavedStep)
      {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep},
      planInterleavedLoop rt hashWordsFn st evPreOk em acc revSteps xs = some (planned, steps) →
      ∀ s ∈ revSteps, s ∈ steps
  | [], _, _, revSteps, _, _, h, s, hs => by
    unfold planInterleavedLoop at h; cases h
    exact (listReverseInterleavedStep_mem revSteps s).mpr hs
  | addr :: rest, em, acc, revSteps, _, _, h, s, hs => by
    unfold planInterleavedLoop at h
    cases his : isAssumedStepNode hashWordsFn st addr with
    | true =>
      rw [his] at h; dsimp only at h
      cases hst : stepAssumedAt rt hashWordsFn st em addr acc.trie acc.natOps acc.natAssumed with
      | none => rw [hst] at h; exact nomatch h
      | some p =>
        obtain ⟨em', cis⟩ := p
        rw [hst] at h; dsimp only at h
        cases cis with
        | nil => exact planInterleavedLoop_mono rt hashWordsFn st evPreOk rest em' _ revSteps h s hs
        | cons c cs => exact planInterleavedLoop_mono rt hashWordsFn st evPreOk rest em' _ _ h s (List.mem_cons_of_mem _ hs)
    | false =>
      rw [his] at h; dsimp only at h
      cases hbo : buildOwnedDeclsAt rt hashWordsFn st em addr acc.trie acc.natOps with
      | none => rw [hbo] at h; exact nomatch h
      | some p =>
        obtain ⟨em', ds, preOk⟩ := p
        rw [hbo] at h; dsimp only at h
        cases hpl : planDeclsFinalLoop (effPreForDecls preOk evPreOk ds) acc ds with
        | none => rw [hpl] at h; exact nomatch h
        | some acc' =>
          rw [hpl] at h; dsimp only at h
          split at h
          · exact nomatch h
          · cases ds with
            | nil => exact planInterleavedLoop_mono rt hashWordsFn st evPreOk rest em' acc' revSteps h s hs
            | cons d0 ds0 =>
              exact planInterleavedLoop_mono rt hashWordsFn st evPreOk rest em' acc' _ h s (List.mem_cons_of_mem _ hs)

private theorem planInterleavedLoop_emits_owned_singleton_aux (rt : WRoleTable)
    (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) (evPreOk : Bool)
    {a : DigestWords} {lc : LoadedConst}
    (hNotAsm : addrSetContains st.assumedSet a = false)
    (hlkA : constTrieLookup st.consts a = some lc)
    (hSing : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) :
    ∀ (xs : List DigestWords) (em : AddrNatTrie) (acc : PlanAcc) (revSteps : List InterleavedStep)
      {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep},
      a ∈ xs →
      planInterleavedLoop rt hashWordsFn st evPreOk em acc revSteps xs = some (planned, steps) →
      ∃ d0 p1 dsA effPre d,
        wSingletonToDeclPreWith rt st.modelKeys a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
        InterleavedStep.owned dsA effPre ∈ steps ∧
        SingletonDeclHeaderMatch d0 d ∧ d ∈ dsA
  | [], _, _, _, _, _, hm, _ => nomatch hm
  | addr :: rest, em, acc, revSteps, planned, steps, hm, h => by
    rcases List.mem_cons.mp hm with rfl | hRest
    · unfold planInterleavedLoop at h
      have hIsNotAsm : isAssumedStepNode hashWordsFn st a = false := by
        unfold isAssumedStepNode; rw [hNotAsm]
      rw [hIsNotAsm] at h; dsimp only at h
      cases hbo : buildOwnedDeclsAt rt hashWordsFn st em a acc.trie acc.natOps with
      | none => rw [hbo] at h; exact nomatch h
      | some p =>
        obtain ⟨em', dsA, preOk⟩ := p
        rw [hbo] at h; dsimp only at h
        cases hpl : planDeclsFinalLoop (effPreForDecls preOk evPreOk dsA) acc dsA with
        | none => rw [hpl] at h; exact nomatch h
        | some acc' =>
          rw [hpl] at h; dsimp only at h
          have hEmit : ∃ d0 p1 d,
              wSingletonToDeclPreWith rt st.modelKeys a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
              dsA ≠ [] ∧ SingletonDeclHeaderMatch d0 d ∧ d ∈ dsA := by
            unfold buildOwnedDeclsAt at hbo
            rw [hlkA] at hbo; dsimp only at hbo
            rcases hSing with ⟨wd, hinfo⟩ | ⟨wa, hinfo⟩
            · rw [hinfo] at hbo; dsimp only at hbo
              cases hw : wSingletonToDeclPreWith rt st.modelKeys a lc.c (hintOfTag lc.hintTag) st.blobs with
              | none => rw [hw] at hbo; exact nomatch hbo
              | some res =>
                obtain ⟨d0, p1⟩ := res
                rw [hw] at hbo; dsimp only at hbo
                have hSelfMatch : SingletonDeclHeaderMatch d0 d0 := by
                  cases d0 <;> simp [SingletonDeclHeaderMatch]
                cases hd0 : d0 with
                | defnDecl cv valE hint =>
                  rw [hd0] at hbo; dsimp only at hbo
                  cases hrw : tryProjRewriteDefn rt hashWordsFn st acc.trie lc.c wd cv valE acc.natOps with
                  | none =>
                    rw [hrw] at hbo; dsimp only at hbo
                    have hdsEq : dsA = [.defnDecl cv valE hint] :=
                      (congrArg (fun x => x.2.1) (Option.some.inj hbo)).symm
                    rw [hdsEq]
                    exact ⟨.defnDecl cv valE hint, p1, .defnDecl cv valE hint, rfl,
                      List.cons_ne_nil _ _, ⟨valE, rfl⟩, List.mem_cons_self⟩
                  | some valR =>
                    rw [hrw] at hbo; dsimp only at hbo
                    cases hpu : (indexedFind? acc.trie 0 punitName).isNone with
                    | true =>
                      rw [hpu] at hbo; dsimp only at hbo
                      have hdsEq : dsA = [.basisDecl .punitK, .defnDecl cv valR hint] :=
                        (congrArg (fun x => x.2.1) (Option.some.inj hbo)).symm
                      rw [hdsEq]
                      exact ⟨.defnDecl cv valE hint, p1, .defnDecl cv valR hint, rfl,
                        List.cons_ne_nil _ _, ⟨valR, rfl⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩
                    | false =>
                      rw [hpu] at hbo; dsimp only at hbo
                      have hdsEq : dsA = [.defnDecl cv valR hint] :=
                        (congrArg (fun x => x.2.1) (Option.some.inj hbo)).symm
                      rw [hdsEq]
                      exact ⟨.defnDecl cv valE hint, p1, .defnDecl cv valR hint, rfl,
                        List.cons_ne_nil _ _, ⟨valR, rfl⟩, List.mem_cons_self⟩
                | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | basisDecl _ | indDecl _ _ | quotDecl _ _ =>
                  rw [hd0] at hbo; dsimp only at hbo
                  have hdsEq : dsA = [d0] := by
                    have h1 := (congrArg (fun x => x.2.1) (Option.some.inj hbo)).symm
                    rw [hd0]; exact h1
                  rw [hdsEq]
                  exact ⟨d0, p1, d0, by rw [hd0], List.cons_ne_nil _ _, hSelfMatch, List.mem_cons_self⟩
            · rw [hinfo] at hbo; dsimp only at hbo
              cases hw : wSingletonToDeclPreWith rt st.modelKeys a lc.c (hintOfTag lc.hintTag) st.blobs with
              | none => rw [hw] at hbo; exact nomatch hbo
              | some res =>
                obtain ⟨d0, p1⟩ := res
                rw [hw] at hbo; dsimp only at hbo
                have hdsEq : dsA = [d0] :=
                  (congrArg (fun x => x.2.1) (Option.some.inj hbo)).symm
                rw [hdsEq]
                have hSelfMatch : SingletonDeclHeaderMatch d0 d0 := by
                  cases d0 <;> simp [SingletonDeclHeaderMatch]
                exact ⟨d0, p1, d0, rfl, List.cons_ne_nil _ _, hSelfMatch, List.mem_cons_self⟩
          obtain ⟨d0, p1, d, hw, hNe, hMatch, hInDs⟩ := hEmit
          cases hds : dsA with
          | nil => exact absurd hds hNe
          | cons dH dT =>
            rw [hds] at h hInDs
            have hStepNext : planInterleavedLoop rt hashWordsFn st evPreOk em' acc'
                (.owned (dH :: dT) (effPreForDecls preOk evPreOk (dH :: dT)) :: revSteps) rest =
                some (planned, steps) := by
              split at h
              · exact nomatch h
              · exact h
            have hStepMem := planInterleavedLoop_mono rt hashWordsFn st evPreOk rest em' acc'
              (.owned (dH :: dT) (effPreForDecls preOk evPreOk (dH :: dT)) :: revSteps)
              hStepNext _ List.mem_cons_self
            exact ⟨d0, p1, dH :: dT, effPreForDecls preOk evPreOk (dH :: dT), d, hw, hStepMem, hMatch, hInDs⟩
    · unfold planInterleavedLoop at h
      cases his : isAssumedStepNode hashWordsFn st addr with
      | true =>
        rw [his] at h; dsimp only at h
        cases hst : stepAssumedAt rt hashWordsFn st em addr acc.trie acc.natOps acc.natAssumed with
        | none => rw [hst] at h; exact nomatch h
        | some p =>
          rw [hst] at h; dsimp only at h
          exact planInterleavedLoop_emits_owned_singleton_aux rt hashWordsFn st evPreOk
            hNotAsm hlkA hSing rest _ _ _ hRest h
      | false =>
        rw [his] at h; dsimp only at h
        cases hbo : buildOwnedDeclsAt rt hashWordsFn st em addr acc.trie acc.natOps with
        | none => rw [hbo] at h; exact nomatch h
        | some p =>
          rw [hbo] at h; dsimp only at h
          cases hpl : planDeclsFinalLoop _ acc _ with
          | none => rw [hpl] at h; exact nomatch h
          | some acc' =>
            rw [hpl] at h; dsimp only at h
            split at h
            · exact nomatch h
            · exact planInterleavedLoop_emits_owned_singleton_aux rt hashWordsFn st evPreOk
                hNotAsm hlkA hSing rest _ acc' _ hRest h

/-- Any owned singleton seed (`a ∈ st.order`, `addrSetContains st.assumedSet a = false`,
`lc.c.info` is `.defn` or `.axio`) is emitted into an `.owned dsA effPre ∈ steps` step by
`planInterleavedLoop` with its exact `ConstantVal` header matching `wSingletonToDeclPreWith`! -/
theorem planInterleavedLoop_emits_owned_singleton {rt : WRoleTable}
    {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv} {evPreOk natAssumed : Bool}
    {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep}
    {a : DigestWords} {lc : LoadedConst}
    (hplan : planInterleavedLoop rt hashWordsFn st evPreOk .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := natAssumed } [] st.order =
      some (planned, steps))
    (hOrd : a ∈ st.order)
    (hNotAsm : addrSetContains st.assumedSet a = false)
    (hlk : constTrieLookup st.consts a = some lc)
    (hSing : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) :
    ∃ d0 p1 dsA effPre d,
      wSingletonToDeclPreWith rt st.modelKeys a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
      InterleavedStep.owned dsA effPre ∈ steps ∧
      SingletonDeclHeaderMatch d0 d ∧ d ∈ dsA :=
  planInterleavedLoop_emits_owned_singleton_aux rt hashWordsFn st evPreOk hNotAsm hlk hSing
    st.order .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := natAssumed } [] hOrd hplan

/-! ### 2.4 Unpacking `IxCCAiur.IxVM.verify = 1` for `Binding`, `Check`, and `CheckEnv` -/

private theorem absurd_zero_eq_one {P : Prop} (h : (0 : Nat) = 1) : P := nomatch h

private theorem addedRecCtorsOkIdx_empty_false_pg (final : FinalTrie .anon) :
    (!addedRecCtorsOkIdx final (Env.empty (md := .anon)).consts.length
      (Env.empty (md := .anon)).consts) = false := rfl

/-- Unconditional kernel soundness and exact final-trie agreement for any accepted
`ClaimVerify.runCertifiedKernelTrie` starting from `Env.empty`. -/
theorem runCertifiedKernelTrie_envModelT_facts (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {res : FinalEnv .anon × Env .anon}
    (h : runCertifiedKernelTrie pre ev ds = some res) :
    EnvModelT V .verified res.2 ∧
    FinalTrieInv res.1.trie ∧
    FinalEnvAgree res.2 res.1 ∧
    (∀ k, finalFind? res.1.trie k = res.2.find? k) := by
  unfold runCertifiedKernelTrie at h
  cases hplan : planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => rw [hplan] at h; exact nomatch h
  | some planned =>
    rw [hplan] at h; dsimp only at h
    cases hchk : checkDeclsTrieFinalWithFinal claimKernelFuel pre ev planned ds with
    | error _ => rw [hchk] at h; exact nomatch h
    | ok res0 =>
      rw [hchk] at h
      obtain rfl := Option.some.inj h
      unfold checkDeclsTrieFinalWithFinal checkDeclsTrieFinalFromWithFinal at hchk
      dsimp only at hchk
      rw [addedRecCtorsOkIdx_empty_false_pg] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hmkEq : mkFinalTrieFrom (Env.empty (md := .anon)) planned = mkFinalTrie planned := rfl
      have hlen0 : (Env.empty (md := .anon)).consts.length = 0 := rfl
      have hnat0 : (!listHasNatOpRoleFO (Env.empty (md := .anon)).consts) = true := rfl
      have hctx0 : mkFinalEnvWith true (mkFinalTrie planned) 0 = mkFinalEnv (mkFinalTrie planned) 0 := rfl
      rw [hmkEq, hlen0, Nat.zero_add, hnat0, hctx0] at hchk
      cases hl : checkDeclsTrieFinalLoop claimKernelFuel pre ev
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
      | error _ => simp only [hl] at hchk; exact nomatch hchk
      | ok st1 =>
        obtain ⟨ctx', limit', env'⟩ := st1
        simp only [hl] at hchk
        by_cases hlim : Nat.beq limit' planned.length = true
        · simp only [hlim, ↓reduceIte] at hchk
          obtain rfl := SilentM.ok.inj hchk
          have hlimEq : limit' = planned.length := (natBeq_eq_true limit' planned.length).mp hlim
          have hinv : FinalTrieInv (mkFinalEnv (mkFinalTrie planned) 0).trie :=
            mkFinalTrie_inv planned
          have hag0 : EnvAgree (mkFinalEnv (mkFinalTrie planned) 0).trie 0 Env.empty :=
            mkFinalTrie_agree planned
          have hcaps0 : FinalCapsMatch (mkFinalEnv (mkFinalTrie planned) 0) Env.empty :=
            FinalCapsMatch.mkFinalEnv hag0
          have hnlaEnd : NoLateAux (mkFinalEnv (mkFinalTrie planned) 0).trie limit' :=
            NoLateAux.of_bound (fun _ _ _ hf => hlimEq ▸ mkFinalTrie_bound planned hf)
          obtain ⟨ht', _, _, hag', hcaps', _, _, _, hM'⟩ :=
            checkDeclsTrieFinalLoop_envModelT (V := V) hinv hag0 hnlaEnd hcaps0
              RecCtorsResolved.empty (PrimEnableValid.empty PrimEnable.none) (EnvModelT.empty (V := V)) hl
          refine ⟨hM', ht'.symm ▸ hinv,
            FinalEnvAgree.of_caps (ht'.symm ▸ hinv) (ht'.symm ▸ hag') (ht'.symm ▸ hnlaEnd) hcaps',
            fun k => ?_⟩
          rw [ht']
          exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
        · simp only [hlim] at hchk
          exact nomatch hchk

/-- Extracted collector-pinned semantic witness of an accepted `Binding` leaf verification at
binding hash `b` (`N1` fix: includes the exact `collectStoreFuel` equation so `stB` and all
subsequent outputs are deterministically pinned to `(pB, b)`). -/
def BindingLeafWitness (pB : VerifyParams) (b : Address)
    (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
    (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon) : Prop :=
  loadRoleTableStore pB.index (digestWordsOfAddress b) = some rtB ∧
  allRolesBoundB rtB = true ∧
  collectStoreFuel pB.index rtB false false .empty .empty claimWalkFuel
      (listAppendWorkItem (mkWorkItems false (bindingAddrs rtB.bound))
        (mkWorkItems false (collectEvProofAddrs rtB.evidence)))
      .empty default = some stB ∧
  buildDeclsFromLoaded rtB blake3PureWords stB = some (dsB, evB, preB) ∧
  runCertifiedKernelTrie preB evB dsB = some resB ∧
  (checkRoleEquationsStrictFO resB.1 rtB evB = true ∧
   resB.1.hasStr = true ∧
   checkBindingRoleShapesFO resB.1 = true) ∧
  seedsStored rtB blake3PureWords stB resB.1.trie (nonInertBindingAddrs rtB.bound) = true

/-- **Determinism of `BindingLeafWitness` (`N1` closure):**
`(rtB, stB, dsB, evB, preB, resB)` are uniquely determined by `(pB, b)` — no synthetic or
arbitrary `stB` can satisfy `BindingLeafWitness`. -/
theorem bindingLeafWitness_unique {pB : VerifyParams} {b : Address}
    {rt1 rt2 : WRoleTable} {st1 st2 : LoadedEnv}
    {ds1 ds2 : List (Declaration .anon)} {ev1 ev2 : Evidences .anon}
    {pre1 pre2 : Bool} {res1 res2 : FinalEnv .anon × Env .anon}
    (h1 : BindingLeafWitness pB b rt1 st1 ds1 ev1 pre1 res1)
    (h2 : BindingLeafWitness pB b rt2 st2 ds2 ev2 pre2 res2) :
    rt1 = rt2 ∧ st1 = st2 ∧ ds1 = ds2 ∧ ev1 = ev2 ∧ pre1 = pre2 ∧ res1 = res2 := by
  obtain ⟨hrt1, _, hcol1, hbd1, hrun1, _, _⟩ := h1
  obtain ⟨hrt2, _, hcol2, hbd2, hrun2, _, _⟩ := h2
  have hrt : rt1 = rt2 := Option.some.inj (hrt1.symm.trans hrt2)
  subst hrt
  have hst : st1 = st2 := Option.some.inj (hcol1.symm.trans hcol2)
  subst hst
  have hbd : (ds1, ev1, pre1) = (ds2, ev2, pre2) := Option.some.inj (hbd1.symm.trans hbd2)
  obtain ⟨rfl, h23⟩ := Prod.mk.inj hbd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
  exact ⟨rfl, rfl, rfl, rfl, rfl, Option.some.inj (hrun1.symm.trans hrun2)⟩

/-- **Unconditional Binding-to-Glued Native-Primitive Validity (`B2`):**
any `BindingLeafWitness` delivers `Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals` and therefore
both `PrimEnableValidND p X` and `PrimEnableValid p X` for EVERY `p : PrimEnable` (including
`PrimEnable.all`) on EVERY environment `X` extending `resB.2`! -/
theorem bindingLeafWitness_primEqnEnv (V : Type w) [SetTheory V]
    {pB : VerifyParams} {b : Address} {rtB : WRoleTable} {stB : LoadedEnv}
    {dsB : List (Declaration .anon)} {evB : Evidences .anon} {preB : Bool}
    {resB : FinalEnv .anon × Env .anon}
    (hBindW : BindingLeafWitness pB b rtB stB dsB evB preB resB) :
    Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals ∧
    (∀ X : Env .anon, EnvExt resB.2 X →
      ∀ p : PrimEnable, PrimEnableValidND p X ∧ PrimEnableValid p X) := by
  rcases resB with ⟨ctxB, envB⟩
  obtain ⟨_, hallB, _, _, hrun, ⟨hchkFO, hstr, hshFO⟩, _⟩ := hBindW
  obtain ⟨_, hfa, hfind, hwf, _, hrc, hnop, hm, hprim⟩ :=
    PrimEqnsBridge.runCertifiedKernelTrie_facts V hrun
  obtain ⟨hwfT, hprimNone⟩ :=
    PrimEqnsBridge.runCertifiedKernelTrie_trieWF_and_prim V hrun
  have hprimND : PrimEnableValidND ctxB.prim envB := by
    rw [hprimNone]; exact PrimEnableValidND.none envB
  have hall : PrimEqnsBridge.AllEqnsBound rtB :=
    PrimEqnsBridge.allEqnsBound_of_allRolesBoundB hallB
  have hstrict : PrimEqnsBridge.checkRoleEquationsStrict ctxB rtB evB = true :=
    PrimEqnsBridge.checkRoleEquationsStrict_of_FO hchkFO
  have hmin : PrimEqnsBridge.checkBindingRoleShapesMinFinal ctxB = true :=
    PrimEqnsBridge.checkBindingRoleShapesMinFinal_of_FO hshFO
  have hpeE : Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals :=
    PrimEqnsBridge.primEqnEnv_eraseThmVals_of_checkRoleEquationsStrict_of_allEqnsBound
      hm hfa hwfT hfind hwf hrc hnop hprim hprimND hstr hall hmin hstrict
  refine ⟨hpeE, fun X hExt p => ?_⟩
  have hExtTB : EnvExtThmBlind envB X := EnvExtThmBlind.of_envExt hExt
  exact ⟨PrimEqnsBridge.primEnableValidND_of_primEqnEnv_erase_weaken hpeE hExtTB p,
    PrimEqnsBridge.primEnableValid_of_primEqnEnv_erase_weaken hpeE hExtTB p⟩

/-- Unpack an accepted `IxCCAiur.IxVM.verify pB dB = 1` on a `Binding` claim with strictly
verifier-hashed collision predicate (`CompiledLeaf.RunHashedCollision hashed refs`). -/
theorem verifyBinding_unpack_runHashed {hashed refs : List ByteArray} {pB : VerifyParams}
    {bindRef : ByteArray} {b : Address}
    (hok : ParamsByteListOk pB)
    (hpMem : byteArrayOfByteList pB.claim ∈ hashed)
    (hrMem : bindRef ∈ refs)
    (hDe : Ix.Claim.de bindRef = .ok (.binding (addressOfDigestWords specDigestWords) b))
    (hVer :
      let d := digestWordsOfAddress (Address.blake3Pure bindRef)
      IxCCAiur.IxVM.verify pB d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) :
    Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashed refs ∨
      ∃ rtB stB dsB evB preB resB, BindingLeafWitness pB b rtB stB dsB evB preB resB := by
  dsimp only at hVer
  generalize hdDef : digestWordsOfAddress (Address.blake3Pure bindRef) = d at hVer
  cases d with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    dsimp only at hVer
    unfold IxCCAiur.IxVM.verify verifyClaimStore at hVer
    cases hrc : pB.index.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ with
    | none => rw [hrc] at hVer; exact absurd_zero_eq_one hVer
    | some claimBytes =>
      rw [hrc] at hVer; dsimp only at hVer
      obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
      rw [← hdDef] at hhash
      have hclaimEq : pB.index.claim = pB.claim := rfl
      rw [hclaimEq] at hcb; subst hcb
      rcases claim_eq_or_runHashedCollision hok.1 hpMem hrMem hhash with hEq | hCol
      · right
        rw [hEq] at hVer
        obtain ⟨hhdrOk, hkind, hval, hpSpecOk, hpSpecEq, hpBindOk, hBindAddr, hBindRest⟩ :=
          claimDe_binding_refines_wire hDe
        have hhdrRestOk : ByteListOk (parseClaimHeader (byteListOfByteArray bindRef)).rest :=
          (parseClaimHeader_reads (byteListOk_ofByteArray bindRef) rfl hhdrOk
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hkind, hval⟩)))))).1
        have hpSpecRestOk : ByteListOk (parseAddrWords (parseClaimHeader (byteListOfByteArray bindRef)).rest).rest :=
          (parseAddrWords_reads hhdrRestOk rfl hpSpecOk).2.1
        have hdBindOk : DigestWordsOk
            (parseAddrWords (parseAddrWords (parseClaimHeader (byteListOfByteArray bindRef)).rest).rest).addr :=
          (parseAddrWords_reads hpSpecRestOk rfl hpBindOk).1
        have hBindDig :
            (parseAddrWords (parseAddrWords (parseClaimHeader (byteListOfByteArray bindRef)).rest).rest).addr =
              digestWordsOfAddress b := by
          rw [← hBindAddr, digestWordsOfAddress_ofDigestWords hdBindOk]
        rw [hhdrOk, hkind] at hVer; dsimp only at hVer
        unfold verifyBindingStore at hVer
        rw [hval, show Nat.beq 3 3 = true from rfl] at hVer; dsimp only at hVer
        rw [hpSpecOk, hpSpecEq, show (true && true) = true from rfl] at hVer; dsimp only at hVer
        rw [hpBindOk, hBindRest, hBindDig] at hVer; dsimp only at hVer
        cases hrt : loadRoleTableStore pB.index (digestWordsOfAddress b) with
        | none => rw [hrt] at hVer; exact absurd_zero_eq_one hVer
        | some rtB =>
          rw [hrt] at hVer; dsimp only at hVer
          cases hall : allRolesBoundB rtB with
          | false => rw [hall] at hVer; exact absurd_zero_eq_one hVer
          | true =>
            rw [hall] at hVer; dsimp only at hVer
            cases hcol : collectStoreFuel pB.index rtB false false .empty .empty claimWalkFuel
                (listAppendWorkItem (mkWorkItems false (bindingAddrs rtB.bound))
                  (mkWorkItems false (collectEvProofAddrs rtB.evidence)))
                .empty default with
            | none => rw [hcol] at hVer; exact absurd_zero_eq_one hVer
            | some stB =>
              rw [hcol] at hVer; dsimp only at hVer
              cases hbd : buildDeclsFromLoaded rtB blake3PureWords stB with
              | none => rw [hbd] at hVer; exact absurd_zero_eq_one hVer
              | some bRes =>
                obtain ⟨dsB, evB, preB⟩ := bRes
                rw [hbd] at hVer; dsimp only at hVer
                cases hrk : runCertifiedKernelTrie preB evB dsB with
                | none => rw [hrk] at hVer; exact absurd_zero_eq_one hVer
                | some resB =>
                  rw [hrk] at hVer; dsimp only at hVer
                  cases hre : checkRoleEquationsStrictFO resB.1 rtB evB with
                  | false => rw [hre] at hVer; exact absurd_zero_eq_one hVer
                  | true =>
                    rw [hre] at hVer; dsimp only at hVer
                    cases hstr : resB.1.hasStr with
                    | false => rw [hstr] at hVer; exact absurd_zero_eq_one hVer
                    | true =>
                      rw [hstr] at hVer; dsimp only at hVer
                      cases hsh : checkBindingRoleShapesFO resB.1 with
                      | false => rw [hsh] at hVer; exact absurd_zero_eq_one hVer
                      | true =>
                        rw [hsh] at hVer; dsimp only at hVer
                        cases hss : seedsStored rtB blake3PureWords stB resB.1.trie
                            (nonInertBindingAddrs rtB.bound) with
                        | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
                        | true =>
                          rw [hss] at hVer; dsimp only at hVer
                          cases hrbk : checkRoleBindingKinds rtB blake3PureWords stB rtB.bound with
                          | false => rw [hrbk] at hVer; exact absurd_zero_eq_one hVer
                          | true =>
                            exact ⟨rtB, stB, dsB, evB, preB, resB, hrt, hall, hcol, hbd, hrk,
                              ⟨hre, hstr, hsh⟩, hss⟩
      · exact Or.inl hCol

/-- Legacy wrapper of `verifyBinding_unpack_runHashed` over `HashedCollision pool`. -/
theorem verifyBinding_unpack {pool : List ByteArray} {pB : VerifyParams}
    {bindRef : ByteArray} {b : Address}
    (hok : ParamsByteListOk pB)
    (hpMem : byteArrayOfByteList pB.claim ∈ pool)
    (hrMem : bindRef ∈ pool)
    (hDe : Ix.Claim.de bindRef = .ok (.binding (addressOfDigestWords specDigestWords) b))
    (hVer :
      let d := digestWordsOfAddress (Address.blake3Pure bindRef)
      IxCCAiur.IxVM.verify pB d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) :
    HashedCollision pool ∨
      ∃ rtB stB dsB evB preB resB, BindingLeafWitness pB b rtB stB dsB evB preB resB := by
  rcases verifyBinding_unpack_runHashed hok hpMem hrMem hDe hVer with ⟨x, hx, y, hy, hne, heq⟩ | hW
  · refine Or.inl ⟨x, hx, y, ?_, hne, heq⟩
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact hy1
    · exact hy2
  · exact Or.inr hW

/-- Execution witness of an accepted `Check` or `CheckEnv` shard leaf: either self-contained
(`runCertifiedKernelTrie`) or compositional (`runInterleavedWith`), together with `seedsStored = true`. -/
inductive ShardExec (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords)
    (res : FinalEnv .anon × Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (hbuild : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk))
      (hrun : runCertifiedKernelTrie preOk ev ds = some res)
      (hseeds : seedsStored rt blake3PureWords st res.1.trie seeds = true) :
      ShardExec rt st seeds res
  | compositional (allowNativePrims : Bool)
      (hrun : runInterleavedWith allowNativePrims rt blake3PureWords st = some res)
      (hseeds : seedsStored rt blake3PureWords st res.1.trie seeds = true) :
      ShardExec rt st seeds res

/-- In-scope `Check` or `CheckEnv` claim under binding `b`, pinned spec digest, and no literal class. -/
def ShardClaimInScope (b : Address) : Ix.Claim → Prop
  | .check ctx _ _ =>
      ctx.spec = addressOfDigestWords specDigestWords ∧ ctx.binding = b
  | .checkEnv ctx _ _ =>
      ctx.spec = addressOfDigestWords specDigestWords ∧
      ctx.literalClass = false ∧
      ctx.binding = b
  | _ => False

/-- Deterministic seed-digest extraction from `(p, c)`:
- `.check _ target _`: singleton `[digestWordsOfAddress target]`;
- `.checkEnv _ root _`: the non-empty Merkle leaf list authenticated by
  `loadAssumptionTreeStore p.index (digestWordsOfAddress root)`. -/
def shardSeedsOf (p : VerifyParams) : Ix.Claim → Option (List DigestWords)
  | .check _ target _ => some [digestWordsOfAddress target]
  | .checkEnv _ root _ =>
      let rootRes := loadAssumptionTreeStore p.index (digestWordsOfAddress root)
      match rootRes.ok with
      | false => none
      | true =>
        match rootRes.leaves with
        | .nil => none
        | .cons h t => some (digestWordsListToList (.cons h t))
  | _ => none

/-- One verified shard entry in a closed ordered partition. -/
structure ShardLeafInput where
  params : VerifyParams
  claimBytes : ByteArray
  claim : Ix.Claim

/-- Exact collector-to-executor binding for an accepted `Check` or `CheckEnv` shard (`A3d-1` fix):
pins `rt`, ALL 9 fields of `st : LoadedEnv` (`consts`, `blobs`, `modelKeys`, `adviceSet`,
`recsByMajor`, `modelRecBlocks`, `assumedSet`, `order`, `orderSet`), `seeds`, the preparation
mode (`selfContained` vs `compositional`), and the exact native-prim flag
`validatorAllowsNativePrims hdr.validator` deterministically to `prepareCheckStore` /
`prepareCheckEnvStore` on `(s.params.index, hdr.validator, hdr.rest)`. -/
def ShardCollectorExec (rt : WRoleTable) (s : ShardLeafInput)
    (st : LoadedEnv) (seeds : List DigestWords) (res : FinalEnv .anon × Env .anon) : Prop :=
  let hdr := parseClaimHeader (byteListOfByteArray s.claimBytes)
  let prepOpt : Option PreparedKernelClaim :=
    match s.claim with
    | .check _ _ _ => prepareCheckStore s.params.index hdr.validator hdr.rest
    | .checkEnv _ _ _ => prepareCheckEnvStore s.params.index hdr.validator hdr.rest
    | _ => none
  (∃ ds ev preOk,
      prepOpt = some (.selfContained rt st seeds ds ev preOk) ∧
      runCertifiedKernelTrie preOk ev ds = some res ∧
      seedsStored rt blake3PureWords st res.1.trie seeds = true) ∨
  (prepOpt = some (.compositional rt st seeds) ∧
   runInterleavedWith (validatorAllowsNativePrims hdr.validator) rt blake3PureWords st = some res ∧
   seedsStored rt blake3PureWords st res.1.trie seeds = true)

/-- **Determinism of `ShardCollectorExec` (`A3d-1` closure):**
`(rt, st, seeds, res)` are uniquely determined by `s : ShardLeafInput`! -/
theorem shardCollectorExec_unique {rt1 rt2 : WRoleTable} {s : ShardLeafInput}
    {st1 st2 : LoadedEnv} {seeds1 seeds2 : List DigestWords}
    {res1 res2 : FinalEnv .anon × Env .anon}
    (h1 : ShardCollectorExec rt1 s st1 seeds1 res1)
    (h2 : ShardCollectorExec rt2 s st2 seeds2 res2) :
    rt1 = rt2 ∧ st1 = st2 ∧ seeds1 = seeds2 ∧ res1 = res2 := by
  unfold ShardCollectorExec at h1 h2
  dsimp only at h1 h2
  rcases h1 with ⟨ds1, ev1, pre1, hp1, hr1, _⟩ | ⟨hp1, hr1, _⟩ <;>
  rcases h2 with ⟨ds2, ev2, pre2, hp2, hr2, _⟩ | ⟨hp2, hr2, _⟩
  · have hEq := Option.some.inj (hp1.symm.trans hp2)
    injection hEq with hrt hst hsd hds hev hpre
    subst hrt; subst hst; subst hsd; subst hds; subst hev; subst hpre
    exact ⟨rfl, rfl, rfl, Option.some.inj (hr1.symm.trans hr2)⟩
  · exact nomatch (Option.some.inj (hp1.symm.trans hp2))
  · exact nomatch (Option.some.inj (hp1.symm.trans hp2))
  · have hEq := Option.some.inj (hp1.symm.trans hp2)
    injection hEq with hrt hst hsd
    subst hrt; subst hst; subst hsd
    exact ⟨rfl, rfl, rfl, Option.some.inj (hr1.symm.trans hr2)⟩

/-- Full authenticated, collector-pinned shard witness unpacked from `IxCCAiur.IxVM.verify = 1`
under shared role table `rt` at binding `b`, carrying collector constant provenance
(`ConstTrieAuthBoth`), per-seed ownership/order/full-wire-parse provenance (`A3`), AND exact
collector determinism (`ShardCollectorExec`, closing `A3d-1`)! -/
def ShardPreparedAt (rt : WRoleTable) (b : Address) (s : ShardLeafInput)
    (st : LoadedEnv) (seeds : List DigestWords) (res : FinalEnv .anon × Env .anon) : Prop :=
  loadRoleTableStore s.params.index (digestWordsOfAddress b) = some rt ∧
  ConstTrieAuthBoth s.params.index st.consts ∧
  (∀ a ∈ seeds,
    addrSetContains st.assumedSet a = false ∧
    (∀ lc, constTrieLookup st.consts a = some lc →
      ∃ raw pc, s.params.index.readConst a = some raw ∧ lc.c = pc.c ∧
        parseWConstantWithRefs raw = some pc) ∧
    (s.params.index.absent a = false → a ∈ st.order)) ∧
  shardSeedsOf s.params s.claim = some seeds ∧
  ShardExec rt st seeds res ∧
  ShardCollectorExec rt s st seeds res

/-- **Determinism of `ShardPreparedAt` (`A3d-1` closure):**
all 9 fields of `st`, `seeds`, and `res` are uniquely determined by `s : ShardLeafInput` — no
synthetic `LoadedEnv` or flipped `allowNativePrims`/execution mode can satisfy `ShardPreparedAt`. -/
theorem shardPreparedAt_unique {rt1 rt2 : WRoleTable} {b : Address} {s : ShardLeafInput}
    {st1 st2 : LoadedEnv} {seeds1 seeds2 : List DigestWords}
    {res1 res2 : FinalEnv .anon × Env .anon}
    (h1 : ShardPreparedAt rt1 b s st1 seeds1 res1)
    (h2 : ShardPreparedAt rt2 b s st2 seeds2 res2) :
    rt1 = rt2 ∧ st1 = st2 ∧ seeds1 = seeds2 ∧ res1 = res2 :=
  shardCollectorExec_unique h1.2.2.2.2.2 h2.2.2.2.2.2

private theorem prepareCheckStore_extract {s : Store} {validator : Nat} {payload : ByteList}
    {p : PreparedKernelClaim}
    (hp : prepareCheckStore s validator payload = some p) :
    let pCtx := parseClaimContext payload
    let pTarget := parseAddrWords pCtx.rest
    pCtx.ok = true ∧ pTarget.ok = true ∧
      match p with
      | .selfContained rt st seeds ds ev preOk =>
          loadRoleTableStore s pCtx.bindingAddr = some rt ∧
          seeds = [pTarget.addr] ∧
          ConstTrieAuthBoth s st.consts ∧
          addrSetContains st.assumedSet pTarget.addr = false ∧
          (∀ lc, constTrieLookup st.consts pTarget.addr = some lc →
            ∃ raw pc, s.readConst pTarget.addr = some raw ∧ lc.c = pc.c ∧
              parseWConstantWithRefs raw = some pc) ∧
          (s.absent pTarget.addr = false → pTarget.addr ∈ st.order) ∧
          buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk)
      | .compositional rt st seeds =>
          loadRoleTableStore s pCtx.bindingAddr = some rt ∧
          seeds = [pTarget.addr] ∧
          ConstTrieAuthBoth s st.consts ∧
          addrSetContains st.assumedSet pTarget.addr = false ∧
          (∀ lc, constTrieLookup st.consts pTarget.addr = some lc →
            ∃ raw pc, s.readConst pTarget.addr = some raw ∧ lc.c = pc.c ∧
              parseWConstantWithRefs raw = some pc) ∧
          (s.absent pTarget.addr = false → pTarget.addr ∈ st.order) := by
  unfold prepareCheckStore at hp
  dsimp only at hp ⊢
  cases hval : isCheckValidator validator with
  | false => rw [hval] at hp; exact nomatch hp
  | true =>
    rw [hval] at hp; dsimp only at hp
    cases hctx : (parseClaimContext payload).ok with
    | false => rw [hctx] at hp; exact nomatch hp
    | true =>
      rw [hctx] at hp; dsimp only at hp
      cases htgt : (parseAddrWords (parseClaimContext payload).rest).ok with
      | false => rw [htgt] at hp; exact nomatch hp
      | true =>
        rw [htgt] at hp; dsimp only at hp
        cases hasm : (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).ok with
        | false => rw [hasm] at hp; exact nomatch hp
        | true =>
          rw [hasm] at hp; dsimp only at hp
          cases htr : checkTrailingEvalRootStore s validator
              (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).rest with
          | false => rw [htr] at hp; exact nomatch hp
          | true =>
            rw [htr] at hp; dsimp only at hp
            cases hax : axiomsTreeOkStore s (parseClaimContext payload).hasAxioms
                (parseClaimContext payload).axiomsAddr with
            | false => rw [hax] at hp; exact nomatch hp
            | true =>
              rw [hax] at hp; dsimp only at hp
              cases hrt : loadRoleTableStore s (parseClaimContext payload).bindingAddr with
              | none => rw [hrt] at hp; exact nomatch hp
              | some rt =>
                rw [hrt] at hp; dsimp only at hp
                cases hinert : addrIsInertRole rt (parseAddrWords (parseClaimContext payload).rest).addr with
                | true => rw [hinert] at hp; exact nomatch hp
                | false =>
                  rw [hinert] at hp; dsimp only at hp
                  let tgt := (parseAddrWords (parseClaimContext payload).rest).addr
                  cases hHas : (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).hasAddr with
                  | false =>
                    rw [hHas] at hp; dsimp only at hp
                    have hAsmEmpty : addrSetOfDigestWordsList .empty .nil = .empty := rfl
                    have hNotInEmpty : addrSetContains .empty tgt = false := rfl
                    have hstInitEq :
                        { (default : LoadedEnv) with
                          consts := (default : LoadedEnv).consts, blobs := (default : LoadedEnv).blobs,
                          recsByMajor := (default : LoadedEnv).recsByMajor } = (default : LoadedEnv) := rfl
                    rw [hAsmEmpty, hNotInEmpty, hstInitEq] at hp; dsimp only at hp
                    cases hcol : collectStoreFuel s rt false false .empty .empty claimWalkFuel
                        [.enter tgt false false] .empty default with
                    | none => rw [hcol] at hp; exact nomatch hp
                    | some st =>
                      rw [hcol] at hp; dsimp only at hp
                      cases hna : addrSetContains st.assumedSet tgt with
                      | true => rw [hna] at hp; exact nomatch hp
                      | false =>
                        rw [hna] at hp; dsimp only at hp
                        cases hbd : buildDeclsFromLoaded rt blake3PureWords st with
                        | none => rw [hbd] at hp; exact nomatch hp
                        | some bRes =>
                          obtain ⟨ds, ev, preOk⟩ := bRes
                          rw [hbd] at hp; cases hp
                          obtain ⟨hB, hRoots⟩ := collectStoreFuel_from_empty_selfContained
                            (roots := [tgt]) (List.cons_ne_nil _ _) hcol
                          obtain ⟨hFull, hOrd⟩ := hRoots tgt List.mem_cons_self
                          exact ⟨rfl, rfl, rfl, rfl, hB, hna, hFull hna, hOrd, hbd⟩
                  | true =>
                    rw [hHas] at hp; dsimp only at hp
                    let asmRes := loadAssumptionTreeStore s
                      (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr
                    cases haok : asmRes.ok with
                    | false => rw [haok] at hp; exact nomatch hp
                    | true =>
                      rw [haok] at hp; dsimp only at hp
                      let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
                      cases hinAsm : addrSetContains asmSet tgt with
                      | true => rw [hinAsm] at hp; exact nomatch hp
                      | false =>
                        rw [hinAsm] at hp; dsimp only at hp
                        cases hpo : collectOwnedSetEnvStoreFuel s rt false asmSet .empty claimWalkFuel
                            [.enter tgt false] .empty default with
                        | none => rw [hpo] at hp; exact nomatch hp
                        | some pOwned =>
                          obtain ⟨ownedSet, stPre⟩ := pOwned
                          rw [hpo] at hp; dsimp only at hp
                          have hPinPre : TargetPinnedFull s tgt stPre.consts ∧ ConstTrieDepthLe 8 stPre.consts :=
                            collectOwnedSetEnvStoreFuel_target claimWalkFuel [.enter tgt false] .empty default
                              (fun _ _ h => nomatch h) trivial trivial (Or.inl hinAsm)
                              (Or.inr ⟨hinAsm, ⟨false, List.mem_cons_self⟩, fun h => nomatch h⟩) hpo
                          have hdOwn : AddrTrieDepthLe 8 ownedSet := by
                            have hAux : ∀ (f : Nat) (td : List OwnedSetItem) (os : AddrNatTrie) (st0 : LoadedEnv)
                                {os' : AddrNatTrie} {st1 : LoadedEnv},
                                AddrTrieDepthLe 8 os →
                                collectOwnedSetEnvStoreFuel s rt false asmSet .empty f td os st0 = some (os', st1) →
                                AddrTrieDepthLe 8 os' := by
                              intro f
                              induction f with
                              | zero => intro _ _ _ _ _ _ hc; exact nomatch hc
                              | succ f ih =>
                                intro td os st0 os' st1 hdo hc
                                cases td with
                                | nil => cases hc; exact hdo
                                | cons it rest =>
                                  unfold collectOwnedSetEnvStoreFuel at hc
                                  cases it with
                                  | checkModel _ =>
                                    dsimp only at hc
                                    cases hok : (loadModelAdviceStore _ _ _ _ _).ok with
                                    | false => rw [hok] at hc; exact nomatch hc
                                    | true => rw [hok] at hc; dsimp only at hc; exact ih _ os _ hdo hc
                                  | enter addr _ =>
                                    dsimp only at hc
                                    split at hc
                                    · exact nomatch hc
                                    · cases hsk : (addrSetContains os addr || (addrSetContains asmSet addr && !addrSetContains st0.adviceSet addr)) with
                                      | true => rw [hsk] at hc; exact ih rest os st0 hdo hc
                                      | false =>
                                        rw [hsk] at hc; dsimp only at hc
                                        repeat (first
                                          | contradiction
                                          | exact ih _ (addrSetInsert os addr) _ (addrSetInsert_depthLe hdo addr) hc
                                          | split at hc)
                            exact hAux claimWalkFuel _ .empty default trivial hpo
                          cases hcol1 : collectStoreFuel s rt true false asmSet ownedSet claimWalkFuel
                              [.enter tgt false false] .empty
                              { (default : LoadedEnv) with
                                consts := stPre.consts, blobs := stPre.blobs,
                                recsByMajor := stPre.recsByMajor } with
                          | none => rw [hcol1] at hp; exact nomatch hp
                          | some st1 =>
                            rw [hcol1] at hp; dsimp only at hp
                            have hPinAll : ∀ t ∈ [tgt], TargetPinnedFull s t stPre.consts := fun t ht => by
                              simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht; exact hPinPre.1
                            obtain ⟨hB1, hRoots1⟩ := collectStoreFuel_from_pinned
                              (roots := [tgt]) (List.cons_ne_nil _ _) hPinAll hcol1
                            cases hprom : promoteAssumedModeledLoopStore s rt false .empty [tgt] 8
                                asmSet ownedSet .empty stPre st1 with
                            | none => rw [hprom] at hp; exact nomatch hp
                            | some st =>
                              rw [hprom] at hp; dsimp only at hp
                              cases hna : addrSetContains st.assumedSet tgt with
                              | true => rw [hna] at hp; exact nomatch hp
                              | false =>
                                rw [hna] at hp; cases hp
                                obtain ⟨hB, hRoots⟩ := promoteAssumedModeledLoopStore_invs 8 asmSet ownedSet .empty
                                  stPre st1 st (List.cons_ne_nil _ _) hPinAll hPinPre.2 hdOwn hB1 hRoots1 hprom
                                obtain ⟨hFull, hOrd⟩ := hRoots tgt List.mem_cons_self
                                exact ⟨rfl, rfl, rfl, rfl, hB, hna, hFull hna, fun _ => hOrd⟩

private theorem prepareCheckEnvStore_extract {s : Store} {validator : Nat} {payload : ByteList}
    {p : PreparedKernelClaim}
    (hp : prepareCheckEnvStore s validator payload = some p) :
    let pCtx := parseClaimContext payload
    let pRoot := parseAddrWords pCtx.rest
    let rootRes := loadAssumptionTreeStore s pRoot.addr
    pCtx.ok = true ∧ pRoot.ok = true ∧ rootRes.ok = true ∧
      ∃ h t, rootRes.leaves = .cons h t ∧
        let seeds0 := digestWordsListToList (.cons h t)
        match p with
        | .selfContained rt st seeds ds ev preOk =>
            loadRoleTableStore s pCtx.bindingAddr = some rt ∧
            seeds = seeds0 ∧
            ConstTrieAuthBoth s st.consts ∧
            (∀ a ∈ seeds0,
              addrSetContains st.assumedSet a = false ∧
              (∀ lc, constTrieLookup st.consts a = some lc →
                ∃ raw pc, s.readConst a = some raw ∧ lc.c = pc.c ∧
                  parseWConstantWithRefs raw = some pc) ∧
              (s.absent a = false → a ∈ st.order)) ∧
            buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk)
        | .compositional rt st seeds =>
            loadRoleTableStore s pCtx.bindingAddr = some rt ∧
            seeds = seeds0 ∧
            ConstTrieAuthBoth s st.consts ∧
            (∀ a ∈ seeds0,
              addrSetContains st.assumedSet a = false ∧
              (∀ lc, constTrieLookup st.consts a = some lc →
                ∃ raw pc, s.readConst a = some raw ∧ lc.c = pc.c ∧
                  parseWConstantWithRefs raw = some pc) ∧
              (s.absent a = false → a ∈ st.order)) := by
  unfold prepareCheckEnvStore at hp
  dsimp only at hp ⊢
  cases hval : isCheckValidator validator with
  | false => rw [hval] at hp; exact nomatch hp
  | true =>
    rw [hval] at hp; dsimp only at hp
    cases hctx : (parseClaimContext payload).ok with
    | false => rw [hctx] at hp; exact nomatch hp
    | true =>
      rw [hctx] at hp; dsimp only at hp
      cases hroot : (parseAddrWords (parseClaimContext payload).rest).ok with
      | false => rw [hroot] at hp; exact nomatch hp
      | true =>
        rw [hroot] at hp; dsimp only at hp
        cases hasm : (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).ok with
        | false => rw [hasm] at hp; exact nomatch hp
        | true =>
          rw [hasm] at hp; dsimp only at hp
          cases htr : checkTrailingEvalRootStore s validator
              (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).rest with
          | false => rw [htr] at hp; exact nomatch hp
          | true =>
            rw [htr] at hp; dsimp only at hp
            cases hax : axiomsTreeOkStore s (parseClaimContext payload).hasAxioms
                (parseClaimContext payload).axiomsAddr with
            | false => rw [hax] at hp; exact nomatch hp
            | true =>
              rw [hax] at hp; dsimp only at hp
              cases hrt : loadRoleTableStore s (parseClaimContext payload).bindingAddr with
              | none => rw [hrt] at hp; exact nomatch hp
              | some rt =>
                rw [hrt] at hp; dsimp only at hp
                cases hrok : (loadAssumptionTreeStore s
                    (parseAddrWords (parseClaimContext payload).rest).addr).ok with
                | false => rw [hrok] at hp; exact nomatch hp
                | true =>
                  rw [hrok] at hp; dsimp only at hp
                  cases hrl : (loadAssumptionTreeStore s
                      (parseAddrWords (parseClaimContext payload).rest).addr).leaves with
                  | nil => rw [hrl] at hp; exact nomatch hp
                  | cons hd tl =>
                    rw [hrl] at hp; dsimp only at hp
                    let ownedList := digestWordsListToList (.cons hd tl)
                    have hNeOwned : ownedList ≠ [] := List.cons_ne_nil _ _
                    cases hinert : anyAddrIsInertRole rt ownedList with
                    | true => rw [hinert] at hp; exact nomatch hp
                    | false =>
                      rw [hinert] at hp; dsimp only at hp
                      cases hHas : (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).hasAddr with
                      | false =>
                        rw [hHas] at hp; dsimp only at hp
                        have hAsmEmpty : addrSetOfDigestWordsList .empty .nil = .empty := rfl
                        have hstInitEq :
                            { (default : LoadedEnv) with
                              consts := (default : LoadedEnv).consts, blobs := (default : LoadedEnv).blobs,
                              recsByMajor := (default : LoadedEnv).recsByMajor } = (default : LoadedEnv) := rfl
                        rw [hAsmEmpty, hstInitEq] at hp
                        cases hna0 : anyDigestInSet .empty ownedList with
                        | true => rw [hna0] at hp; exact nomatch hp
                        | false =>
                          rw [hna0] at hp; dsimp only at hp
                          let origOwnedSet := addrSetOfDigestWordsList .empty (.cons hd tl)
                          cases hcol : collectStoreFuel s rt false false .empty origOwnedSet claimWalkFuel
                              (mkWorkItems false ownedList) .empty default with
                          | none => rw [hcol] at hp; exact nomatch hp
                          | some st =>
                            rw [hcol] at hp; dsimp only at hp
                            cases hna : anyDigestInSet st.assumedSet ownedList with
                            | true => rw [hna] at hp; exact nomatch hp
                            | false =>
                              rw [hna] at hp; dsimp only at hp
                              cases hbd : buildDeclsFromLoaded rt blake3PureWords st with
                              | none => rw [hbd] at hp; exact nomatch hp
                              | some bRes =>
                                obtain ⟨ds, ev, preOk⟩ := bRes
                                rw [hbd] at hp; cases hp
                                obtain ⟨hB, hRoots⟩ := collectStoreFuel_from_empty_selfContained hNeOwned hcol
                                have hAllNA := (anyDigestInSet_false_iff st.assumedSet ownedList).mp hna
                                refine ⟨rfl, rfl, rfl, hd, tl, rfl, rfl, rfl, hB, fun a ha => ?_, hbd⟩
                                obtain ⟨hFull, hOrd⟩ := hRoots a ha
                                exact ⟨hAllNA a ha, hFull (hAllNA a ha), hOrd⟩
                      | true =>
                        rw [hHas] at hp; dsimp only at hp
                        let asmRes := loadAssumptionTreeStore s
                          (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr
                        cases haok : asmRes.ok with
                        | false => rw [haok] at hp; exact nomatch hp
                        | true =>
                          rw [haok] at hp; dsimp only at hp
                          let asmSet := addrSetOfDigestWordsList .empty asmRes.leaves
                          cases hinAsm : anyDigestInSet asmSet ownedList with
                          | true => rw [hinAsm] at hp; exact nomatch hp
                          | false =>
                            rw [hinAsm] at hp; dsimp only at hp
                            have hAllNotInAsm := (anyDigestInSet_false_iff asmSet ownedList).mp hinAsm
                            let origOwnedSet := addrSetOfDigestWordsList .empty (.cons hd tl)
                            cases hpo : collectOwnedSetEnvStoreFuel s rt true asmSet origOwnedSet claimWalkFuel
                                (mkOwnedSetItems true ownedList) .empty default with
                            | none => rw [hpo] at hp; exact nomatch hp
                            | some pOwned =>
                              obtain ⟨ownedSet, stPre⟩ := pOwned
                              rw [hpo] at hp; dsimp only at hp
                              have hPinAll : ∀ a ∈ ownedList, TargetPinnedFull s a stPre.consts := fun a ha =>
                                (collectOwnedSetEnvStoreFuel_target claimWalkFuel (mkOwnedSetItems true ownedList) .empty default
                                  (fun _ _ h => nomatch h) trivial trivial (Or.inl (hAllNotInAsm a ha))
                                  (Or.inr ⟨hAllNotInAsm a ha, ⟨true, mkOwnedSetItems_enter_mem true ha⟩, fun h => nomatch h⟩) hpo).1
                              have hdPre : ConstTrieDepthLe 8 stPre.consts :=
                                (collectOwnedSetEnvStoreFuel_target claimWalkFuel (mkOwnedSetItems true ownedList) .empty default
                                  (fun _ _ h => nomatch h) trivial trivial (Or.inl (hAllNotInAsm hd List.mem_cons_self))
                                  (Or.inr ⟨hAllNotInAsm hd List.mem_cons_self, ⟨true, mkOwnedSetItems_enter_mem true List.mem_cons_self⟩, fun h => nomatch h⟩) hpo).2
                              have hdOwn : AddrTrieDepthLe 8 ownedSet := by
                                have hAux : ∀ (f : Nat) (td : List OwnedSetItem) (os : AddrNatTrie) (st0 : LoadedEnv)
                                    {os' : AddrNatTrie} {st1 : LoadedEnv},
                                    AddrTrieDepthLe 8 os →
                                    collectOwnedSetEnvStoreFuel s rt true asmSet origOwnedSet f td os st0 = some (os', st1) →
                                    AddrTrieDepthLe 8 os' := by
                                  intro f
                                  induction f with
                                  | zero => intro _ _ _ _ _ _ hc; exact nomatch hc
                                  | succ f ih =>
                                    intro td os st0 os' st1 hdo hc
                                    cases td with
                                    | nil => cases hc; exact hdo
                                    | cons it rest =>
                                      unfold collectOwnedSetEnvStoreFuel at hc
                                      cases it with
                                      | checkModel _ =>
                                        dsimp only at hc
                                        cases hok : (loadModelAdviceStore _ _ _ _ _).ok with
                                        | false => rw [hok] at hc; exact nomatch hc
                                        | true => rw [hok] at hc; dsimp only at hc; exact ih _ os _ hdo hc
                                      | enter addr _ =>
                                        dsimp only at hc
                                        split at hc
                                        · exact nomatch hc
                                        · cases hsk : (addrSetContains os addr || (addrSetContains asmSet addr && !addrSetContains st0.adviceSet addr)) with
                                          | true => rw [hsk] at hc; exact ih rest os st0 hdo hc
                                          | false =>
                                            rw [hsk] at hc; dsimp only at hc
                                            repeat (first
                                              | contradiction
                                              | exact ih _ (addrSetInsert os addr) _ (addrSetInsert_depthLe hdo addr) hc
                                              | split at hc)
                                exact hAux claimWalkFuel _ .empty default trivial hpo
                              cases hcol1 : collectStoreFuel s rt true true asmSet ownedSet claimWalkFuel
                                  (mkWorkItems true ownedList) .empty
                                  { (default : LoadedEnv) with
                                    consts := stPre.consts, blobs := stPre.blobs,
                                    recsByMajor := stPre.recsByMajor } with
                              | none => rw [hcol1] at hp; exact nomatch hp
                              | some st1 =>
                                rw [hcol1] at hp; dsimp only at hp
                                obtain ⟨hB1, hRoots1⟩ := collectStoreFuel_from_pinned hNeOwned hPinAll hcol1
                                cases hprom : promoteAssumedModeledLoopStore s rt true origOwnedSet ownedList 8
                                    asmSet ownedSet .empty stPre st1 with
                                | none => rw [hprom] at hp; exact nomatch hp
                                | some st =>
                                  rw [hprom] at hp; dsimp only at hp
                                  cases hna : anyDigestInSet st.assumedSet ownedList with
                                  | true => rw [hna] at hp; exact nomatch hp
                                  | false =>
                                    rw [hna] at hp; cases hp
                                    obtain ⟨hB, hRoots⟩ := promoteAssumedModeledLoopStore_invs 8 asmSet ownedSet .empty
                                      stPre st1 st hNeOwned hPinAll hdPre hdOwn hB1 hRoots1 hprom
                                    have hAllNA := (anyDigestInSet_false_iff st.assumedSet ownedList).mp hna
                                    refine ⟨rfl, rfl, rfl, hd, tl, rfl, rfl, rfl, hB, fun a ha => ?_⟩
                                    obtain ⟨hFull, hOrd⟩ := hRoots a ha
                                    exact ⟨hAllNA a ha, hFull (hAllNA a ha), fun _ => hOrd⟩

/-- **Strictly verifier-hashed shard unpacker (`A3` + `A4`)**:
unpacks an accepted `IxCCAiur.IxVM.verify s.params d_s = 1` on any in-scope `Check` or `CheckEnv`
shard into EITHER `CompiledLeaf.RunHashedCollision hashed refs` OR a full `ShardPreparedAt rt b s st seeds res`
carrying authenticated `ConstTrieAuthBoth` + owned-seed full-wire-parse + order provenance! -/
theorem verifyShard_unpack_runHashed {hashed refs : List ByteArray} {b : Address} {s : ShardLeafInput}
    (hok : ParamsByteListOk s.params)
    (hpMem : byteArrayOfByteList s.params.claim ∈ hashed)
    (hrMem : s.claimBytes ∈ refs)
    (hDe : Ix.Claim.de s.claimBytes = .ok s.claim)
    (hScope : ShardClaimInScope b s.claim)
    (hVer :
      let d := digestWordsOfAddress (Address.blake3Pure s.claimBytes)
      IxCCAiur.IxVM.verify s.params d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) :
    Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashed refs ∨
      ∃ rt st seeds res, ShardPreparedAt rt b s st seeds res := by
  dsimp only at hVer
  generalize hdDef : digestWordsOfAddress (Address.blake3Pure s.claimBytes) = d at hVer
  cases d with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    dsimp only at hVer
    unfold IxCCAiur.IxVM.verify verifyClaimStore at hVer
    cases hrc : s.params.index.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ with
    | none => rw [hrc] at hVer; exact absurd_zero_eq_one hVer
    | some claimBytes =>
      rw [hrc] at hVer; dsimp only at hVer
      obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
      rw [← hdDef] at hhash
      have hclaimEq : s.params.index.claim = s.params.claim := rfl
      rw [hclaimEq] at hcb; subst hcb
      rcases claim_eq_or_runHashedCollision hok.1 hpMem hrMem hhash with hEq | hCol
      · right
        rw [hEq] at hVer
        cases hcl : s.claim with
        | check ctx target _ =>
          rw [hcl] at hDe hScope
          obtain ⟨hspec, hbind⟩ := hScope
          obtain ⟨hhdrOk, hkind, hval, hpCtxOk, hBindAddr, _, hpTgtOk, hTgtAddr, _, _, _⟩ :=
            claimDe_check_refines_wire hspec hDe
          have hval34 : (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator = 3 ∨
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator = 4 := by
            rw [hval]; cases ctx.bindingAssumed <;> simp
          have hhdrRestOk : ByteListOk (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest :=
            (parseClaimHeader_reads (byteListOk_ofByteArray s.claimBytes) rfl hhdrOk
              (Or.inr (Or.inl ⟨hkind, hval34⟩))).1
          obtain ⟨hdBind, _, hpCtxRestOk, _⟩ := parseClaimContext_reads hhdrRestOk rfl hpCtxOk
          have hdTgt : DigestWordsOk
              (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).rest).addr :=
            (parseAddrWords_reads hpCtxRestOk rfl hpTgtOk).1
          have hBindDig : (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).bindingAddr =
              digestWordsOfAddress b := by
            rw [← hbind, ← hBindAddr, digestWordsOfAddress_ofDigestWords hdBind]
          have hTgtDig : (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).rest).addr =
              digestWordsOfAddress target := by
            rw [← hTgtAddr, digestWordsOfAddress_ofDigestWords hdTgt]
          rw [hhdrOk, hkind] at hVer; dsimp only at hVer
          unfold verifyCheckStore at hVer
          cases hp : prepareCheckStore s.params.index
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest with
          | none => rw [hp] at hVer; exact absurd_zero_eq_one hVer
          | some prep =>
            have hex := prepareCheckStore_extract hp
            rw [hp] at hVer; dsimp only at hex
            cases prep with
            | selfContained rt st seeds ds ev preOk =>
              dsimp only at hVer hex
              obtain ⟨_, _, hrt, rfl, hAuth, hNA, hFull, hOrd, hbd⟩ := hex
              rw [hBindDig] at hrt
              rw [hTgtDig] at hp hVer hNA hFull hOrd
              cases hrk : runCertifiedKernelTrie preOk ev ds with
              | none => rw [hrk] at hVer; exact absurd_zero_eq_one hVer
              | some res =>
                rw [hrk] at hVer; dsimp only at hVer
                cases hss : seedsStored rt blake3PureWords st res.1.trie [digestWordsOfAddress target] with
                | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
                | true =>
                  refine ⟨rt, st, [digestWordsOfAddress target], res, hrt, hAuth, ?_, by rw [hcl]; rfl,
                    .selfContained ds ev preOk hbd hrk hss,
                    Or.inl ⟨ds, ev, preOk, by rw [hcl]; exact hp, hrk, hss⟩⟩
                  intro a ha
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  subst ha; exact ⟨hNA, hFull, hOrd⟩
            | compositional rt st seeds =>
              dsimp only at hVer hex
              obtain ⟨_, _, hrt, rfl, hAuth, hNA, hFull, hOrd⟩ := hex
              rw [hBindDig] at hrt
              rw [hTgtDig] at hp hVer hNA hFull hOrd
              cases hri : runInterleavedWith
                  (validatorAllowsNativePrims (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator)
                  rt blake3PureWords st with
              | none => rw [hri] at hVer; exact absurd_zero_eq_one hVer
              | some res =>
                rw [hri] at hVer; dsimp only at hVer
                cases hss : seedsStored rt blake3PureWords st res.1.trie [digestWordsOfAddress target] with
                | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
                | true =>
                  refine ⟨rt, st, [digestWordsOfAddress target], res, hrt, hAuth, ?_, by rw [hcl]; rfl,
                    .compositional _ hri hss,
                    Or.inr ⟨by rw [hcl]; exact hp, hri, hss⟩⟩
                  intro a ha
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  subst ha; exact ⟨hNA, hFull, hOrd⟩
        | checkEnv ctx root asm =>
          rw [hcl] at hDe hScope
          obtain ⟨hspec, hnoClass, hbind⟩ := hScope
          obtain ⟨hhdrOk, hkind, hval, hpCtxOk, hBindAddr, _, hpRootOk, hRootAddr, _, _, _⟩ :=
            claimDe_checkEnv_refines_wire hspec hnoClass hDe
          have hval34 : (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator = 3 ∨
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator = 4 := by
            rw [hval]; cases ctx.bindingAssumed <;> simp
          have hhdrRestOk : ByteListOk (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest :=
            (parseClaimHeader_reads (byteListOk_ofByteArray s.claimBytes) rfl hhdrOk
              (Or.inr (Or.inr (Or.inl ⟨hkind, hval34⟩)))).1
          obtain ⟨hdBind, _, hpCtxRestOk, _⟩ := parseClaimContext_reads hhdrRestOk rfl hpCtxOk
          have hdRoot : DigestWordsOk
              (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).rest).addr :=
            (parseAddrWords_reads hpCtxRestOk rfl hpRootOk).1
          have hBindDig : (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).bindingAddr =
              digestWordsOfAddress b := by
            rw [← hbind, ← hBindAddr, digestWordsOfAddress_ofDigestWords hdBind]
          have hRootDig : (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).rest).addr =
              digestWordsOfAddress root := by
            rw [← hRootAddr, digestWordsOfAddress_ofDigestWords hdRoot]
          rw [hhdrOk, hkind] at hVer; dsimp only at hVer
          unfold verifyCheckEnvStore at hVer
          cases hp : prepareCheckEnvStore s.params.index
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator
              (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest with
          | none => rw [hp] at hVer; exact absurd_zero_eq_one hVer
          | some prep =>
            have hex := prepareCheckEnvStore_extract hp
            rw [hp] at hVer; dsimp only at hex
            obtain ⟨_, _, hrok, hd, tl, hrl, hbr⟩ := hex
            rw [hRootDig] at hrok hrl
            have hSeedsEq : shardSeedsOf s.params (.checkEnv ctx root asm) =
                some (digestWordsListToList (.cons hd tl)) := by
              unfold shardSeedsOf; dsimp only; rw [hrok, hrl]
            cases prep with
            | selfContained rt st seeds ds ev preOk =>
              dsimp only at hVer hbr
              obtain ⟨hrt, rfl, hAuth, hSeedsProv, hbd⟩ := hbr
              rw [hBindDig] at hrt
              cases hrk : runCertifiedKernelTrie preOk ev ds with
              | none => rw [hrk] at hVer; exact absurd_zero_eq_one hVer
              | some res =>
                rw [hrk] at hVer; dsimp only at hVer
                cases hss : seedsStored rt blake3PureWords st res.1.trie
                    (digestWordsListToList (.cons hd tl)) with
                | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
                | true =>
                  exact ⟨rt, st, digestWordsListToList (.cons hd tl), res, hrt, hAuth, hSeedsProv,
                    by rw [hcl]; exact hSeedsEq, .selfContained ds ev preOk hbd hrk hss,
                    Or.inl ⟨ds, ev, preOk, by rw [hcl]; exact hp, hrk, hss⟩⟩
            | compositional rt st seeds =>
              dsimp only at hVer hbr
              obtain ⟨hrt, rfl, hAuth, hSeedsProv⟩ := hbr
              rw [hBindDig] at hrt
              cases hri : runInterleavedWith
                  (validatorAllowsNativePrims (parseClaimHeader (byteListOfByteArray s.claimBytes)).validator)
                  rt blake3PureWords st with
              | none => rw [hri] at hVer; exact absurd_zero_eq_one hVer
              | some res =>
                rw [hri] at hVer; dsimp only at hVer
                cases hss : seedsStored rt blake3PureWords st res.1.trie
                    (digestWordsListToList (.cons hd tl)) with
                | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
                | true =>
                  exact ⟨rt, st, digestWordsListToList (.cons hd tl), res, hrt, hAuth, hSeedsProv,
                    by rw [hcl]; exact hSeedsEq, .compositional _ hri hss,
                    Or.inr ⟨by rw [hcl]; exact hp, hri, hss⟩⟩
        | eval _ _ _ _ | reveal _ _ _ | contains _ _ | catalog _ | binding _ _ | compile _ | «elab» _ =>
          rw [hcl] at hScope; exact False.elim hScope
      · exact Or.inl hCol

/-- Legacy wrapper of `verifyShard_unpack_runHashed` over `HashedCollision pool`. -/
theorem verifyShard_unpack {pool : List ByteArray} {b : Address} {s : ShardLeafInput}
    (hok : ParamsByteListOk s.params)
    (hpMem : byteArrayOfByteList s.params.claim ∈ pool)
    (hrMem : s.claimBytes ∈ pool)
    (hDe : Ix.Claim.de s.claimBytes = .ok s.claim)
    (hScope : ShardClaimInScope b s.claim)
    (hVer :
      let d := digestWordsOfAddress (Address.blake3Pure s.claimBytes)
      IxCCAiur.IxVM.verify s.params d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) :
    HashedCollision pool ∨
      ∃ rt st seeds res,
        loadRoleTableStore s.params.index (digestWordsOfAddress b) = some rt ∧
        shardSeedsOf s.params s.claim = some seeds ∧
        ShardExec rt st seeds res := by
  rcases verifyShard_unpack_runHashed hok hpMem hrMem hDe hScope hVer with
    ⟨x, hx, y, hy, hne, heq⟩ | ⟨rt, st, seeds, res, hrt, _, _, hSm, hExec, _⟩
  · refine Or.inl ⟨x, hx, y, ?_, hne, heq⟩
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact hy1
    · exact hy2
  · exact Or.inr ⟨rt, st, seeds, res, hrt, hSm, hExec⟩


/-! ## Section 3: `PartitionScheduleFrom`, Execution-Coupled `ShardGluesFrom` & `ShardExecChain`, and `SeedSingletonByteTied` (`A1`, `A3`) -/

/-- A multi-leaf partition schedule over `Ix.Kernel.PartitionStep` starting from an arbitrary
certified base environment `X₀` (e.g. the `Binding` leaf's verified environment `envB`).
Completely independent of the set-theoretic universe `V`, so a single constructed schedule
delivers `Ix.Kernel.Model W X` for EVERY `Ix.Kernel.SetTheory W` across all universes! -/
inductive PartitionScheduleFrom (n : Nat) (X₀ : Env .anon) :
    (Fin n → Env .anon) → Env .anon → Prop where
  | empty : PartitionScheduleFrom n X₀ (fun _ => Env.empty) X₀
  | step {leafEnvs leafEnvs' : Fin n → Env .anon} {X X' : Env .anon} :
      PartitionScheduleFrom n X₀ leafEnvs X →
      PartitionStep n leafEnvs X leafEnvs' X' →
      PartitionScheduleFrom n X₀ leafEnvs' X'

/-- Lift any single-leaf schedule `LeafScheduleFrom (leafEnvs k) X envLeaf' X'` at slot `k`
directly onto an existing `PartitionScheduleFrom n X₀ leafEnvs X`. -/
theorem LeafScheduleFrom.liftToPartitionFrom {n : Nat} {X₀ : Env .anon} (k : Fin n)
    {leafEnvs : Fin n → Env .anon} {X envLeaf' X' : Env .anon}
    (hpart : PartitionScheduleFrom n X₀ leafEnvs X)
    (hleaf : LeafScheduleFrom (leafEnvs k) X envLeaf' X') :
    PartitionScheduleFrom n X₀ (fun j => if j = k then envLeaf' else leafEnvs j) X' := by
  induction hleaf with
  | refl =>
    have hfun : (fun j => if j = k then leafEnvs k else leafEnvs j) = leafEnvs := by
      funext j
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]
    rw [hfun]
    exact hpart
  | @step e1 X1 e2 X2 _ hstep ih =>
    have hstepAt : LeafStep ((fun j => if j = k then e1 else leafEnvs j) k) X1 e2 X2 := by
      simpa only [↓reduceIte] using hstep
    have hnext := PartitionScheduleFrom.step ih (hstepAt.toPartitionStep k)
    have hfun : (fun j => if j = k then e2 else if j = k then e1 else leafEnvs j) =
        (fun j => if j = k then e2 else leafEnvs j) := by
      funext j
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]
    rw [hfun] at hnext
    exact hnext

/-- **Universe-polymorphic soundness of `PartitionScheduleFrom`**:
given `EnvModelT W .verified X₀` in ANY set theory `W : Type u`, a completed
`PartitionScheduleFrom n X₀ leafEnvs X` yields `EnvModelT W .verified X`,
`Nonempty (Ix.Kernel.Model W X)`, `Ix.Kernel.Consistent X` (no `False`), no `Empty`,
and `∀ j : Fin n, EnvExtThmBlind (leafEnvs j) X`. -/
theorem partitionScheduleFrom_envModelT (W : Type u) [SetTheory W] {n : Nat}
    {X₀ : Env .anon} {leafEnvs : Fin n → Env .anon} {X : Env .anon}
    (hM0 : EnvModelT W .verified X₀)
    (hsched : PartitionScheduleFrom n X₀ leafEnvs X) :
    EnvModelT W .verified X ∧
    (∀ j : Fin n, EnvExtCoherent (leafEnvs j) X) ∧
    Nonempty (Ix.Kernel.Model W X) ∧
    Ix.Kernel.Consistent X ∧
    (∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False) := by
  have hcore : EnvModelT W .verified X ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X := by
    induction hsched with
    | empty => exact ⟨hM0, fun _ => EnvExtCoherent.of_envExt (envExt_empty X₀)⟩
    | step _ hstep ih => exact partition_step_envModelT hstep ih.1 ih.2
  obtain ⟨hM, hExt⟩ := hcore
  have hM' := hM
  obtain ⟨⟨mp, _⟩, _⟩ := hM'
  refine ⟨hM, hExt, ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩,
    fun c hc hty => no_constant_of_False mp c hc hty,
    fun c hc hty => no_constant_of_Empty mp c hc hty⟩

/-- Every owned declaration emitted by an accepted shard execution on `(rt, st)` is kept in `X`
via `DeclKeptIn X d`. -/
inductive ShardDeclKeptIn (rt : WRoleTable) (st : LoadedEnv) (X : Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (hbuild : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk))
      (hkept : ∀ d ∈ ds, DeclKeptIn X d) :
      ShardDeclKeptIn rt st X
  | compositional (natAssumed : Bool) (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep)
      (hplan : planInterleavedLoop rt blake3PureWords st
        (resolveEvEntries rt blake3PureWords st rt.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := natAssumed } [] st.order =
        some (planned, steps))
      (hkept : ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
        ∀ d ∈ ds, DeclKeptIn X d) :
      ShardDeclKeptIn rt st X

theorem ShardDeclKeptIn.weaken {rt : WRoleTable} {st : LoadedEnv} {X X' : Env .anon}
    (hExt : EnvExt X X') (h : ShardDeclKeptIn rt st X) :
    ShardDeclKeptIn rt st X' := by
  cases h with
  | selfContained ds ev preOk hbuild hkept =>
    exact .selfContained ds ev preOk hbuild (fun d hd => (hkept d hd).weaken hExt)
  | compositional natAssumed planned steps hplan hkept =>
    exact .compositional natAssumed planned steps hplan (fun ds effPre hs d hd => (hkept ds effPre hs d hd).weaken hExt)

/-- **Universe-free, execution-coupled single-shard gluing witness (`A1`)**:
couples a concrete accepted `ShardExec rt st seeds res` directly to an actual `DeclsGlueFrom`
or `InterleavedStepsGlue` derivation from the ACTUAL accumulated environment `X` to the ACTUAL
next environment `X'`. Zero universal `∀ X` quantification and zero `SetTheory` universe
dependency! -/
inductive ShardGluesFrom (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords)
    (res : FinalEnv .anon × Env .anon) (X X' : Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (planned : List (ConstantInfo .anon))
      (hbuild : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk))
      (hplan : planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds = some planned)
      (hrun : runCertifiedKernelTrie preOk ev ds = some res)
      (hseeds : seedsStored rt blake3PureWords st res.1.trie seeds = true)
      (hglue : DeclsGlueFrom claimKernelFuel preOk ev (mkFinalEnv (mkFinalTrie planned) 0)
        0 Env.empty X ds X') :
      ShardGluesFrom rt st seeds res X X'
  | compositional (allowNativePrims : Bool)
      (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep)
      (hplan : planInterleavedLoop rt blake3PureWords st
        (resolveEvEntries rt blake3PureWords st rt.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps))
      (hrun : runInterleavedWith allowNativePrims rt blake3PureWords st = some res)
      (hseeds : seedsStored rt blake3PureWords st res.1.trie seeds = true)
      (hglue : InterleavedStepsGlue
        (resolveEvEntries rt blake3PureWords st rt.evidence).1
        (mkFinalEnvWithPrim
          (match allowNativePrims with
           | true => primEnableForPlan (mkFinalTrie planned) steps
           | false => PrimEnable.none)
          (mkFinalTrie planned) 0)
        0 Env.empty X steps X') :
      ShardGluesFrom rt st seeds res X X'

/-- **Single-shard execution-coupled advance (`A1`)**:
advances `X` to the EXACT `X'` fixed by `ShardGluesFrom rt st seeds res X X'`, yielding
`EnvExt X X'`, `EnvModelT V .verified X'`, `EnvExtThmBlind res.2 X'`, every seed stored in `X'`,
`LeafScheduleFrom Env.empty X res.2 X'`, AND `ShardDeclKeptIn rt st X'`. -/
theorem shardGluesFrom_advance (V : Type w) [SetTheory V]
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {res : FinalEnv .anon × Env .anon} {X X' : Env .anon}
    (hM : EnvModelT V .verified X)
    (hGlue : ShardGluesFrom rt st seeds res X X') :
    EnvExt X X' ∧
    EnvModelT V .verified X' ∧
    EnvExtCoherent res.2 X' ∧
    (∀ a ∈ seeds, SeedStoredInEnv rt blake3PureWords st X' a) ∧
    LeafScheduleFrom Env.empty X res.2 X' ∧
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
          obtain ⟨ht', _, _, hag', _, _, _, _, _, hXX', hM', hx', hsched, hkept⟩ :=
            checkDeclsTrieFinalLoop_leafSchedule hglue hinv hwfT hag0 hnlaEnd hcaps0
              StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
              (PrimEnableValidND.empty PrimEnable.none) hM (EnvExtCoherent.of_envExt (envExt_empty X)) hl
          have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
            rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
          exact ⟨hXX', hM', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
            .selfContained ds ev preOk hbuild (fun d hd => (hkept d hd).2)⟩
        · simp only [hlim] at hchk; exact nomatch hchk
  | compositional allowNativePrims planned steps hplan hrun hseeds hglue =>
    unfold runInterleavedWith at hrun
    dsimp only at hrun
    rw [hplan] at hrun; dsimp only at hrun
    let p : PrimEnable := match allowNativePrims with
      | true => primEnableForPlan (mkFinalTrie planned) steps
      | false => PrimEnable.none
    have hglue' : InterleavedStepsGlue
        (resolveEvEntries rt blake3PureWords st rt.evidence).1
        (mkFinalEnvWithPrim p (mkFinalTrie planned) 0)
        0 Env.empty X steps X' := by
      cases allowNativePrims <;> exact hglue
    have hrun' : (match execInterleavedFinalLoop (resolveEvEntries rt blake3PureWords st rt.evidence).1
          (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps with
        | none => none
        | some (ctx', limit', env') =>
          match Nat.beq limit' planned.length with
          | true => some (ctx', env')
          | false => none) = some res := by
      cases allowNativePrims <;> exact hrun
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
        obtain ⟨ht', _, _, hag', _, _, _, hXX', hM', hx', hsched, hkept⟩ :=
          execInterleavedFinalLoop_leafSchedule hglue' hinv hwfT hag0 hnlaEnd hcaps0
            StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
            (PrimEnableValidND.empty p) hM (EnvExtCoherent.of_envExt (envExt_empty X)) hexec
        have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
          rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
        exact ⟨hXX', hM', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
          .compositional allowNativePrims planned steps hplan (fun ds effPre hs d hd => (hkept ds effPre hs d hd).2)⟩

/-- **Universe-free, execution-coupled partition gluing chain (`ShardExecChain`, `A1`)**:
inductively threads concrete `ShardGluesFrom` derivations across the ACTUAL accumulated
environments `X₀ → X₁ → ... → X_fin` for an ordered list of unpacked shard executions.
Zero universal `∀ X` quantification and zero set-theoretic universe dependence! -/
inductive ShardExecChain (rtB : WRoleTable) :
    Env .anon → List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon)) →
    Env .anon → Prop where
  | nil (X : Env .anon) : ShardExecChain rtB X [] X
  | cons {X X1 Xfin : Env .anon}
      {st : LoadedEnv} {seeds : List DigestWords} {res : FinalEnv .anon × Env .anon}
      {rest : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
      (hstep : ShardGluesFrom rtB st seeds res X X1)
      (hrest : ShardExecChain rtB X1 rest Xfin) :
      ShardExecChain rtB X ((st, seeds, res) :: rest) Xfin

private theorem shardExecChain_prefix_sound (V : Type w) [SetTheory V] {rtB : WRoleTable}
    {X₀ Xfin : Env .anon}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (hM0 : EnvModelT V .verified X₀)
    (hChain : ShardExecChain rtB X₀ execs Xfin) :
    EnvExt X₀ Xfin ∧
    EnvModelT V .verified Xfin ∧
    PartitionScheduleFrom execs.length X₀ (fun j => (execs[j.1]'j.2).2.2.2) Xfin ∧
    (∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin) ∧
    (∀ j : Fin execs.length, ∀ a ∈ (execs[j.1]'j.2).2.1,
      SeedStoredInEnv rtB blake3PureWords (execs[j.1]'j.2).1 Xfin a) ∧
    (∀ j : Fin execs.length, ShardDeclKeptIn rtB (execs[j.1]'j.2).1 Xfin) := by
  -- Prove by reverse-prefix (append-on-left via `PartitionScheduleFrom.step` induction on `hrest`)!
  let consEnv : ∀ {n : Nat}, Env .anon → (Fin n → Env .anon) → Fin (n + 1) → Env .anon :=
    fun e0 f j => match j with
      | ⟨0, _⟩ => e0
      | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  have hLiftHead : ∀ {n : Nat} {X₀' X₁' X₂' : Env .anon} {e0 : Env .anon}
      {tailEnvs : Fin n → Env .anon},
      PartitionScheduleFrom (n + 1) X₀' (consEnv e0 (fun _ => Env.empty)) X₁' →
      PartitionScheduleFrom n X₁' tailEnvs X₂' →
      PartitionScheduleFrom (n + 1) X₀' (consEnv e0 tailEnvs) X₂' := by
    intro n X₀' X₁' X₂' e0 tailEnvs hHead hTail
    have hFun : ∀ (l1 : Fin n → Env .anon) (k : Fin n) (e' : Env .anon),
        (fun j : Fin (n + 1) =>
          if j = ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ then e' else consEnv e0 l1 j) =
        consEnv e0 (fun m => if m = k then e' else l1 m) := by
      intro l1 k e'
      funext j
      cases j with
      | mk v hv =>
        cases v with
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
      | @assumed k _ _ ctx ctx' limit limit' envLeaf' cis hinv hag hcaps hrc hadv hcoh =>
        have hst' := PartitionStep.assumed (md := .anon) (n := n + 1) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
          (leafEnvs := consEnv e0 l1) (X := Xa) hinv hag hcaps hrc hadv hcoh
        rw [hFun l1 k envLeaf'] at hst'
        exact PartitionScheduleFrom.step ih hst'
      | @owned k _ _ _ fuel pre ev ctx ctx' limit limit' envLeaf' d
          hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hnlm hfresh hfreshInd hfreshPt hXeq =>
        have hst' := PartitionStep.owned (md := .anon) (n := n + 1) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
          (leafEnvs := consEnv e0 l1) (X := Xa) (X' := Xb)
          hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hnlm hfresh hfreshInd hfreshPt hXeq
        rw [hFun l1 k envLeaf'] at hst'
        exact PartitionScheduleFrom.step ih hst'
      | @ownedIdemp k _ _ fuel pre ev ctx ctx' limit limit' envLeaf' d added
          hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh =>
        have hst' := PartitionStep.ownedIdemp (md := .anon) (n := n + 1) ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
          (leafEnvs := consEnv e0 l1) (X := Xa)
          hinv hwfT hag hnla hcaps hwf hrc hnop hprim hcheck hadded hcoh
        rw [hFun l1 k envLeaf'] at hst'
        exact PartitionScheduleFrom.step ih hst'
  induction hChain with
  | nil X =>
    have hFun : (fun j : Fin ([] : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))).length =>
        (([] : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon)))[j.1]'j.2).2.2.2) =
        (fun _ => Env.empty) := by
      funext j; exact Fin.elim0 j
    rw [hFun]
    exact ⟨EnvExt.refl X, hM0, .empty, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | @cons X X1 Xfin st seeds res rest hstep hrest ih =>
    obtain ⟨hXX1, hM1, hx1, hSeeds1, hLeaf1, hKept1⟩ := shardGluesFrom_advance V hM0 hstep
    obtain ⟨hX1Fin, hMFin, hTailSched, hTailExt, hTailSeeds, hTailKept⟩ := ih hM1
    have hHead0 : PartitionScheduleFrom (rest.length + 1) X
        (fun j : Fin (rest.length + 1) =>
          if j = ⟨0, Nat.zero_lt_succ _⟩ then res.2 else Env.empty) X1 :=
      LeafScheduleFrom.liftToPartitionFrom ⟨0, Nat.zero_lt_succ _⟩ PartitionScheduleFrom.empty hLeaf1
    have hHeadEq : (fun j : Fin (rest.length + 1) =>
          if j = ⟨0, Nat.zero_lt_succ _⟩ then res.2 else Env.empty) =
        consEnv res.2 (fun _ => Env.empty) := by
      funext j
      cases j with
      | mk v hv =>
        cases v with
        | zero =>
          dsimp only [consEnv]
          rw [ite_eq_left rfl]
        | succ _ =>
          dsimp only [consEnv]
          rw [ite_eq_right (fun heq => Nat.noConfusion (congrArg Fin.val heq))]
    rw [hHeadEq] at hHead0
    have hAllSched := hLiftHead hHead0 hTailSched
    have hFinalEq : consEnv res.2 (fun k : Fin rest.length => (rest[k.1]'k.2).2.2.2) =
        (fun j : Fin ((st, seeds, res) :: rest).length => (((st, seeds, res) :: rest)[j.1]'j.2).2.2.2) := by
      funext j; cases j with | mk v hv => cases v <;> rfl
    rw [hFinalEq] at hAllSched
    refine ⟨hXX1.trans hX1Fin, hMFin, hAllSched, ?_, ?_, ?_⟩
    · intro j
      cases j with
      | mk v hv =>
        cases v with
        | zero => exact hx1.trans (EnvExtCoherent.of_envExt hX1Fin)
        | succ k => exact hTailExt ⟨k, Nat.lt_of_succ_lt_succ hv⟩
    · intro j a ha
      cases j with
      | mk v hv =>
        cases v with
        | zero => exact (hSeeds1 a ha).weaken hX1Fin
        | succ k => exact hTailSeeds ⟨k, Nat.lt_of_succ_lt_succ hv⟩ a ha
    · intro j
      cases j with
      | mk v hv =>
        cases v with
        | zero => exact hKept1.weaken hX1Fin
        | succ k => exact hTailKept ⟨k, Nat.lt_of_succ_lt_succ hv⟩

/-- **Soundness of `ShardExecChain` (`A1`)**:
turns any universe-free `ShardExecChain rtB X₀ execs Xfin` plus `EnvModelT V .verified X₀` into
`EnvExt X₀ Xfin`, `EnvModelT V .verified Xfin`, `PartitionScheduleFrom`, per-shard `EnvExtCoherent`,
per-shard `SeedStoredInEnv`, AND per-shard `ShardDeclKeptIn`! -/
theorem shardExecChain_sound (V : Type w) [SetTheory V] {rtB : WRoleTable}
    {X₀ Xfin : Env .anon}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (hM0 : EnvModelT V .verified X₀)
    (hChain : ShardExecChain rtB X₀ execs Xfin) :
    EnvExt X₀ Xfin ∧
    EnvModelT V .verified Xfin ∧
    PartitionScheduleFrom execs.length X₀ (fun j => (execs[j.1]'j.2).2.2.2) Xfin ∧
    (∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin) ∧
    (∀ j : Fin execs.length, ∀ a ∈ (execs[j.1]'j.2).2.1,
      SeedStoredInEnv rtB blake3PureWords (execs[j.1]'j.2).1 Xfin a) ∧
    (∀ j : Fin execs.length, ShardDeclKeptIn rtB (execs[j.1]'j.2).1 Xfin) :=
  shardExecChain_prefix_sound V hM0 hChain

/-- **Authenticated Singleton Seed-to-Byte Tie (`A3`)**:
for any claimed seed `a` of an accepted shard `(rtB, st, p, X_final)`:
1. `st.consts` stores `lc` at `a`, authenticated directly by `p.index.readConst a = some raw`
   (`blake3PureWords raw = a`) and decoded in full by `parseWConstantWithRefs raw = some pc`
   with `lc.c = pc.c`;
2. Whenever `lc.c.info` is a singleton `.defn` or `.axio`, `wSingletonToDeclPreWith` decodes `lc.c`
   into `d0`, and a declaration `d` matching `d0`'s exact `ConstantVal` header
   (`SingletonDeclHeaderMatch d0 d`) is kept in `X_final` (`DeclKeptIn X_final d`), tying the
   constant stored in `X_final` directly back to the authenticated wire bytes `raw`! -/
def SeedSingletonByteTied (rtB : WRoleTable) (st : LoadedEnv) (p : VerifyParams)
    (X : Env .anon) (a : DigestWords) : Prop :=
  ∃ lc raw pc,
    constTrieLookup st.consts a = some lc ∧
    p.index.readConst a = some raw ∧
    lc.c = pc.c ∧
    parseWConstantWithRefs raw = some pc ∧
    (((∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) →
      ∃ d0 p1 d,
        wSingletonToDeclPreWith rtB st.modelKeys a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1) ∧
        SingletonDeclHeaderMatch d0 d ∧
        DeclKeptIn X d)

theorem SeedSingletonByteTied.weaken {rtB : WRoleTable} {st : LoadedEnv} {p : VerifyParams}
    {X X' : Env .anon} {a : DigestWords}
    (hExt : EnvExt X X') (h : SeedSingletonByteTied rtB st p X a) :
    SeedSingletonByteTied rtB st p X' a := by
  obtain ⟨lc, raw, pc, hlk, hrc, hc, hparse, hSing⟩ := h
  refine ⟨lc, raw, pc, hlk, hrc, hc, hparse, fun hs => ?_⟩
  obtain ⟨d0, p1, d, hw, hm, hdk⟩ := hSing hs
  exact ⟨d0, p1, d, hw, hm, hdk.weaken hExt⟩

theorem seedSingletonByteTied_of_prepared {rtB : WRoleTable} {b : Address} {s : ShardLeafInput}
    {st : LoadedEnv} {seeds : List DigestWords} {res : FinalEnv .anon × Env .anon}
    {X : Env .anon} {a : DigestWords}
    (hPrep : ShardPreparedAt rtB b s st seeds res)
    (hSeed : SeedStoredInEnv rtB blake3PureWords st X a)
    (hKept : ShardDeclKeptIn rtB st X)
    (ha : a ∈ seeds) :
    SeedSingletonByteTied rtB st s.params X a := by
  obtain ⟨lc, hlk, _⟩ := hSeed
  obtain ⟨hNotAsm, hFull, hOrd⟩ := hPrep.2.2.1 a ha
  obtain ⟨raw, pc, hrc, hc, hparse⟩ := hFull lc hlk
  have hNotAbs : s.params.index.absent a = false := by
    unfold Store.absent; rw [(readAuth_sound hrc).1]; rfl
  have hInOrd : a ∈ st.order := hOrd hNotAbs
  refine ⟨lc, raw, pc, hlk, hrc, hc, hparse, fun hSing => ?_⟩
  cases hKept with
  | selfContained ds ev preOk hbuild hkd =>
    obtain ⟨d0, p1, d, hw, hm, hdIn⟩ :=
      buildDeclsFromLoaded_emits_owned_singleton hbuild hInOrd hNotAsm hlk hSing
    exact ⟨d0, p1, d, hw, hm, hkd d hdIn⟩
  | compositional _ planned steps hplan hkd =>
    obtain ⟨d0, p1, dsA, effPre, d, hw, hStepIn, hm, hdIn⟩ :=
      planInterleavedLoop_emits_owned_singleton hplan hInOrd hNotAsm hlk hSing
    exact ⟨d0, p1, d, hw, hm, hkd dsA effPre hStepIn d hdIn⟩

/-- **Direct `A3` Non-Contradiction Consequence (`seedSingletonByteTied_no_False`)**:
if `X` is consistent (`Ix.Kernel.Consistent X`) and `SeedSingletonByteTied rtB st p X a` holds on
a singleton `.defn` or `.axio` seed `a`, then `wSingletonToDeclPreWith` CANNOT decode `a`'s
authenticated wire constant into a definition, theorem, non-compiler-trust opaque, or
non-compiler-trust/non-quotSound/non-sorryAx axiom whose wire type is `False` (`.const falseName []`)! -/
theorem seedSingletonByteTied_no_False {rtB : WRoleTable} {st : LoadedEnv} {p : VerifyParams}
    {X : Env .anon} {a : DigestWords}
    (hCons : Ix.Kernel.Consistent X)
    (hTied : SeedSingletonByteTied rtB st p X a)
    {lc : LoadedConst} (hlk : constTrieLookup st.consts a = some lc)
    (hSing : (∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa))
    {d0 : Declaration .anon} {p1 : Bool}
    (hw : wSingletonToDeclPreWith rtB st.modelKeys a lc.c (hintOfTag lc.hintTag) st.blobs = some (d0, p1)) :
    (∀ cv val hint, d0 = .defnDecl cv val hint → cv.type ≠ .const falseName []) ∧
    (∀ cv val, d0 = .thmDecl cv val → cv.type ≠ .const falseName []) ∧
    (∀ cv val, d0 = .opaqueDecl cv val → keyIsCompilerTrustOpaqueFO cv.name = false →
      cv.type ≠ .const falseName []) ∧
    (∀ cv, d0 = .axiomDecl cv →
      keyIsCompilerTrustAxiomFO cv.name = false →
      cv.name ≠ quotSoundName →
      cv.name ≠ sorryAxName →
      cv.type ≠ .const falseName []) := by
  obtain ⟨lc0, _, _, hlk0, _, _, _, hFn⟩ := hTied
  have hlcEq : lc0 = lc := Option.some.inj (hlk0.symm.trans hlk)
  subst hlcEq
  obtain ⟨d0', p1', d, hw', hm, hdk⟩ := hFn hSing
  have hPair : (d0', p1') = (d0, p1) := Option.some.inj (hw'.symm.trans hw)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cv _ _ hd0 hty
    subst hd0
    obtain ⟨_, rfl⟩ := hm
    obtain ⟨type', _, hAnn, hFind⟩ := hdk
    rw [hty] at hAnn
    have hEq := annot_const_eq hAnn
    subst hEq
    unfold Env.find? at hFind
    exact hCons _ (List.mem_of_find?_eq_some hFind) rfl
  · intro cv _ hd0 hty
    subst hd0
    dsimp only [SingletonDeclHeaderMatch] at hm
    subst hm
    obtain ⟨type', _, hAnn, hFind⟩ := hdk
    rw [hty] at hAnn
    have hEq := annot_const_eq hAnn
    subst hEq
    unfold Env.find? at hFind
    exact hCons _ (List.mem_of_find?_eq_some hFind) rfl
  · intro cv _ hd0 hNotCT hty
    subst hd0
    dsimp only [SingletonDeclHeaderMatch] at hm
    subst hm
    obtain ⟨type', hAnn, hFind⟩ := hdk hNotCT
    rw [hty] at hAnn
    have hEq := annot_const_eq hAnn
    subst hEq
    unfold Env.find? at hFind
    exact hCons _ (List.mem_of_find?_eq_some hFind) rfl
  · intro cv hd0 hNotCT hNeQ hNeS hty
    subst hd0
    dsimp only [SingletonDeclHeaderMatch] at hm
    subst hm
    obtain ⟨type', hAnn, hFind⟩ := hdk hNotCT hNeQ hNeS
    rw [hty] at hAnn
    have hEq := annot_const_eq hAnn
    subst hEq
    unfold Env.find? at hFind
    exact hCons _ (List.mem_of_find?_eq_some hFind) rfl

/-! ## Section 4: Closed-Ordered-Partition Induction (`A1`, `A3`, `A4`, Backwards-Compatible!) -/

/-- A verified closed-ordered partition:
1. An accepted `Binding` leaf `(pBind, bindRef, b)` with `ParamsByteListOk pBind`;
2. An ordered list `shards` of accepted in-scope `Check` / `CheckEnv` leaves under `b`
   with `ParamsByteListOk`. -/
structure VerifiedPartition (pBind : VerifyParams) (bindRef : ByteArray) (b : Address)
    (shards : List ShardLeafInput) : Prop where
  bindOk : ParamsByteListOk pBind
  bindDe : Ix.Claim.de bindRef = .ok (.binding (addressOfDigestWords specDigestWords) b)
  bindVer :
    let d := digestWordsOfAddress (Address.blake3Pure bindRef)
    IxCCAiur.IxVM.verify pBind d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1
  shardsValid : ∀ s ∈ shards,
    ParamsByteListOk s.params ∧
    Ix.Claim.de s.claimBytes = .ok s.claim ∧
    ShardClaimInScope b s.claim ∧
    let d := digestWordsOfAddress (Address.blake3Pure s.claimBytes)
    IxCCAiur.IxVM.verify s.params d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1

/-- **Non-vacuous, execution-coupled ordered partition coherence (`A1`)**:
replaces the vacuous universal `∀ X : Env .anon` body with the universe-free execution-coupled
chain `∃ X_fin, ShardExecChain rtB resB.2 execs X_fin` starting at the ACTUAL binding environment
`resB.2` and threading the ACTUAL unpacked `ShardPreparedAt rtB b` shard runs — while keeping the
exact signature `(V : Type w) [SetTheory V] (pBind : VerifyParams) (b : Address)
(shards : List ShardLeafInput) : Prop` 100% backwards-compatible with `IxVMCertChain.lean`! -/
def PartitionOrderedCoherent (_V : Type w) [_inst : SetTheory _V]
    (pBind : VerifyParams) (b : Address) (shards : List ShardLeafInput) : Prop :=
  ∀ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
    (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
    (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))),
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    ∃ X_fin, ShardExecChain rtB resB.2 execs X_fin

private theorem unpackAllShards_runHashed {pBind : VerifyParams} {bindRef : ByteArray}
    {b : Address} {rtB : WRoleTable} {shards : List ShardLeafInput}
    (hBindOk : ParamsByteListOk pBind)
    (hBindRt : loadRoleTableStore pBind.index (digestWordsOfAddress b) = some rtB)
    (hShards : ∀ s ∈ shards,
      ParamsByteListOk s.params ∧
      Ix.Claim.de s.claimBytes = .ok s.claim ∧
      ShardClaimInScope b s.claim ∧
      let d := digestWordsOfAddress (Address.blake3Pure s.claimBytes)
      IxCCAiur.IxVM.verify s.params d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) :
    let hashed := partitionRunHashedBytes pBind b (shards.map (·.params))
    let refs := bindRef :: shards.map (·.claimBytes)
    ∀ (sub : List ShardLeafInput),
      (∀ s ∈ sub, s ∈ shards) →
      Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashed refs ∨
        ∃ (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))),
          List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) sub execs := by
  intro hashed refs sub
  induction sub with
  | nil => intro _; exact Or.inr ⟨[], List.Forall₂.nil⟩
  | cons s rest ih =>
    intro hsub
    have hsMem : s ∈ shards := hsub s List.mem_cons_self
    obtain ⟨hokS, hDeS, hScopeS, hVerS⟩ := hShards s hsMem
    have hpSMem : s.params ∈ shards.map (·.params) := List.mem_map.mpr ⟨s, hsMem, rfl⟩
    have hcSMem : s.claimBytes ∈ refs := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s, hsMem, rfl⟩)
    have hSubS : ∀ ba ∈ leafClaimRoleHashedBytes s.params b, ba ∈ hashed :=
      fun ba hba => mem_partitionRunHashedBytes_shard hpSMem hba
    have hSubB : ∀ ba ∈ leafClaimRoleHashedBytes pBind b, ba ∈ hashed :=
      fun ba hba => mem_partitionRunHashedBytes_bind hba
    rcases verifyShard_unpack_runHashed hokS (hSubS _ (mem_leafClaimRoleHashedBytes_claim s.params b))
        hcSMem hDeS hScopeS hVerS with hCol | ⟨rtS, stS, seedsS, resS, hPrepS⟩
    · exact Or.inl hCol
    · rcases roleTable_eq_or_runHashedCollision hokS hBindOk hSubS hSubB hPrepS.1 hBindRt with
        hrteq | hCol
      · subst hrteq
        rcases ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) with hCol | ⟨exRest, hF2⟩
        · exact Or.inl hCol
        · exact Or.inr ⟨(stS, seedsS, resS) :: exRest, List.Forall₂.cons hPrepS hF2⟩
      · exact Or.inl hCol

private theorem forall₂_getElem {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys →
      xs.length = ys.length ∧ ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), P (xs[i]'hx) (ys[i]'hy)
  | [], [], List.Forall₂.nil => ⟨rfl, fun _ hx => nomatch hx⟩
  | _ :: _, _ :: _, List.Forall₂.cons h rest => by
    obtain ⟨hlen, hget⟩ := forall₂_getElem rest
    refine ⟨congrArg Nat.succ hlen, fun i hx hy => ?_⟩
    cases i with
    | zero => exact h
    | succ k => exact hget k (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

/-- **Constant-Origin Provenance along `PartitionScheduleFrom` (`B1d-2`):**
`PartitionStep.assumed` and `PartitionStep.ownedIdemp` never modify the glued environment `X`,
so every constant `c ∈ X_final.consts` originates EITHER in the base environment `X₀.consts` OR
in the freshly checked `added` slice of an owned declaration accepted by `checkDeclTrieFinal` —
never injected solely by an assumed step. -/
theorem partitionScheduleFrom_const_origin {n : Nat} {X₀ X_final : Env .anon}
    {leafEnvs : Fin n → Env .anon}
    (hSched : PartitionScheduleFrom n X₀ leafEnvs X_final) :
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
  | empty =>
    intro c hc
    exact Or.inl hc
  | @step _ _ _ _ _ hst ih =>
    intro c hc
    cases hst with
    | @assumed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ih c hc
    | @ownedIdemp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ih c hc
    | @owned _ _ _ _ fuel pre ev ctx ctx' limit limit' envLeaf' d
        _ _ _ _ _ _ _ _ _ hcheck _ _ _ _ hXeq =>
      rcases hXeq with ⟨_, rfl⟩ | ⟨added, hEnvEq, hX'Eq⟩
      · exact ih c hc
      · rw [hX'Eq] at hc
        rcases List.mem_append.mp hc with hInAdd | hInPrev
        · exact Or.inr ⟨fuel, pre, ev, ctx, ctx', limit, limit', _, envLeaf', d, added,
            hcheck, hEnvEq, hInAdd⟩
        · exact ih c hInPrev

/-- **Headline Strictly-Hashed, Byte-Tied, Collector-Pinned, Execution-Coupled Partition Gluing Theorem (`A1`+`A3`+`A4`+`N1`+`A3d-1`+`N4`+`B2`)**:
From a `VerifiedPartition` and execution-coupled `PartitionOrderedCoherent V`, discharges EITHER
a strictly verifier-hashed `ActuallyHashedCollision` (ZERO witness padding in `advice`, `trees`,
`hints`, `consts`, `blobs`, or unread `roles`) OR a single unified glued environment `X_final`
with:
- Collector-pinned `BindingLeafWitness pBind b rtB stB dsB evB preB resB` (`N1`, unique by
  `bindingLeafWitness_unique`),
- Content-tied bound role-table bytes (`pBind.index.readRole (digestWordsOfAddress b) = some bsB`,
  `blake3PureWords bsB = digestWordsOfAddress b`, `parseWRoleTableExact bsB = some rtB`,
  `checkWRoleTable rtB = true`),
- Unconditional native-primitive validity (`Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals` and
  `∀ p : PrimEnable, PrimEnableValidND p X_final ∧ PrimEnableValid p X_final`, `B2`),
- `EnvExt resB.2 X_final` and `EnvModelT V .verified X_final`,
- **Universal models across EVERY `SetTheory W` in ANY universe `u`**:
  `∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final)`,
- `Ix.Kernel.Consistent X_final` (no `False`) and no `Empty`,
- `PartitionScheduleFrom shards.length resB.2 (fun j => (leafRess j).2) X_final` with
  `EnvExtThmBlind (leafRess j).2 X_final`,
- Collector-pinned `ShardPreparedAt rtB b (shards[j]) (leafSts j) (leafSeeds j) (leafRess j)`
  per shard (`A3d-1`, unique by `shardPreparedAt_unique`, pinning `modelKeys`/`blobs`/`order`/mode/prims),
- Concrete `SeedStoredInEnv` AND authenticated byte-to-`ConstantInfo` tie `SeedSingletonByteTied`
  for every seed of every shard! -/
theorem gluePartition_actually_hashed_byte_tied (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : PartitionOrderedCoherent V pBind b shards) :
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
    · obtain ⟨X_final, hChain⟩ := hCoh rtB stB dsB evB preB resB execs hBindW hF2
      obtain ⟨hLen, hGet⟩ := forall₂_getElem hF2
      obtain ⟨hMBV, _, _, hFindB⟩ := runCertifiedKernelTrie_envModelT_facts V hBindW.2.2.2.2.1
      obtain ⟨hExtB, hMFin, hSchedEx, hExtEx, hSeedsEx, hKeptEx⟩ :=
        shardExecChain_sound V hMBV hChain
      obtain ⟨bsB, hrBsB, _, hhBsB, hpBsB, hcBsB⟩ := loadRoleTableStore_bytes hPart.bindOk hBindW.1
      obtain ⟨hPeB, hPrimX⟩ := bindingLeafWitness_primEqnEnv V hBindW
      have hBindSeeds0 : ∀ s ∈ nonInertBindingAddrs rtB.bound,
          SeedStoredInEnv rtB blake3PureWords stB resB.2 s :=
        seedsStored_to_glued hFindB (EnvExtThmBlind.refl resB.2) hBindW.2.2.2.2.2.2
      have hUniv : ∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final) := by
        intro W _
        have hMBW : EnvModelT W .verified resB.2 :=
          (runCertifiedKernelTrie_envModelT_facts W hBindW.2.2.2.2.1).1
        exact (partitionScheduleFrom_envModelT W hMBW hSchedEx).2.2.1
      obtain ⟨_, _, _, hCons, hNoEmpty⟩ := partitionScheduleFrom_envModelT V hMBV hSchedEx
      -- Reindex `execs.length` to `shards.length` via `hLen : shards.length = execs.length`
      have hReidx : ∀ {n m : Nat} (h : n = m) {f : Fin m → Env .anon},
          PartitionScheduleFrom m resB.2 f X_final →
          PartitionScheduleFrom n resB.2 (fun j : Fin n => f ⟨j.1, h ▸ j.2⟩) X_final := by
        intro n m h f hs; cases h; exact hs
      have hSchedSh : PartitionScheduleFrom shards.length resB.2
          (fun j : Fin shards.length => (execs[j.1]'(hLen ▸ j.2)).2.2.2) X_final :=
        hReidx hLen hSchedEx
      refine Or.inr ⟨rtB, stB, dsB, evB, preB, resB, X_final,
        fun j => (execs[j.1]'(hLen ▸ j.2)).1,
        fun j => (execs[j.1]'(hLen ▸ j.2)).2.1,
        fun j => (execs[j.1]'(hLen ▸ j.2)).2.2,
        hBindW, ⟨bsB, hrBsB, hhBsB, hpBsB, hcBsB⟩, hPeB, hPrimX X_final hExtB,
        hExtB, hMFin, hUniv, hCons, hNoEmpty, hSchedSh,
        fun j => hExtEx ⟨j.1, hLen ▸ j.2⟩,
        fun s hs => (hBindSeeds0 s hs).weaken hExtB,
        fun j => ?_⟩
      have hPrepJ := hGet j.1 j.2 (hLen ▸ j.2)
      refine ⟨hPrepJ, fun a ha => ?_⟩
      have hSeedA := hSeedsEx ⟨j.1, hLen ▸ j.2⟩ a ha
      exact ⟨hSeedA, seedSingletonByteTied_of_prepared hPrepJ hSeedA (hKeptEx ⟨j.1, hLen ▸ j.2⟩) ha⟩

/-- **Headline Collector-Pinned `A3` Non-Contradiction Corollary (`gluePartition_no_False_seed`, closing `N5`)**:
in any verified closed-ordered partition satisfying `PartitionOrderedCoherent`, either a strictly
verifier-hashed `ActuallyHashedCollision` occurred OR — for the uniquely determined, content-tied
bound role table `rtB` (`BindingLeafWitness`) and collector-pinned shard states `leafSts j`
(`ShardPreparedAt`, fixing `modelKeys` and `blobs`) — NO shard can claim an authenticated singleton
seed (`a ∈ leafSeeds j`) whose `wSingletonToDeclPreWith`-decoded declaration is a definition,
theorem, non-compiler-trust opaque, or non-compiler-trust/non-quotSound/non-sorryAx axiom of type
`False`! -/
theorem gluePartition_no_False_seed (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : PartitionOrderedCoherent V pBind b shards) :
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
                wSingletonToDeclPreWith rtB (leafSts j).modelKeys a lc.c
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
  rcases gluePartition_actually_hashed_byte_tied.{w, w} V hPart hCoh with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, X_final, leafSts, leafSeeds, leafRess,
      hBindW, hRoleBytes, _, _, _, _, _, hCons, _, _, _, _, hJ⟩
  · exact Or.inl hCol
  · refine Or.inr ⟨rtB, stB, dsB, evB, preB, resB, leafSts, leafSeeds, leafRess,
      hBindW, hRoleBytes, fun j => ?_⟩
    obtain ⟨hPrepJ, hCov⟩ := hJ j
    refine ⟨hPrepJ, fun a ha => ?_⟩
    have hTied := (hCov a ha).2
    obtain ⟨lc, raw, pc, hlk, hrc, hc, hparse, _⟩ := (hCov a ha).2
    exact ⟨lc, raw, pc, hlk, hrc, hc, hparse, fun hSing d0 p1 hw =>
      seedSingletonByteTied_no_False hCons hTied hlk hSing hw⟩

/-- **Sharded Assumed-`.axio` Non-Smuggling Theorem (`gluePartition_no_assumed_only_const_in_glued`, `B1d-2`):**
in any verified closed-ordered partition satisfying `PartitionOrderedCoherent`, either a strictly
verifier-hashed `ActuallyHashedCollision` occurred OR every constant `c ∈ X_final.consts` in the
glued environment originates EITHER in the verified binding environment `resB.2.consts` OR in an
owned declaration accepted by `checkDeclTrieFinal` (never inserted solely by `PartitionStep.assumed`).

**Honest scope note (`B1d-2`):** `ClaimVerify.stepAssumedAt` itself does not cross-check assumed
`.axio` records against the shard's axioms tree; this theorem establishes that in any closed
glued partition (`PartitionOrderedCoherent`), no unchecked assumed `.axio` can enter `X_final`. -/
theorem gluePartition_no_assumed_only_const_in_glued (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : PartitionOrderedCoherent V pBind b shards) :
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
  rcases gluePartition_actually_hashed_byte_tied.{w, w} V hPart hCoh with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, X_final, _, _, _,
      hBindW, _, _, _, _, _, _, hCons, _, hSched, _, _, _⟩
  · exact Or.inl hCol
  · exact Or.inr ⟨rtB, stB, dsB, evB, preB, resB, X_final, hBindW, hCons,
      partitionScheduleFrom_const_origin hSched⟩

/-- **Backwards-compatible Headline Real Partition Gluing Theorem (`S2`, `A3-F3`)**:
derived directly from `gluePartition_actually_hashed_byte_tied` + `actuallyHashedCollision_imp_hashedCollision`. -/
theorem gluePartition_schedule_and_model (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : PartitionOrderedCoherent V pBind b shards) :
    HashedCollision (partitionHashedBytes pBind bindRef (shards.map fun s => (s.params, s.claimBytes))) ∨
    ∃ (rtB : WRoleTable) (stB : LoadedEnv) (envB X_final : Env .anon)
      (leafSts : Fin shards.length → LoadedEnv)
      (leafSeeds : Fin shards.length → List DigestWords)
      (leafEnvs : Fin shards.length → Env .anon),
      allRolesBoundB rtB = true ∧
      EnvExt envB X_final ∧
      EnvModelT V .verified X_final ∧
      (∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
      Ix.Kernel.Consistent X_final ∧
      (∀ c ∈ X_final.consts, c.toConstantVal.type = .const emptyName [] → False) ∧
      PartitionScheduleFrom shards.length envB leafEnvs X_final ∧
      (∀ j : Fin shards.length, EnvExtCoherent (leafEnvs j) X_final) ∧
      (∀ s ∈ nonInertBindingAddrs rtB.bound, SeedStoredInEnv rtB blake3PureWords stB X_final s) ∧
      (∀ j : Fin shards.length,
        shardSeedsOf (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some (leafSeeds j) ∧
        ∀ a ∈ leafSeeds j, SeedStoredInEnv rtB blake3PureWords (leafSts j) X_final a) := by
  rcases gluePartition_actually_hashed_byte_tied.{w, u} V hPart hCoh with
    hCol | ⟨rtB, stB, _, _, _, resB, X_final, leafSts, leafSeeds, leafRess,
      hBindW, _, _, _, hExtB, hMFin, hUniv, hCons, hNoEmpty, hSched, hLeafExt, hBindSeeds, hShards⟩
  · exact Or.inl (actuallyHashedCollision_imp_hashedCollision hCol)
  · exact Or.inr ⟨rtB, stB, resB.2, X_final, leafSts, leafSeeds, fun j => (leafRess j).2,
      hBindW.2.1, hExtB, hMFin, hUniv, hCons, hNoEmpty, hSched, hLeafExt, hBindSeeds,
      fun j => ⟨(hShards j).1.2.2.2.1, fun a ha => ((hShards j).2 a ha).1⟩⟩

/-- Concrete, non-vacuous seed coverage predicate over the glued partition's authenticated
role table `rtB` and shard `LoadedEnv`s. -/
def PartitionSeedCovered (rtB : WRoleTable) (sts : List LoadedEnv)
    (env : Env .anon) (a : Address) : Prop :=
  ∃ st ∈ sts, SeedStoredInEnv rtB blake3PureWords st env (digestWordsOfAddress a)

/-- `PartitionSeedCovered` is strictly false on `Env.empty` (ruling out `A3-F2` vacuity). -/
theorem partitionSeedCovered_not_empty (rtB : WRoleTable) (sts : List LoadedEnv) (a : Address) :
    ¬ PartitionSeedCovered rtB sts Env.empty a := by
  rintro ⟨st, _, hs⟩
  exact SeedStoredInEnv.not_empty rtB blake3PureWords st (digestWordsOfAddress a) hs

/-- **Backwards-compatible Direct Non-Vacuous Coherence Discharger (`A3-F3`)**
(preserves exact signature consumed by `IxVMCertChain.ixvmC_partition_glued_of_runOk`). -/
theorem gluePartition_discharges_coherence (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : PartitionOrderedCoherent V pBind b shards) :
    HashedCollision (partitionHashedBytes pBind bindRef (shards.map fun s => (s.params, s.claimBytes))) ∨
    ∃ (rtB : WRoleTable) (sts : List LoadedEnv) (X_final : Env .anon),
      allRolesBoundB rtB = true ∧
      (∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
      Ix.Kernel.Consistent X_final ∧
      (∀ c ∈ X_final.consts, c.toConstantVal.type = .const emptyName [] → False) ∧
      (shards ≠ [] → X_final.consts ≠ []) ∧
      (∀ (j : Fin shards.length) (seeds : List DigestWords),
        shardSeedsOf (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some seeds →
        ∀ a : Address, digestWordsOfAddress a ∈ seeds →
          PartitionSeedCovered rtB sts X_final a) := by
  rcases gluePartition_schedule_and_model.{w, u} V hPart hCoh with
    hCol | ⟨rtB, _, _, X_final, leafSts, leafSeeds, _, hAllRoles, _, _, hUniv, hCons, hNoEmpty,
      _, _, _, hSeeds⟩
  · exact Or.inl hCol
  · let sts : List LoadedEnv := (List.finRange shards.length).map leafSts
    refine Or.inr ⟨rtB, sts, X_final, hAllRoles, hUniv, hCons, hNoEmpty, ?_, ?_⟩
    · intro hne hempty
      have hpos : 0 < shards.length := by
        cases shards with
        | nil => exact absurd rfl hne
        | cons _ _ => exact Nat.zero_lt_succ _
      let j0 : Fin shards.length := ⟨0, hpos⟩
      obtain ⟨hSm0, hCov0⟩ := hSeeds j0
      have hNonEmptySeeds : leafSeeds j0 ≠ [] := by
        dsimp only [j0] at hSm0
        cases hcl : (shards[0]'hpos).claim with
        | check _ _ _ =>
          rw [hcl] at hSm0; unfold shardSeedsOf at hSm0
          rw [← Option.some.inj hSm0]; exact List.cons_ne_nil _ _
        | checkEnv _ root _ =>
          rw [hcl] at hSm0; unfold shardSeedsOf at hSm0; dsimp only at hSm0
          cases hok : (loadAssumptionTreeStore (shards[0]'hpos).params.index (digestWordsOfAddress root)).ok with
          | false => rw [hok] at hSm0; exact nomatch hSm0
          | true =>
            rw [hok] at hSm0; dsimp only at hSm0
            cases hlv : (loadAssumptionTreeStore (shards[0]'hpos).params.index (digestWordsOfAddress root)).leaves with
            | nil => rw [hlv] at hSm0; exact nomatch hSm0
            | cons _ _ =>
              rw [hlv] at hSm0; dsimp only at hSm0
              rw [← Option.some.inj hSm0]; exact List.cons_ne_nil _ _
        | eval _ _ _ _ | reveal _ _ _ | contains _ _ | catalog _ | binding _ _ | compile _ | «elab» _ =>
          rw [hcl] at hSm0; exact nomatch hSm0
      cases hls : leafSeeds j0 with
      | nil => exact hNonEmptySeeds hls
      | cons a0 _ =>
        have hst0 := hCov0 a0 (by rw [hls]; exact List.mem_cons_self)
        have hXempty : X_final = Env.empty := by
          cases X_final with
          | mk cs => simp only at hempty; subst hempty; rfl
        rw [hXempty] at hst0
        exact SeedStoredInEnv.not_empty rtB blake3PureWords (leafSts j0) a0 hst0
    · intro j seeds hSm a ha
      obtain ⟨hSmJ, hCovJ⟩ := hSeeds j
      have hEq : seeds = leafSeeds j := Option.some.inj (hSm.symm.trans hSmJ)
      subst hEq
      exact ⟨leafSts j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, hCovJ _ ha⟩

/-! ## Section 5: 2-Shard Non-Vacuity Witness (`A1`) & `CompiledLeaf.CompiledPartitionCoherence` Bridge (`A5`) -/

/-- **Synthetic 2-Shard Compositional Positive Control (`partitionGluesChain_inhabited_two_shard`, `A1`, `N8`):**
constructs an explicit 2-shard `ShardExecChain` on two synthetic `LoadedEnv` shards under
`default` role table and `PrimEnable.none` (positive control against vacuity of `ShardExecChain`,
NOT a full `VerifiedPartition` / native-prim shard):
- Shard 1 (`witnessStDefn`): owns `d₁ : Type 0 := Prop`, checked from `Env.empty` into `X₁ = ⟨[witnessCi1]⟩`;
- Shard 2 (`witnessStAssumedAndOwned`): assumes `d₁` and owns `d₄ : Type 0 := d₁`, glued onto `X₁`
  into `X₂ = ⟨[witnessCi4, witnessCi1]⟩`;
and runs `shardExecChain_sound` end-to-end into `EnvModelT W .verified X₂`, `PartitionScheduleFrom`,
`SeedStoredInEnv`, and `ShardDeclKeptIn` in EVERY set theory `W`. -/
theorem partitionGluesChain_inhabited_two_shard (W : Type u) [SetTheory W] :
    ∃ (res1 res2 : FinalEnv .anon × Env .anon),
      ShardExecChain default Env.empty
        [(witnessStDefn, [witnessAddr1], res1),
         (witnessStAssumedAndOwned, [witnessAddr4], res2)]
        ⟨[witnessCi4, witnessCi1]⟩ ∧
      EnvModelT W .verified ⟨[witnessCi4, witnessCi1]⟩ ∧
      Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ ∧
      SeedStoredInEnv default blake3PureWords witnessStDefn ⟨[witnessCi4, witnessCi1]⟩ witnessAddr1 ∧
      SeedStoredInEnv default blake3PureWords witnessStAssumedAndOwned ⟨[witnessCi4, witnessCi1]⟩ witnessAddr4 := by
  obtain ⟨fk, hfk⟩ := claimKernelFuel_eq_add16
  obtain ⟨hCoh1, _, _⟩ := interleavedLeafCoherent_inhabited_defn
  obtain ⟨hCoh2, _, _⟩ := interleavedLeafCoherent_inhabited_assumed_and_owned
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
  have hrun1 : runInterleavedWith false default blake3PureWords witnessStDefn = some res1 := by
    have hev : resolveEvEntries default blake3PureWords witnessStDefn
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
  have hrun2 : runInterleavedWith false default blake3PureWords witnessStAssumedAndOwned = some res2 := by
    have hev : resolveEvEntries default blake3PureWords witnessStAssumedAndOwned
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith; dsimp only; rw [hev]; dsimp only
    rw [plan_witnessAssumedAndOwned]
    unfold execInterleavedFinalLoop; dsimp only
    rw [hadv1]
    unfold execInterleavedFinalLoop; dsimp only
    rw [hloop4]; rfl
  have hseeds1 : seedsStored default blake3PureWords witnessStDefn res1.1.trie [witnessAddr1] = true := rfl
  have hseeds2 : seedsStored default blake3PureWords witnessStAssumedAndOwned res2.1.trie [witnessAddr4] = true := rfl
  obtain ⟨X1, hGlue1⟩ := hCoh1 [witnessCi1] [.owned [witnessDecl1] true] plan_witnessDefn
  have hX1Eq : X1 = ⟨[witnessCi1]⟩ := by
    cases hGlue1 with
    | owned _ hds1 hnil1 =>
      cases hnil1
      cases hds1 with
      | @consFresh _ _ _ _ _ env1 _ _ _ _ _ hchk1' _ _ _ _ hstep1 hnil2 =>
        cases hnil2
        have hEq1 := SilentM.ok.inj (hchk1'.symm.trans hchk1)
        have hEnv1 : env1 = ⟨[witnessCi1]⟩ := congrArg (fun p => p.2.2) hEq1
        rcases hstep1 with ⟨hno, _⟩ | ⟨added, hA1, hX1⟩
        · rw [hEnv1] at hno; exact nomatch hno
        · rw [hEnv1] at hA1
          have hAdd : added = [witnessCi1] := by
            have hc := congrArg Env.consts hA1
            simpa only [Env.empty, List.append_nil] using hc.symm
          subst hAdd
          simpa only [Env.empty, List.append_nil] using hX1
      | @consIdemp _ _ _ _ _ env1 _ _ _ _ added hchk1' hpre1 hcoh1 _ =>
        have hEq1 := SilentM.ok.inj (hchk1'.symm.trans hchk1)
        have hEnv1 : env1 = ⟨[witnessCi1]⟩ := congrArg (fun p => p.2.2) hEq1
        have hAdd : added = [witnessCi1] := by
          have hc := congrArg Env.consts (hEnv1.symm.trans hpre1)
          simpa only [Env.empty, List.append_nil] using hc.symm
        have hIn := hcoh1.coherent witnessCi1 (by rw [hAdd]; exact List.mem_cons_self)
        obtain ⟨_, hf, _⟩ := hIn
        exact nomatch hf
  subst hX1Eq
  obtain ⟨X2, hGlue2⟩ := hCoh2 [witnessCi1, witnessCi4] [.assumed [witnessCi1], .owned [witnessDecl4] true]
    plan_witnessAssumedAndOwned
  have hX2Eq : X2 = ⟨[witnessCi4, witnessCi1]⟩ := by
    cases hGlue2 with
    | @assumed _ ctxA _ limA _ envA _ _ _ _ hadv' _ hrest2 =>
      have hEqA := Option.some.inj (hadv'.symm.trans hadv1)
      have hCtxA : ctxA = ctx1_2 := congrArg Prod.fst hEqA
      have hLimA : limA = 1 := congrArg (fun p => p.2.1) hEqA
      have hEnvA : envA = ⟨[witnessCi1]⟩ := congrArg (fun p => p.2.2) hEqA
      subst hCtxA; subst hLimA; subst hEnvA
      cases hrest2 with
      | owned _ hds4 hnil4 =>
        cases hnil4
        cases hds4 with
        | @consFresh _ _ _ _ _ env4 _ _ _ _ _ hchk4' _ _ _ _ hstep4 hnil5 =>
          cases hnil5
          have hEq4 := SilentM.ok.inj (hchk4'.symm.trans hchk4)
          have hEnv4 : env4 = ⟨[witnessCi4, witnessCi1]⟩ := congrArg (fun p => p.2.2) hEq4
          rcases hstep4 with ⟨hno, _⟩ | ⟨added, hA4, hX2⟩
          · rw [hEnv4] at hno; exact nomatch hno
          · rw [hEnv4] at hA4
            have hAdd : added = [witnessCi4] := by
              have hc : added ++ [witnessCi1] = [witnessCi4, witnessCi1] := (congrArg Env.consts hA4).symm
              cases added with
              | nil => exact nomatch hc
              | cons a rest =>
                simp only [List.cons_append, List.cons.injEq] at hc
                obtain ⟨rfl, hrest⟩ := hc
                have hl := congrArg List.length hrest
                simp only [List.length_append] at hl
                have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hnil; rfl
            subst hAdd; exact hX2
        | @consIdemp _ _ _ _ _ env4 _ _ _ _ added hchk4' hpre4 hcoh4 _ =>
          have hEq4 := SilentM.ok.inj (hchk4'.symm.trans hchk4)
          have hEnv4 : env4 = ⟨[witnessCi4, witnessCi1]⟩ := congrArg (fun p => p.2.2) hEq4
          have hAdd : added = [witnessCi4] := by
            have hc : added ++ [witnessCi1] = [witnessCi4, witnessCi1] := (congrArg Env.consts (hEnv4.symm.trans hpre4)).symm
            cases added with
            | nil => exact nomatch hc
            | cons a rest =>
              simp only [List.cons_append, List.cons.injEq] at hc
              obtain ⟨rfl, hrest⟩ := hc
              have hl := congrArg List.length hrest
              simp only [List.length_append] at hl
              have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hnil; rfl
          have hIn := hcoh4.coherent witnessCi4 (by rw [hAdd]; exact List.mem_cons_self)
          obtain ⟨_, hf, _⟩ := hIn
          have hNone : (⟨[witnessCi1]⟩ : Env .anon).find? witnessCi4.name = none := by decide
          rw [hNone] at hf; exact nomatch hf
  subst hX2Eq
  have hStep1 : ShardGluesFrom default witnessStDefn [witnessAddr1] res1 Env.empty ⟨[witnessCi1]⟩ :=
    .compositional false [witnessCi1] [.owned [witnessDecl1] true] plan_witnessDefn hrun1 hseeds1 hGlue1
  have hStep2 : ShardGluesFrom default witnessStAssumedAndOwned [witnessAddr4] res2
      ⟨[witnessCi1]⟩ ⟨[witnessCi4, witnessCi1]⟩ :=
    .compositional false [witnessCi1, witnessCi4] [.assumed [witnessCi1], .owned [witnessDecl4] true]
      plan_witnessAssumedAndOwned hrun2 hseeds2 hGlue2
  have hChain : ShardExecChain default Env.empty
      [(witnessStDefn, [witnessAddr1], res1),
       (witnessStAssumedAndOwned, [witnessAddr4], res2)]
      ⟨[witnessCi4, witnessCi1]⟩ :=
    .cons hStep1 (.cons hStep2 (.nil _))
  obtain ⟨_, hMW, hSchedW, _, hSeedsW, _⟩ :=
    shardExecChain_sound W (EnvModelT.empty (V := W)) hChain
  obtain ⟨_, _, _, hConsW, _⟩ :=
    partitionScheduleFrom_envModelT W (EnvModelT.empty (V := W)) hSchedW
  exact ⟨res1, res2, hChain, hMW, hConsW,
    hSeedsW ⟨0, Nat.zero_lt_succ 1⟩ witnessAddr1 List.mem_cons_self,
    hSeedsW ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ witnessAddr4 List.mem_cons_self⟩

/-! ### 5.1 Role-Table Refinement & Constructive Bridge to `CompiledLeaf.CompiledPartitionCoherence` (`A5`) -/

/-- **Role-table & projection-address refinement contract (`A5`)**:
witnesses that the role-table bytes `tblBytes` parsed by `loadRoleTableStore` into `rtB`
refine an admitted, fully-bound `Ix.Kernel.RoleTable` `t` whose key mapping `IxVM.Consistency.keyOf t`
matches `keyOfAddr rtB` on all 32-byte addresses and whose `.muts` member/constructor projection
addresses match `mutMemberProjAddr` / `mutCtorProjAddr`. -/
structure RoleTableRefinesSpec (tblBytes : ByteArray) (rtB : WRoleTable)
    (t : Ix.Kernel.RoleTable) : Prop where
  ofBytes : Ix.Kernel.RoleTable.ofBytes tblBytes = some t
  checked : t.check = .ok ()
  allBound : IxVM.Consistency.AllBound t
  keyEq : ∀ a : Address, a.hash.size = 32 →
    keyOfAddr rtB (digestWordsOfAddress a) = IxVM.Consistency.keyOf t a
  memberAddrEq : ∀ (s : Address) (i : Nat) (m : Ixon.MutConst), s.hash.size = 32 →
    keyOfAddr rtB (mutMemberProjAddr blake3PureWords (digestWordsOfAddress s) i (ofIxonMutConst m)) =
      IxVM.Consistency.keyOf t (IxVM.Consistency.memberAddr s i m)
  ctorAddrEq : ∀ (s : Address) (i j : Nat), s.hash.size = 32 →
    keyOfAddr rtB (mutCtorProjAddr blake3PureWords (digestWordsOfAddress s) i j) =
      IxVM.Consistency.keyOf t (IxVM.Consistency.ctorAddr s i j)

private theorem seedMutsKeysStored_getElem {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {env : Env .anon} {blk : DigestWords} :
    ∀ (base : Nat) (ms : List WMutConst),
      SeedMutsKeysStored rt hashWordsFn env blk base ms →
      ∀ (k : Nat) (m : WMutConst), ms[k]? = some m →
        (env.find? (keyOfAddr rt (mutMemberProjAddr hashWordsFn blk (base + k) m))).isSome = true ∧
        (∀ ind, m = .indc ind → SeedCtorKeysStored rt hashWordsFn env blk (base + k) ind.ctors)
  | _, [], _, _, _, hm => nomatch hm
  | base, m0 :: rest, ⟨hMem0, hCtor0, hRest⟩, 0, m, hm => by
    obtain rfl := Option.some.inj hm
    rw [Nat.add_zero]
    refine ⟨hMem0, fun ind hind => ?_⟩
    subst hind; exact hCtor0
  | base, _ :: rest, ⟨_, _, hRest⟩, k + 1, m, hm => by
    have hEq : base + (k + 1) = Nat.succ base + k := by omega
    rw [hEq]
    exact seedMutsKeysStored_getElem (Nat.succ base) rest hRest k m hm

private theorem isSome_to_exists {α : Type} {o : Option α} (h : o.isSome = true) :
    ∃ a, o = some a := by
  cases o with
  | none => exact nomatch h
  | some a => exact ⟨a, rfl⟩

/-- **Bridge from `SeedStoredInEnv` to `CompiledLeaf.SeedStoredAt` (`A5`)**:
using `WireLift.parseWConstantWithRefs_refines_deConstantExact_byteList` + `RoleTableRefinesSpec`,
lifts concrete `SeedStoredInEnv` coverage in `PartitionGlue` directly into
`Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt`! -/
theorem seedStoredAt_of_seedStoredInEnv
    {tblBytes : ByteArray} {rtB : WRoleTable} {t : Ix.Kernel.RoleTable}
    {p : VerifyParams} {st : LoadedEnv} {blobs : List ByteArray}
    {env : Env .anon} {s : Address}
    (hsSize : s.hash.size = 32)
    (hSpec : RoleTableRefinesSpec tblBytes rtB t)
    (hok : ParamsByteListOk p)
    (hAuth : ConstTrieAuthBoth p.index st.consts)
    (hBlob : ∀ raw, p.index.readConst (digestWordsOfAddress s) = some raw →
      byteArrayOfByteList raw ∈ blobs)
    (hCidx : ∀ (raw : ByteList) (c : Ixon.Constant) (ms : Array Ixon.MutConst),
      p.index.readConst (digestWordsOfAddress s) = some raw →
      Ixon.deConstantExact (byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j)
    (hSeed : SeedStoredInEnv rtB blake3PureWords st env (digestWordsOfAddress s)) :
    Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt t blobs env s := by
  obtain ⟨lc, hlk, hBody⟩ := hSeed
  cases hinfo : lc.c.info with
  | muts msW =>
    rw [hinfo] at hBody
    obtain ⟨hmsNe, hMuts⟩ := hBody
    obtain ⟨raw, pc, hrc, hcEq, hParseOr⟩ := hAuth (digestWordsOfAddress s) lc hlk
    have hPcInfo : pc.c.info = .muts msW := hcEq ▸ hinfo
    have hParse : parseWConstantWithRefs raw = some pc := by
      rcases hParseOr with h1 | ⟨_, h2⟩
      · exact h1
      · exact parseWConstantAssumedWithRefs_of_muts h2 hPcInfo
    obtain ⟨hTrieMem, hHashRaw⟩ := readAuth_sound hrc
    have hOkRaw : ByteListOk raw := hok.2.1 _ (index_consts_mem hTrieMem)
    have hAddrEq : Address.blake3Pure (byteArrayOfByteList raw) = s :=
      addressBlake3_eq_of_blake3PureWords_eq hsSize hHashRaw
    obtain ⟨c, hDeC, hOfC⟩ := parseWConstantWithRefs_refines_deConstantExact_byteList hOkRaw hParse
    have hOfInfo : ofIxonConstInfo c.info = .muts msW := by
      have : (ofIxonConstant c).info = pc.c.info := congrArg WConstant.info hOfC
      exact this.trans hPcInfo
    cases hcInfo : c.info with
    | muts ms =>
      rw [hcInfo] at hOfInfo
      unfold ofIxonConstInfo at hOfInfo
      have hMsEq : ms.toList.map ofIxonMutConst = msW := WConstInfo.muts.inj hOfInfo
      have hPos : 0 < ms.size := by
        cases hsz : ms.size with
        | zero =>
          have hNil : ms.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [Array.length_toList] using hsz)
          rw [hNil] at hMsEq; exact absurd hMsEq.symm hmsNe
        | succ _ => exact Nat.zero_lt_succ _
      refine Or.inr ⟨byteArrayOfByteList raw, c, ms, hBlob raw hrc, hAddrEq, hDeC, hcInfo, hPos,
        fun i m hm => ?_⟩
      have hListGet : ms.toList[i]? = some m := by
        rw [Array.getElem?_toList]; exact hm
      have hMapGet : msW[i]? = some (ofIxonMutConst m) := by
        rw [← hMsEq, List.getElem?_map, hListGet]; rfl
      obtain ⟨hMemStored, hCtorStored⟩ :=
        seedMutsKeysStored_getElem 0 msW hMuts i (ofIxonMutConst m) hMapGet
      rw [Nat.zero_add] at hMemStored hCtorStored
      rw [hSpec.memberAddrEq s i m hsSize] at hMemStored
      refine ⟨isSome_to_exists hMemStored, fun ind hind j hj => ?_⟩
      have hIndStored := hCtorStored (ofIxonInd ind) (by rw [hind]; rfl)
      obtain ⟨ct, hctMem, hctIdx⟩ := hCidx raw c ms hrc hDeC hcInfo i ind (by rw [← hind]; exact hm) j hj
      have hWctMem : ofIxonCtor ct ∈ (ofIxonInd ind).ctors :=
        List.mem_map.mpr ⟨ct, hctMem, rfl⟩
      have hKeyC := hIndStored (ofIxonCtor ct) hWctMem
      have hCidxEq : (ofIxonCtor ct).cidx = j := hctIdx
      rw [hCidxEq, hSpec.ctorAddrEq s i j hsSize] at hKeyC
      exact isSome_to_exists hKeyC
    | defn _ | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ =>
      rw [hcInfo] at hOfInfo; exact nomatch hOfInfo
  | defn _ | recr _ | axio _ | quot _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
    rw [hinfo] at hBody
    rw [hSpec.keyEq s hsSize] at hBody
    exact Or.inl (isSome_to_exists hBody)

/-- **Pure `VerifyParams`-Backed Leaf Verdict Interface (`LeafVerdictToVerifyParams`, `A5`)**:
connects any compiled-leaf `Verdict claimDigest claimBytes c blobs` (such as
`IxVMCertChain.IxVMLeafVerdict`) to an accepted `IxCCAiur.IxVM.verify p d0..d7 = 1` run whose
`blobs` record every byte array actually authenticated (`p.claim`, `readRole`, and `readConst`),
and whose binding/check/checkEnv claims are pinned to `specDigestWords`. -/
def LeafVerdictToVerifyParams
    (Verdict : Address → ByteArray → Ix.Claim → List ByteArray → Prop) (b : Address) : Prop :=
  ∀ (claimDigest : Address) (claimBytes : ByteArray) (c : Ix.Claim) (blobs : List ByteArray),
    claimDigest = Address.blake3Pure claimBytes →
    Verdict claimDigest claimBytes c blobs →
    ∃ p : VerifyParams,
      ParamsByteListOk p ∧
      (let d := digestWordsOfAddress claimDigest
       IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) ∧
      byteArrayOfByteList p.claim ∈ blobs ∧
      (∀ bs, p.index.readRole (digestWordsOfAddress b) = some bs →
        byteArrayOfByteList bs ∈ blobs) ∧
      (∀ a raw, p.index.readConst a = some raw →
        byteArrayOfByteList raw ∈ blobs) ∧
      (∀ bindingSpec, c = .binding bindingSpec b →
        bindingSpec = addressOfDigestWords specDigestWords) ∧
      (∀ ctx tgt asm, c = .check ctx tgt asm →
        ctx.spec = addressOfDigestWords specDigestWords) ∧
      (∀ ctx root asm, c = .checkEnv ctx root asm →
        ctx.spec = addressOfDigestWords specDigestWords ∧ ctx.literalClass = false)

/-- **Constructive Bridge from `PartitionGlue` to `CompiledLeaf.CompiledPartitionCoherence` (`A5`, closing `N3`)**:
builds `Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u} Verdict b assumed V entries`
DIRECTLY (without `ofStepGlue`'s false universal quantification over arbitrary `env_k`) from:
- `LeafVerdictToVerifyParams Verdict b`,
- `RoleTableRefinesSpec` on accepted binding role tables,
- per-shard seed alignment (between `e.seeds` and `shardSeedsOf`),
- constructor-index well-formedness scoped strictly to verified shard `VerifyParams`
  (`ParamsByteListOk p` ∧ `IxCCAiur.IxVM.verify p ... = 1`), and
- execution-coupled `PartitionOrderedCoherent V0 pB b shards` on the ACTUAL unpacked
  `VerifiedPartition pB bindingBytes b shards` matching `entries` (threading the actual
  `resB.2 → ... → X_final` chain, with collector-pinned `BindingLeafWitness` & `ShardPreparedAt`)! -/
theorem compiledPartitionCoherence_of_partitionGlue (V0 : Type w) [SetTheory V0]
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
    (hCoh : ∀ (pB : VerifyParams) (bindingBytes : ByteArray) (shards : List ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      VerifiedPartition pB bindingBytes b shards →
      PartitionOrderedCoherent V0 pB b shards) :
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
      addressBlake3_eq_of_blake3PureWords_eq hbSize hHashBsB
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
              (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))),
              shards.map (fun s => (s.claimBytes, s.claim)) =
                subE.map (fun e => (e.claimBytes, e.claim)) ∧
              (∀ s ∈ shards,
                ParamsByteListOk s.params ∧
                Ix.Claim.de s.claimBytes = .ok s.claim ∧
                ShardClaimInScope b s.claim ∧
                let d := digestWordsOfAddress (Address.blake3Pure s.claimBytes)
                IxCCAiur.IxVM.verify s.params d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) ∧
              List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs ∧
              List.Forall₂ (fun _ s =>
                ∀ a raw, s.params.index.readConst a = some raw → byteArrayOfByteList raw ∈ hashed)
                subE shards ∧
              List.Forall₂ (fun e ex =>
                ∀ s ∈ e.seeds, s.hash.size = 32 ∧ digestWordsOfAddress s ∈ ex.2.1)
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
          hToParams e.claimDigest e.claimBytes e.claim blobs rfl hVerdictK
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
        rcases verifyShard_unpack_runHashed (hashed := hashed) (refs := refs) (s := sLeafK)
            hokK (hBlobsSub _ hClaimInK) hRefKMem hDeK hScopeK hVerK with
          hCol | ⟨rtK, stK, seedsK, resK, hPrepK⟩
        · exact Or.inl hCol
        · obtain ⟨bsK, hrBsK, hokBsK, hHashBsK, hParseBsK, _⟩ :=
            loadRoleTableStore_bytes hokK hPrepK.1
          have hAddrK : Address.blake3Pure (byteArrayOfByteList bsK) = b :=
            addressBlake3_eq_of_blake3PureWords_eq hbSize hHashBsK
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
                · exact ⟨hokK, hDeK, hScopeK, hVerK⟩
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
      obtain ⟨X_final, hChain⟩ :=
        hCoh pB bindingBytes shards hMapEq hVP rtB stB dsB evB preB resB execs hBindW hF2Prep
      have hMBV0 : EnvModelT V0 .verified resB.2 :=
        (runCertifiedKernelTrie_envModelT_facts V0 hBindW.2.2.2.2.1).1
      obtain ⟨_, _, hSchedEx, _, hSeedsEx, _⟩ := shardExecChain_sound V0 hMBV0 hChain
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
          (fun raw hrc => hConstK (digestWordsOfAddress s) raw hrc)
          (fun raw c ms hrc hde hc =>
            hCidx (entries[k]'hkE) (shards[k]'hkSh).params s raw c ms
              (List.getElem_mem hkE) hokK hVerK hrc hde hc)
          (hSeedsEx ⟨k, hkEx⟩ (digestWordsOfAddress s) hAlignK.2)
      · intro W _
        exact (partitionScheduleFrom_envModelT W
          (runCertifiedKernelTrie_envModelT_facts W hBindW.2.2.2.2.1).1 hSchedEx).2.2.1

/-! ### 5.2 Compositional Shard Hardening: `stepAssumedAt` Axioms-Tree Cross-Check & `primValid` Discharge (`P1-8`) -/

/-- Exact case analysis of `ClaimVerify.stepAssumedAt` on an assumed `.axio` constant:
either `isQuotSoundKey selfKey = true` (emitting standard `BasisKind.quotK.declsA`), or `selfKey`
is already present in `trie` (emitting `[]`), or `stepAssumedAt` emits the singleton
`[.axiomInfo ⟨selfKey, levelParamsRange a.lvls, tyA⟩]`. -/
theorem stepAssumedAt_axio_cases {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {emitted emitted' : AddrNatTrie} {addr : DigestWords}
    {trie : FinalTrie .anon} {natOps : Bool} {cis : List (ConstantInfo .anon)}
    {lc : LoadedConst} {a : WAxiom}
    (hlk : constTrieLookup st.consts addr = some lc)
    (hinfo : lc.c.info = .axio a)
    (hstep : stepAssumedAt rt hashWordsFn st emitted addr trie natOps = some (emitted', cis)) :
    emitted' = emitted ∧
    addrIsInertRole rt addr = false ∧
    wConstIsUnsafe lc.c = false ∧
    anyCiNeverInstalled cis = false ∧
    let selfKey := keyOfAddrWith rt st.modelKeys addr
    (isQuotSoundKey selfKey = true ∧ cis = BasisKind.quotK.declsA) ∨
    (isQuotSoundKey selfKey = false ∧ (indexedFind? trie 0 selfKey).isSome = true ∧ cis = []) ∨
    (isQuotSoundKey selfKey = false ∧ indexedFind? trie 0 selfKey = none ∧
      ∃ tyA, cis = [.axiomInfo ⟨selfKey, levelParamsRange a.lvls, tyA⟩]) := by
  unfold stepAssumedAt at hstep
  rw [hlk] at hstep; dsimp only at hstep
  cases hbad : addrIsInertRole rt addr || wConstIsUnsafe lc.c with
  | true => rw [hbad] at hstep; exact nomatch hstep
  | false =>
    rw [hbad] at hstep; dsimp only at hstep
    have hInert : addrIsInertRole rt addr = false := by
      cases h1 : addrIsInertRole rt addr with
      | false => rfl
      | true => rw [h1] at hbad; exact nomatch hbad
    have hUnsafe : wConstIsUnsafe lc.c = false := by
      cases h2 : wConstIsUnsafe lc.c with
      | false => rfl
      | true => rw [hInert, h2] at hbad; exact nomatch hbad
    rw [hinfo] at hstep; dsimp only at hstep
    unfold buildAssumedSingletonCis at hstep
    dsimp only at hstep
    rw [hinfo] at hstep; dsimp only at hstep
    cases hqs : isQuotSoundKey (keyOfAddrWith rt st.modelKeys addr) with
    | true =>
      rw [hqs] at hstep; dsimp only at hstep
      cases hpin : (verifyAssumedQuotSoundPin rt addr lc.c a && optIsEqAFO (indexedFind? trie 0 eqName)) with
      | false => rw [hpin] at hstep; exact nomatch hstep
      | true =>
      rw [hpin] at hstep; dsimp only at hstep
      cases hni : anyCiNeverInstalled BasisKind.quotK.declsA with
      | true => rw [hni] at hstep; exact nomatch hstep
      | false =>
        rw [hni] at hstep
        have hEq := Option.some.inj hstep
        have hEm : emitted' = emitted := (congrArg Prod.fst hEq).symm
        have hCis : cis = BasisKind.quotK.declsA := (congrArg Prod.snd hEq).symm
        subst hEm; subst hCis
        exact ⟨rfl, hInert, hUnsafe, hni, Or.inl ⟨hqs, rfl⟩⟩
    | false =>
      rw [hqs] at hstep; dsimp only at hstep
      cases hres : keyListContainsFO reservedBasisNames (keyOfAddrWith rt st.modelKeys addr) with
      | true => rw [hres] at hstep; exact nomatch hstep
      | false =>
        rw [hres] at hstep; simp only [Bool.false_eq_true, ite_false] at hstep
        cases hf : indexedFind? trie 0 (keyOfAddrWith rt st.modelKeys addr) with
        | some ci =>
          rw [hf] at hstep; dsimp only at hstep
          cases hni : anyCiNeverInstalled [] with
          | true => rw [hni] at hstep; exact nomatch hstep
          | false =>
            rw [hni] at hstep
            have hEq := Option.some.inj hstep
            have hEm : emitted' = emitted := (congrArg Prod.fst hEq).symm
            have hCis : cis = [] := (congrArg Prod.snd hEq).symm
            subst hEm; subst hCis
            exact ⟨rfl, hInert, hUnsafe, hni, Or.inr (Or.inl ⟨hqs, by rw [hf]; rfl, rfl⟩)⟩
        | none =>
          rw [hf] at hstep; dsimp only at hstep
          cases hfin : finalizeAssumedExpr trie _ natOps with
          | none => rw [hfin] at hstep; exact nomatch hstep
          | some tyA =>
            rw [hfin] at hstep; dsimp only at hstep
            cases hni : anyCiNeverInstalled [.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange a.lvls, tyA⟩] with
            | true => rw [hni] at hstep; exact nomatch hstep
            | false =>
              rw [hni] at hstep
              have hEq := Option.some.inj hstep
              have hEm : emitted' = emitted := (congrArg Prod.fst hEq).symm
              have hCis : cis = [.axiomInfo ⟨keyOfAddrWith rt st.modelKeys addr, levelParamsRange a.lvls, tyA⟩] :=
                (congrArg Prod.snd hEq).symm
              subst hEm; subst hCis
              exact ⟨rfl, hInert, hUnsafe, hni, Or.inr (Or.inr ⟨hqs, hf, tyA, rfl⟩)⟩

/-- Decidable single-shard authorization check for an assumed `.axio` address `addr`:
permits ONLY `Quot.sound`, `propext`, `Classical.choice`, compiler-trust axioms, or an address
explicitly present in the shard's Merkle-authenticated axioms tree set `axSet`. -/
def assumedAxioAllowedB (rt : WRoleTable) (modelKeys : AddrModelTrie) (axSet : AddrNatTrie)
    (addr : DigestWords) : Bool :=
  let selfKey := keyOfAddrWith rt modelKeys addr
  isQuotSoundKey selfKey ||
  keyEqFO selfKey propextName ||
  keyEqFO selfKey choiceName ||
  keyIsCompilerTrustAxiomFO selfKey ||
  addrSetContains axSet addr

/-- Axioms-tree-checked wrapper around `ClaimVerify.stepAssumedAt`: for every assumed `.axio`
node, enforces `assumedAxioAllowedB rt st.modelKeys axSet addr = true` before delegating to
`stepAssumedAt`. -/
def stepAssumedAtWithAxiomsCheck (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
    (st : LoadedEnv) (axSet : AddrNatTrie) (emitted : AddrNatTrie) (addr : DigestWords)
    (trie : FinalTrie .anon) : Option (AddrNatTrie × List (ConstantInfo .anon)) :=
  match constTrieLookup st.consts addr with
  | none => none
  | some lc =>
    match lc.c.info with
    | .axio _ =>
      match assumedAxioAllowedB rt st.modelKeys axSet addr with
      | false => none
      | true => stepAssumedAt rt hashWordsFn st emitted addr trie
    | _ => stepAssumedAt rt hashWordsFn st emitted addr trie

private theorem addrSetOfDigestWordsList_mem_aux :
    ∀ (t : AddrNatTrie) (ds : DigestWordsList) {a : DigestWords},
      addrSetContains (addrSetOfDigestWordsList t ds) a = true →
      a ∈ digestWordsListToList ds ∨ addrSetContains t a = true
  | _, .nil, _, h => Or.inr h
  | t, .cons d rest, a, h => by
    unfold addrSetOfDigestWordsList at h
    rcases addrSetOfDigestWordsList_mem_aux (addrSetInsert t d) rest h with hRest | hIns
    · exact Or.inl (List.mem_cons_of_mem _ hRest)
    · rcases addrSetContains_insert_mem hIns with rfl | hOld
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hOld

private theorem addrSetContains_ofDigestWordsList_mem {ds : DigestWordsList} {a : DigestWords}
    (h : addrSetContains (addrSetOfDigestWordsList .empty ds) a = true) :
    a ∈ digestWordsListToList ds := by
  rcases addrSetOfDigestWordsList_mem_aux .empty ds h with hMem | hEmpty
  · exact hMem
  · exact nomatch hEmpty

/-- Single-shard axioms-tree leaf list extracted from a shard's claim context (`[]` when
`pCtx.hasAxioms = false`). -/
def shardAxiomsTreeLeaves (s : ShardLeafInput) : List DigestWords :=
  let pCtx := parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest
  match pCtx.hasAxioms with
  | false => []
  | true => digestWordsListToList (loadAssumptionTreeStore s.params.index pCtx.axiomsAddr).leaves

/-- Single-shard axioms-tree address trie built from a shard's authenticated axioms tree. -/
def shardAxiomsTreeSet (s : ShardLeafInput) : AddrNatTrie :=
  let pCtx := parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest
  match pCtx.hasAxioms with
  | false => .empty
  | true => addrSetOfDigestWordsList .empty (loadAssumptionTreeStore s.params.index pCtx.axiomsAddr).leaves

/-- **Single-shard assumed-`.axio` axioms-tree cross-check predicate (`P1-8`)**:
every assumed `.axio` node in `st.order` has a key that is either `Quot.sound`, `propext`,
`Classical.choice`, a compiler-trust axiom, OR an address explicitly authenticated in the shard's
Merkle axioms tree (`pCtx.hasAxioms = true ∧ addr ∈ shardAxiomsTreeLeaves s`). -/
def ShardAssumedAxioCrossChecked (s : ShardLeafInput) (rt : WRoleTable) (st : LoadedEnv) : Prop :=
  let pCtx := parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest
  ∀ addr ∈ st.order,
    isAssumedStepNode blake3PureWords st addr = true →
    ∀ lc a, constTrieLookup st.consts addr = some lc →
    lc.c.info = .axio a →
    let selfKey := keyOfAddrWith rt st.modelKeys addr
    isQuotSoundKey selfKey = true ∨
    selfKey = propextName ∨
    selfKey = choiceName ∨
    keyIsCompilerTrustAxiomFO selfKey = true ∨
    (pCtx.hasAxioms = true ∧ addr ∈ shardAxiomsTreeLeaves s)

/-- Decidable single-shard cross-checker for `ShardAssumedAxioCrossChecked`. -/
def checkShardAssumedAxioCrossCheck (s : ShardLeafInput) (rt : WRoleTable) (st : LoadedEnv) : Bool :=
  let axSet := shardAxiomsTreeSet s
  st.order.all fun addr =>
    if isAssumedStepNode blake3PureWords st addr then
      match constTrieLookup st.consts addr with
      | some lc =>
        match lc.c.info with
        | .axio _ => assumedAxioAllowedB rt st.modelKeys axSet addr
        | _ => true
      | none => true
    else true

/-- **Soundness of `checkShardAssumedAxioCrossCheck` (`P1-8`)**:
whenever the decidable checker returns `true`, `ShardAssumedAxioCrossChecked s rt st` holds. -/
theorem checkShardAssumedAxioCrossCheck_sound {s : ShardLeafInput} {rt : WRoleTable}
    {st : LoadedEnv} (h : checkShardAssumedAxioCrossCheck s rt st = true) :
    ShardAssumedAxioCrossChecked s rt st := by
  unfold checkShardAssumedAxioCrossCheck at h
  rw [List.all_eq_true] at h
  intro addr hOrd hAsm lc a hlk hinfo
  have hAt := h addr hOrd
  simp only [hAsm, ↓reduceIte, hlk, hinfo] at hAt
  unfold assumedAxioAllowedB at hAt
  simp only [Bool.or_eq_true, keyEqFO_eq, beq_iff_eq] at hAt
  rcases hAt with (((hqs | hpe) | hcc) | hct) | hax
  · exact Or.inl hqs
  · exact Or.inr (Or.inl hpe)
  · exact Or.inr (Or.inr (Or.inl hcc))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hct)))
  · right; right; right; right
    unfold shardAxiomsTreeSet at hax
    unfold shardAxiomsTreeLeaves
    dsimp only at hax ⊢
    cases hh : (parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest).hasAxioms with
    | false => rw [hh] at hax; exact nomatch hax
    | true =>
      rw [hh] at hax
      exact ⟨rfl, addrSetContains_ofDigestWordsList_mem hax⟩

/-- **Single-shard `stepAssumedAt` Axioms-Tree Membership Cross-Check Theorem (`P1-8`)**:
for any single shard satisfying `ShardAssumedAxioCrossChecked s rt st` (e.g. via
`checkShardAssumedAxioCrossCheck_sound`) and `axiomsTreeOkStore` on its claim context:
1. `stepAssumedAtWithAxiomsCheck` agrees identically with `stepAssumedAt` on every assumed `.axio`
   node `addr ∈ st.order`;
2. Every newly emitted `.axiomInfo cv ∈ cis` from an assumed `.axio` step at `addr ∈ st.order` is
   EITHER a standard/compiler-trust axiom (`Quot.sound` / `propext` / `Classical.choice` /
   `keyIsCompilerTrustAxiomFO`) OR explicitly authenticated in the shard's Merkle axioms tree
   (`pCtx.hasAxioms = true ∧ (loadAssumptionTreeStore s.params.index pCtx.axiomsAddr).ok = true ∧
    addr ∈ shardAxiomsTreeLeaves s`);
3. When `pCtx.hasAxioms = false`, NO unverified user `.axio` can EVER be emitted by `stepAssumedAt`. -/
theorem stepAssumedAt_axio_crossCheck_sound {s : ShardLeafInput} {rt : WRoleTable}
    {st : LoadedEnv} {emitted emitted' : AddrNatTrie} {addr : DigestWords}
    {trie : FinalTrie .anon} {cis : List (ConstantInfo .anon)}
    {lc : LoadedConst} {a : WAxiom}
    (hCross : ShardAssumedAxioCrossChecked s rt st)
    (hAxOk : let pCtx := parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest
      axiomsTreeOkStore s.params.index pCtx.hasAxioms pCtx.axiomsAddr = true)
    (hOrd : addr ∈ st.order)
    (hAsm : isAssumedStepNode blake3PureWords st addr = true)
    (hlk : constTrieLookup st.consts addr = some lc)
    (hinfo : lc.c.info = .axio a)
    (hstep : stepAssumedAt rt blake3PureWords st emitted addr trie = some (emitted', cis)) :
    let pCtx := parseClaimContext (parseClaimHeader (byteListOfByteArray s.claimBytes)).rest
    ∀ (cv : Ix.Kernel.ConstantVal .anon), Ix.Kernel.ConstantInfo.axiomInfo cv ∈ cis →
      Ix.Kernel.ConstantInfo.axiomInfo cv ∈ BasisKind.quotK.declsA ∨
      cv.name = propextName ∨
      cv.name = choiceName ∨
      keyIsCompilerTrustAxiomFO cv.name = true ∨
      (pCtx.hasAxioms = true ∧
        (loadAssumptionTreeStore s.params.index pCtx.axiomsAddr).ok = true ∧
        addr ∈ shardAxiomsTreeLeaves s) := by
  intro pCtx cv hMem
  obtain ⟨_, _, _, _, hCases⟩ := stepAssumedAt_axio_cases hlk hinfo hstep
  have hAuth := hCross addr hOrd hAsm lc a hlk hinfo
  rcases hCases with ⟨_, hQuot⟩ | ⟨_, _, hNil⟩ | ⟨hqsFalse, _, tyA, hSing⟩
  · rw [hQuot] at hMem
    exact Or.inl hMem
  · rw [hNil] at hMem; exact nomatch hMem
  · rw [hSing] at hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    cases hMem
    rcases hAuth with hqs | hpe | hcc | hct | ⟨hHas, hInLeaves⟩
    · rw [hqsFalse] at hqs; exact nomatch hqs
    · exact Or.inr (Or.inl hpe)
    · exact Or.inr (Or.inr (Or.inl hcc))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hct)))
    · right; right; right; right
      unfold axiomsTreeOkStore at hAxOk
      dsimp only at hAxOk
      rw [hHas] at hAxOk
      exact ⟨hHas, hAxOk, hInLeaves⟩

/-- **Coherent-Partition `stepAssumedAt` `.axio` Origin Theorem (`P1-8`):**
Even without an extra single-shard axioms-tree cross-check, in any glued environment `X` built by
`PartitionScheduleFrom n resB.2 leafEnvs X` with `EnvModelT V .verified X`, whenever
`stepAssumedAt` emits `.axiomInfo cv ∈ cis` on an assumed `.axio` node and `CoherentAssumed envLeaf X cis`
holds (as enforced at every `.assumed` step of `InterleavedStepsGlue` inside `PartitionOrderedCoherent`):
1. `X.find? cv.name = some (.axiomInfo cv)` verbatim (never fabricated solely inside the assuming shard);
2. `ConstantInfo.axiomInfo cv` originates EITHER in `resB.2.consts` (the verified binding leaf) OR
   in an owned declaration accepted by `checkDeclTrieFinal` in an earlier shard;
3. `cv.type ≠ .const falseName [] ∧ cv.type ≠ .const emptyName []`. -/
theorem stepAssumedAt_axio_coherent_in_glued (V : Type w) [SetTheory V]
    {n : Nat} {resBEnv X envLeaf : Env .anon} {leafEnvs : Fin n → Env .anon}
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {emitted emitted' : AddrNatTrie} {addr : DigestWords}
    {trie : FinalTrie .anon} {cis : List (ConstantInfo .anon)}
    {lc : LoadedConst} {a : WAxiom}
    (hM : EnvModelT V .verified X)
    (hSched : PartitionScheduleFrom n resBEnv leafEnvs X)
    (hCoh : CoherentAssumed envLeaf X cis)
    (hlk : constTrieLookup st.consts addr = some lc)
    (hinfo : lc.c.info = .axio a)
    (hstep : stepAssumedAt rt hashWordsFn st emitted addr trie = some (emitted', cis)) :
    ∀ (cv : Ix.Kernel.ConstantVal .anon), Ix.Kernel.ConstantInfo.axiomInfo cv ∈ cis →
      (Ix.Kernel.ConstantInfo.axiomInfo cv ∈ BasisKind.quotK.declsA ∨
        cv.name = keyOfAddrWith rt st.modelKeys addr) ∧
      X.find? cv.name = some (.axiomInfo cv) ∧
      (Ix.Kernel.ConstantInfo.axiomInfo cv ∈ resBEnv.consts ∨
        ∃ (fuel : Nat) (pre : Bool) (ev : Evidences .anon)
          (ctx ctx' : FinalEnv .anon) (limit limit' : Nat)
          (eL eL' : Env .anon) (d : Declaration .anon) (added : List (Ix.Kernel.ConstantInfo .anon)),
          checkDeclTrieFinal fuel pre ev (ctx, limit, eL) d = .ok (ctx', limit', eL') ∧
          eL' = ⟨added ++ eL.consts⟩ ∧
          Ix.Kernel.ConstantInfo.axiomInfo cv ∈ added) ∧
      cv.type ≠ .const falseName [] ∧
      cv.type ≠ .const emptyName [] := by
  intro cv hMem
  obtain ⟨_, _, _, _, hCases⟩ := stepAssumedAt_axio_cases hlk hinfo hstep
  have hKind : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ BasisKind.quotK.declsA ∨
      cv.name = keyOfAddrWith rt st.modelKeys addr := by
    rcases hCases with ⟨_, hQuot⟩ | ⟨_, _, hNil⟩ | ⟨_, _, _, hSing⟩
    · rw [hQuot] at hMem; exact Or.inl hMem
    · rw [hNil] at hMem; exact nomatch hMem
    · rw [hSing] at hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      cases hMem; exact Or.inr rfl
  obtain ⟨cX, hFindX, hConstCoh⟩ := hCoh.coherent (.axiomInfo cv) hMem
  have hcXEq : cX = .axiomInfo cv := by
    unfold ConstCoherent at hConstCoh
    cases cX with
    | axiomInfo cvX =>
      simp only [Ix.Kernel.ConstantInfo.canonCoherent] at hConstCoh
      exact hConstCoh.symm
    | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
      simp only [Ix.Kernel.ConstantInfo.canonCoherent] at hConstCoh
      exact nomatch hConstCoh
  subst hcXEq
  have hInX : Ix.Kernel.ConstantInfo.axiomInfo cv ∈ X.consts := List.mem_of_find?_eq_some hFindX
  have hOrig := partitionScheduleFrom_const_origin hSched (.axiomInfo cv) hInX
  obtain ⟨⟨mp, _⟩, _⟩ := hM
  have hNoFalse : cv.type ≠ .const falseName [] :=
    fun hty => no_constant_of_False mp (.axiomInfo cv) hInX hty
  have hNoEmpty : cv.type ≠ .const emptyName [] :=
    fun hty => no_constant_of_Empty mp (.axiomInfo cv) hInX hty
  exact ⟨hKind, hFindX, hOrig, hNoFalse, hNoEmpty⟩

/-! #### `AssumedBatchCoherent.primValid` Discharge & Weakening Analysis (`P1-8`)

In `IxCK/Kernel/Verify/CoreFastThmBlind.lean`, `checkDeclTrieFinal_step_rulesJND` takes
`hprim : PrimEnableValidND ctx.prim envLeaf`, which requires `Rules.Red envLeaf.eraseThmVals`
for any enabled primitive operation (`intPrimOpNames`, `bitVecPrimOpNames`, `strPrimOpNames`)
present in `envLeaf` itself. Without modifying `IxCK/`, `AssumedBatchCoherent.primValid` CANNOT
be deleted for a partial shard that assumes a native primitive operation (e.g. `Int.pow`) with
`ctx.prim.int = true` while omitting its `envB` reduction dependencies.

However, we discharge `AssumedBatchCoherent.primValid` **unconditionally** without touching `IxCK/`
in ALL of the following cases:
1. `prim = PrimEnable.none` (validators `3`/`10`);
2. **Every non-prim assumed batch on ANY partial shard** (`assumedBatchCoherent_of_glued_nonPrim`):
   whenever `cis` introduces no newly-present enabled prim-op key, `PrimEnableValidND.weaken_thmBlind`
   preserves `PrimEnableValidND prim envLeaf` unconditionally with ZERO `envB` requirement;
3. **Per-family binding-backed discharge (`assumedBatchCoherent_of_glued_binding_per_family`)**:
   using `bindingLeafWitness_primEqnEnv`, each enabled family (`int`, `bitVec`, `str`) is
   discharged independently either because `cis` adds no key of that family OR because
   `installIdempSpec envLeaf cis` extends `resB.2` theorem-blindly. -/

private theorem installIdempSpec_find_mono :
    ∀ (env : Env .anon) (cis : List (Ix.Kernel.ConstantInfo .anon))
      {k : Key .anon} {c : Ix.Kernel.ConstantInfo .anon},
      env.find? k = some c → (installIdempSpec env cis).find? k = some c
  | _, [], _, _, h => h
  | env, ci :: rest, k, c, h => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ => exact installIdempSpec_find_mono env rest h
    | none =>
      apply installIdempSpec_find_mono ⟨ci :: env.consts⟩ rest
      unfold Env.find? at h ⊢
      simp only [List.find?_cons]
      by_cases heq : ci.name = k
      · subst heq
        unfold Env.find? at hf
        rw [hf] at h
        exact nomatch h
      · rw [beq_false_of_ne heq]
        exact h

private theorem installIdempSpec_find_eq_of_not_added :
    ∀ (env : Env .anon) (cis : List (Ix.Kernel.ConstantInfo .anon)) (k : Key .anon),
      (∀ c ∈ cis, c.name = k → (env.find? k).isSome = true) →
      (installIdempSpec env cis).find? k = env.find? k
  | env, [], _, _ => rfl
  | env, ci :: rest, k, hNoAdd => by
    unfold installIdempSpec
    cases hf : env.find? ci.name with
    | some _ =>
      exact installIdempSpec_find_eq_of_not_added env rest k
        (fun c hc hck => hNoAdd c (List.mem_cons_of_mem _ hc) hck)
    | none =>
      have hne : ci.name ≠ k := by
        intro heq
        have his := hNoAdd ci List.mem_cons_self heq
        rw [heq] at hf
        rw [hf] at his
        exact nomatch his
      have hFind1 : (⟨ci :: env.consts⟩ : Env .anon).find? k = env.find? k := by
        unfold Env.find?
        simp only [List.find?_cons, beq_false_of_ne hne]
      have hRec := installIdempSpec_find_eq_of_not_added ⟨ci :: env.consts⟩ rest k
        (fun c hc hck => by
          rw [hFind1]
          exact hNoAdd c (List.mem_cons_of_mem _ hc) hck)
      rw [hRec, hFind1]

private theorem envExt_installIdempSpec_of_noBack (env : Env .anon)
    (cis : List (Ix.Kernel.ConstantInfo .anon))
    (hNoBack : ∀ ci ∈ cis, ∀ T cv caps, env.find? T = some (.indInfo cv caps) →
      ci.name ≠ projTableName T) :
    EnvExt env (installIdempSpec env cis) where
  find := fun h => installIdempSpec_find_mono env cis h
  tables := fun hT =>
    installIdempSpec_find_eq_of_not_added env cis _
      (fun c hc hck => absurd hck (hNoBack c hc _ _ _ hT))

/-- Predicate asserting that an assumed batch `cis` installs no newly-present constant from any
primitive family enabled in `prim`. -/
def PrimOpsDisjointFromBatch (prim : PrimEnable) (envLeaf : Env .anon)
    (cis : List (ConstantInfo .anon)) : Prop :=
  (prim.int = true → ∀ c ∈ cis, c.name ∈ intPrimOpNames → (envLeaf.find? c.name).isSome = true) ∧
  (prim.bitVec = true → ∀ c ∈ cis, c.name ∈ bitVecPrimOpNames → (envLeaf.find? c.name).isSome = true) ∧
  (prim.str = true → ∀ c ∈ cis, c.name ∈ strPrimOpNames → (envLeaf.find? c.name).isSome = true)

/-- **Unconditional Non-Prim Assumed-Batch Discharge (`P1-8`):**
for ANY `prim : PrimEnable` (including `PrimEnable.all` / validators `4`/`11`) and ANY partial
shard `envLeaf` (with ZERO `envB` inclusion requirement!), every assumed batch `cis` satisfying
`AssumedBatchCoherentGlued envLeaf X cis` and `PrimOpsDisjointFromBatch prim envLeaf cis`
automatically discharges `AssumedBatchCoherent.primValid` via `PrimEnableValidND.weaken_thmBlind`! -/
theorem assumedBatchCoherent_of_glued_nonPrim {envLeaf X : Env .anon} {prim : PrimEnable}
    {cis : List (ConstantInfo .anon)}
    (hGlued : AssumedBatchCoherentGlued envLeaf X cis)
    (hDisj : PrimOpsDisjointFromBatch prim envLeaf cis) :
    AssumedBatchCoherent envLeaf X prim cis where
  coh := hGlued.coh
  resolves := hGlued.resolves
  projHeads := hGlued.projHeads
  natOps := hGlued.natOps
  primValid := fun hPrim =>
    PrimEnableValidND.weaken_thmBlind
      (EnvExtThmBlind.of_envExt (envExt_installIdempSpec_of_noBack envLeaf cis hGlued.coh.noBackTable))
      ⟨fun hi k hk =>
          installIdempSpec_find_eq_of_not_added envLeaf cis k
            (fun c hc hck => hDisj.1 hi c hc (hck ▸ hk) |> fun h => hck ▸ h),
       fun hb k hk =>
          installIdempSpec_find_eq_of_not_added envLeaf cis k
            (fun c hc hck => hDisj.2.1 hb c hc (hck ▸ hk) |> fun h => hck ▸ h),
       fun hs k hk =>
          installIdempSpec_find_eq_of_not_added envLeaf cis k
            (fun c hc hck => hDisj.2.2 hs c hc (hck ▸ hk) |> fun h => hck ▸ h)⟩
      hPrim

/-- **Binding-Backed Per-Family `AssumedBatchCoherent.primValid` Discharge (`P1-8`):**
directly connects `BindingLeafWitness` (via `bindingLeafWitness_primEqnEnv`) to
`AssumedBatchCoherent envLeaf X prim cis`: for EACH enabled primitive family (`int`, `bitVec`,
`str`) independently, `primValid` is discharged whenever EITHER `cis` introduces no newly-present
op of that family OR `installIdempSpec envLeaf cis` extends `resB.2` theorem-blindly.
Subsumes `AssumedBatchCoherent.of_glued_none`, `AssumedBatchCoherent.of_glued_binding`, and
`assumedBatchCoherent_of_glued_nonPrim`. -/
theorem assumedBatchCoherent_of_glued_binding_per_family (V : Type w) [SetTheory V]
    {pB : VerifyParams} {b : Address} {rtB : WRoleTable} {stB : LoadedEnv}
    {dsB : List (Declaration .anon)} {evB : Evidences .anon} {preB : Bool}
    {resB : FinalEnv .anon × Env .anon}
    {envLeaf X : Env .anon} {prim : PrimEnable} {cis : List (ConstantInfo .anon)}
    (hBindW : BindingLeafWitness pB b rtB stB dsB evB preB resB)
    (hGlued : AssumedBatchCoherentGlued envLeaf X cis)
    (hInt : prim.int = true →
      (∀ c ∈ cis, c.name ∈ intPrimOpNames → (envLeaf.find? c.name).isSome = true) ∨
      EnvExtThmBlind resB.2 (installIdempSpec envLeaf cis))
    (hBv : prim.bitVec = true →
      (∀ c ∈ cis, c.name ∈ bitVecPrimOpNames → (envLeaf.find? c.name).isSome = true) ∨
      EnvExtThmBlind resB.2 (installIdempSpec envLeaf cis))
    (hStr : prim.str = true →
      (∀ c ∈ cis, c.name ∈ strPrimOpNames → (envLeaf.find? c.name).isSome = true) ∨
      EnvExtThmBlind resB.2 (installIdempSpec envLeaf cis)) :
    AssumedBatchCoherent envLeaf X prim cis where
  coh := hGlued.coh
  resolves := hGlued.resolves
  projHeads := hGlued.projHeads
  natOps := hGlued.natOps
  primValid := fun hPrim => by
    have hpe : Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals :=
      (bindingLeafWitness_primEqnEnv V hBindW).1
    have hExtLeaf : EnvExt envLeaf.eraseThmVals (installIdempSpec envLeaf cis).eraseThmVals :=
      (EnvExtThmBlind.of_envExt (envExt_installIdempSpec_of_noBack envLeaf cis hGlued.coh.noBackTable)).toEnvExt_eraseThmVals
    refine ⟨?_, ?_, ?_⟩
    · intro hi
      rcases hInt hi with hNoInt | hExtB
      · exact (hPrim.1 hi).weaken hExtLeaf (fun k hk => by
          rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals,
            installIdempSpec_find_eq_of_not_added envLeaf cis k
              (fun c hc hck => by have := hNoInt c hc (hck ▸ hk); rwa [hck] at this)])
      · exact (PrimEqnsBridge.primEnableValidND_of_primEqnEnv_erase_weaken hpe hExtB prim).1 hi
    · intro hb
      rcases hBv hb with hNoBv | hExtB
      · exact (hPrim.2.1 hb).weaken hExtLeaf (fun k hk => by
          rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals,
            installIdempSpec_find_eq_of_not_added envLeaf cis k
              (fun c hc hck => by have := hNoBv c hc (hck ▸ hk); rwa [hck] at this)])
      · exact (PrimEqnsBridge.primEnableValidND_of_primEqnEnv_erase_weaken hpe hExtB prim).2.1 hb
    · intro hs
      rcases hStr hs with hNoStr | hExtB
      · exact (hPrim.2.2 hs).weaken hExtLeaf (fun k hk => by
          rw [Env.find?_eraseThmVals, Env.find?_eraseThmVals,
            installIdempSpec_find_eq_of_not_added envLeaf cis k
              (fun c hc hck => by have := hNoStr c hc (hck ▸ hk); rwa [hck] at this)])
      · exact (PrimEqnsBridge.primEnableValidND_of_primEqnEnv_erase_weaken hpe hExtB prim).2.2 hs

/-! ## Section 6: Whole-Module & Headline Axiom Hygiene Fences -/

#guard_module_axioms IxCCAiur.IxVM.ConditionalSound

/--
info: 'IxCCAiur.IxVM.PartitionGlue.bindingLeafWitness_primEqnEnv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bindingLeafWitness_primEqnEnv

/--
info: 'IxCCAiur.IxVM.PartitionGlue.partitionScheduleFrom_envModelT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms partitionScheduleFrom_envModelT

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_actually_hashed_byte_tied' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_actually_hashed_byte_tied

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_no_False_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_no_False_seed

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_no_assumed_only_const_in_glued' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_no_assumed_only_const_in_glued

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_schedule_and_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_schedule_and_model

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_discharges_coherence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_discharges_coherence

/--
info: 'IxCCAiur.IxVM.PartitionGlue.partitionGluesChain_inhabited_two_shard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms partitionGluesChain_inhabited_two_shard

/--
info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_of_partitionGlue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms compiledPartitionCoherence_of_partitionGlue

/--
info: 'IxCCAiur.IxVM.PartitionGlue.checkShardAssumedAxioCrossCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms checkShardAssumedAxioCrossCheck_sound

/--
info: 'IxCCAiur.IxVM.PartitionGlue.stepAssumedAt_axio_crossCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stepAssumedAt_axio_crossCheck_sound

/--
info: 'IxCCAiur.IxVM.PartitionGlue.stepAssumedAt_axio_coherent_in_glued' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stepAssumedAt_axio_coherent_in_glued

/--
info: 'IxCCAiur.IxVM.PartitionGlue.assumedBatchCoherent_of_glued_nonPrim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms assumedBatchCoherent_of_glued_nonPrim

/--
info: 'IxCCAiur.IxVM.PartitionGlue.assumedBatchCoherent_of_glued_binding_per_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms assumedBatchCoherent_of_glued_binding_per_family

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

private theorem env_cons_ne_self_cp {env : Env .anon} (c : ConstantInfo .anon) :
    (⟨c :: env.consts⟩ : Env .anon) ≠ env := by
  intro h
  have hl := congrArg (fun e : Env .anon => e.consts.length) h
  simp only [List.length_cons] at hl
  omega

private theorem checkConstantValFinal_name_cp {fuel : Nat} {pre : Bool}
    {ctx : FinalEnv .anon} {limit : Nat} {cv cv' : ConstantVal .anon}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cv') :
    cv'.name = cv.name := by
  unfold checkConstantValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 cv.type with
  | error _ => simp only [ha] at h; exact nomatch h
  | ok type' =>
    simp only [ha] at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 type' with
    | error _ => simp only [hi] at h; exact nomatch h
    | ok stype =>
      simp only [hi] at h
      cases hs : ensureSortFinal fuel ctx 0 stype with
      | error _ => simp only [hs] at h; exact nomatch h
      | ok _ =>
        simp only [hs] at h
        obtain rfl := SilentM.ok.inj h
        rfl

private theorem checkDefnValFinal_env_cons_cp {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value jv : Expr .anon} {hint : ReducibilityHint}
    (h : checkDefnValFinal fuel pre ctx limit env cv value hint = .ok (ctx', limit', env', jv)) :
    env' = ⟨.defnInfo cv jv hint :: env.consts⟩ := by
  unfold checkDefnValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 value with
  | error _ => simp only [ha] at h; exact nomatch h
  | ok jv0 =>
    simp only [ha] at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 jv0 with
    | error _ => simp only [hi] at h; exact nomatch h
    | ok vtype =>
      simp only [hi] at h
      cases hd : isDefEqFinal fuel ctx 0 vtype cv.type with
      | error _ => simp only [hd] at h; exact nomatch h
      | ok ok =>
        simp only [hd] at h
        cases ok with
        | false => exact nomatch h
        | true =>
          dsimp only at h
          cases hsl : slotAdvance? ctx.trie limit (.defnInfo cv jv0 hint) with
          | none => simp only [hsl] at h; exact nomatch h
          | some lim' =>
            simp only [hsl] at h
            have ht := SilentM.ok.inj h
            have he := congrArg (fun p => p.2.2.1) ht
            have hj := congrArg (fun p => p.2.2.2) ht
            subst hj
            exact he.symm

private theorem checkThmValFinal_env_cons_cp {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value : Expr .anon}
    (h : checkThmValFinal fuel pre ctx limit env cv value = .ok (ctx', limit', env')) :
    ∃ jv, env' = ⟨.thmInfo cv jv :: env.consts⟩ := by
  unfold checkThmValFinal at h
  cases hi1 : inferFinal fuel ctx 0 cv.type with
  | error _ => simp only [hi1] at h; exact nomatch h
  | ok stype =>
    simp only [hi1] at h
    cases hs : ensureSortFinal fuel ctx 0 stype with
    | error _ => simp only [hs] at h; exact nomatch h
    | ok u =>
      simp only [hs] at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases ha : annotateFinal fuel ctx pre 0 value with
      | error _ => simp only [ha] at h; exact nomatch h
      | ok jv0 =>
        simp only [ha] at h
        split at h; · exact nomatch h
        cases hi2 : inferFinal fuel ctx 0 jv0 with
        | error _ => simp only [hi2] at h; exact nomatch h
        | ok vtype =>
          simp only [hi2] at h
          cases hd : isDefEqFinal fuel ctx 0 vtype cv.type with
          | error _ => simp only [hd] at h; exact nomatch h
          | ok ok =>
            simp only [hd] at h
            cases ok with
            | false => exact nomatch h
            | true =>
              dsimp only at h
              cases hsl : slotAdvance? ctx.trie limit (.thmInfo cv jv0) with
              | none => simp only [hsl] at h; exact nomatch h
              | some lim' =>
                simp only [hsl] at h
                have ht := SilentM.ok.inj h
                have he := congrArg (fun p => p.2.2) ht
                exact ⟨jv0, he.symm⟩

private theorem checkOpaqueValFinal_env_cons_cp {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value : Expr .anon}
    (h : checkOpaqueValFinal fuel pre ctx limit env cv value = .ok (ctx', limit', env')) :
    env' = ⟨.axiomInfo cv :: env.consts⟩ := by
  unfold checkOpaqueValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 value with
  | error _ => simp only [ha] at h; exact nomatch h
  | ok jv0 =>
    simp only [ha] at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 jv0 with
    | error _ => simp only [hi] at h; exact nomatch h
    | ok vtype =>
      simp only [hi] at h
      cases hd : isDefEqFinal fuel ctx 0 vtype cv.type with
      | error _ => simp only [hd] at h; exact nomatch h
      | ok ok =>
        simp only [hd] at h
        cases ok with
        | false => exact nomatch h
        | true =>
          dsimp only at h
          cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cv) with
          | none => simp only [hsl] at h; exact nomatch h
          | some lim' =>
            simp only [hsl] at h
            have ht := SilentM.ok.inj h
            have he := congrArg (fun p => p.2.2) ht
            exact he.symm

private theorem checkDeclTrieFinal_ne_env_of_defn_cp {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value : Expr .anon} {hint : ReducibilityHint}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.defnDecl cv value hint) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  dsimp only at h
  split at h; · exact nomatch h
  cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) with
  | true => rw [hct] at h; exact nomatch h
  | false =>
    rw [hct] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      cases hdv : checkDefnValFinal fuel pre ctx limit env cv' value hint with
      | error _ => simp only [hdv] at h; exact nomatch h
      | ok res2 =>
        obtain ⟨ctx2, limit2, env2, val2⟩ := res2
        simp only [hdv] at h
        have hcons := checkDefnValFinal_env_cons_cp hdv
        have heq : env' = env2 := by
          cases hno : keyListContainsFO natOpNames cv'.name with
          | true =>
            rw [hno] at h; simp only [↓reduceIte] at h
            cases hev : evidenceDefeqOkFO ev cv'.name with
            | false => rw [hev] at h; exact nomatch h
            | true =>
              rw [hev] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hg : (natOpGuardIdx ctx.trie limit2 cv'.name &&
                  allNatOpStoredOkIdx ctx.trie limit2 (natOpDepsFO cv'.name)) with
              | false => rw [hg] at h; exact nomatch h
              | true =>
                rw [hg] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                cases hr : allNatOpEqsResolveIdx ctx.trie limit
                    (substNatOpEqs cv'.name val2 (natOpEquationsFO 0 cv'.name)) with
                | false => rw [hr] at h; exact nomatch h
                | true =>
                  rw [hr] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hcert : certifyNatEqsFinal fuel ctx
                      (substNatOpEqs cv'.name val2 (natOpEquationsFO 0 cv'.name)) with
                  | error _ => simp only [hcert] at h; exact nomatch h
                  | ok okB =>
                    simp only [hcert] at h
                    cases okB with
                    | false => exact nomatch h
                    | true =>
                      dsimp only at h
                      cases hdm : keyListContainsFO natDivModNames cv'.name with
                      | true =>
                        rw [hdm] at h; simp only [↓reduceIte] at h
                        cases hdmc : checkDivModEvidenceFinal fuel pre ev ctx limit limit2 cv'.name val2 with
                        | error _ => simp only [hdmc] at h; exact nomatch h
                        | ok _ =>
                          simp only [hdmc] at h
                          exact (congrArg (fun p => p.2.2) (SilentM.ok.inj h)).symm
                      | false =>
                        rw [hdm] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                        exact (congrArg (fun p => p.2.2) (SilentM.ok.inj h)).symm
          | false =>
            rw [hno] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases hdm : keyListContainsFO natDivModNames cv'.name with
            | true =>
              rw [hdm] at h; simp only [↓reduceIte] at h
              cases hdmc : checkDivModEvidenceFinal fuel pre ev ctx limit limit2 cv'.name val2 with
              | error _ => simp only [hdmc] at h; exact nomatch h
              | ok _ =>
                simp only [hdmc] at h
                exact (congrArg (fun p => p.2.2) (SilentM.ok.inj h)).symm
            | false =>
              rw [hdm] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              exact (congrArg (fun p => p.2.2) (SilentM.ok.inj h)).symm
        rw [heq, hcons]
        exact env_cons_ne_self_cp _

private theorem checkDeclTrieFinal_ne_env_of_thm_cp {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value : Expr .anon}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.thmDecl cv value) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  dsimp only at h
  split at h; · exact nomatch h
  by_cases hct : (keyIsCompilerTrustFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
  · simp only [hct, ↓reduceIte] at h; exact nomatch h
  · simp only [hct] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      obtain ⟨_, hcons⟩ := checkThmValFinal_env_cons_cp h
      rw [hcons]
      exact env_cons_ne_self_cp _

private theorem checkDeclTrieFinal_ne_env_of_opaque_cp {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {value : Expr .anon}
    (hnotTrust : keyIsCompilerTrustOpaqueFO cv.name = false)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.opaqueDecl cv value) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  dsimp only at h
  split at h; · exact nomatch h
  simp only [hnotTrust, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hct : (keyIsCompilerTrustAxiomFO cv.name || (ctx.prim.any && keyIsEnabledPrimOpFO ctx.prim cv.name)) = true
  · simp only [hct, ↓reduceIte] at h; exact nomatch h
  · simp only [hct] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cv' =>
      simp only [hcv] at h
      have hcons := checkOpaqueValFinal_env_cons_cp h
      rw [hcons]
      exact env_cons_ne_self_cp _

private theorem checkDeclTrieFinal_ne_env_of_axiom_cp {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon}
    (hnotTrust : keyIsCompilerTrustAxiomFO cv.name = false)
    (hnotQuot : cv.name ≠ quotSoundName)
    (hnotSorry : cv.name ≠ sorryAxName)
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) (.axiomDecl cv) =
      .ok (ctx', limit', env')) :
    env' ≠ env := by
  unfold checkDeclTrieFinal at h
  dsimp only at h
  split at h; · exact nomatch h
  have hqF : keyEqFO cv.name quotSoundName = false := by
    rw [keyEqFO_eq, beq_eq_false_iff_ne]; exact hnotQuot
  simp only [hqF, hnotTrust, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hco : keyIsCompilerTrustOpaqueFO cv.name = true
  · simp only [hco, ↓reduceIte] at h; exact nomatch h
  · simp only [hco] at h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => simp only [hcv] at h; exact nomatch h
    | ok cvA =>
      simp only [hcv] at h
      have hnm : cvA.name = cv.name := checkConstantValFinal_name_cp hcv
      by_cases hstd : stdAxiomOkIdx ctx.trie limit cvA = true
      · simp only [hstd, ↓reduceIte] at h
        cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
        | none => simp only [hsl] at h; exact nomatch h
        | some lim' =>
          simp only [hsl] at h
          have ht := SilentM.ok.inj h
          have he := congrArg (fun p => p.2.2) ht
          dsimp only at he
          rw [← he]
          exact env_cons_ne_self_cp _
      · simp only [hstd] at h
        by_cases hpc : (keyEqFO cvA.name propextName || keyEqFO cvA.name choiceName) = true
        · simp only [hpc, ↓reduceIte] at h; exact nomatch h
        · simp only [hpc] at h
          have hsF : keyEqFO cvA.name sorryAxName = false := by
            rw [hnm, keyEqFO_eq, beq_eq_false_iff_ne]; exact hnotSorry
          simp only [hsF, Bool.false_eq_true, ↓reduceIte] at h
          exact nomatch h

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
      refine ⟨type', value', hcv.2.2.2.2.2.2.1, ?_⟩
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

private theorem list_append_cancel_right_pg {α : Type} {a b c : List α} (h : a ++ c = b ++ c) :
    a = b := by
  have hrev : c.reverse ++ a.reverse = c.reverse ++ b.reverse := by
    rw [← List.reverse_append, ← List.reverse_append, h]
  simpa only [List.reverse_reverse] using congrArg List.reverse (List.append_cancel_left hrev)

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
    (hM : EnvModelT V .verified X)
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
    EnvModelT V .verified X' ∧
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
      EnvExt.refl X, hM, hx, .refl, fun _ hm => nomatch hm⟩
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
    have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM).wf
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, _, hstep1⟩ :=
      checkDeclTrieFinal_step_rulesJNDIn hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hS1 : StoreInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hS
      · exact declRunJ_rulesJNDIn_preserves_storeInv hS hrun
    have hnop1 : NatOpGuardInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hnop
      · exact declRunJ_rulesJNDIn_preserves_natOpGuardInv hnop hrun
    have hcompat : TwinEnvCompat envLeaf X :=
      twinEnvCompat_of_leaf_invariants hS.wf hrc hnlm
    obtain ⟨X₁, hXX₁, hx₁, hM₁, hprimX₁, hrel₁⟩ :=
      partition_owned_step_envModelT_gluedPrim hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX
        hchk hx hcompat hfresh hfreshInd hfreshPt hM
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
    have hM1 : EnvModelT V .verified X1 := hEqX.symm ▸ hM₁
    have hx1 : EnvExtCoherent env1 X1 := hEqX.symm ▸ hx₁
    have hprimX1 : PrimEnableValidND ctx1.prim X1 := hp1.symm ▸ hEqX.symm ▸ hprimX₁
    have hlstep1 : LeafStepGluedPrim envLeaf X env1 X1 :=
      .owned hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX hchk
        hnlm hfresh hfreshInd hfreshPt hX1
    have hkept1 : DeclKeptIn env1 d :=
      checkDeclTrieFinal_keptIn_gluedPrim hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2,
      hS2, hrc2, hnop2, hprimX2, hXX1.trans hX12, hM2, hx2,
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
    have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM).wf
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, _, hstep1⟩ :=
      checkDeclTrieFinal_step_rulesJNDIn hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hS1 : StoreInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hS
      · exact declRunJ_rulesJNDIn_preserves_storeInv hS hrun
    have hnop1 : NatOpGuardInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hnop
      · exact declRunJ_rulesJNDIn_preserves_natOpGuardInv hnop hrun
    have hlstep1 : LeafStepGluedPrim envLeaf X env1 X :=
      .ownedIdemp hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX hchk hadded hcoh
    obtain ⟨hXX1, hM1, hx1⟩ := leafStepGluedPrim_envModelT hlstep1 hM hx
    have hprimX1 : PrimEnableValidND ctx1.prim X := hp1.symm ▸ hprimX
    have hkept1 : DeclKeptIn env1 d :=
      checkDeclTrieFinal_keptIn_gluedPrim hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2, hcaps2,
      hS2, hrc2, hnop2, hprimX2, hXX1.trans hX12, hM2, hx2,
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
def InterleavedLeafCoherentCompositional (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords)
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
    (hM : EnvModelT V .verified X)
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
    EnvModelT V .verified X' ∧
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
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, hprimX, EnvExt.refl X, hM, hx, .refl,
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
      henv1 ▸ storeInv_installIdempSpec_of_coherent hS (EnvModelT.storeInv hM) hx hbatch.coh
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
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
      hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hx2,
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
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hS1, hrc1, hnop1, hprimX1, hXX1, hM1, hx1, hsched1, hkept1⟩ :=
      checkDeclsTrieFinalLoop_leafSchedule_gluedPrim hdsGlue hinv hwfT hag hnlaLim1 hcaps
        hS hrc hnop hprimX hM hx hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
      hcaps2, hrc2, hfa2, hprimX2, hXX1.trans hX12, hM2, hx2, hsched1.trans hsched2, ?_⟩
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
    (hM0 : EnvModelT W .verified X₀)
    (hsched : PartitionScheduleFromGluedPrim n X₀ leafEnvs X) :
    EnvModelT W .verified X ∧
    (∀ j : Fin n, EnvExtCoherent (leafEnvs j) X) ∧
    Nonempty (Ix.Kernel.Model W X) ∧
    Ix.Kernel.Consistent X ∧
    (∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False) := by
  have hcore : EnvModelT W .verified X ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X := by
    induction hsched with
    | empty => exact ⟨hM0, fun _ => EnvExtCoherent.of_envExt (envExt_empty X₀)⟩
    | step _ hstep ih => exact partitionStepGluedPrim_envModelT hstep ih.1 ih.2
  obtain ⟨hM, hExt⟩ := hcore
  have hM' := hM
  obtain ⟨⟨mp, _⟩, _⟩ := hM'
  refine ⟨hM, hExt, ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩,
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
inductive ShardGluesFromCompositional (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords)
    (res : FinalEnv .anon × Env .anon) (X X' : Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (planned : List (ConstantInfo .anon))
      (hbuild : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk))
      (hplan : planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds = some planned)
      (hrun : runCertifiedKernelTrie preOk ev ds = some res)
      (hseeds : seedsStored rt blake3PureWords st res.1.trie seeds = true)
      (hglue : DeclsGlueFrom claimKernelFuel preOk ev (mkFinalEnv (mkFinalTrie planned) 0)
        0 Env.empty X ds X') :
      ShardGluesFromCompositional rt st seeds res X X'
  | compositional (allowNativePrims : Bool)
      (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep)
      (hplan : planInterleavedLoop rt blake3PureWords st
        (resolveEvEntries rt blake3PureWords st rt.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps))
      (hrun : runInterleavedWith allowNativePrims rt blake3PureWords st = some res)
      (hseeds : seedsStored rt blake3PureWords st res.1.trie seeds = true)
      (hglue : InterleavedStepsGlueCompositional
        (resolveEvEntries rt blake3PureWords st rt.evidence).1
        (mkFinalEnvWithPrim
          (match allowNativePrims with
           | true => primEnableForPlan (mkFinalTrie planned) steps
           | false => PrimEnable.none)
          (mkFinalTrie planned) 0)
        0 Env.empty X steps X') :
      ShardGluesFromCompositional rt st seeds res X X'

/-- Every legacy `ShardGluesFrom` weakens to `ShardGluesFromCompositional`. -/
theorem ShardGluesFrom.toCompositional {rt : WRoleTable} {st : LoadedEnv}
    {seeds : List DigestWords} {res : FinalEnv .anon × Env .anon} {X X' : Env .anon}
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
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {res : FinalEnv .anon × Env .anon} {X X' : Env .anon}
    (hM : EnvModelT V .verified X)
    (hPrimX : ∀ p : PrimEnable, PrimEnableValidND p X)
    (hGlue : ShardGluesFromCompositional rt st seeds res X X') :
    EnvExt X X' ∧
    EnvModelT V .verified X' ∧
    EnvExtCoherent res.2 X' ∧
    (∀ a ∈ seeds, SeedStoredInEnv rt blake3PureWords st X' a) ∧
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
          obtain ⟨ht', _, _, hag', _, _, _, _, _, hXX', hM', hx', hsched, hkept⟩ :=
            checkDeclsTrieFinalLoop_leafSchedule_gluedPrim hglue hinv hwfT hag0 hnlaEnd hcaps0
              StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
              (hPrimX PrimEnable.none) hM (EnvExtCoherent.of_envExt (envExt_empty X)) hl
          have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
            rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
          exact ⟨hXX', hM', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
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
        (resolveEvEntries rt blake3PureWords st rt.evidence).1
        (mkFinalEnvWithPrim p (mkFinalTrie planned) 0)
        0 Env.empty X steps X' := by
      cases allowNativePrims <;> exact hglue
    have hrun' : (match execInterleavedFinalLoop (resolveEvEntries rt blake3PureWords st rt.evidence).1
          (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps with
        | none => none
        | some (ctx', limit', env') =>
          match Nat.beq limit' planned.length with
          | true => some (ctx', env')
          | false => none) = some res := by
      cases allowNativePrims <;> exact hrun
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
        obtain ⟨ht', _, _, hag', _, _, _, _, hXX', hM', hx', hsched, hkept⟩ :=
          execInterleavedFinalLoop_leafSchedule_gluedPrim hglue' hinv hwfT hag0 hnlaEnd hcaps0
            StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
            (hPrimX p) hM (EnvExtCoherent.of_envExt (envExt_empty X)) hexec
        have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
          rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
        exact ⟨hXX', hM', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
          .compositional allowNativePrims planned steps hplan (fun ds effPre hs d hd => (hkept ds effPre hs d hd).2)⟩

/-- **`primValid`-free multi-shard execution-coupled chain (`ShardExecChainCompositional`)**:
inductively threads `ShardGluesFromCompositional` across `X₀ → X₁ → ... → X_fin` with ZERO
`AssumedBatchCoherent.primValid` on any shard leaf. Universe-free! -/
inductive ShardExecChainCompositional (rtB : WRoleTable) :
    Env .anon → List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon)) →
    Env .anon → Prop where
  | nil (X : Env .anon) : ShardExecChainCompositional rtB X [] X
  | cons {X X1 Xfin : Env .anon}
      {st : LoadedEnv} {seeds : List DigestWords} {res : FinalEnv .anon × Env .anon}
      {rest : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
      (hstep : ShardGluesFromCompositional rtB st seeds res X X1)
      (hrest : ShardExecChainCompositional rtB X1 rest Xfin) :
      ShardExecChainCompositional rtB X ((st, seeds, res) :: rest) Xfin

/-- Every legacy `ShardExecChain` weakens to `ShardExecChainCompositional`. -/
theorem ShardExecChain.toCompositional {rtB : WRoleTable} {X₀ Xfin : Env .anon}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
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
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (hM0 : EnvModelT V .verified X₀)
    (hPrimExt : ∀ X, EnvExt X₀ X → ∀ p : PrimEnable, PrimEnableValidND p X)
    (hChain : ShardExecChainCompositional rtB X₀ execs Xfin) :
    EnvExt X₀ Xfin ∧
    EnvModelT V .verified Xfin ∧
    PartitionScheduleFromGluedPrim execs.length X₀ (fun j => (execs[j.1]'j.2).2.2.2) Xfin ∧
    (∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin) ∧
    (∀ j : Fin execs.length, ∀ a ∈ (execs[j.1]'j.2).2.1,
      SeedStoredInEnv rtB blake3PureWords (execs[j.1]'j.2).1 Xfin a) ∧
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
  induction hChain with
  | nil X =>
    have hFun : (fun j : Fin ([] : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))).length =>
        (([] : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon)))[j.1]'j.2).2.2.2) =
        (fun _ => Env.empty) := by
      funext j; exact Fin.elim0 j
    rw [hFun]
    exact ⟨EnvExt.refl X, hM0, .empty, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | @cons X X1 Xfin st seeds res rest hstep hrest ih =>
    obtain ⟨hXX1, hM1, hx1, hSeeds1, hLeaf1, hKept1⟩ :=
      shardGluesFromCompositional_advance V hM0 (hPrimExt X (EnvExt.refl X)) hstep
    obtain ⟨hX1Fin, hMFin, hTailSched, hTailExt, hTailSeeds, hTailKept⟩ :=
      ih hM1 (fun Y hExt1 => hPrimExt Y (hXX1.trans hExt1))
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
    refine ⟨hXX1.trans hX1Fin, hMFin, hAllSched, ?_, ?_, ?_⟩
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
    (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))),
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
    (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))),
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
      PartitionScheduleFromGluedPrim shards.length resB.2 (fun j => (leafRess j).2) X_final ∧
      (∀ j : Fin shards.length, EnvExtCoherent (leafRess j).2 X_final) ∧
      (∀ s ∈ nonInertBindingAddrs rtB.bound, SeedStoredInEnv rtB blake3PureWords stB X_final s) ∧
      (∀ j : Fin shards.length,
        ShardPreparedAt rtB b (shards[j.1]'j.2) (leafSts j) (leafSeeds j) (leafRess j) ∧
        ∀ a ∈ leafSeeds j,
          SeedStoredInEnv rtB blake3PureWords (leafSts j) X_final a ∧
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
      obtain ⟨hMBV, _, _, hFindB⟩ := runCertifiedKernelTrie_envModelT_facts V hBindW.2.2.2.2.1
      obtain ⟨hExtB, hMFin, hSchedEx, hExtEx, hSeedsEx, hKeptEx⟩ :=
        shardExecChainCompositional_sound V hMBV hPrimExt hChain
      obtain ⟨bsB, hrBsB, _, hhBsB, hpBsB, hcBsB⟩ := loadRoleTableStore_bytes hPart.bindOk hBindW.1
      have hBindSeeds0 : ∀ s ∈ nonInertBindingAddrs rtB.bound,
          SeedStoredInEnv rtB blake3PureWords stB resB.2 s :=
        seedsStored_to_glued hFindB (EnvExtThmBlind.refl resB.2) hBindW.2.2.2.2.2.2
      have hUniv : ∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final) := by
        intro W _
        have hMBW : EnvModelT W .verified resB.2 :=
          (runCertifiedKernelTrie_envModelT_facts W hBindW.2.2.2.2.1).1
        exact (partitionScheduleFromGluedPrim_envModelT W hMBW hSchedEx).2.2.1
      obtain ⟨_, _, _, hCons, hNoEmpty⟩ := partitionScheduleFromGluedPrim_envModelT V hMBV hSchedEx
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
            cases hok : (loadAssumptionTreeStore (shards[0]'hpos).params.index (digestWordsOfAddress root)).ok with
            | false => rw [hok] at hSm0; exact nomatch hSm0
            | true =>
              rw [hok] at hSm0; dsimp only at hSm0
              cases hlv : (loadAssumptionTreeStore (shards[0]'hpos).params.index (digestWordsOfAddress root)).leaves with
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
          exact SeedStoredInEnv.not_empty rtB blake3PureWords (execs[0]'(hLen ▸ hpos)).1 a0 hst0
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
      addressBlake3_eq_of_blake3PureWords_eq hbSize hHashBsB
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
              (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))),
              shards.map (fun s => (s.claimBytes, s.claim)) =
                subE.map (fun e => (e.claimBytes, e.claim)) ∧
              (∀ s ∈ shards,
                ParamsByteListOk s.params ∧
                Ix.Claim.de s.claimBytes = .ok s.claim ∧
                ShardClaimInScope b s.claim ∧
                let d := digestWordsOfAddress (Address.blake3Pure s.claimBytes)
                IxCCAiur.IxVM.verify s.params d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) ∧
              List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs ∧
              List.Forall₂ (fun _ s =>
                ∀ a raw, s.params.index.readConst a = some raw → byteArrayOfByteList raw ∈ hashed)
                subE shards ∧
              List.Forall₂ (fun e ex =>
                ∀ s ∈ e.seeds, s.hash.size = 32 ∧ digestWordsOfAddress s ∈ ex.2.1)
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
          hToParams e.claimDigest e.claimBytes e.claim blobs rfl hVerdictK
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
        rcases verifyShard_unpack_runHashed (hashed := hashed) (refs := refs) (s := sLeafK)
            hokK (hBlobsSub _ hClaimInK) hRefKMem hDeK hScopeK hVerK with
          hCol | ⟨rtK, stK, seedsK, resK, hPrepK⟩
        · exact Or.inl hCol
        · obtain ⟨bsK, hrBsK, hokBsK, hHashBsK, hParseBsK, _⟩ :=
            loadRoleTableStore_bytes hokK hPrepK.1
          have hAddrK : Address.blake3Pure (byteArrayOfByteList bsK) = b :=
            addressBlake3_eq_of_blake3PureWords_eq hbSize hHashBsK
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
                · exact ⟨hokK, hDeK, hScopeK, hVerK⟩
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
      have hMBV0 : EnvModelT V0 .verified resB.2 :=
        (runCertifiedKernelTrie_envModelT_facts V0 hBindW.2.2.2.2.1).1
      obtain ⟨_, _, hSchedEx, _, hSeedsEx, _⟩ :=
        shardExecChainCompositional_sound V0 hMBV0 hPrimExt hChain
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
          (fun raw hrc => hConstK (digestWordsOfAddress s) raw hrc)
          (fun raw c ms hrc hde hc =>
            hCidx (entries[k]'hkE) (shards[k]'hkSh).params s raw c ms
              (List.getElem_mem hkE) hokK hVerK hrc hde hc)
          (hSeedsEx ⟨k, hkEx⟩ (digestWordsOfAddress s) hAlignK.2)
      · intro W _
        exact (partitionScheduleFromGluedPrim_envModelT W
          (runCertifiedKernelTrie_envModelT_facts W hBindW.2.2.2.2.1).1 hSchedEx).2.2.1

/-- **Concrete `VSet.{u}` Specialization of `compiledPartitionCoherence_compositional_of_partitionGlue`**:
eliminates both `AssumedBatchCoherent.primValid` AND the abstract `SetTheory V0` parameter via
`Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ`. -/
theorem compiledPartitionCoherence_compositional_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{v})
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
                wSingletonToDeclPreWith rtB (leafSts j).modelKeys a lc.c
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
  -- Enclosing `X = ⟨[witnessCi1]⟩` satisfies `EnvModelT W .verified` and `PrimEnableValidND primEnableAll`
  have hM1 : EnvModelT W .verified ⟨[witnessCi1]⟩ := by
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
    exact (checkDeclsTrieFinalLoop_leafSchedule_gluedPrim hDecls1
      (mkFinalTrie_inv [witnessCi1]) (mkFinalTrie_wf [witnessCi1]) hag1_0
      (NoLateAux.of_bound (fun _ _ _ hf => mkFinalTrie_bound [witnessCi1] hf))
      (FinalCapsMatch.mkFinalEnvWithPrim (prim := PrimEnable.none) hag1_0)
      StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
      (PrimEnableValidND.none Env.empty) (EnvModelT.empty (V := W))
      (EnvExtCoherent.refl Env.empty) hloop1).2.2.2.2.2.2.2.2.2.2.1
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
  obtain ⟨_, hp2, _, _, _, _, _, hPrimX2, _, hM2, _, _, _⟩ :=
    execInterleavedFinalLoop_leafSchedule_gluedPrim hStepsGlue
      (mkFinalTrie_inv planned) (mkFinalTrie_wf planned) hag0
      (NoLateAux.of_bound (fun _ _ _ hf => mkFinalTrie_bound planned hf))
      (FinalCapsMatch.mkFinalEnvWithPrim (prim := primEnableAll) hag0)
      StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty
      hPrimX1 hM1 (EnvExtCoherent.of_envExt (envExt_empty ⟨[witnessCi1]⟩)) hexec
  rw [hp2] at hPrimX2
  have hCons2 : Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ := by
    obtain ⟨⟨mp, _⟩, _⟩ := hM2
    exact fun c hc hty => no_constant_of_False mp c hc hty
  exact ⟨hStepsGlue, hexec, hM2, hPrimX2, hCons2⟩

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
      SeedStoredInEnv default blake3PureWords witnessStDefn ⟨[witnessCi4, witnessCi1]⟩ witnessAddr1 ∧
      SeedStoredInEnv default blake3PureWords witnessStAssumedAndOwned ⟨[witnessCi4, witnessCi1]⟩ witnessAddr4 := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨res1, res2, hChain, hM, hCons, hS1, hS2⟩ :=
    partitionGluesChain_inhabited_two_shard Ix.Kernel.VSet.{u}
  exact ⟨res1, res2, hChain.toCompositional, hM, hCons, hS1, hS2⟩

end CompositionalGluedPrim

/-! ### 7.6 Axiom Hygiene Fences for Section 7 (`#guard_msgs in #print axioms`) -/

/-- info: 'IxCCAiur.IxVM.PartitionGlue.checkDeclTrieFinal_keptIn_gluedPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checkDeclTrieFinal_keptIn_gluedPrim

/-- info: 'IxCCAiur.IxVM.PartitionGlue.checkDeclsTrieFinalLoop_leafSchedule_gluedPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checkDeclsTrieFinalLoop_leafSchedule_gluedPrim

/-- info: 'IxCCAiur.IxVM.PartitionGlue.execInterleavedFinalLoop_leafSchedule_gluedPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms execInterleavedFinalLoop_leafSchedule_gluedPrim

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionScheduleFromGluedPrim_envModelT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionScheduleFromGluedPrim_envModelT

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionScheduleFromGluedPrim_const_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionScheduleFromGluedPrim_const_origin

/-- info: 'IxCCAiur.IxVM.PartitionGlue.shardGluesFromCompositional_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shardGluesFromCompositional_advance

/-- info: 'IxCCAiur.IxVM.PartitionGlue.shardExecChainCompositional_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shardExecChainCompositional_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_compositional_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_compositional_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_compositional_no_assumed_only_const_in_glued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_compositional_no_assumed_only_const_in_glued

/-- info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_compositional_of_partitionGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compiledPartitionCoherence_compositional_of_partitionGlue

/-- info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_compositional_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compiledPartitionCoherence_compositional_VSet

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_compositional_VSet_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_compositional_VSet_no_False

/-- info: 'IxCCAiur.IxVM.PartitionGlue.assumedBatchCoherentGlued_strictly_weaker_than_assumedBatchCoherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assumedBatchCoherentGlued_strictly_weaker_than_assumedBatchCoherent

/-- info: 'IxCCAiur.IxVM.PartitionGlue.execInterleavedFinalLoop_compositional_primAll_no_leaf_primValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms execInterleavedFinalLoop_compositional_primAll_no_leaf_primValid

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionGluesChainCompositional_inhabited_two_shard_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionGluesChainCompositional_inhabited_two_shard_VSet

/-- info: 'IxCCAiur.IxVM.PartitionGlue.interleavedStepsGlue_toCompositional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms interleavedStepsGlue_toCompositional

/-- info: 'IxCCAiur.IxVM.PartitionGlue.LeafScheduleGluedPrim.liftToPartitionFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeafScheduleGluedPrim.liftToPartitionFrom

/-- info: 'IxCCAiur.IxVM.PartitionGlue.ShardGluesFrom.toCompositional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ShardGluesFrom.toCompositional

/-- info: 'IxCCAiur.IxVM.PartitionGlue.ShardExecChain.toCompositional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ShardExecChain.toCompositional

/-- info: 'IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent.toCompositional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PartitionOrderedCoherent.toCompositional

/-- info: 'IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherentCompositional.toExplicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PartitionOrderedCoherentCompositional.toExplicit


/-! ## Section 8: Wave 18 Move 1 — `VerifiedPartition → Glued Soundness & Coherent Partition Discharge`

Eliminates ALL FOUR remaining external/legacy bottlenecks of pre-Wave-18 sharded gluing:
1. **`AssumedBatchCoherent.primValid` eliminated:** native primitive validity is checked ONLY on
   the enclosing glued environment `X` (discharged automatically from `BindingLeafWitness`).
2. **`NoLateModel` eliminated for all `IxCCAiur.IxVM` declarations (`NonTwinDecl`):** every
   `.indDecl block nP` emitted by `convertMutsIndBlock` / `buildOwnedDeclsAt` / `buildDeclsFromLoaded`
   / `planInterleavedLoop` carries an `.indInfo` member (`NonTwinDecl`), ruling out the standalone
   twin-recursor route `DeclRecTwinRunJ` and weakening across `EnvExtCoherent` with ZERO `NoLateModel`!
3. **Validator `3`/`10` assumed-`Nat`-op `NatOpGuardInv` eliminated (`*_natOpt`):** using Stage 1
   `IxCK`'s `advanceAssumedListFinal_disables_natOps` and `checkDeclTrieFinal_step_rulesJNDIn_natOpt`,
   `ctx.natOps = true → NatOpGuardInv envLeaf` is preserved across every step with ZERO `natOpGuard`
   obligation whenever `ctx.prim.natAssumed = false` (validators `3`/`10`).
4. **Non-`Prop` structure `ProjTable.guards` coherence (F44 Gap 1):** `EnvExtCoherent` +
   `ConstCoherent` + `k2c_projInfo_nonProp_guards_coherent` allow assumed non-`Prop` structures
   (such as `Prod`) carrying dummy `[.zero, ...]` guards to cohere cleanly with owned `ProjTable`s.

Provides:
- `LeafStepMove1` / `LeafScheduleMove1` / `PartitionStepMove1` / `PartitionScheduleFromMove1`
  (strictly generalizing `LeafStepGluedPrim` / `PartitionScheduleFromGluedPrim`);
- `addedSlice`, `AssumedBatchCoherentMove1`, `OwnedDeclFreshMove1`, `DeclsMove1Covered`,
  `StepsMove1Covered`, `ShardMove1Step`, `PartitionMove1DAG`, and `PartitionMove1Closed`;
- Headline Move 1 theorems (`gluePartition_move1_sound`, `gluePartition_move1_no_assumed_only_const_in_glued`,
  `compiledPartitionCoherence_move1_of_partitionGlue`, `compiledPartitionCoherence_move1_VSet`,
  `gluePartition_move1_VSet_no_False`) directly discharging `CompiledPartitionCoherence` and `VSet.{u}`
  `no-False` from `VerifiedPartition` + `PartitionMove1Closed` (eliminating `PartitionOrderedCoherent`
  as an external assumption!);
- Constructive positive controls (`move1_prod_nonProp_coherence_witness`,
  `move1_validator3_assumed_natAdd_no_natOpGuard`, `partitionMove1_two_shard_VSet_witness`);
- Strict `#guard_msgs in #print axioms` fences `⊆ [propext, Classical.choice, Quot.sound]`. -/

section Move1PartitionDischarge

universe v

/-! ### 8.1 `NonTwinDecl`, `natOps` Preservation, & `NoLateModel`-Free / `NatOpt` Glued Steps -/

/-- A declaration is non-twin iff any non-basis `.indDecl block nP` contains at least one
`.indInfo` member (ruling out `DeclRecTwinRunJ`, where every member of `block` is a `.recInfo`).
Every declaration emitted by `IxCCAiur.IxVM` satisfies `NonTwinDecl` unconditionally. -/
def NonTwinDecl : Declaration .anon → Prop
  | .indDecl block _ => basisPinHit block ≠ none ∨ ∃ cv caps, ConstantInfo.indInfo cv caps ∈ block
  | _ => True

private theorem listAppendConstInfo_eq_append :
    ∀ (a b : List (ConstantInfo .anon)), listAppendConstInfo a b = a ++ b
  | [], _ => rfl
  | x :: xs, b => by
    unfold listAppendConstInfo
    rw [listAppendConstInfo_eq_append xs b, List.cons_append]

private theorem wSingletonToDeclPreWith_nonTwin {rt : WRoleTable} {mk : AddrModelTrie}
    {addr : DigestWords} {c : WConstant} {hint : ReducibilityHint} {blobs : BlobTrie}
    {d : Declaration .anon} {p : Bool}
    (h : wSingletonToDeclPreWith rt mk addr c hint blobs = some (d, p)) :
    NonTwinDecl d := by
  unfold wSingletonToDeclPreWith at h
  dsimp only at h
  cases hinfo : c.info with
  | defn wd =>
    rw [hinfo] at h; dsimp only at h
    split at h; · exact nomatch h
    cases hk : wd.kind with
    | defn =>
      rw [hk] at h; dsimp only at h
      cases hs : wd.safety with
      | safe =>
        rw [hs] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases h; trivial
      | unsaf | part => rw [hs] at h; exact nomatch h
    | thm =>
      rw [hk] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases h; trivial
    | opaq =>
      rw [hk] at h; dsimp only at h
      split at h; · exact nomatch h
      cases hs : wd.safety with
      | unsaf => rw [hs] at h; exact nomatch h
      | safe | part =>
        rw [hs] at h; dsimp only at h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases h; trivial
  | axio wa =>
    rw [hinfo] at h; dsimp only at h
    split at h; · exact nomatch h
    cases hu : wa.isUnsafe with
    | true => rw [hu] at h; exact nomatch h
    | false =>
      rw [hu] at h; dsimp only at h
      split at h
      · exact nomatch h
      · cases h; trivial
      · cases h; trivial
  | quot _ =>
    rw [hinfo] at h; dsimp only at h
    split at h; · exact nomatch h
    split at h
    · exact nomatch h
    · cases h; trivial
    · cases h; trivial
  | recr _ | muts _ | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
    rw [hinfo] at h; exact nomatch h

private theorem convertMutsIndBlock_collectInds_nonEmpty
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (blockAddr : DigestWords)
    (ctx : ConvCtx) (shareTree : IdxExprTree) :
    ∀ (idx0 : Nat) (ms' : List WMutConst)
      (indInfos ctorInfos : List (ConstantInfo .anon)) (ctorKeys : List (Key .anon))
      (numParams indIndices indLvls : Nat) (firstIndAddr : DigestWords),
      mutsHasIndc ms' = true →
      convertMutsIndBlock.collectInds rt hashWordsFn blockAddr ctx shareTree idx0 ms' =
        some (indInfos, ctorInfos, ctorKeys, numParams, indIndices, indLvls, firstIndAddr) →
      ∃ cv caps restInds, indInfos = ConstantInfo.indInfo cv caps :: restInds
  | _, [], _, _, _, _, _, _, _, hm, _ => nomatch hm
  | idx0, .indc ind :: rest, indInfos, ctorInfos, ctorKeys, numParams, indIndices, indLvls, firstIndAddr, _, hci => by
    unfold convertMutsIndBlock.collectInds at hci; dsimp only at hci
    split at hci; · exact nomatch hci
    split at hci; · exact nomatch hci
    split at hci; · exact nomatch hci
    cases hci; exact ⟨_, _, _, rfl⟩
  | idx0, .recr _ :: rest, indInfos, ctorInfos, ctorKeys, numParams, indIndices, indLvls, firstIndAddr, hm, hci => by
    unfold convertMutsIndBlock.collectInds at hci
    unfold mutsHasIndc at hm
    exact convertMutsIndBlock_collectInds_nonEmpty rt hashWordsFn blockAddr ctx shareTree
      (Nat.succ idx0) rest indInfos ctorInfos ctorKeys numParams indIndices indLvls firstIndAddr hm hci
  | _, .defn _ :: _, _, _, _, _, _, _, _, _, hci => by
    unfold convertMutsIndBlock.collectInds at hci; exact nomatch hci

theorem convertMutsIndBlock_nonTwin {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {trieOpt : Option (FinalTrie .anon)} {blockAddr : DigestWords}
    {c : WConstant} {ms : List WMutConst} {natOps : Bool} {d : Declaration .anon}
    (hm : mutsHasIndc ms = true)
    (h : convertMutsIndBlock rt hashWordsFn st trieOpt blockAddr c ms natOps = some d) :
    NonTwinDecl d := by
  unfold convertMutsIndBlock at h
  cases hnd : wMutConstsNoDefn ms with
  | false => rw [hnd] at h; exact nomatch h
  | true =>
    rw [hnd] at h; dsimp only at h
    split at h; · exact nomatch h
    rename_i indInfos ctorInfos ctorKeys numParams indIndices indLvls firstIndAddr hci
    have hIndNonEmpty := convertMutsIndBlock_collectInds_nonEmpty rt hashWordsFn blockAddr _ _
      0 ms indInfos ctorInfos ctorKeys numParams indIndices indLvls firstIndAddr hm hci
    obtain ⟨cv, caps, restInds, hIndEq⟩ := hIndNonEmpty
    have hMemInd : ∀ tail : List (ConstantInfo .anon),
        ConstantInfo.indInfo cv caps ∈ listAppendConstInfo indInfos tail := fun tail => by
      rw [listAppendConstInfo_eq_append, hIndEq]
      exact List.mem_cons_self
    cases hmr : addrDigestLookup st.modelRecBlocks blockAddr with
    | some recBlock =>
      rw [hmr] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases h
      exact Or.inr ⟨cv, caps, hMemInd _⟩
    | none =>
      rw [hmr] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h
      · split at h
        · cases h; exact Or.inr ⟨cv, caps, hMemInd _⟩
        · exact nomatch h
      · cases h; exact Or.inr ⟨cv, caps, hMemInd _⟩

private theorem convertMutsDefnBlock_go_nonTwin
    (rt : WRoleTable) (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv)
    (blockAddr : DigestWords) (rctx : RootConvCtx) :
    ∀ (idx0 ro0 : Nat) (ms' : List WMutConst) (ds : List (Declaration .anon)) (p : Bool),
      convertMutsDefnBlock.go rt hashWordsFn st blockAddr rctx idx0 ro0 ms' = some (ds, p) →
      ∀ d ∈ ds, NonTwinDecl d
  | _, _, [], _, _, h => by
    unfold convertMutsDefnBlock.go at h; cases h; intro _ hm; exact nomatch hm
  | idx0, ro0, .defn wd :: rest, ds, p, h => by
    unfold convertMutsDefnBlock.go at h; dsimp only at h
    split at h; · exact nomatch h
    rename_i decl p1 hdOpt
    split at h; · exact nomatch h
    rename_i restDs pRest hrest
    cases h
    have hdNT : NonTwinDecl decl := by
      split at hdOpt; · exact nomatch hdOpt
      split at hdOpt; · exact nomatch hdOpt
      cases hdk : wd.kind with
      | defn =>
        rw [hdk] at hdOpt; dsimp only at hdOpt
        cases hds : wd.safety with
        | safe =>
          rw [hds] at hdOpt; dsimp only at hdOpt
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hdOpt.symm); trivial
        | unsaf | part => rw [hds] at hdOpt; exact nomatch hdOpt
      | thm =>
        rw [hdk] at hdOpt; dsimp only at hdOpt
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hdOpt.symm); trivial
      | opaq =>
        rw [hdk] at hdOpt; dsimp only at hdOpt
        cases hds : wd.safety with
        | unsaf => rw [hds] at hdOpt; exact nomatch hdOpt
        | safe | part =>
          rw [hds] at hdOpt; dsimp only at hdOpt
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hdOpt.symm); trivial
    intro d hm
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact hdNT
    · exact convertMutsDefnBlock_go_nonTwin rt hashWordsFn st blockAddr rctx
        (Nat.succ idx0) (Nat.add ro0 2) rest restDs pRest hrest d hmem
  | _, _, .indc _ :: _, _, _, h => by unfold convertMutsDefnBlock.go at h; exact nomatch h
  | _, _, .recr _ :: _, _, _, h => by unfold convertMutsDefnBlock.go at h; exact nomatch h

private theorem convertMutsDefnBlock_nonTwin {rt : WRoleTable}
    {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv} {blockAddr : DigestWords}
    {c : WConstant} {ms : List WMutConst} {ds : List (Declaration .anon)} {p : Bool}
    (h : convertMutsDefnBlock rt hashWordsFn st blockAddr c ms = some (ds, p)) :
    ∀ d ∈ ds, NonTwinDecl d := by
  unfold convertMutsDefnBlock at h; dsimp only at h
  exact convertMutsDefnBlock_go_nonTwin rt hashWordsFn st blockAddr _ 0 0 ms ds p h

private theorem rewriteMutsDefnDecls_nonTwin {rt : WRoleTable}
    {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv} {trie : FinalTrie .anon}
    {c : WConstant} {natOps : Bool} :
    ∀ (ms : List WMutConst) (ds : List (Declaration .anon)) (pre needPU : Bool),
      (∀ d ∈ ds, NonTwinDecl d) →
      ∀ d ∈ (rewriteMutsDefnDecls rt hashWordsFn st trie c ms ds pre needPU natOps).1,
        NonTwinDecl d
  | [], ds, _, _, hnt => hnt
  | _ :: _, [], _, _, _ => fun _ hm => nomatch hm
  | m :: msRest, d0 :: dsRest, pre, needPU, hnt => by
    have h0 : NonTwinDecl d0 := hnt d0 List.mem_cons_self
    have hRest := rewriteMutsDefnDecls_nonTwin (rt := rt) (hashWordsFn := hashWordsFn)
      (st := st) (trie := trie) (c := c) (natOps := natOps) msRest dsRest pre needPU
      (fun d hd => hnt d (List.mem_cons_of_mem _ hd))
    unfold rewriteMutsDefnDecls
    cases m with
    | defn wd =>
      cases d0 with
      | defnDecl cv valE hint =>
        dsimp only
        cases tryProjRewriteDefn rt hashWordsFn st trie c wd cv valE natOps with
        | some valR =>
          intro d hm
          rcases List.mem_cons.mp hm with rfl | hmem
          · trivial
          · exact hRest d hmem
        | none =>
          intro d hm
          rcases List.mem_cons.mp hm with rfl | hmem
          · trivial
          · exact hRest d hmem
      | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | basisDecl _ | indDecl _ _ | quotDecl _ _ =>
        intro d hm
        rcases List.mem_cons.mp hm with rfl | hmem
        · exact h0
        · exact hRest d hmem
    | indc _ | recr _ =>
      intro d hm
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact h0
      · exact hRest d hmem

theorem buildOwnedDeclsAt_nonTwin {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {emitted emitted' : AddrNatTrie} {addr : DigestWords}
    {planTrie : FinalTrie .anon} {natOps : Bool}
    {ds : List (Declaration .anon)} {preOk : Bool}
    (h : buildOwnedDeclsAt rt hashWordsFn st emitted addr planTrie natOps = some (emitted', ds, preOk)) :
    ∀ d ∈ ds, NonTwinDecl d := by
  unfold buildOwnedDeclsAt at h
  cases hlk : constTrieLookup st.consts addr with
  | none => rw [hlk] at h; exact nomatch h
  | some lc =>
    rw [hlk] at h; dsimp only at h
    cases hinfo : lc.c.info with
    | defn wd =>
      rw [hinfo] at h; dsimp only at h
      cases hw : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
      | none => rw [hw] at h; exact nomatch h
      | some res =>
        obtain ⟨d0, p0⟩ := res
        rw [hw] at h; dsimp only at h
        have hd0 := wSingletonToDeclPreWith_nonTwin hw
        cases d0 with
        | defnDecl cv valE hint =>
          dsimp only at h
          cases hrw : tryProjRewriteDefn rt hashWordsFn st planTrie lc.c wd cv valE natOps with
          | some valR =>
            rw [hrw] at h; dsimp only at h
            cases hpu : (indexedFind? planTrie 0 punitName).isNone with
            | true =>
              rw [hpu] at h; dsimp only at h
              have hds : ds = [.basisDecl .punitK, .defnDecl cv valR hint] :=
                (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
              rw [hds]; intro d hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl <;> trivial
            | false =>
              rw [hpu] at h; dsimp only at h
              have hds : ds = [.defnDecl cv valR hint] :=
                (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
              rw [hds]; intro d hm
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              subst hm; trivial
          | none =>
            rw [hrw] at h; dsimp only at h
            have hds : ds = [.defnDecl cv valE hint] :=
              (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
            rw [hds]; intro d hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            subst hm; trivial
        | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | basisDecl _ | indDecl _ _ | quotDecl _ _ =>
          have hds : ds = [_] := (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
          rw [hds]; intro d hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          subst hm; exact hd0
    | axio _ | quot _ =>
      rw [hinfo] at h; dsimp only at h
      cases hw : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
      | none => rw [hw] at h; exact nomatch h
      | some res =>
        rw [hw] at h
        have hds : ds = [res.1] := (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
        rw [hds]; intro d hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        subst hm; exact wSingletonToDeclPreWith_nonTwin hw
    | recr r =>
      rw [hinfo] at h; dsimp only at h
      cases hmi : majorIndInfo rt hashWordsFn st lc.c r with
      | none => rw [hmi] at h; exact nomatch h
      | some mInfo =>
        rw [hmi] at h; dsimp only at h
        cases hasm : addrSetContains st.assumedSet mInfo.blockAddr with
        | false =>
          rw [hasm] at h; dsimp only at h
          have hds : ds = [] := (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
          rw [hds]; intro _ hm; exact nomatch hm
        | true =>
          rw [hasm] at h; dsimp only at h
          cases hpr : blockPromotedToOwned hashWordsFn st mInfo.blockAddr with
          | true =>
            rw [hpr] at h; dsimp only at h
            have hds : ds = [] := (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
            rw [hds]; intro _ hm; exact nomatch hm
          | false => rw [hpr] at h; exact nomatch h
    | cPrj _ _ b | rPrj _ b | iPrj _ b | dPrj _ b =>
      rw [hinfo] at h; dsimp only at h
      cases hbl : constTrieLookup st.consts b with
      | none => rw [hbl] at h; exact nomatch h
      | some blkLC =>
        rw [hbl] at h; dsimp only at h
        cases hu : wConstIsUnsafe blkLC.c with
        | true => rw [hu] at h; exact nomatch h
        | false =>
          rw [hu] at h; dsimp only at h
          cases hasm : addrSetContains st.assumedSet b with
          | false =>
            rw [hasm] at h; dsimp only at h
            have hds : ds = [] := (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
            rw [hds]; intro _ hm; exact nomatch hm
          | true =>
            rw [hasm] at h; dsimp only at h
            cases hpr : blockPromotedToOwned hashWordsFn st b with
            | true =>
              rw [hpr] at h; dsimp only at h
              have hds : ds = [] := (congrArg (fun x => x.2.1) (Option.some.inj h)).symm
              rw [hds]; intro _ hm; exact nomatch hm
            | false => rw [hpr] at h; exact nomatch h
    | muts ms =>
      rw [hinfo] at h; dsimp only at h
      cases haem : addrSetContains emitted addr with
      | true => rw [haem] at h; cases h; intro _ hm; exact nomatch hm
      | false =>
        rw [haem] at h; dsimp only at h
        cases hi : mutsHasIndc ms with
        | true =>
          rw [hi] at h; dsimp only at h
          cases hu : wConstIsUnsafe lc.c with
          | true => rw [hu] at h; exact nomatch h
          | false =>
            rw [hu] at h; dsimp only at h
            cases hnd : (!wMutConstsNoDefn ms) with
            | true => rw [hnd] at h; exact nomatch h
            | false =>
              rw [hnd] at h; simp only [Bool.false_eq_true, ite_false] at h
              split at h
              · split at h
                · cases h; intro _ hm; exact nomatch hm
                · exact nomatch h
              · cases hcm : convertMutsIndBlock rt hashWordsFn st (some planTrie) addr lc.c ms natOps with
                | none => rw [hcm] at h; exact nomatch h
                | some dInd =>
                  rw [hcm] at h; dsimp only at h
                  have hdsEq : ds = [dInd] := by
                    split at h
                    · cases h; rfl
                    · split at h
                      · cases h; rfl
                      · exact nomatch h
                  subst hdsEq
                  intro d hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  subst hm; exact convertMutsIndBlock_nonTwin hi hcm
        | false =>
          rw [hi] at h; dsimp only at h
          cases har : mutsAllRecr ms with
          | true =>
            rw [har] at h; dsimp only at h
            split at h
            · cases h; intro _ hm; exact nomatch hm
            · exact nomatch h
          | false =>
            rw [har] at h; dsimp only at h
            cases hcd : convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
            | none => rw [hcd] at h; exact nomatch h
            | some res =>
              rw [hcd] at h; dsimp only at h
              have hrw := rewriteMutsDefnDecls_nonTwin (rt := rt) (hashWordsFn := hashWordsFn)
                (st := st) (trie := planTrie) (c := lc.c) (natOps := natOps)
                ms res.1 res.2 false (convertMutsDefnBlock_nonTwin hcd)
              split at h
              · cases h; intro d hm
                rcases List.mem_cons.mp hm with rfl | hmem
                · trivial
                · exact hrw d hmem
              · cases h; exact hrw

private theorem listRevPrependDecl_mem_iff (xs acc : List (Declaration .anon)) (d : Declaration .anon) :
    d ∈ listRevPrependDecl xs acc ↔ d ∈ xs ∨ d ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listRevPrependDecl]
  | cons x rest ih =>
    unfold listRevPrependDecl
    rw [ih (x :: acc)]
    simp only [List.mem_cons]
    tauto

private theorem listReverseDecl_mem_iff (xs : List (Declaration .anon)) (d : Declaration .anon) :
    d ∈ listReverseDecl xs ↔ d ∈ xs := by
  unfold listReverseDecl
  rw [listRevPrependDecl_mem_iff]
  simp

private theorem buildDeclsFromLoaded_buildList_nonTwin (rt : WRoleTable)
    (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) :
    ∀ (xs : List DigestWords) (em : AddrNatTrie) (revDs : List (Declaration .anon))
      (pre0 pu0 : Bool) (seen : KeyTrie .anon Bool)
      {ds : List (Declaration .anon)} {preOut : Bool},
      (∀ d ∈ revDs, NonTwinDecl d) →
      buildDeclsFromLoaded.buildList rt hashWordsFn st em revDs pre0 pu0 seen xs = some (ds, preOut) →
      ∀ d ∈ ds, NonTwinDecl d
  | [], _, revDs, _, _, _, _, _, hrev, h => by
    unfold buildDeclsFromLoaded.buildList at h; cases h
    intro d hd; exact hrev d ((listReverseDecl_mem_iff revDs d).mp hd)
  | addr :: rest, em, revDs, pre0, pu0, seen, _, _, hrev, h => by
    unfold buildDeclsFromLoaded.buildList at h
    cases hasm : addrSetContains st.assumedSet addr with
    | true => rw [hasm] at h; exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em revDs pre0 pu0 seen hrev h
    | false =>
      rw [hasm] at h; dsimp only at h
      cases hlk : constTrieLookup st.consts addr with
      | none => rw [hlk] at h; exact nomatch h
      | some lc =>
        rw [hlk] at h; dsimp only at h
        cases hinfo : lc.c.info with
        | defn wd =>
          rw [hinfo] at h; dsimp only at h
          cases hw : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hw] at h; exact nomatch h
          | some res =>
            obtain ⟨d0, p0⟩ := res
            rw [hw] at h; dsimp only at h
            have hd0 := wSingletonToDeclPreWith_nonTwin hw
            have hcons : ∀ d ∈ d0 :: revDs, NonTwinDecl d := fun d hm =>
              (List.mem_cons.mp hm).elim (fun he => he ▸ hd0) (hrev d)
            cases hmp : isModeledProjDefn st lc.c wd with
            | false =>
              rw [hmp] at h; dsimp only at h
              exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em _ _ _ _ hcons h
            | true =>
              rw [hmp] at h; dsimp only at h
              cases d0 with
              | defnDecl cv valE hint =>
                dsimp only at h
                cases hpl : planDeclsFinalLoop false
                    { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } (listReverseDecl revDs) with
                | none => rw [hpl] at h; exact nomatch h
                | some acc =>
                  rw [hpl] at h; dsimp only at h
                  cases hrw : tryProjRewriteDefn rt hashWordsFn st acc.trie lc.c wd cv valE with
                  | none =>
                    rw [hrw] at h; dsimp only at h
                    exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em _ _ _ _ hcons h
                  | some valR =>
                    rw [hrw] at h; dsimp only at h
                    cases hpu : (indexedFind? acc.trie 0 punitName).isNone with
                    | false =>
                      rw [hpu] at h; dsimp only at h
                      exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em _ _ _ _
                        (fun d hm => by
                          rcases List.mem_cons.mp hm with rfl | hm'
                          · trivial
                          · exact hrev d hm') h
                    | true =>
                      rw [hpu] at h; dsimp only at h
                      exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em _ _ _ _
                        (fun d hm => by
                          rcases List.mem_cons.mp hm with rfl | hm'
                          · trivial
                          · rcases List.mem_cons.mp hm' with rfl | hm''
                            · trivial
                            · exact hrev d hm'') h
              | axiomDecl _ | thmDecl _ _ | opaqueDecl _ _ | basisDecl _ | indDecl _ _ | quotDecl _ _ =>
                exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em _ _ _ _ hcons h
        | axio _ | quot _ =>
          rw [hinfo] at h; dsimp only at h
          cases hw : wSingletonToDeclPreWith rt st.modelKeys addr lc.c (hintOfTag lc.hintTag) st.blobs with
          | none => rw [hw] at h; exact nomatch h
          | some res =>
            rw [hw] at h; dsimp only at h
            exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em _ _ _ _
              (fun d hm => (List.mem_cons.mp hm).elim (fun he => he ▸ wSingletonToDeclPreWith_nonTwin hw) (hrev d)) h
        | recr _ =>
          rw [hinfo] at h; dsimp only at h
          split at h
          · exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em revDs pre0 pu0 seen hrev h
          · exact nomatch h
        | cPrj _ _ _ | rPrj _ _ | iPrj _ _ | dPrj _ _ =>
          rw [hinfo] at h; dsimp only at h
          exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em revDs pre0 pu0 seen hrev h
        | muts ms =>
          rw [hinfo] at h; dsimp only at h
          cases haem : addrSetContains em addr with
          | true =>
            rw [haem] at h
            exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest em revDs pre0 pu0 seen hrev h
          | false =>
            rw [haem] at h; dsimp only at h
            cases hi : mutsHasIndc ms with
            | true =>
              rw [hi] at h; dsimp only at h
              cases hnd : (!wMutConstsNoDefn ms) with
              | true => rw [hnd] at h; exact nomatch h
              | false =>
                rw [hnd] at h; simp only [Bool.false_eq_true, ite_false] at h
                split at h
                · split at h
                  · exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest _ revDs pre0 pu0 seen hrev h
                  · exact nomatch h
                · split at h
                  · exact nomatch h
                  · rename_i dInd hdOpt
                    have hdNT : NonTwinDecl dInd := by
                      cases hcm1 : convertMutsIndBlock rt hashWordsFn st none addr lc.c ms with
                      | some d1 =>
                        rw [hcm1] at hdOpt; obtain rfl := Option.some.inj hdOpt
                        exact convertMutsIndBlock_nonTwin hi hcm1
                      | none =>
                        rw [hcm1] at hdOpt; dsimp only at hdOpt
                        cases hpl : planDeclsFinalLoop false
                            { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                            (listReverseDecl revDs) with
                        | none => rw [hpl] at hdOpt; exact nomatch hdOpt
                        | some acc =>
                          rw [hpl] at hdOpt; dsimp only at hdOpt
                          exact convertMutsIndBlock_nonTwin hi hdOpt
                    have hIndNT : ∀ d ∈ dInd :: revDs, NonTwinDecl d := fun d hm =>
                      (List.mem_cons.mp hm).elim (fun he => he ▸ hdNT) (hrev d)
                    split at h
                    · exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest _ (dInd :: revDs) pre0 pu0 seen hIndNT h
                    · split at h
                      · exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest _ (dInd :: revDs) pre0 pu0 seen hIndNT h
                      · exact nomatch h
            | false =>
              rw [hi] at h; dsimp only at h
              cases har : mutsAllRecr ms with
              | true =>
                rw [har] at h; dsimp only at h
                split at h
                · exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest _ revDs pre0 pu0 seen hrev h
                · exact nomatch h
              | false =>
                rw [har] at h; dsimp only at h
                cases hcd : convertMutsDefnBlock rt hashWordsFn st addr lc.c ms with
                | none => rw [hcd] at h; exact nomatch h
                | some res =>
                  rw [hcd] at h; dsimp only at h
                  have hcdNT := convertMutsDefnBlock_nonTwin hcd
                  cases hmp : mutsHasModeledProjDefn st lc.c ms with
                  | false =>
                    rw [hmp] at h; dsimp only at h
                    exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest _ _ _ _ _
                      (fun d hm => ((listRevPrependDecl_mem_iff _ _ d).mp hm).elim (hcdNT d) (hrev d)) h
                  | true =>
                    rw [hmp] at h; dsimp only at h
                    cases hpl : planDeclsFinalLoop false
                        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] }
                        (listReverseDecl revDs) with
                    | none => rw [hpl] at h; exact nomatch h
                    | some acc =>
                      rw [hpl] at h; dsimp only at h
                      have hrwNT := rewriteMutsDefnDecls_nonTwin (rt := rt) (hashWordsFn := hashWordsFn)
                        (st := st) (trie := acc.trie) (c := lc.c) (natOps := true)
                        ms res.1 res.2 false hcdNT
                      split at h
                      · exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest _ _ _ _ _
                          (fun d hm => by
                            rcases (listRevPrependDecl_mem_iff _ _ d).mp hm with h1 | h2
                            · exact hrwNT d h1
                            · rcases List.mem_cons.mp h2 with rfl | h3
                              · trivial
                              · exact hrev d h3) h
                      · exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st rest _ _ _ _ _
                          (fun d hm => ((listRevPrependDecl_mem_iff _ _ d).mp hm).elim (hrwNT d) (hrev d)) h

theorem buildDeclsFromLoaded_nonTwin {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {ds : List (Declaration .anon)} {ev : Evidences .anon} {preOk : Bool}
    (h : buildDeclsFromLoaded rt hashWordsFn st = some (ds, ev, preOk)) :
    ∀ d ∈ ds, NonTwinDecl d := by
  unfold buildDeclsFromLoaded at h
  cases hbl : buildDeclsFromLoaded.buildList rt hashWordsFn st .empty [] true false KeyTrie.empty st.order with
  | none => rw [hbl] at h; exact nomatch h
  | some p =>
    obtain ⟨ds0, pre0⟩ := p
    rw [hbl] at h; dsimp only at h
    have hdsEq : ds = ds0 := by
      split at h
      · cases h; rfl
      · split at h
        · exact nomatch h
        · split at h
          · cases h; rfl
          · exact nomatch h
    subst hdsEq
    exact buildDeclsFromLoaded_buildList_nonTwin rt hashWordsFn st st.order .empty [] true false KeyTrie.empty
      (fun _ hm => nomatch hm) hbl

private theorem planInterleavedLoop_nonTwin_aux (rt : WRoleTable)
    (hashWordsFn : ByteList → DigestWords) (st : LoadedEnv) (evPreOk : Bool) :
    ∀ (xs : List DigestWords) (em : AddrNatTrie) (acc : PlanAcc) (revSteps : List InterleavedStep)
      {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep},
      (∀ ds effPre, InterleavedStep.owned ds effPre ∈ revSteps → ∀ d ∈ ds, NonTwinDecl d) →
      planInterleavedLoop rt hashWordsFn st evPreOk em acc revSteps xs = some (planned, steps) →
      ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps → ∀ d ∈ ds, NonTwinDecl d
  | [], _, _, revSteps, _, _, hrev, h => by
    unfold planInterleavedLoop at h; cases h
    intro ds effPre hm
    exact hrev ds effPre ((listReverseInterleavedStep_mem revSteps _).mp hm)
  | addr :: rest, em, acc, revSteps, _, _, hrev, h => by
    unfold planInterleavedLoop at h
    cases his : isAssumedStepNode hashWordsFn st addr with
    | true =>
      rw [his] at h; dsimp only at h
      cases hst : stepAssumedAt rt hashWordsFn st em addr acc.trie acc.natOps acc.natAssumed with
      | none => rw [hst] at h; exact nomatch h
      | some p =>
        obtain ⟨em', cis⟩ := p
        rw [hst] at h; dsimp only at h
        cases cis with
        | nil => exact planInterleavedLoop_nonTwin_aux rt hashWordsFn st evPreOk rest em' _ revSteps hrev h
        | cons c cs =>
          exact planInterleavedLoop_nonTwin_aux rt hashWordsFn st evPreOk rest em' _ _
            (fun ds effPre hm => by
              rcases List.mem_cons.mp hm with hEq | hMem
              · exact nomatch hEq
              · exact hrev ds effPre hMem) h
    | false =>
      rw [his] at h; dsimp only at h
      cases hbo : buildOwnedDeclsAt rt hashWordsFn st em addr acc.trie acc.natOps with
      | none => rw [hbo] at h; exact nomatch h
      | some p =>
        obtain ⟨em', dsA, preOk⟩ := p
        rw [hbo] at h; dsimp only at h
        cases hpl : planDeclsFinalLoop (effPreForDecls preOk evPreOk dsA) acc dsA with
        | none => rw [hpl] at h; exact nomatch h
        | some acc' =>
          rw [hpl] at h; dsimp only at h
          split at h
          · exact nomatch h
          · have hntA := buildOwnedDeclsAt_nonTwin hbo
            cases dsA with
            | nil =>
              exact planInterleavedLoop_nonTwin_aux rt hashWordsFn st evPreOk rest em' acc' revSteps hrev h
            | cons dH dT =>
              exact planInterleavedLoop_nonTwin_aux rt hashWordsFn st evPreOk rest em' acc' _
                (fun ds effPre hm => by
                  rcases List.mem_cons.mp hm with hEq | hMem
                  · cases hEq; exact hntA
                  · exact hrev ds effPre hMem) h

theorem planInterleavedLoop_nonTwin {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {evPreOk : Bool} {acc0 : PlanAcc}
    {planned : List (ConstantInfo .anon)} {steps : List InterleavedStep}
    (h : planInterleavedLoop rt hashWordsFn st evPreOk .empty acc0 [] st.order = some (planned, steps)) :
    ∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps → ∀ d ∈ ds, NonTwinDecl d :=
  planInterleavedLoop_nonTwin_aux rt hashWordsFn st evPreOk st.order .empty acc0 []
    (fun _ _ hm => nomatch hm) h

private theorem checkBasisDeclFinal_natOps {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
    {env env' : Env .anon} {kind : BasisKind}
    (h : checkBasisDeclFinal (ctx, limit, env) kind = .ok (ctx', limit', env')) :
    ctx'.natOps = ctx.natOps := by
  unfold checkBasisDeclFinal at h; dsimp only at h
  split at h
  · exact nomatch h
  · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact refreshFinalEnvCaps_natOps ctx _

private theorem checkDefnValFinal_natOps {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {val jv : Expr .anon} {hint : ReducibilityHint}
    (h : checkDefnValFinal fuel pre ctx limit env cv val hint = .ok (ctx', limit', env', jv)) :
    ctx'.natOps = ctx.natOps := by
  unfold checkDefnValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 val with
  | error _ => rw [ha] at h; exact nomatch h
  | ok jv0 =>
    rw [ha] at h; dsimp only at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 jv0 with
    | error _ => rw [hi] at h; exact nomatch h
    | ok vty =>
      rw [hi] at h; dsimp only at h
      cases hd : isDefEqFinal fuel ctx 0 vty cv.type with
      | error _ => rw [hd] at h; exact nomatch h
      | ok ok =>
        rw [hd] at h; cases ok with
        | false => exact nomatch h
        | true =>
          dsimp only at h
          cases hsl : slotAdvance? ctx.trie limit (.defnInfo cv jv0 hint) with
          | none => rw [hsl] at h; exact nomatch h
          | some lim' =>
            rw [hsl] at h
            have hcEq := congrArg Prod.fst (SilentM.ok.inj h)
            dsimp only at hcEq; rw [← hcEq]
            exact refreshFinalEnvCaps_natOps ctx lim'

private theorem checkThmValFinal_natOps {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {val : Expr .anon}
    (h : checkThmValFinal fuel pre ctx limit env cv val = .ok (ctx', limit', env')) :
    ctx'.natOps = ctx.natOps := by
  unfold checkThmValFinal at h
  cases hi1 : inferFinal fuel ctx 0 cv.type with
  | error _ => rw [hi1] at h; exact nomatch h
  | ok stype =>
    rw [hi1] at h; dsimp only at h
    cases hs : ensureSortFinal fuel ctx 0 stype with
    | error _ => rw [hs] at h; exact nomatch h
    | ok u =>
      rw [hs] at h; dsimp only at h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      split at h; · exact nomatch h
      cases ha : annotateFinal fuel ctx pre 0 val with
      | error _ => rw [ha] at h; exact nomatch h
      | ok jv0 =>
        rw [ha] at h; dsimp only at h
        split at h; · exact nomatch h
        cases hi2 : inferFinal fuel ctx 0 jv0 with
        | error _ => rw [hi2] at h; exact nomatch h
        | ok vty =>
          rw [hi2] at h; dsimp only at h
          cases hd : isDefEqFinal fuel ctx 0 vty cv.type with
          | error _ => rw [hd] at h; exact nomatch h
          | ok ok =>
            rw [hd] at h; cases ok with
            | false => exact nomatch h
            | true =>
              dsimp only at h
              cases hsl : slotAdvance? ctx.trie limit (.thmInfo cv jv0) with
              | none => rw [hsl] at h; exact nomatch h
              | some lim' =>
                rw [hsl] at h
                have hcEq := congrArg Prod.fst (SilentM.ok.inj h)
                dsimp only at hcEq; rw [← hcEq]
                exact refreshFinalEnvCaps_natOps ctx lim'

private theorem checkOpaqueValFinal_natOps {fuel : Nat} {pre : Bool}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {cv : ConstantVal .anon} {val : Expr .anon}
    (h : checkOpaqueValFinal fuel pre ctx limit env cv val = .ok (ctx', limit', env')) :
    ctx'.natOps = ctx.natOps := by
  unfold checkOpaqueValFinal at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases ha : annotateFinal fuel ctx pre 0 val with
  | error _ => rw [ha] at h; exact nomatch h
  | ok jv0 =>
    rw [ha] at h; dsimp only at h
    split at h; · exact nomatch h
    cases hi : inferFinal fuel ctx 0 jv0 with
    | error _ => rw [hi] at h; exact nomatch h
    | ok vty =>
      rw [hi] at h; dsimp only at h
      cases hd : isDefEqFinal fuel ctx 0 vty cv.type with
      | error _ => rw [hd] at h; exact nomatch h
      | ok ok =>
        rw [hd] at h; cases ok with
        | false => exact nomatch h
        | true =>
          dsimp only at h
          cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cv) with
          | none => rw [hsl] at h; exact nomatch h
          | some lim' =>
            rw [hsl] at h
            have hcEq := congrArg Prod.fst (SilentM.ok.inj h)
            dsimp only at hcEq; rw [← hcEq]
            exact refreshFinalEnvCaps_natOps ctx lim'

theorem checkDeclTrieFinal_natOps {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {env env' : Env .anon}
    {d : Declaration .anon}
    (h : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx', limit', env')) :
    ctx'.natOps = ctx.natOps := by
  unfold checkDeclTrieFinal at h; dsimp only at h
  split at h; · exact nomatch h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    split at h; · exact nomatch h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => rw [hcv] at h; exact nomatch h
    | ok cv' =>
      rw [hcv] at h; dsimp only at h
      cases hdv : checkDefnValFinal fuel pre ctx limit env cv' value hint with
      | error _ => rw [hdv] at h; exact nomatch h
      | ok res2 =>
        obtain ⟨ctx2, limit2, env2, val2⟩ := res2
        rw [hdv] at h; dsimp only at h
        have h2 := checkDefnValFinal_natOps hdv
        have hcEq : ctx' = ctx2 := by
          split at h; · exact nomatch h
          split at h
          · split at h
            · exact (congrArg Prod.fst (SilentM.ok.inj h)).symm
            · exact nomatch h
          · exact (congrArg Prod.fst (SilentM.ok.inj h)).symm
        rw [hcEq, h2]
  | thmDecl cv value =>
    dsimp only at h
    split at h; · exact nomatch h
    cases hcv : checkConstantValFinal fuel pre ctx limit cv with
    | error _ => rw [hcv] at h; exact nomatch h
    | ok cv' => rw [hcv] at h; exact checkThmValFinal_natOps h
  | opaqueDecl cv value =>
    dsimp only at h
    split at h
    · split at h
      · split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at h; exact nomatch h
        | ok _ => rw [hcv] at h; obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
      · exact nomatch h
    · split at h; · exact nomatch h
      cases hcv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => rw [hcv] at h; exact nomatch h
      | ok cv' => rw [hcv] at h; exact checkOpaqueValFinal_natOps h
  | axiomDecl cv =>
    dsimp only at h
    split at h
    · split at h
      · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
      · exact nomatch h
    · split at h
      · split at h
        · split at h; · exact nomatch h
          split at h
          · cases hcv : checkConstantValFinal fuel pre ctx limit cv with
            | error _ => rw [hcv] at h; exact nomatch h
            | ok _ => rw [hcv] at h; obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
          · split at h; · exact nomatch h
            split at h; · exact nomatch h
            split at h; · exact nomatch h
            split at h; · exact nomatch h
            obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
        · exact nomatch h
      · split at h; · exact nomatch h
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at h; exact nomatch h
        | ok cvA =>
          rw [hcv] at h; dsimp only at h
          split at h
          · split at h
            · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
              exact refreshFinalEnvCaps_natOps ctx _
            · exact nomatch h
          · split at h; · exact nomatch h
            split at h
            · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
            · exact nomatch h
  | basisDecl kind => exact checkBasisDeclFinal_natOps h
  | indDecl block nP =>
    dsimp only at h
    split at h; · exact nomatch h
    cases hbp : basisPinHitFO block with
    | some kind => rw [hbp] at h; dsimp only at h; exact checkBasisDeclFinal_natOps h
    | none =>
      rw [hbp] at h; dsimp only at h
      split at h
      · split at h; · exact nomatch h
        split at h
        · split at h; · exact nomatch h
          split at h
          · split at h
            · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
              exact refreshFinalEnvCaps_natOps ctx _
            · exact nomatch h
          · exact nomatch h
        · exact nomatch h
      · exact nomatch h
  | quotDecl k cv =>
    dsimp only at h
    split at h
    · cases k with
      | type => exact checkBasisDeclFinal_natOps h
      | ctor | lift | ind | sound =>
        obtain ⟨rfl, _, _⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
    · exact nomatch h

theorem advanceAssumedListFinal_natOps_of_true {ctx ctx' : FinalEnv .anon}
    {limit limit' : Nat} {env env' : Env .anon} {cis : List (ConstantInfo .anon)}
    (hadv : advanceAssumedListFinal (ctx, limit, env) cis = some (ctx', limit', env'))
    (htrue : ctx'.natOps = true) :
    ctx.natOps = true ∧ (ctx.prim.natAssumed = false → listHasNatOpRoleFO cis = false) := by
  unfold advanceAssumedListFinal at hadv; dsimp only at hadv
  cases hl : advanceAssumedIdempLoop ctx.trie limit limit env cis with
  | none => rw [hl] at hadv; exact nomatch hadv
  | some res =>
    obtain ⟨lim1, env1⟩ := res
    rw [hl] at hadv; dsimp only at hadv
    split at hadv
    · have hcEq := congrArg Prod.fst (Option.some.inj hadv)
      dsimp only at hcEq
      by_cases hdis : (!ctx.prim.natAssumed && listHasNatOpRoleFO cis) = true
      · rw [ite_eq_left hdis] at hcEq
        rw [← hcEq, disableNatOpsFinalEnv_natOps] at htrue
        exact nomatch htrue
      · rw [ite_eq_right hdis] at hcEq
        rw [← hcEq, refreshFinalEnvCaps_natOps] at htrue
        refine ⟨htrue, fun hno => ?_⟩
        cases hhas : listHasNatOpRoleFO cis with
        | false => rfl
        | true =>
          have : (!ctx.prim.natAssumed && listHasNatOpRoleFO cis) = true := by
            rw [hno, hhas]; rfl
          exact absurd this hdis
    · exact nomatch hadv

private theorem isNatOpRoleKeyFO_of_mem_natOpOrDivMod {k : Key .anon}
    (h : k ∈ natOpNames ∨ k ∈ natDivModNames) :
    isNatOpRoleKeyFO k = true := by
  rcases h with h1 | h2
  · simp only [natOpNames, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [natDivModNames, List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem listHasNatOpRoleFO_false_mem {cis : List (ConstantInfo .anon)}
    (hf : listHasNatOpRoleFO cis = false) {c : ConstantInfo .anon} (hc : c ∈ cis) :
    isNatOpRoleKeyFO c.name = false := by
  induction cis with
  | nil => exact nomatch hc
  | cons x xs ih =>
    unfold listHasNatOpRoleFO at hf
    have hboth := Bool.or_eq_false_iff.mp hf
    rcases List.mem_cons.mp hc with rfl | hxs
    · exact hboth.1
    · exact ih hboth.2 hxs

theorem natOpGuardInv_installIdempSpec_of_noNatOpRole {env : Env .anon}
    {cis : List (ConstantInfo .anon)}
    (hf : listHasNatOpRoleFO cis = false)
    (hnop : NatOpGuardInv env) :
    NatOpGuardInv (installIdempSpec env cis) :=
  natOpGuardInv_installIdempSpec hnop fun c hc hnat _ => by
    have h1 := isNatOpRoleKeyFO_of_mem_natOpOrDivMod hnat
    have h2 := listHasNatOpRoleFO_false_mem hf hc
    rw [h2] at h1; exact nomatch h1

/-- **`NoLateModel`-free inductive weakening for non-twin blocks (`indRoutesJ_weaken_coherent_nonTwin`)**:
every inductive block carrying an `.indInfo` member cannot take the standalone twin-recursor route
`DeclRecTwinRunJ`, so `IndRoutesJ rulesJND` weakens along `EnvExtCoherent` using ONLY `EnvWF env`
(giving `CtorTypesResolve env`) and `IndBlockFresh X block nP` — ZERO `NoLateModel`! -/
private theorem sumSplit_mem_ctor_m1 :
    ∀ {rest : List (ConstantInfo .anon)} {cs : List (ConstantVal .anon × Nat × Nat)}
      {cvR : ConstantVal .anon} {mI rP : Nat} {rules : List (RecRule .anon)},
      Ix.Kernel.sumSplit rest = some (cs, cvR, mI, rP, rules) →
      ∀ c ∈ cs, ConstantInfo.ctorInfo c.1 c.2.1 c.2.2 ∈ rest := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ h; exact nomatch h
  | cons ci tail ih =>
    intro cs cvR mI rP rules h c hc
    cases ci with
    | recInfo _ _ _ _ =>
      cases tail with
      | nil =>
        simp only [Ix.Kernel.sumSplit, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact nomatch hc
      | cons _ _ => exact nomatch h
    | ctorInfo _ _ _ =>
      simp only [Ix.Kernel.sumSplit, Option.map_eq_some_iff] at h
      obtain ⟨⟨cs', q⟩, hq, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hq c hc')
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | projInfo _ => exact nomatch h

private theorem sumSplit_mem_rec_m1 :
    ∀ {rest : List (ConstantInfo .anon)} {cs : List (ConstantVal .anon × Nat × Nat)}
      {cvR : ConstantVal .anon} {mI rP : Nat} {rules : List (RecRule .anon)},
      Ix.Kernel.sumSplit rest = some (cs, cvR, mI, rP, rules) →
      ConstantInfo.recInfo cvR mI rP rules ∈ rest := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ h; exact nomatch h
  | cons ci tail ih =>
    intro cs cvR mI rP rules h
    cases ci with
    | recInfo _ _ _ _ =>
      cases tail with
      | nil =>
        simp only [Ix.Kernel.sumSplit, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl, rfl, rfl⟩ := h
        exact List.mem_cons_self
      | cons _ _ => exact nomatch h
    | ctorInfo _ _ _ =>
      simp only [Ix.Kernel.sumSplit, Option.map_eq_some_iff] at h
      obtain ⟨⟨_, q⟩, hq, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨-, rfl⟩ := heq
      exact List.mem_cons_of_mem _ (ih hq)
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | projInfo _ => exact nomatch h

private theorem nativeParts?_members_m1 {nPd : Nat} {block : List (ConstantInfo .anon)}
    {p₀ : NativeParts .anon} (h : Ix.Kernel.nativeParts? nPd block = some p₀) :
    (∃ caps, ConstantInfo.indInfo p₀.cvT caps ∈ block) ∧
    (∀ c ∈ p₀.ctors, ∃ nPc, ConstantInfo.ctorInfo c.1 nPc c.2 ∈ block) ∧
    (∃ mI rP rules, ConstantInfo.recInfo p₀.cvR mI rP rules ∈ block) := by
  simp only [Ix.Kernel.nativeParts?, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  unfold Ix.Kernel.nativeShape? at hs
  split at hs
  · rename_i cvT caps rest
    split at hs
    · rename_i cs cvR mI rP rules hsplit
      have key : s.cvT = cvT ∧ s.cvR = cvR ∧ s.ctors = cs.map fun c => (c.1, c.2.2) := by
        cases hnc : Ix.Kernel.nativeCounts? nPd cvT cs mI rP with
        | none => rw [hnc] at hs; exact nomatch hs
        | some np =>
          rw [hnc] at hs; dsimp only at hs
          cases hcond : (reservedBasisNames.contains cvT.name == false &&
              reservedBasisNames.contains cvR.name == false &&
              cs.all (fun c => c.2.1 == np.1 && c.1.levelParams == cvT.levelParams &&
                reservedBasisNames.contains c.1.name == false)) with
          | false => rw [hcond] at hs; exact nomatch hs
          | true =>
            rw [hcond] at hs; simp only [↓reduceIte] at hs
            cases hrlp : cvR.levelParams with
            | nil =>
              rw [hrlp] at hs; cases hs; exact ⟨rfl, rfl, rfl⟩
            | cons elim relps =>
              rw [hrlp] at hs; dsimp only at hs
              cases hcond2 : (relps == cvT.levelParams && !cvT.levelParams.contains elim) <;>
                (rw [hcond2] at hs; cases hs; exact ⟨rfl, rfl, rfl⟩)
      refine ⟨⟨caps, by show ConstantInfo.indInfo s.cvT caps ∈ _; rw [key.1]; exact List.mem_cons_self⟩,
        fun c hc => ?_,
        ⟨mI, rP, rules, ?_⟩⟩
      · have hc' : c ∈ cs.map fun c => (c.1, c.2.2) := by rw [← key.2.2]; exact hc
        obtain ⟨⟨cvC, nPc, nFc⟩, hmem, rfl⟩ := List.mem_map.mp hc'
        exact ⟨nPc, List.mem_cons_of_mem _ (sumSplit_mem_ctor_m1 hsplit _ hmem)⟩
      · show ConstantInfo.recInfo s.cvR mI rP rules ∈ _
        rw [key.2.1]
        exact List.mem_cons_of_mem _ (sumSplit_mem_rec_m1 hsplit)
    · exact nomatch hs
  · exact nomatch hs

private theorem nativePartsNoRec?_members_m1 {nPd : Nat} {block : List (ConstantInfo .anon)}
    {p₀ : NativeParts .anon} (h : nativePartsNoRec? nPd block = some p₀) :
    (∃ caps, ConstantInfo.indInfo p₀.cvT caps ∈ block) ∧
    (∀ c ∈ p₀.ctors, ∃ nPc, ConstantInfo.ctorInfo c.1 nPc c.2 ∈ block) := by
  unfold nativePartsNoRec? at h
  cases block with
  | nil => exact nomatch h
  | cons ci rest =>
    cases ci with
    | indInfo cvT caps =>
      dsimp only at h
      split at h
      · next hall =>
        obtain ⟨⟨_, hT⟩, hC, -⟩ := nativeParts?_members_m1 h
        refine ⟨⟨caps, ?_⟩, fun c hc => ?_⟩
        · rcases List.mem_cons.mp hT with heq | hmem
          · have hcvT : p₀.cvT = cvT := (ConstantInfo.indInfo.inj heq).1
            rw [hcvT]; exact List.mem_cons_self
          · exfalso
            rcases List.mem_append.mp hmem with hrest | hstub
            · have := List.all_eq_true.mp hall _ hrest
              exact nomatch this
            · rw [List.mem_singleton] at hstub
              unfold nativeRecStub at hstub; exact nomatch hstub
        · obtain ⟨nPc, hmem⟩ := hC c hc
          rcases List.mem_cons.mp hmem with heq | hmem'
          · exact nomatch heq
          · rcases List.mem_append.mp hmem' with hrest | hstub
            · exact ⟨nPc, List.mem_cons_of_mem _ hrest⟩
            · rw [List.mem_singleton] at hstub
              unfold nativeRecStub at hstub; exact nomatch hstub
      · exact nomatch h
    | _ => exact nomatch h

/-- **`twinModels`-free inductive-block freshness (`IndBlockFreshNonTwin`)**:
drops the unused `twinModels` field of `IndBlockFresh` for all non-twin inductive blocks
(i.e. every inductive declaration emitted by `IxCCAiur.IxVM`). -/
structure IndBlockFreshNonTwin (X : Env .anon) (block : List (ConstantInfo .anon)) (nP : Nat) : Prop where
  members : ∀ ci ∈ block, X.find? ci.name = none
  projTables : ∀ ci ∈ block, (∃ cv caps, ci = .indInfo cv caps) →
    X.find? (projTableName ci.name) = none
  projFns : ∀ p₀, (Ix.Kernel.nativeParts? nP block = some p₀ ∨
      nativePartsNoRec? nP block = some p₀) →
    p₀.nIdx = 0 → ∀ c, p₀.ctors = [c] → ∀ j < c.2,
    X.find? (projFnName p₀.cvT.name j) = none

theorem IndBlockFresh.toNonTwin {X : Env .anon} {block : List (ConstantInfo .anon)} {nP : Nat}
    (h : IndBlockFresh X block nP) : IndBlockFreshNonTwin X block nP :=
  ⟨h.members, h.projTables, h.projFns⟩

theorem IndBlockFreshNonTwin.canonCoherent {X : Env .anon} {block : List (ConstantInfo .anon)} {nP : Nat}
    (h : IndBlockFreshNonTwin X block nP) : IndBlockFreshNonTwin X.canonCoherent block nP where
  members := fun ci hci => (Env.find?_canonCoherent_eq_none_iff X ci.name).mpr (h.members ci hci)
  projTables := fun ci hci hind =>
    (Env.find?_canonCoherent_eq_none_iff X (projTableName ci.name)).mpr (h.projTables ci hci hind)
  projFns := fun p₀ hp h0 c hc j hj =>
    (Env.find?_canonCoherent_eq_none_iff X (projFnName p₀.cvT.name j)).mpr (h.projFns p₀ hp h0 c hc j hj)

theorem indRoutesJ_weaken_coherent_nonTwin {env env₂ X : Env .anon}
    {block : List (ConstantInfo .anon)} {nP : Nat}
    (hwf : EnvWF env)
    (hx : EnvExtCoherent env X)
    (hfresh : IndBlockFreshNonTwin X block nP)
    (hHasInd : ∃ cv caps, ConstantInfo.indInfo cv caps ∈ block)
    (h : IndRoutesJ Semantics.rulesJND env block nP env₂) :
    ∃ added, env₂ = ⟨added ++ env.consts⟩ ∧
      IndRoutesJ Semantics.rulesJND X block nP ⟨added ++ X.consts⟩ := by
  have heqL := EnvCohEquiv.of_canonCoherent_right env
  have heqR := EnvCohEquiv.of_canonCoherent_left X
  obtain ⟨added, rfl, hE⟩ := IndRoutesJ.congr_cohEquiv_rulesJND heqL h
  have hExtC : EnvExt env.canonCoherent X.canonCoherent := hx.toEnvExt_canonCoherent
  have hFreshC : IndBlockFreshNonTwin X.canonCoherent block nP := hfresh.canonCoherent
  have hCtorResC : CtorTypesResolve env.canonCoherent := fun {k} {cv} {cnP} {cnF} hf => by
    rw [Expr.constsResolve_canonCoherent]
    exact ctorTypesResolve_of_envWF hwf (Env.find?_canonCoherent_nonThmProj_mp hf rfl)
  have hWeakC : ∃ added', (⟨added ++ env.canonCoherent.consts⟩ : Env .anon) =
      ⟨added' ++ env.canonCoherent.consts⟩ ∧
      IndRoutesJ Semantics.rulesJND X.canonCoherent block nP ⟨added' ++ X.canonCoherent.consts⟩ := by
    rcases hE with ⟨p₀, hp₀, hnat⟩ | hmod | ⟨p₀, hp₀, hnr⟩ | htwin
    · obtain ⟨⟨caps, hTmem⟩, hCmem, ⟨_, _, _, hRmem⟩⟩ := nativeParts?_members_m1 hp₀
      obtain ⟨added', henv₂, hnatX⟩ := hnat.weaken judgementsWeaken_rulesJND hExtC
        (hFreshC.members _ hTmem)
        (fun c hc => by obtain ⟨_, hmem⟩ := hCmem c hc; exact hFreshC.members _ hmem)
        (hFreshC.members _ hRmem)
        (hFreshC.projTables _ hTmem ⟨p₀.cvT, caps, rfl⟩)
        (hFreshC.projFns p₀ (Or.inl hp₀))
      exact ⟨added', henv₂, Or.inl ⟨p₀, hp₀, hnatX⟩⟩
    · obtain ⟨added', henv₂, hmodX⟩ := hmod.weaken judgementsWeaken_rulesJND hExtC hCtorResC
        hFreshC.members hFreshC.projTables
      exact ⟨added', henv₂, Or.inr (Or.inl hmodX)⟩
    · obtain ⟨⟨caps, hTmem⟩, hCmem⟩ := nativePartsNoRec?_members_m1 hp₀
      obtain ⟨added', henv₂, hnrX⟩ := hnr.weaken judgementsWeaken_rulesJND hExtC
        (hFreshC.members _ hTmem)
        (fun c hc => by obtain ⟨_, hmem⟩ := hCmem c hc; exact hFreshC.members _ hmem)
        (hFreshC.projTables _ hTmem ⟨p₀.cvT, caps, rfl⟩)
        (hFreshC.projFns p₀ (Or.inr hp₀))
      exact ⟨added', henv₂, Or.inr (Or.inr (Or.inl ⟨p₀, hp₀, hnrX⟩))⟩
    · obtain ⟨ws, -, -, hblk, -⟩ := htwin
      obtain ⟨cv, caps, hmem⟩ := hHasInd
      rw [hblk] at hmem
      obtain ⟨w, _, hwEq⟩ := List.mem_map.mp hmem
      exact nomatch hwEq
  obtain ⟨added', hlen, hXE⟩ := hWeakC
  have hsame : added' = added :=
    (list_append_cancel_right_pg (congrArg Env.consts hlen)).symm
  rw [hsame] at hXE
  obtain ⟨added'', hEq', hX⟩ := IndRoutesJ.congr_cohEquiv_rulesJND heqR hXE
  have hsame' : added'' = added :=
    (list_append_cancel_right_pg (congrArg Env.consts hEq')).symm
  rw [hsame'] at hX
  exact ⟨added, rfl, hX⟩

/-- **`NoLateModel`-free declaration weakening (`declRunJ_rulesJNDIn_weaken_nonTwin`)**:
weakens any `NonTwinDecl d` along `EnvExtCoherent env X` using ONLY `EnvWF env`, `DeclFresh X d`,
and `IndBlockFresh X block nP` — ZERO `NoLateModel`! -/
theorem declRunJ_rulesJNDIn_weaken_nonTwin {env env' X : Env .anon} {d : Declaration .anon}
    (hwf : EnvWF env) (hx : EnvExtCoherent env X)
    (hnt : NonTwinDecl d)
    (hfresh : DeclFresh X d)
    (hfreshInd : ∀ block nP, d = .indDecl block nP → basisPinHit block = none →
      IndBlockFreshNonTwin X block nP)
    (hrun : DeclRunJ (Semantics.rulesJNDIn X) (IndRoutesJ Semantics.rulesJND env) env d env') :
    env' = env ∨
    ∃ added, env' = ⟨added ++ env.consts⟩ ∧
      DeclRunJ Semantics.rulesJND (IndRoutesJ Semantics.rulesJND X) X d ⟨added ++ X.consts⟩ := by
  cases d with
  | indDecl block nP =>
    cases hpin : basisPinHit block with
    | some kind =>
      exact declRunJ_rulesJNDIn_weaken_nonInd (EnvExtAssumed.of_envExtCoherent hx) hfresh
        (fun b _ heq => by cases heq; rw [hpin]; exact nofun) hrun
    | none =>
      have hHasInd : ∃ cv caps, ConstantInfo.indInfo cv caps ∈ block := by
        rcases hnt with hne | hEx
        · exact absurd hpin hne
        · exact hEx
      have hrun' : IndRoutesJ Semantics.rulesJND env block nP env' := by
        simp only [DeclRunJ, hpin] at hrun; exact hrun
      obtain ⟨added, henv', hX⟩ :=
        indRoutesJ_weaken_coherent_nonTwin hwf hx (hfreshInd block nP rfl hpin) hHasInd hrun'
      exact Or.inr ⟨added, henv', by simp only [DeclRunJ, hpin]; exact hX⟩
  | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | axiomDecl _ | basisDecl _ | quotDecl _ _ =>
    exact declRunJ_rulesJNDIn_weaken_nonInd (EnvExtAssumed.of_envExtCoherent hx) hfresh
      (fun _ _ h0 => nomatch h0) hrun

/-- **Move 1 single-declaration owned step gluing (`partition_owned_step_envModelT_move1`)**:
combines ALL Move 1 weakenings simultaneously:
- `EnvExtCoherent envLeaf X` (F44 Gap 1 — non-`Prop` `ProjTable.guards` canonized);
- `ctx.natOps = true → NatOpGuardInv envLeaf` (F55/F60 — vacuous when `ctx.natOps = false`);
- `PrimEnableValidND ctx.prim X` (glued-`X` only, ZERO leaf `primValid`);
- `NonTwinDecl d ∨ NoLateModel envLeaf X` (ZERO `NoLateModel` for every `IxCCAiur.IxVM` declaration!). -/
theorem partition_owned_step_envModelT_move1 {V : Type w} [SetTheory V]
    {ctx ctx' : FinalEnv .anon} {limit limit' : Nat} {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {envLeaf envLeaf' X : Env .anon} {d : Declaration .anon}
    (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
    (hag : EnvAgree ctx.trie limit envLeaf) (hnla : NoLateAux ctx.trie limit)
    (hcaps : FinalCapsMatch ctx envLeaf) (hwf : EnvWF envLeaf)
    (hrc : RecCtorsResolved envLeaf) (hnop : ctx.natOps = true → NatOpGuardInv envLeaf)
    (hprimX : PrimEnableValidND ctx.prim X)
    (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
    (hx : EnvExtCoherent envLeaf X)
    (hntOrNlm : (NonTwinDecl d ∧
        (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFreshNonTwin X block nP)) ∨
      (NoLateModel envLeaf X ∧
        (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFresh X block nP)))
    (hfresh : DeclFresh X d)
    (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
      ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
    (hM : EnvModelT V .verified X) :
    ∃ X',
      EnvExt X X' ∧
      EnvExtCoherent envLeaf' X' ∧
      EnvModelT V .verified X' ∧
      PrimEnableValidND ctx.prim X' ∧
      (envLeaf' = envLeaf ∧ X' = X ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) := by
  rcases hntOrNlm with ⟨hnt, hfreshInd⟩ | ⟨hnlm, hfreshInd⟩
  · have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM).wf
    obtain ⟨_, _, _, _, _, _, _, hpresAll, hstep⟩ :=
      checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnla hcaps hwf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hcheck
    rcases hstep with rfl | hrun
    · exact ⟨X, EnvExt.refl X, hx, hM, hprimX, Or.inl ⟨rfl, rfl⟩⟩
    · rcases declRunJ_rulesJNDIn_weaken_nonTwin hwf hx hnt hfresh hfreshInd hrun with
        rfl | ⟨added, rfl, hXrun⟩
      · exact ⟨X, EnvExt.refl X, hx, hM, hprimX, Or.inl ⟨rfl, rfl⟩⟩
      · have hExtX : EnvExt X ⟨added ++ X.consts⟩ := declRunJ_envExt_routes hXrun
        refine ⟨⟨added ++ X.consts⟩, hExtX,
          hx.append_same (hfreshPt added rfl),
          declStep_preservesT_rulesJND hXrun hM,
          hprimX.weaken_of_preserved hExtX (hpresAll X added rfl),
          Or.inr ⟨added, rfl, rfl⟩⟩
  · exact partition_owned_step_envModelT_gluedPrim_natOpt hinv hwfT hag hnla hcaps hwf hrc hnop
      hprimX hcheck hx (twinEnvCompat_of_leaf_invariants hwf hrc hnlm) hfresh hfreshInd hfreshPt hM

/-- Move 1 atomic single-leaf step: strictly generalizes `Ix.Kernel.LeafStepGluedPrim` with
weakened `ctx.natOps = true → NatOpGuardInv envLeaf` AND `NonTwinDecl d ∨ NoLateModel envLeaf X`. -/
inductive LeafStepMove1 : Env .anon → Env .anon → Env .anon → Env .anon → Prop where
  | assumed {envLeaf envLeaf' X : Env .anon}
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {cis : List (ConstantInfo .anon)}
      (hinv : FinalTrieInv ctx.trie)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hadv : advanceAssumedListFinal (ctx, limit, envLeaf) cis = some (ctx', limit', envLeaf'))
      (hcoh : CoherentAssumed envLeaf X cis) :
      LeafStepMove1 envLeaf X envLeaf' X
  | owned {envLeaf envLeaf' X X' : Env .anon}
      {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {d : Declaration .anon}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hwf : EnvWF envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hnop : ctx.natOps = true → NatOpGuardInv envLeaf)
      (hprimX : PrimEnableValidND ctx.prim X)
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
      (hntOrNlm : (NonTwinDecl d ∧
          (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFreshNonTwin X block nP)) ∨
        (NoLateModel envLeaf X ∧
          (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFresh X block nP)))
      (hfresh : DeclFresh X d)
      (hfreshPt : ∀ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ →
        ∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)
      (hXeq : (envLeaf' = envLeaf ∧ X' = X) ∨
        ∃ added, envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧ X' = ⟨added ++ X.consts⟩) :
      LeafStepMove1 envLeaf X envLeaf' X'
  | ownedIdemp {envLeaf envLeaf' X : Env .anon}
      {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
      {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {d : Declaration .anon} {added : List (ConstantInfo .anon)}
      (hinv : FinalTrieInv ctx.trie) (hwfT : ctx.trie.WF)
      (hag : EnvAgree ctx.trie limit envLeaf)
      (hnla : NoLateAux ctx.trie limit)
      (hcaps : FinalCapsMatch ctx envLeaf)
      (hwf : EnvWF envLeaf)
      (hrc : RecCtorsResolved envLeaf)
      (hnop : ctx.natOps = true → NatOpGuardInv envLeaf)
      (hprimX : PrimEnableValidND ctx.prim X)
      (hcheck : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx', limit', envLeaf'))
      (hadded : envLeaf' = ⟨added ++ envLeaf.consts⟩)
      (hcoh : CoherentAdded envLeaf X added) :
      LeafStepMove1 envLeaf X envLeaf' X

/-- Every `LeafStepGluedPrim` embeds into `LeafStepMove1`. -/
theorem LeafStepGluedPrim.toMove1 {envLeaf envLeaf' X X' : Env .anon}
    (h : LeafStepGluedPrim envLeaf X envLeaf' X') :
    LeafStepMove1 envLeaf X envLeaf' X' := by
  cases h with
  | assumed hinv hag hcaps hrc hadv hcoh => exact .assumed hinv hag hcaps hrc hadv hcoh
  | owned hinv hwfT hag hnla hcaps hwf hrc hnop hprimX hcheck hnlm hfresh hfreshInd hfreshPt hXeq =>
    exact .owned hinv hwfT hag hnla hcaps hwf hrc (fun _ => hnop) hprimX hcheck (Or.inr ⟨hnlm, hfreshInd⟩)
      hfresh hfreshPt hXeq
  | ownedIdemp hinv hwfT hag hnla hcaps hwf hrc hnop hprimX hcheck hadded hcoh =>
    exact .ownedIdemp hinv hwfT hag hnla hcaps hwf hrc (fun _ => hnop) hprimX hcheck hadded hcoh

inductive LeafScheduleMove1 (envLeaf₀ X₀ : Env .anon) : Env .anon → Env .anon → Prop where
  | refl : LeafScheduleMove1 envLeaf₀ X₀ envLeaf₀ X₀
  | step {env₁ X₁ env₂ X₂ : Env .anon} :
      LeafScheduleMove1 envLeaf₀ X₀ env₁ X₁ →
      LeafStepMove1 env₁ X₁ env₂ X₂ →
      LeafScheduleMove1 envLeaf₀ X₀ env₂ X₂

theorem LeafScheduleMove1.trans {e0 X0 e1 X1 e2 X2 : Env .anon}
    (h1 : LeafScheduleMove1 e0 X0 e1 X1) (h2 : LeafScheduleMove1 e1 X1 e2 X2) :
    LeafScheduleMove1 e0 X0 e2 X2 := by
  induction h2 with
  | refl => exact h1
  | step _ hs ih => exact .step ih hs

theorem leafStepMove1_envModelT {V : Type w} [SetTheory V]
    {envLeaf envLeaf' X X' : Env .anon}
    (hstep : LeafStepMove1 envLeaf X envLeaf' X')
    (hM : EnvModelT V .verified X)
    (hx : EnvExtCoherent envLeaf X) :
    EnvExt X X' ∧ EnvModelT V .verified X' ∧ EnvExtCoherent envLeaf' X' := by
  cases hstep with
  | assumed hinv hag hcaps hrc hadv hcoh =>
    obtain ⟨_, _, _, _, _, hx'⟩ :=
      advanceAssumed_preserves_envExtCoherent hinv hag hcaps hrc hadv hx hcoh
    exact ⟨EnvExt.refl X, hM, hx'⟩
  | owned hinv hwfT hag hnla hcaps hwf hrc hnop hprimX hcheck hntOrNlm hfresh hfreshPt hXeq =>
    obtain ⟨X₁, hXX₁, hx₁, hM₁, _, hrel₁⟩ :=
      partition_owned_step_envModelT_move1 hinv hwfT hag hnla hcaps hwf hrc hnop hprimX
        hcheck hx hntOrNlm hfresh hfreshPt hM
    have hEqX : X' = X₁ := by
      rcases hXeq with ⟨heL, rfl⟩ | ⟨a1, h1, rfl⟩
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
        · have ha : a1 = a2 := list_append_cancel_right_pg (congrArg Env.consts (h1.symm.trans h2))
          subst ha; rfl
    subst hEqX
    exact ⟨hXX₁, hM₁, hx₁⟩
  | ownedIdemp hinv hwfT hag hnla hcaps hwf hrc hnop hprimX hcheck hadded hcoh =>
    obtain ⟨_, _, _, _, _, _, _, hx', hM'⟩ :=
      partition_owned_idemp_step_envModelT_gluedPrim_natOpt hinv hwfT hag hnla hcaps hwf hrc hnop
        hprimX hcheck hx hadded hcoh hM
    exact ⟨EnvExt.refl X, hM', hx'⟩

inductive PartitionStepMove1 (n : Nat) :
    (Fin n → Env .anon) → Env .anon → (Fin n → Env .anon) → Env .anon → Prop where
  | ofLeaf (k : Fin n) {leafEnvs : Fin n → Env .anon} {X envLeaf' X' : Env .anon}
      (hstep : LeafStepMove1 (leafEnvs k) X envLeaf' X') :
      PartitionStepMove1 n leafEnvs X
        (fun j => if j = k then envLeaf' else leafEnvs j) X'

inductive PartitionScheduleFromMove1 (n : Nat) (X₀ : Env .anon) :
    (Fin n → Env .anon) → Env .anon → Prop where
  | empty : PartitionScheduleFromMove1 n X₀ (fun _ => Env.empty) X₀
  | step {leafEnvs leafEnvs' : Fin n → Env .anon} {X X' : Env .anon} :
      PartitionScheduleFromMove1 n X₀ leafEnvs X →
      PartitionStepMove1 n leafEnvs X leafEnvs' X' →
      PartitionScheduleFromMove1 n X₀ leafEnvs' X'

theorem LeafScheduleMove1.liftToPartitionFrom {n : Nat} {X₀ : Env .anon} (k : Fin n)
    {leafEnvs : Fin n → Env .anon} {X envLeaf' X' : Env .anon}
    (hpart : PartitionScheduleFromMove1 n X₀ leafEnvs X)
    (hleaf : LeafScheduleMove1 (leafEnvs k) X envLeaf' X') :
    PartitionScheduleFromMove1 n X₀ (fun j => if j = k then envLeaf' else leafEnvs j) X' := by
  induction hleaf with
  | refl =>
    have hfun : (fun j => if j = k then leafEnvs k else leafEnvs j) = leafEnvs := by
      funext j; by_cases hjk : j = k <;> simp [hjk]
    rw [hfun]; exact hpart
  | @step e1 X1 e2 X2 _ hstep ih =>
    have hstepAt : LeafStepMove1 ((fun j => if j = k then e1 else leafEnvs j) k) X1 e2 X2 := by
      simpa only [↓reduceIte] using hstep
    have hnext := PartitionScheduleFromMove1.step ih (PartitionStepMove1.ofLeaf k hstepAt)
    have hfun : (fun j => if j = k then e2 else if j = k then e1 else leafEnvs j) =
        (fun j => if j = k then e2 else leafEnvs j) := by
      funext j; by_cases hjk : j = k <;> simp [hjk]
    rw [hfun] at hnext; exact hnext

theorem partitionScheduleFromMove1_envModelT (W : Type u) [SetTheory W] {n : Nat}
    {X₀ : Env .anon} {leafEnvs : Fin n → Env .anon} {X : Env .anon}
    (hM0 : EnvModelT W .verified X₀)
    (hsched : PartitionScheduleFromMove1 n X₀ leafEnvs X) :
    EnvModelT W .verified X ∧
    (∀ j : Fin n, EnvExtCoherent (leafEnvs j) X) ∧
    Nonempty (Ix.Kernel.Model W X) ∧
    Ix.Kernel.Consistent X ∧
    (∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False) := by
  have hcore : EnvModelT W .verified X ∧ ∀ j : Fin n, EnvExtCoherent (leafEnvs j) X := by
    induction hsched with
    | empty => exact ⟨hM0, fun _ => EnvExtCoherent.of_envExt (envExt_empty X₀)⟩
    | step _ hstep ih =>
      cases hstep with
      | ofLeaf k hleaf =>
        obtain ⟨hXX', hM', hx'⟩ := leafStepMove1_envModelT hleaf ih.1 (ih.2 k)
        refine ⟨hM', fun j => ?_⟩
        dsimp only
        by_cases hjk : j = k
        · rw [ite_eq_left hjk]; exact hx'
        · rw [ite_eq_right hjk]; exact (ih.2 j).trans (EnvExtCoherent.of_envExt hXX')
  obtain ⟨hM, hExt⟩ := hcore
  have hM' := hM
  obtain ⟨⟨mp, _⟩, _⟩ := hM'
  refine ⟨hM, hExt, ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩,
    fun c hc hty => no_constant_of_False mp c hc hty,
    fun c hc hty => no_constant_of_Empty mp c hc hty⟩

theorem partitionScheduleFromMove1_const_origin {n : Nat} {X₀ X_final : Env .anon}
    {leafEnvs : Fin n → Env .anon}
    (hSched : PartitionScheduleFromMove1 n X₀ leafEnvs X_final) :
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
      | owned _ _ _ _ _ _ _ _ _ hcheck _ _ _ hXeq =>
        rcases hXeq with ⟨_, rfl⟩ | ⟨added, hEnvEq, hX'Eq⟩
        · exact ih c hc
        · rw [hX'Eq] at hc
          rcases List.mem_append.mp hc with hInAdd | hInPrev
          · exact Or.inr ⟨_, _, _, _, _, _, _, _, _, _, added, hcheck, hEnvEq, hInAdd⟩
          · exact ih c hInPrev

/-! ### 8.2 Constructive `addedSlice`, `AssumedBatchCoherentMove1`, & Step-Level Gluing Builders -/

/-- Exact slice of constants prepended when advancing a leaf environment from `envLeaf` to `env1`. -/
def addedSlice (envLeaf env1 : Env .anon) : List (ConstantInfo .anon) :=
  env1.consts.take (env1.consts.length - envLeaf.consts.length)

theorem addedSlice_append (envLeaf : Env .anon) (added : List (ConstantInfo .anon)) :
    addedSlice envLeaf ⟨added ++ envLeaf.consts⟩ = added := by
  unfold addedSlice
  simp only [List.length_append, Nat.add_sub_cancel]
  exact List.take_left

theorem addedSlice_self (envLeaf : Env .anon) : addedSlice envLeaf envLeaf = [] := by
  unfold addedSlice; simp only [Nat.sub_self, List.take_zero]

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
    (hrun : DeclRunJ (Semantics.rulesJNDIn X) (IndRoutesJ Semantics.rulesJND env) env d env1) :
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
      obtain ⟨added, hEq, _⟩ := IndRoutesJ.congr_cohEquiv_rulesJND (EnvCohEquiv.refl env) hrun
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
      refine ⟨type', value', hcv.2.2.2.2.2.2.1, ?_⟩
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

/-- **`NoLateModel`-free freshness predicate for a Move 1 owned declaration step.** -/
def OwnedDeclFreshMove1 (X : Env .anon) (d : Declaration .anon)
    (added : List (ConstantInfo .anon)) : Prop :=
  DeclFresh X d ∧
  (∀ block nP, d = .indDecl block nP → basisPinHit block = none → IndBlockFreshNonTwin X block nP) ∧
  (∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → X.find? (projTableName cv.name) = none)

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
    (hM : EnvModelT V .verified X)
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
    EnvModelT V .verified X' ∧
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
      EnvExt.refl X, hM, hx, .refl, fun _ hm => nomatch hm⟩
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
    have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM).wf
    have hnat1 : ctx1.natOps = ctx.natOps := checkDeclTrieFinal_natOps hchk
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, _, hstep1⟩ :=
      checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hSlice : env1 = ⟨addedSlice envLeaf env1 ++ envLeaf.consts⟩ := by
      rcases hstep1 with rfl | hrun
      · rw [addedSlice_self]; rfl
      · exact declRunJ_rulesJNDIn_addedSlice hrun
    have hS1 : StoreInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hS
      · exact declRunJ_rulesJNDIn_preserves_storeInv hS hrun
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
    obtain ⟨X₁, hXX₁, hx₁, hM₁, hprimX₁, hrel₁⟩ :=
      partition_owned_step_envModelT_move1 hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX
        hchk hx (Or.inl ⟨hntD, hfresh.2.1⟩) hfresh.1 hfreshPt hM
    let X1 : Env .anon := ⟨addedSlice envLeaf env1 ++ X.consts⟩
    have hEqX : X1 = X₁ := by
      rcases hrel₁ with ⟨heL, rfl⟩ | ⟨a2, h2, rfl⟩
      · subst heL; simp only [X1, addedSlice_self, List.nil_append]
      · have haEq : addedSlice envLeaf env1 = a2 := by rw [h2, addedSlice_append]
        simp only [X1, haEq]
    have hXX1 : EnvExt X X1 := hEqX.symm ▸ hXX₁
    have hM1 : EnvModelT V .verified X1 := hEqX.symm ▸ hM₁
    have hx1 : EnvExtCoherent env1 X1 := hEqX.symm ▸ hx₁
    have hprimX1 : PrimEnableValidND ctx1.prim X1 := hp1.symm ▸ hEqX.symm ▸ hprimX₁
    have hlstep1 : LeafStepMove1 envLeaf X env1 X1 :=
      .owned hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX hchk
        (Or.inl ⟨hntD, hfresh.2.1⟩) hfresh.1 hfreshPt (Or.inr ⟨addedSlice envLeaf env1, hSlice, rfl⟩)
    have hkept1 : DeclKeptIn env1 d :=
      checkDeclTrieFinal_keptIn_natOpt hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hnat2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hntRest hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, hnat2.trans hnat1, Nat.le_trans hle1 hle2,
      ht1 ▸ hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hXX1.trans hX12, hM2, hx2,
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
    have hSCX : StoreClosed X := StoreClosed.of_envWF (EnvModelT.storeInv hM).wf
    have hnat1 : ctx1.natOps = ctx.natOps := checkDeclTrieFinal_natOps hchk
    obtain ⟨_, hp1, hle1, hag1, hcaps1, hrc1, _, _, hstep1⟩ :=
      checkDeclTrieFinal_step_rulesJNDIn_natOpt hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hSlice : env1 = ⟨addedSlice envLeaf env1 ++ envLeaf.consts⟩ := by
      rcases hstep1 with rfl | hrun
      · rw [addedSlice_self]; rfl
      · exact declRunJ_rulesJNDIn_addedSlice hrun
    have hS1 : StoreInv env1 := by
      rcases hstep1 with rfl | hrun
      · exact hS
      · exact declRunJ_rulesJNDIn_preserves_storeInv hS hrun
    have hnop1 : ctx1.natOps = true → NatOpGuardInv env1 := fun h1 => by
      have h0 : NatOpGuardInv envLeaf := hnop (hnat1 ▸ h1)
      rcases hstep1 with rfl | hrun
      · exact h0
      · exact declRunJ_rulesJNDIn_preserves_natOpGuardInv h0 hrun
    have hlstep1 : LeafStepMove1 envLeaf X env1 X :=
      .ownedIdemp hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hprimX hchk hSlice hcoh
    obtain ⟨hXX1, hM1, hx1⟩ := leafStepMove1_envModelT hlstep1 hM hx
    have hprimX1 : PrimEnableValidND ctx1.prim X := hp1.symm ▸ hprimX
    have hkept1 : DeclKeptIn env1 d :=
      checkDeclTrieFinal_keptIn_natOpt hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop
        (EnvExtAssumed.of_envExtCoherent hx) hSCX hprimX hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hnat2, hle2, hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hntRest hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, hnat2.trans hnat1, Nat.le_trans hle1 hle2,
      ht1 ▸ hag2, hcaps2, hS2, hrc2, hnop2, hprimX2, hXX1.trans hX12, hM2, hx2,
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
    (hM : EnvModelT V .verified X)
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
    EnvModelT V .verified X' ∧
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
      FinalEnvAgree.of_caps hinv hag hnlaEnd hcaps, hprimX, EnvExt.refl X, hM, hx, .refl,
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
      henv1 ▸ storeInv_installIdempSpec_of_coherent hS (EnvModelT.storeInv hM) hx hbatch.coh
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
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hntRest hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
      hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hx2,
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
    obtain ⟨_, hp1, _, hle1, hag1, hcaps1, hS1, hrc1, hnop1, hprimX1, hXX1, hM1, hx1, hsched1, hkept1⟩ :=
      checkDeclsTrieFinalLoop_move1_sound hdsCov hntHead hinv hwfT hag hnlaLim1 hcaps
        hS hrc hnop hprimX hM hx hchk
    have hag1' : EnvAgree ctx1.trie limit1 env1 := ht1.symm ▸ hag1
    obtain ⟨ht2, hp2, hle2, hag2, hcaps2, hrc2, hfa2, hprimX2, hX12, hM2, hx2, hsched2, hkeptRest⟩ :=
      ih hntRest hinv1 hwfT1 hag1' hnlaEnd1 hcaps1 hS1 hrc1 hnop1 hprimX1 hM1 hx1 h
    refine ⟨ht2.trans ht1, hp2.trans hp1, Nat.le_trans hle1 hle2, ht1 ▸ hag2,
      hcaps2, hrc2, hfa2, hprimX2, hXX1.trans hX12, hM2, hx2, hsched1.trans hsched2, ?_⟩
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
inductive ShardMove1Step (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords)
    (res : FinalEnv .anon × Env .anon) (X X' : Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (planned : List (ConstantInfo .anon))
      (hbuild : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk))
      (hplan : planDeclsFinalFrom preOk KeyTrie.empty Env.empty ds = some planned)
      (hrun : runCertifiedKernelTrie preOk ev ds = some res)
      (hseeds : seedsStored rt blake3PureWords st res.1.trie seeds = true)
      (hcov : DeclsMove1Covered claimKernelFuel preOk ev (mkFinalEnv (mkFinalTrie planned) 0)
        0 Env.empty X ds X') :
      ShardMove1Step rt st seeds res X X'
  | compositional (allowNativePrims : Bool)
      (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep)
      (hplan : planInterleavedLoop rt blake3PureWords st
        (resolveEvEntries rt blake3PureWords st rt.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps))
      (hrun : runInterleavedWith allowNativePrims rt blake3PureWords st = some res)
      (hseeds : seedsStored rt blake3PureWords st res.1.trie seeds = true)
      (hcov : StepsMove1Covered
        (resolveEvEntries rt blake3PureWords st rt.evidence).1
        (mkFinalEnvWithPrim
          (match allowNativePrims with
           | true => primEnableForPlan (mkFinalTrie planned) steps
           | false => PrimEnable.none)
          (mkFinalTrie planned) 0)
        0 Env.empty X steps X') :
      ShardMove1Step rt st seeds res X X'

theorem shardMove1Step_advance (V : Type w) [SetTheory V]
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {res : FinalEnv .anon × Env .anon} {X X' : Env .anon}
    (hM : EnvModelT V .verified X)
    (hPrimX : ∀ p : PrimEnable, PrimEnableValidND p X)
    (hStep : ShardMove1Step rt st seeds res X X') :
    EnvExt X X' ∧
    EnvModelT V .verified X' ∧
    EnvExtCoherent res.2 X' ∧
    (∀ a ∈ seeds, SeedStoredInEnv rt blake3PureWords st X' a) ∧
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
          obtain ⟨ht', _, _, _, hag', _, _, _, _, _, hXX', hM', hx', hsched, hkept⟩ :=
            checkDeclsTrieFinalLoop_move1_sound hcov hntAll hinv hwfT hag0 hnlaEnd hcaps0
              StoreInv.empty RecCtorsResolved.empty (fun _ => NatOpGuardInv.empty)
              (hPrimX PrimEnable.none) hM (EnvExtCoherent.of_envExt (envExt_empty X)) hl
          have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
            rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
          exact ⟨hXX', hM', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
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
        (resolveEvEntries rt blake3PureWords st rt.evidence).1
        (mkFinalEnvWithPrim p (mkFinalTrie planned) 0)
        0 Env.empty X steps X' := by
      cases allowNativePrims <;> exact hcov
    have hrun' : (match execInterleavedFinalLoop (resolveEvEntries rt blake3PureWords st rt.evidence).1
          (mkFinalEnvWithPrim p (mkFinalTrie planned) 0, 0, Env.empty) steps with
        | none => none
        | some (ctx', limit', env') =>
          match Nat.beq limit' planned.length with
          | true => some (ctx', env')
          | false => none) = some res := by
      cases allowNativePrims <;> exact hrun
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
        obtain ⟨ht', _, _, hag', _, _, _, _, hXX', hM', hx', hsched, hkept⟩ :=
          execInterleavedFinalLoop_move1_sound hcov' hntAll hinv hwfT hag0 hnlaEnd hcaps0
            StoreInv.empty RecCtorsResolved.empty (fun _ => NatOpGuardInv.empty)
            (hPrimX p) hM (EnvExtCoherent.of_envExt (envExt_empty X)) hexec
        have hFindEq : ∀ k, finalFind? ctx'.trie k = env'.find? k := fun k => by
          rw [ht']; exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
        exact ⟨hXX', hM', hx', seedsStored_to_glued_coherent hFindEq hx' hseeds, hsched,
          .compositional allowNativePrims planned steps hplan (fun ds effPre hs d hd => (hkept ds effPre hs d hd).2)⟩

/-- Multi-shard Move 1 topological DAG chain (`PartitionMove1DAG`), completely universe-free! -/
inductive PartitionMove1DAG (rtB : WRoleTable) :
    Env .anon → List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon)) →
    Env .anon → Prop where
  | nil (X : Env .anon) : PartitionMove1DAG rtB X [] X
  | cons {X X1 Xfin : Env .anon}
      {st : LoadedEnv} {seeds : List DigestWords} {res : FinalEnv .anon × Env .anon}
      {rest : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
      (hstep : ShardMove1Step rtB st seeds res X X1)
      (hrest : PartitionMove1DAG rtB X1 rest Xfin) :
      PartitionMove1DAG rtB X ((st, seeds, res) :: rest) Xfin

theorem PartitionMove1DAG.of_indexed {rtB : WRoleTable} {X₀ : Env .anon}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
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
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (hM0 : EnvModelT V .verified X₀)
    (hPrimExt : ∀ X, EnvExt X₀ X → ∀ p : PrimEnable, PrimEnableValidND p X)
    (hDAG : PartitionMove1DAG rtB X₀ execs Xfin) :
    EnvExt X₀ Xfin ∧
    EnvModelT V .verified Xfin ∧
    PartitionScheduleFromMove1 execs.length X₀ (fun j => (execs[j.1]'j.2).2.2.2) Xfin ∧
    (∀ j : Fin execs.length, EnvExtCoherent (execs[j.1]'j.2).2.2.2 Xfin) ∧
    (∀ j : Fin execs.length, ∀ a ∈ (execs[j.1]'j.2).2.1,
      SeedStoredInEnv rtB blake3PureWords (execs[j.1]'j.2).1 Xfin a) ∧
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
  induction hDAG with
  | nil X =>
    have hFun : (fun j : Fin ([] : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))).length =>
        (([] : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon)))[j.1]'j.2).2.2.2) =
        (fun _ => Env.empty) := by
      funext j; exact Fin.elim0 j
    rw [hFun]
    exact ⟨EnvExt.refl X, hM0, .empty, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | @cons X X1 Xfin st seeds res rest hstep hrest ih =>
    obtain ⟨hXX1, hM1, hx1, hSeeds1, hLeaf1, hKept1⟩ :=
      shardMove1Step_advance V hM0 (hPrimExt X (EnvExt.refl X)) hstep
    obtain ⟨hX1Fin, hMFin, hTailSched, hTailExt, hTailSeeds, hTailKept⟩ :=
      ih hM1 (fun Y hExt1 => hPrimExt Y (hXX1.trans hExt1))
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
    refine ⟨hXX1.trans hX1Fin, hMFin, hAllSched, ?_, ?_, ?_⟩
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
    (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))),
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    ∃ X_fin, PartitionMove1DAG rtB resB.2 execs X_fin

private theorem forall₂_shardPreparedAt_unique_m1 {rtB : WRoleTable} {b : Address}
    {shards : List ShardLeafInput}
    {execs1 execs2 : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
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
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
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
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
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
      obtain ⟨hMBV, _, _, hFindB⟩ := runCertifiedKernelTrie_envModelT_facts V hBindW.2.2.2.2.1
      obtain ⟨hExtB, hMFin, hSchedEx, hExtEx, hSeedsEx, hKeptEx⟩ :=
        partitionMove1DAG_sound V hMBV hPrimExt hDAG
      obtain ⟨bsB, hrBsB, _, hhBsB, hpBsB, hcBsB⟩ := loadRoleTableStore_bytes hPart.bindOk hBindW.1
      have hBindSeeds0 : ∀ s ∈ nonInertBindingAddrs rtB.bound,
          SeedStoredInEnv rtB blake3PureWords stB resB.2 s :=
        seedsStored_to_glued hFindB (EnvExtThmBlind.refl resB.2) hBindW.2.2.2.2.2.2
      have hUniv : ∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final) := by
        intro W _
        have hMBW : EnvModelT W .verified resB.2 :=
          (runCertifiedKernelTrie_envModelT_facts W hBindW.2.2.2.2.1).1
        exact (partitionScheduleFromMove1_envModelT W hMBW hSchedEx).2.2.1
      obtain ⟨_, _, _, hCons, hNoEmpty⟩ := partitionScheduleFromMove1_envModelT V hMBV hSchedEx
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
            cases hok : (loadAssumptionTreeStore (shards[0]'hpos).params.index (digestWordsOfAddress root)).ok with
            | false => rw [hok] at hSm0; exact nomatch hSm0
            | true =>
              rw [hok] at hSm0; dsimp only at hSm0
              cases hlv : (loadAssumptionTreeStore (shards[0]'hpos).params.index (digestWordsOfAddress root)).leaves with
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
          exact SeedStoredInEnv.not_empty rtB blake3PureWords (execs[0]'(hLen ▸ hpos)).1 a0 hst0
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
      addressBlake3_eq_of_blake3PureWords_eq hbSize hHashBsB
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
              (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))),
              shards.map (fun s => (s.claimBytes, s.claim)) =
                subE.map (fun e => (e.claimBytes, e.claim)) ∧
              (∀ s ∈ shards,
                ParamsByteListOk s.params ∧
                Ix.Claim.de s.claimBytes = .ok s.claim ∧
                ShardClaimInScope b s.claim ∧
                let d := digestWordsOfAddress (Address.blake3Pure s.claimBytes)
                IxCCAiur.IxVM.verify s.params d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) ∧
              List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs ∧
              List.Forall₂ (fun _ s =>
                ∀ a raw, s.params.index.readConst a = some raw → byteArrayOfByteList raw ∈ hashed)
                subE shards ∧
              List.Forall₂ (fun e ex =>
                ∀ s ∈ e.seeds, s.hash.size = 32 ∧ digestWordsOfAddress s ∈ ex.2.1)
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
          hToParams e.claimDigest e.claimBytes e.claim blobs rfl hVerdictK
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
        rcases verifyShard_unpack_runHashed (hashed := hashed) (refs := refs) (s := sLeafK)
            hokK (hBlobsSub _ hClaimInK) hRefKMem hDeK hScopeK hVerK with
          hCol | ⟨rtK, stK, seedsK, resK, hPrepK⟩
        · exact Or.inl hCol
        · obtain ⟨bsK, hrBsK, hokBsK, hHashBsK, hParseBsK, _⟩ :=
            loadRoleTableStore_bytes hokK hPrepK.1
          have hAddrK : Address.blake3Pure (byteArrayOfByteList bsK) = b :=
            addressBlake3_eq_of_blake3PureWords_eq hbSize hHashBsK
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
                · exact ⟨hokK, hDeK, hScopeK, hVerK⟩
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
      have hMBV0 : EnvModelT V0 .verified resB.2 :=
        (runCertifiedKernelTrie_envModelT_facts V0 hBindW.2.2.2.2.1).1
      obtain ⟨_, _, hSchedEx, _, hSeedsEx, _⟩ :=
        partitionMove1DAG_sound V0 hMBV0 hPrimExt hDAG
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
          (fun raw hrc => hConstK (digestWordsOfAddress s) raw hrc)
          (fun raw c ms hrc hde hc =>
            hCidx (entries[k]'hkE) (shards[k]'hkSh).params s raw c ms
              (List.getElem_mem hkE) hokK hVerK hrc hde hc)
          (hSeedsEx ⟨k, hkEx⟩ (digestWordsOfAddress s) hAlignK.2)
      · intro W _
        exact (partitionScheduleFromMove1_envModelT W
          (runCertifiedKernelTrie_envModelT_facts W hBindW.2.2.2.2.1).1 hSchedEx).2.2.1

/-- **Concrete `VSet.{u}` Move 1 `CompiledPartitionCoherence` Discharger (`compiledPartitionCoherence_move1_VSet`)**. -/
theorem compiledPartitionCoherence_move1_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{v})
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
                wSingletonToDeclPreWith rtB (leafSts j).modelKeys a lc.c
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
      SeedStoredInEnv default blake3PureWords witnessStDefn ⟨[witnessCi4, witnessCi1]⟩ witnessAddr1 ∧
      SeedStoredInEnv default blake3PureWords witnessStAssumedAndOwned ⟨[witnessCi4, witnessCi1]⟩ witnessAddr4 := by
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
  have hrun1 : runInterleavedWith false default blake3PureWords witnessStDefn = some res1 := by
    have hev : resolveEvEntries default blake3PureWords witnessStDefn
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
  have hrun2 : runInterleavedWith false default blake3PureWords witnessStAssumedAndOwned = some res2 := by
    have hev : resolveEvEntries default blake3PureWords witnessStAssumedAndOwned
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
  obtain ⟨_, hM1, _, hS1, hL1, _⟩ :=
    shardMove1Step_advance Ix.Kernel.VSet.{u} (EnvModelT.empty (V := Ix.Kernel.VSet.{u}))
      (fun p => hPrimX Env.empty (EnvExt.refl _) p (Or.inl rfl)) hStep1
  obtain ⟨hX12, hM2, _, hS2, _, _⟩ :=
    shardMove1Step_advance Ix.Kernel.VSet.{u} hM1
      (fun p => hPrimX ⟨[witnessCi1]⟩ (envExt_empty _) p (Or.inr rfl)) hStep2
  have hCons2 : Ix.Kernel.Consistent ⟨[witnessCi4, witnessCi1]⟩ := by
    obtain ⟨⟨mp, _⟩, _⟩ := hM2
    exact fun c hc hty => no_constant_of_False mp c hc hty
  exact ⟨res1, res2, hDAG, hM2, hCons2,
    (hS1 witnessAddr1 List.mem_cons_self).weaken hX12,
    hS2 witnessAddr4 List.mem_cons_self⟩

end Move1PartitionDischarge

/-! ### 8.5 Axiom Hygiene Fences for Section 8 (`#guard_msgs in #print axioms`) -/

/-- info: 'IxCCAiur.IxVM.PartitionGlue.convertMutsIndBlock_nonTwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms convertMutsIndBlock_nonTwin

/-- info: 'IxCCAiur.IxVM.PartitionGlue.buildOwnedDeclsAt_nonTwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms buildOwnedDeclsAt_nonTwin

/-- info: 'IxCCAiur.IxVM.PartitionGlue.buildDeclsFromLoaded_nonTwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms buildDeclsFromLoaded_nonTwin

/-- info: 'IxCCAiur.IxVM.PartitionGlue.planInterleavedLoop_nonTwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms planInterleavedLoop_nonTwin

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partition_owned_step_envModelT_move1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partition_owned_step_envModelT_move1

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionScheduleFromMove1_envModelT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionScheduleFromMove1_envModelT

/-- info: 'IxCCAiur.IxVM.PartitionGlue.checkDeclsTrieFinalLoop_move1_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checkDeclsTrieFinalLoop_move1_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.execInterleavedFinalLoop_move1_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms execInterleavedFinalLoop_move1_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionMove1DAG_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionMove1DAG_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_move1_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_no_assumed_only_const_in_glued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_move1_no_assumed_only_const_in_glued

/-- info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_move1_of_partitionGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compiledPartitionCoherence_move1_of_partitionGlue

/-- info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_move1_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compiledPartitionCoherence_move1_VSet

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_VSet_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_move1_VSet_no_False

/-- info: 'IxCCAiur.IxVM.PartitionGlue.move1_prod_nonProp_coherence_witness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms move1_prod_nonProp_coherence_witness

/-- info: 'IxCCAiur.IxVM.PartitionGlue.move1_validator3_assumed_natAdd_no_natOpGuard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms move1_validator3_assumed_natAdd_no_natOpGuard

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionMove1_two_shard_VSet_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionMove1_two_shard_VSet_witness


/-! ## Section 8.6: Constructive Discharge of `PartitionMove1Closed` (`P0-2`)

Derives `PartitionMove1Closed pBind b shards` (and hence `gluePartition_move1_sound`,
`compiledPartitionCoherence_move1_VSet`, and `gluePartition_move1_VSet_no_False`) **constructively**
directly from `VerifiedPartition` plus concrete, non-circular cross-shard predicates:
- `PartitionLoadedCollision` (verifier-authenticated BLAKE3 collision disjunct);
- `AuxOwnedByInd` & `BasisClosed` (pure kernel glued-env structural invariants, proved for `resB.2`
  and preserved across every accepted `checkDeclTrieFinal` step);
- `PartitionChannelConsistent` (Channel 3 `hintTag` + Channel 7 `modelKeys`/`majorIndInfo` agreement);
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
loaded distinct `ByteList`s via authenticated `readConst` / `readBlob` at the same `DigestWords`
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
        hne, hEq⟩
    · exact ⟨byteArrayOfByteList bs₁,
        hSubParam p₁ hp₁ _ (mem_paramsHashedBytes_blobs (index_blobs_mem (readAuth_sound hr1).1)),
        byteArrayOfByteList bs₂,
        hSubParam p₂ hp₂ _ (mem_paramsHashedBytes_blobs (index_blobs_mem (readAuth_sound hr2).1)),
        hne, hEq⟩

theorem no_partitionLoadedCollision_readConst_eq
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hNoCol : ¬ PartitionLoadedCollision pBind bindRef b shards)
    {p₁ p₂ : VerifyParams} {addr : DigestWords} {bs₁ bs₂ : ByteList}
    (hp₁ : p₁ ∈ pBind :: shards.map (·.params)) (hp₂ : p₂ ∈ pBind :: shards.map (·.params))
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (h1 : p₁.index.readConst addr = some bs₁) (h2 : p₂.index.readConst addr = some bs₂) :
    bs₁ = bs₂ := by
  obtain ⟨hlk1, hh1⟩ := readAuth_sound h1
  obtain ⟨hlk2, hh2⟩ := readAuth_sound h2
  have hokBs1 : ByteListOk bs₁ := hok₁.2.1 (addr, bs₁) (index_consts_mem hlk1)
  have hokBs2 : ByteListOk bs₂ := hok₂.2.1 (addr, bs₂) (index_consts_mem hlk2)
  by_cases hbaEq : byteArrayOfByteList bs₁ = byteArrayOfByteList bs₂
  · rw [← byteListOfByteArray_ofByteList hokBs1, hbaEq, byteListOfByteArray_ofByteList hokBs2]
  · exact absurd (Or.inr ⟨p₁, p₂, bs₁, bs₂, hp₁, hp₂, Or.inl ⟨addr, h1, h2⟩, hbaEq,
      addressBlake3_eq_of_blake3PureWords_eq_words (hh1.trans hh2.symm)⟩) hNoCol

theorem no_partitionLoadedCollision_readBlob_eq
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hNoCol : ¬ PartitionLoadedCollision pBind bindRef b shards)
    {p₁ p₂ : VerifyParams} {addr : DigestWords} {bs₁ bs₂ : ByteList}
    (hp₁ : p₁ ∈ pBind :: shards.map (·.params)) (hp₂ : p₂ ∈ pBind :: shards.map (·.params))
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (h1 : p₁.index.readBlob addr = some bs₁) (h2 : p₂.index.readBlob addr = some bs₂) :
    bs₁ = bs₂ := by
  obtain ⟨hlk1, hh1⟩ := readAuth_sound h1
  obtain ⟨hlk2, hh2⟩ := readAuth_sound h2
  have hokBs1 : ByteListOk bs₁ := hok₁.2.2.1 (addr, bs₁) (index_blobs_mem hlk1)
  have hokBs2 : ByteListOk bs₂ := hok₂.2.2.1 (addr, bs₂) (index_blobs_mem hlk2)
  by_cases hbaEq : byteArrayOfByteList bs₁ = byteArrayOfByteList bs₂
  · rw [← byteListOfByteArray_ofByteList hokBs1, hbaEq, byteListOfByteArray_ofByteList hokBs2]
  · exact absurd (Or.inr ⟨p₁, p₂, bs₁, bs₂, hp₁, hp₂, Or.inr ⟨addr, h1, h2⟩, hbaEq,
      addressBlake3_eq_of_blake3PureWords_eq_words (hh1.trans hh2.symm)⟩) hNoCol

/-! ### 8.6.2 Pure Kernel Glued-Env Invariants (`AuxOwnedByInd`, `BasisClosed`) & `checkDeclTrieFinal` Added-Slice Characterization -/

/-- **Auxiliary-key ownership invariant (`AuxOwnedByInd`)**:
every `projTableName T` stored in `X` has its owning inductive `T` already stored in `X`,
and no `projFnName T j` is ever stored in `X` (`checkConstantValFinal` / `checkConstantValFast`
rejects both `projTableName` and `projFnName`, and `checkStructProjTableFast` only emits
`.projInfo` alongside its inductive `T`). -/
structure AuxOwnedByInd (X : Env .anon) : Prop where
  projTable : ∀ T, X.find? T = none → X.find? (projTableName T) = none
  noProjFn : ∀ T j, X.find? (projFnName T j) = none
  onlyProj : ∀ T c, X.find? (projTableName T) = some c → ∃ tbl, c = .projInfo tbl

/-- **Atomic basis-family invariant (`BasisClosed`)**:
every pinned `BasisKind` (`Nat`, `Eq`, `PUnit`, `Empty`, `False`, `Quot`) is either wholly installed
verbatim in `X` or wholly absent from `X`, and never carries a `projTableName` entry in `X`. -/
structure BasisClosed (X : Env .anon) : Prop where
  allOrNone : ∀ bk : BasisKind,
    (∀ c ∈ (bk.declsA (md := .anon)), X.find? c.name = some c) ∨
    (∀ c ∈ (bk.declsA (md := .anon)), X.find? c.name = none)
  noProjTable : ∀ bk : BasisKind, ∀ c ∈ (bk.declsA (md := .anon)),
    X.find? (projTableName c.name) = none

theorem auxOwnedByInd_empty : AuxOwnedByInd (Env.empty (md := .anon)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => nomatch h⟩

theorem basisClosed_empty : BasisClosed (Env.empty (md := .anon)) :=
  ⟨fun _ => Or.inr (fun _ _ => rfl), fun _ _ _ => rfl⟩

theorem keyIsProjFnShapeFO_projTableName (T : Key .anon) :
    keyIsProjFnShapeFO (projTableName T) = true := rfl

theorem keyIsProjFnShapeFO_projFnName (T : Key .anon) (j : Nat) :
    keyIsProjFnShapeFO (projFnName T j) = true := rfl

theorem ne_projTableName_of_keyIsProjFnShapeFO_false {k : Key .anon}
    (h : keyIsProjFnShapeFO k = false) (T : Key .anon) : k ≠ projTableName T := by
  intro hEq; rw [hEq, keyIsProjFnShapeFO_projTableName] at h; exact nomatch h

theorem ne_projFnName_of_keyIsProjFnShapeFO_false {k : Key .anon}
    (h : keyIsProjFnShapeFO k = false) (T : Key .anon) (j : Nat) : k ≠ projFnName T j := by
  intro hEq; rw [hEq, keyIsProjFnShapeFO_projFnName] at h; exact nomatch h

theorem projTableName_ne_projFnName (T₁ T₂ : Key .anon) (j : Nat) :
    projTableName T₁ ≠ projFnName T₂ j := by
  intro hEq; cases hEq

theorem basisKind_declsA_disjoint {bk₁ bk₂ : BasisKind} (hne : bk₁ ≠ bk₂) :
    ∀ c₁ ∈ (bk₁.declsA (md := .anon)), ∀ c₂ ∈ (bk₂.declsA (md := .anon)), c₁.name ≠ c₂.name := by
  cases bk₁ <;> cases bk₂
  all_goals first
    | exact absurd rfl hne
    | (intro c₁ h1 c₂ h2
       simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
       rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
         rcases h2 with rfl | rfl | rfl | rfl | rfl <;> decide)

theorem basisKind_declsA_nodup (bk : BasisKind) :
    ((bk.declsA (md := .anon)).map ConstantInfo.name).Nodup := by
  cases bk <;> decide

theorem basisKind_declsA_keyIsProjFnShapeFO_false (bk : BasisKind) :
    ∀ c ∈ (bk.declsA (md := .anon)), keyIsProjFnShapeFO c.name = false := by
  cases bk <;> intro c hc <;>
    simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ne_basis_of_not_reserved {k : Key .anon}
    (h : keyListContainsFO reservedBasisNames k = false) (bk : BasisKind) :
    ∀ b ∈ (bk.declsA (md := .anon)), k ≠ b.name := by
  intro b hb hEq
  rw [hEq] at h
  have hRes := basisKind_declsA_all_reserved bk b hb
  rw [hRes] at h; exact nomatch h

private theorem env_find?_append_of_mem_left_nodup {xs : List (ConstantInfo .anon)} {X : Env .anon}
    (hnodup : (xs.map ConstantInfo.name).Nodup) {c : ConstantInfo .anon} (hc : c ∈ xs) :
    (⟨xs ++ X.consts⟩ : Env .anon).find? c.name = some c := by
  induction xs with
  | nil => exact nomatch hc
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hc with rfl | hrest
    · rw [List.cons_append, Env.find?_cons]; simp only [↓reduceIte]
    · rw [List.cons_append, Env.find?_cons]
      have hne : a.name ≠ c.name := fun hEq =>
        hnodup.1 (hEq ▸ List.mem_map.mpr ⟨c, hrest, rfl⟩)
      simp only [hne, ↓reduceIte]
      exact ih hnodup.2 hrest

private theorem env_find?_append_eq_right {xs : List (ConstantInfo .anon)} {X : Env .anon}
    {k : Key .anon} (hnone : ∀ c ∈ xs, c.name ≠ k) :
    (⟨xs ++ X.consts⟩ : Env .anon).find? k = X.find? k := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.cons_append, Env.find?_cons]
    have hne : a.name ≠ k := hnone a List.mem_cons_self
    simp only [hne, ↓reduceIte]
    exact ih (fun c hc => hnone c (List.mem_cons_of_mem _ hc))

private theorem env_find?_append_isSome_of_mem {xs : List (ConstantInfo .anon)} {X : Env .anon}
    {c : ConstantInfo .anon} (hc : c ∈ xs) :
    ((⟨xs ++ X.consts⟩ : Env .anon).find? c.name).isSome = true := by
  induction xs with
  | nil => exact nomatch hc
  | cons a rest ih =>
    rw [List.cons_append, Env.find?_cons]
    by_cases hEq : a.name = c.name
    · simp only [hEq, ↓reduceIte]; rfl
    · simp only [hEq, ↓reduceIte]
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact absurd rfl hEq
      · exact ih hrest

private theorem envExt_append_of_fresh_noBackTable {xs : List (ConstantInfo .anon)} {X : Env .anon}
    (hfresh : ∀ c ∈ xs, X.find? c.name = none)
    (hnoBack : ∀ c ∈ xs, ∀ T cv caps, X.find? T = some (.indInfo cv caps) → c.name ≠ projTableName T) :
    EnvExt X ⟨xs ++ X.consts⟩ where
  find := fun {k} {c} hf => by
    rw [env_find?_append_eq_right]
    · exact hf
    · intro a ha hEq
      have hn := hfresh a ha
      rw [hEq, hf] at hn; exact nomatch hn
  tables := fun {T} {cv} {caps} hf =>
    env_find?_append_eq_right (fun c hc => hnoBack c hc T cv caps hf)

/-- Facts extracted directly from `checkConstantValFinal` (purely syntactic, zero `SetTheory`). -/
private theorem checkConstantValFinal_props {fuel : Nat} {pre : Bool} {ctx : FinalEnv .anon}
    {limit : Nat} {cv cvA : ConstantVal .anon}
    (h : checkConstantValFinal fuel pre ctx limit cv = .ok cvA) :
    cvA.name = cv.name ∧
    (indexedFind? ctx.trie limit cv.name).isSome = false ∧
    keyListContainsFO reservedBasisNames cv.name = false ∧
    keyIsProjFnShapeFO cv.name = false := by
  unfold checkConstantValFinal at h
  cases h1 : (indexedFind? ctx.trie limit cv.name).isSome with
  | true => simp only [h1, ↓reduceIte] at h; exact nomatch h
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : keyListContainsFO reservedBasisNames cv.name with
    | true => simp only [h2, ↓reduceIte] at h; exact nomatch h
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : keyIsProjFnShapeFO cv.name with
      | true => simp only [h3, ↓reduceIte] at h; exact nomatch h
      | false =>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        have hname : cvA.name = cv.name := by
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          cases han : annotateFinal fuel ctx pre 0 cv.type with
          | error _ => rw [han] at h; exact nomatch h
          | ok ty' =>
            rw [han] at h; dsimp only at h
            split at h; · exact nomatch h
            cases hinf : inferFinal fuel ctx 0 ty' with
            | error _ => rw [hinf] at h; exact nomatch h
            | ok st =>
              rw [hinf] at h; dsimp only at h
              cases hens : ensureSortFinal fuel ctx 0 st with
              | error _ => rw [hens] at h; exact nomatch h
              | ok _ =>
                rw [hens] at h
                obtain rfl := SilentM.ok.inj h
                rfl
        exact ⟨hname, rfl, rfl, rfl⟩

/-- Facts extracted directly from `checkConstantValFast` (purely syntactic, zero `SetTheory`). -/
private theorem checkConstantValFast_props {trie : FinalTrie .anon} {cv cvA : ConstantVal .anon}
    {natOps : Bool} (h : checkConstantValFast trie cv natOps = .ok cvA) :
    cvA.name = cv.name ∧
    (indexedFind? trie 0 cv.name).isSome = false ∧
    keyListContainsFO reservedBasisNames cv.name = false ∧
    keyIsProjFnShapeFO cv.name = false := by
  unfold checkConstantValFast at h
  cases h1 : (indexedFind? trie 0 cv.name).isSome with
  | true => simp only [h1, ↓reduceIte] at h; exact nomatch h
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : keyListContainsFO reservedBasisNames cv.name with
    | true => simp only [h2, ↓reduceIte] at h; exact nomatch h
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : keyIsProjFnShapeFO cv.name with
      | true => simp only [h3, ↓reduceIte] at h; exact nomatch h
      | false =>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        have hname : cvA.name = cv.name := by
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          split at h; · exact nomatch h
          cases han : annotateFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) false 0 cv.type with
          | error _ => rw [han] at h; exact nomatch h
          | ok ty' =>
            rw [han] at h; dsimp only at h
            split at h; · exact nomatch h
            split at h; · exact nomatch h
            cases hinf : inferFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 ty' with
            | error _ => rw [hinf] at h; exact nomatch h
            | ok st =>
              rw [hinf] at h; dsimp only at h
              cases hens : ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps trie) 0 st with
              | error _ => rw [hens] at h; exact nomatch h
              | ok _ =>
                rw [hens] at h
                obtain rfl := SilentM.ok.inj h
                rfl
        exact ⟨hname, rfl, rfl, rfl⟩

private theorem checkSumTeleFallbackFast_props {trie : FinalTrie .anon}
    {cv cvTa0 cvTa : ConstantVal .anon} {nA : Nat} {s : Ix.Kernel.Level} {natOps : Bool}
    (h : checkSumTeleFallbackFast trie cv nA cvTa0 natOps = .ok (cvTa, s)) :
    cvTa.name = cv.name ∧
    keyListContainsFO reservedBasisNames cv.name = false ∧
    keyIsProjFnShapeFO cv.name = false := by
  unfold checkSumTeleFallbackFast at h
  cases hwt : whnfTelescopeFast trie natOps 0 nA cvTa0.type with
  | error _ => rw [hwt] at h; exact nomatch h
  | ok r =>
    rw [hwt] at h; dsimp only at h
    cases hcv : checkConstantValFast trie { cv with type := closeTelescope r.1 0 (.sort r.2) } natOps with
    | error _ => rw [hcv] at h; exact nomatch h
    | ok cvA =>
      rw [hcv] at h
      obtain ⟨rfl, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
      have ⟨hn, _, hr, hp⟩ := checkConstantValFast_props hcv
      exact ⟨hn, hr, hp⟩

private theorem checkSumTeleFast_props {trie : FinalTrie .anon}
    {cv cvTa0 cvTa : ConstantVal .anon} {nA : Nat} {s : Ix.Kernel.Level} {natOps : Bool}
    (h0 : cvTa0.name = cv.name ∧ keyListContainsFO reservedBasisNames cv.name = false ∧
      keyIsProjFnShapeFO cv.name = false)
    (h : checkSumTeleFast trie cv nA cvTa0 natOps = .ok (cvTa, s)) :
    cvTa.name = cv.name ∧
    keyListContainsFO reservedBasisNames cv.name = false ∧
    keyIsProjFnShapeFO cv.name = false := by
  unfold checkSumTeleFast at h
  cases hsp : stripPisFO nA cvTa0.type with
  | none => rw [hsp] at h; exact checkSumTeleFallbackFast_props h
  | some p =>
    obtain ⟨bs, e⟩ := p
    rw [hsp] at h; dsimp only at h
    cases e with
    | sort s' =>
      obtain ⟨rfl, _⟩ := Prod.mk.inj (SilentM.ok.inj h)
      exact h0
    | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact checkSumTeleFallbackFast_props h

private theorem checkSumIndFast_props {env env₁ : Env .anon} {p p' : InductiveShape .anon}
    {isRec natOps : Bool} {cvTa : ConstantVal .anon}
    (h : checkSumIndFast env p isRec natOps = .ok (env₁, cvTa, p')) :
    env₁ = ⟨.indInfo cvTa (nativeCapsAtFO p' isRec) :: env.consts⟩ ∧
    cvTa.name = p.cvT.name ∧
    p'.cvT = p.cvT ∧
    p'.ctors = p.ctors ∧
    p'.cvR = p.cvR ∧
    p'.nP = p.nP ∧
    keyListContainsFO reservedBasisNames p.cvT.name = false ∧
    keyIsProjFnShapeFO p.cvT.name = false ∧
    env.find? p.cvT.name = none := by
  unfold checkSumIndFast at h; dsimp only at h
  cases hcv : checkConstantValFast (mkTrieOfEnv env) p.cvT natOps with
  | error _ => rw [hcv] at h; exact nomatch h
  | ok cvTa0 =>
    rw [hcv] at h; dsimp only at h
    obtain ⟨hn0, hfr0, hr0, hp0⟩ := checkConstantValFast_props hcv
    cases hst : checkSumTeleFast (mkTrieOfEnv env) p.cvT (p.nP + p.nIdx) cvTa0 natOps with
    | error _ => rw [hst] at h; exact nomatch h
    | ok pr =>
      obtain ⟨cvTa', s⟩ := pr
      rw [hst] at h; dsimp only at h
      obtain ⟨hn', hr', hp'⟩ := checkSumTeleFast_props ⟨hn0, hr0, hp0⟩ hst
      cases hsp : stripPisFO (p.nP + p.nIdx) cvTa'.type with
      | none => rw [hsp] at h; exact nomatch h
      | some sp =>
        rw [hsp] at h; dsimp only at h
        cases heq : exprEqFO sp.2 (.sort s) with
        | false => simp only [heq, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
        | true =>
          simp only [heq, ↓reduceIte] at h
          have hinj := SilentM.ok.inj h
          have he1 : env₁ = ⟨.indInfo cvTa' (nativeCapsAtFO (inductiveShapeWithSortFO p s) isRec) :: env.consts⟩ :=
            (congrArg Prod.fst hinj).symm
          have hcvEq : cvTa = cvTa' := (congrArg (fun x => x.2.1) hinj).symm
          have hpEq : p' = inductiveShapeWithSortFO p s := (congrArg (fun x => x.2.2) hinj).symm
          subst hcvEq; subst hpEq
          have hEnvNone : env.find? p.cvT.name = none := by
            rw [mkTrieOfEnv_agree env p.cvT.name] at hfr0
            cases hf : env.find? p.cvT.name with
            | none => rfl
            | some _ => rw [hf] at hfr0; exact nomatch hfr0
          exact ⟨he1, hn', rfl, rfl, rfl, rfl, hr', hp', hEnvNone⟩

private theorem normCtorValFast_name {trie : FinalTrie .anon} {T : Key .anon} {nP nF : Nat}
    {cvC cvCa cvOut : ConstantVal .anon} {natOps : Bool}
    (h0 : cvCa.name = cvC.name)
    (h : normCtorValFast trie T nP nF cvC cvCa natOps = .ok cvOut) :
    cvOut.name = cvC.name := by
  unfold normCtorValFast at h
  cases h1 : stripPisFO nP cvCa.type with
  | none => rw [h1] at h; exact nomatch h
  | some p =>
    rw [h1] at h; dsimp only at h
    cases h2 : openPisAtFvarsFO nP cvCa.type 0 with
    | none => rw [h2] at h; exact nomatch h
    | some q =>
      rw [h2] at h; dsimp only at h
      cases h3 : normFieldDomsFast trie T natOps nP nF q.2 with
      | error _ => rw [h3] at h; exact nomatch h
      | ok r =>
        rw [h3] at h; dsimp only at h
        split at h
        · obtain rfl := SilentM.ok.inj h; exact h0
        · exact (checkConstantValFast_props h).1

private theorem checkSumCtorFast_props {trie₀ trie : FinalTrie .anon}
    {T : Key .anon} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Ix.Kernel.Level}
    {isProp large natOps : Bool} {cvC cvTa cvCa : ConstantVal .anon} {nF : Nat}
    {sorts : List Ix.Kernel.Level}
    (h : checkSumCtorFast trie₀ trie T lps nP nIdx resSort isProp large cvC nF cvTa natOps =
      .ok (cvCa, sorts)) :
    cvCa.name = cvC.name ∧
    (indexedFind? trie 0 cvC.name).isSome = false ∧
    keyListContainsFO reservedBasisNames cvC.name = false ∧
    keyIsProjFnShapeFO cvC.name = false := by
  unfold checkSumCtorFast at h
  cases hcv : checkConstantValFast trie cvC natOps with
  | error _ => rw [hcv] at h; exact nomatch h
  | ok cvCa0 =>
    rw [hcv] at h; dsimp only at h
    obtain ⟨hn0, hfr0, hr0, hp0⟩ := checkConstantValFast_props hcv
    cases hnm : normCtorValFast trie T nP nF cvC cvCa0 natOps with
    | error _ => rw [hnm] at h; exact nomatch h
    | ok cvCa' =>
      rw [hnm] at h; dsimp only at h
      have hName := normCtorValFast_name hn0 hnm
      have hEq : cvCa = cvCa' := by
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        split at h; · exact nomatch h
        exact (congrArg Prod.fst (SilentM.ok.inj h)).symm
      subst hEq
      exact ⟨hName, hfr0, hr0, hp0⟩

private theorem checkSumCtorsFast_props {trie₀ trie₁ : FinalTrie .anon}
    {T : Key .anon} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Ix.Kernel.Level}
    {isProp large natOps : Bool} {cvTa : ConstantVal .anon} :
    ∀ (ctors : List (ConstantVal .anon × Nat)) {ctorsA : List (ConstantVal .anon × Nat)}
      {sortss : List (List Ix.Kernel.Level)},
      checkSumCtorsFast trie₀ trie₁ T lps nP nIdx resSort isProp large cvTa natOps ctors =
        .ok (ctorsA, sortss) →
      (∀ c ∈ ctorsA,
        c.1.name ∈ ctors.map (fun p => p.1.name) ∧
        keyListContainsFO reservedBasisNames c.1.name = false ∧
        keyIsProjFnShapeFO c.1.name = false) ∧
      (∀ c ∈ ctors, (indexedFind? trie₁ 0 c.1.name).isSome = false)
  | [], ctorsA, sortss, h => by
    unfold checkSumCtorsFast at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | (cvC, nF) :: rest, ctorsA, sortss, h => by
    unfold checkSumCtorsFast at h
    cases hc1 : checkSumCtorFast trie₀ trie₁ T lps nP nIdx resSort isProp large cvC nF cvTa natOps with
    | error _ => rw [hc1] at h; exact nomatch h
    | ok pr1 =>
      obtain ⟨cvCa, sorts⟩ := pr1
      rw [hc1] at h; dsimp only at h
      obtain ⟨hn, hfr0, hr0, hp0⟩ := checkSumCtorFast_props hc1
      cases hrest : checkSumCtorsFast trie₀ trie₁ T lps nP nIdx resSort isProp large cvTa natOps rest with
      | error _ => rw [hrest] at h; exact nomatch h
      | ok pr2 =>
        obtain ⟨ctorsRest, sortssRest⟩ := pr2
        rw [hrest] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
        obtain ⟨hMemR, hFrR⟩ := checkSumCtorsFast_props rest hrest
        refine ⟨?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hInR
          · exact ⟨by rw [hn]; exact List.mem_cons_self,
              by rw [hn]; exact hr0, by rw [hn]; exact hp0⟩
          · obtain ⟨hm, hr, hp⟩ := hMemR c hInR
            exact ⟨List.mem_cons_of_mem _ hm, hr, hp⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hInR
          · exact hfr0
          · exact hFrR c hInR

private theorem consSumCtors_append (nP : Nat) :
    ∀ (ctorsA : List (ConstantVal .anon × Nat)) (env : Env .anon),
      ∃ xs, consSumCtors nP ctorsA env = ⟨xs ++ env.consts⟩ ∧
        ∀ c ∈ xs, ∃ p ∈ ctorsA, c = .ctorInfo p.1 nP p.2
  | [], env => ⟨[], rfl, fun _ hm => nomatch hm⟩
  | p :: rest, env => by
    obtain ⟨xs, hEq, hMem⟩ := consSumCtors_append nP rest ⟨.ctorInfo p.1 nP p.2 :: env.consts⟩
    refine ⟨xs ++ [.ctorInfo p.1 nP p.2], ?_, ?_⟩
    · simp only [consSumCtors, hEq, List.append_assoc, List.singleton_append]
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨q, hq, rfl⟩ := hMem c h1
        exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        exact ⟨p, List.mem_cons_self, h2⟩

private theorem checkNativeRecFast_props {env₂ : Env .anon} {p : NativeParts .anon}
    {cvTa : ConstantVal .anon} {ctorsA : List (ConstantVal .anon × Nat)} {natOps : Bool}
    {cvRa : ConstantVal .anon} {rhss : List (Expr .anon)}
    (h : checkNativeRecFast env₂ p cvTa ctorsA natOps = .ok (cvRa, rhss)) :
    cvRa.name = p.cvR.name ∧
    keyListContainsFO reservedBasisNames p.cvR.name = false ∧
    keyIsProjFnShapeFO p.cvR.name = false ∧
    env₂.find? p.cvR.name = none := by
  unfold checkNativeRecFast at h
  split at h; swap; · exact nomatch h
  split at h; swap; · exact nomatch h
  dsimp only at h
  cases hcv : checkConstantValFast (mkTrieOfEnv env₂) p.cvR natOps with
  | error _ => rw [hcv] at h; exact nomatch h
  | ok cvRa0 =>
    rw [hcv] at h; dsimp only at h
    obtain ⟨_, hfr0, hr0, hp0⟩ := checkConstantValFast_props hcv
    have hEnvNone : env₂.find? p.cvR.name = none := by
      rw [mkTrieOfEnv_agree env₂ p.cvR.name] at hfr0
      cases hf : env₂.find? p.cvR.name with
      | none => rfl
      | some _ => rw [hf] at hfr0; exact nomatch hfr0
    cases hst : structRecTyRFast p.cvT.name p.cvT.levelParams p.elim p.large p.nP p.nIdx cvTa.type
        (nativeCtors4FO ctorsA p.kinds) with
    | none => rw [hst] at h; exact nomatch h
    | some recTy =>
      rw [hst] at h; dsimp only at h
      split at h; swap; · exact nomatch h
      cases hinf : inferFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env₂)) 0 recTy with
      | error _ => rw [hinf] at h; exact nomatch h
      | ok sty =>
        rw [hinf] at h; dsimp only at h
        cases hens : ensureSortFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env₂)) 0 sty with
        | error _ => rw [hens] at h; exact nomatch h
        | ok _ =>
          rw [hens] at h; dsimp only at h
          cases hdeq : isDefEqFinal fastCheckFuel (mkFinalEnvAt0With natOps (mkTrieOfEnv env₂)) 0 cvRa0.type recTy with
          | error _ => rw [hdeq] at h; exact nomatch h
          | ok b =>
            rw [hdeq] at h; dsimp only at h
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
            | true =>
              simp only [↓reduceIte] at h
              cases hrl : checkNativeRulesFast _ p.cvR.levelParams p.cvT.name p.cvT.levelParams p.elim p.large p.nP p.nIdx
                  cvTa.type (nativeCtors4FO ctorsA p.kinds) p.cvR.name (levelParamsToLevels p.cvR.levelParams) (nativeCtors4FO ctorsA p.kinds).length 0 with
              | error _ => rw [hrl] at h; exact nomatch h
              | ok rhss' =>
                rw [hrl] at h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
                exact ⟨rfl, hr0, hp0, hEnvNone⟩

private theorem checkNativeTableFast_props {p : NativeParts .anon}
    {ctorsA : List (ConstantVal .anon × Nat)} {sortss : List (List Ix.Kernel.Level)} {env env' : Env .anon}
    (h : checkNativeTableFast p ctorsA sortss env = .ok env') :
    env' = env ∨
    ∃ tbl : ProjTable .anon, tbl.structName = p.cvT.name ∧ env' = ⟨.projInfo tbl :: env.consts⟩ := by
  unfold checkNativeTableFast at h
  cases ctorsA with
  | nil => obtain rfl := SilentM.ok.inj h; exact Or.inl rfl
  | cons cA restC =>
    cases restC with
    | cons _ _ => obtain rfl := SilentM.ok.inj h; exact Or.inl rfl
    | nil =>
      cases sortss with
      | nil => obtain rfl := SilentM.ok.inj h; exact Or.inl rfl
      | cons sorts restS =>
        cases restS with
        | cons _ _ => obtain rfl := SilentM.ok.inj h; exact Or.inl rfl
        | nil =>
          dsimp only at h
          cases h0 : Nat.beq p.nIdx 0 with
          | false => simp only [h0, Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := SilentM.ok.inj h; exact Or.inl rfl
          | true =>
            simp only [h0, ↓reduceIte] at h
            unfold checkStructProjTableFast at h
            cases hbod : structProjBodiesFO p.cvT.name p.nP cA.2 cA.1.type with
            | none => rw [hbod] at h; exact nomatch h
            | some bodies =>
              rw [hbod] at h; dsimp only at h
              cases h1 : (!(Nat.beq bodies.size cA.2 && allProjBodyOkIdx p.cvT.levelParams (mkTrieOfEnv env) p.nP bodies.toList)) with
              | true => simp only [h1, ↓reduceIte] at h; exact nomatch h
              | false =>
                simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
                cases h2 : (!allProjFnFreeIdx (mkTrieOfEnv env) p.cvT.name cA.2) with
                | true => simp only [h2, ↓reduceIte] at h; exact nomatch h
                | false =>
                  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
                  cases h3 : (indexedFind? (mkTrieOfEnv env) 0 (projTableName p.cvT.name)).isSome with
                  | true => simp only [h3, ↓reduceIte] at h; exact nomatch h
                  | false =>
                    simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
                    obtain rfl := SilentM.ok.inj h
                    exact Or.inr ⟨⟨p.cvT.name, p.cvT.levelParams, p.nP, cA.1.name, cA.2, p.resSort,
                      bodies, structProjGuardsFO cA.1.type p.nP cA.2 sorts, 1⟩, rfl, rfl⟩

/-- Native inductive checker added-slice characterization (zero `SetTheory`). -/
private theorem checkNativeFast_added_props {env env' : Env .anon}
    {block : List (ConstantInfo .anon)} {nP : Nat} {p₀ : NativeParts .anon} {natOps : Bool}
    (hp₀ : nativeParts?FO nP block = some p₀)
    (h : checkNativeFast env p₀ natOps = .ok env') :
    ∃ added, env' = ⟨added ++ env.consts⟩ ∧
      (∀ ci ∈ block, env.find? ci.name = none) ∧
      (∀ c ∈ added,
        (c.name ∈ block.map ConstantInfo.name ∧
          keyListContainsFO reservedBasisNames c.name = false ∧
          keyIsProjFnShapeFO c.name = false) ∨
        (∃ T ∈ block.map ConstantInfo.name,
          keyListContainsFO reservedBasisNames T = false ∧
          c.name = projTableName T ∧
          (∃ tbl, c = .projInfo tbl) ∧
          ∃ cT ∈ added, cT.name = T)) ∧
      (∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → cv.name ∈ block.map ConstantInfo.name) := by
  have hp₀' : Ix.Kernel.nativeParts? nP block = some p₀ := by
    rwa [← nativeParts?FO_eq]
  obtain ⟨⟨caps0, hTmem⟩, hCmem, ⟨mI0, rP0, rls0, hRmem⟩⟩ := nativeParts?_members_m1 hp₀'
  have hTIn : p₀.cvT.name ∈ block.map ConstantInfo.name :=
    List.mem_map.mpr ⟨.indInfo p₀.cvT caps0, hTmem, rfl⟩
  have hRIn : p₀.cvR.name ∈ block.map ConstantInfo.name :=
    List.mem_map.mpr ⟨.recInfo p₀.cvR mI0 rP0 rls0, hRmem, rfl⟩
  have hSumSplitMem : ∀ (xs : List (ConstantInfo .anon))
      {cs : List (ConstantVal .anon × Nat × Nat)} {cvR : ConstantVal .anon}
      {mI rP : Nat} {rules : List (RecRule .anon)},
      sumSplit xs = some (cs, cvR, mI, rP, rules) →
      ∀ x ∈ xs, x.name ∈ cs.map (fun q => q.1.name) ∨ x.name = cvR.name := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _ h; exact nomatch h
    | cons y ys ih =>
      intro cs cvR mI rP rules h x hx
      cases y with
      | recInfo cvY mIY rPY rlsY =>
        cases ys with
        | nil =>
          unfold sumSplit at h
          have hEq := Option.some.inj h
          have hR : cvR = cvY := (congrArg (fun q => q.2.1) hEq).symm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx; exact Or.inr (congrArg Ix.Kernel.ConstantVal.name hR.symm)
        | cons _ _ => unfold sumSplit at h; exact nomatch h
      | ctorInfo cvC nPC nFC =>
        unfold sumSplit at h
        cases hsub : sumSplit ys with
        | none => rw [hsub] at h; exact nomatch h
        | some q =>
          rw [hsub] at h; dsimp only [Option.map] at h
          have hEq := Option.some.inj h
          have hCs : cs = (cvC, nPC, nFC) :: q.1 := (congrArg Prod.fst hEq).symm
          have hR : cvR = q.2.1 := (congrArg (fun z => z.2.1) hEq).symm
          rcases List.mem_cons.mp hx with rfl | hys
          · rw [hCs]; exact Or.inl List.mem_cons_self
          · rcases ih hsub x hys with h1 | h2
            · rw [hCs]; exact Or.inl (List.mem_cons_of_mem _ h1)
            · rw [hR]; exact Or.inr h2
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | projInfo _ =>
        unfold sumSplit at h; exact nomatch h
  have hBlockMem : ∀ ci ∈ block,
      ci.name = p₀.cvT.name ∨ ci.name ∈ p₀.ctors.map (fun q => q.1.name) ∨ ci.name = p₀.cvR.name := by
    intro ci hci
    unfold Ix.Kernel.nativeParts? at hp₀'
    cases hsh : nativeShape? nP block with
    | none => rw [hsh] at hp₀'; exact nomatch hp₀'
    | some sh =>
      rw [hsh] at hp₀'; dsimp only [Option.map] at hp₀'
      obtain rfl := Option.some.inj hp₀'
      unfold nativeShape? at hsh
      cases block with
      | nil => exact nomatch hsh
      | cons first rest =>
        cases first with
        | indInfo cvT _ =>
          dsimp only at hsh
          cases hsp : sumSplit rest with
          | none => rw [hsp] at hsh; exact nomatch hsh
          | some q =>
            obtain ⟨cs, cvR, mI, rP, rules⟩ := q
            rw [hsp] at hsh; dsimp only at hsh
            cases hcnt : nativeCounts? nP cvT cs mI rP with
            | none => rw [hcnt] at hsh; exact nomatch hsh
            | some pr =>
              rw [hcnt] at hsh; dsimp only at hsh
              split at hsh
              · split at hsh <;> (
                  obtain rfl := Option.some.inj hsh
                  rcases List.mem_cons.mp hci with rfl | hrest
                  · exact Or.inl rfl
                  · rcases hSumSplitMem rest hsp ci hrest with h1 | h2
                    · right; left
                      obtain ⟨c, hc, hcn⟩ := List.mem_map.mp h1
                      exact List.mem_map.mpr ⟨(c.1, c.2.2), List.mem_map.mpr ⟨c, hc, rfl⟩, hcn⟩
                    · exact Or.inr (Or.inr h2))
              · exact nomatch hsh
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
          exact nomatch hsh
  have hPassTail : ∀ (q : NativePass .anon (Env .anon)) (isRec : Bool),
      checkNativePassFast env p₀ isRec natOps = .ok (q, true) →
      checkNativeTailFast env q natOps = .ok env' →
      ∃ added, env' = ⟨added ++ env.consts⟩ ∧
        (∀ ci ∈ block, env.find? ci.name = none) ∧
        (∀ c ∈ added,
          (c.name ∈ block.map ConstantInfo.name ∧
            keyListContainsFO reservedBasisNames c.name = false ∧
            keyIsProjFnShapeFO c.name = false) ∨
          (∃ T ∈ block.map ConstantInfo.name,
            keyListContainsFO reservedBasisNames T = false ∧
            c.name = projTableName T ∧
            (∃ tbl, c = .projInfo tbl) ∧
            ∃ cT ∈ added, cT.name = T)) ∧
        (∀ c ∈ added, ∀ cv caps, c = .indInfo cv caps → cv.name ∈ block.map ConstantInfo.name) := by
    intro q isRec hpass htail
    unfold checkNativePassFast at hpass
    cases hind : checkSumIndFast env p₀.toInductiveShape isRec natOps with
    | error _ => rw [hind] at hpass; exact nomatch hpass
    | ok pr1 =>
      obtain ⟨env₁, cvTa, p₁⟩ := pr1
      rw [hind] at hpass; dsimp only at hpass
      obtain ⟨he1, hnT, hpcvT, hpctors, hpcvR, hpnP, hrT, hpT, hFrT⟩ := checkSumIndFast_props hind
      cases hct : checkSumCtorsFast (mkTrieOfEnv env₁) (mkTrieOfEnv env₁) _ _ _ _ _ _ _ cvTa natOps _ with
      | error _ => rw [hct] at hpass; exact nomatch hpass
      | ok pr2 =>
        obtain ⟨ctorsA, sortss⟩ := pr2
        rw [hct] at hpass; dsimp only at hpass
        obtain ⟨hCtMem, hCtFr⟩ := checkSumCtorsFast_props _ hct
        cases hcl : classifyFixKindsFast _ _ _ _ ctorsA with
        | error _ => rw [hcl] at hpass; exact nomatch hpass
        | ok kinds =>
          rw [hcl] at hpass
          obtain ⟨rfl, _⟩ := Prod.mk.inj (SilentM.ok.inj hpass)
          unfold checkNativeTailFast at htail; dsimp only at htail
          split at htail; · exact nomatch htail
          split at htail; · exact nomatch htail
          split at htail; · exact nomatch htail
          split at htail; · exact nomatch htail
          split at htail; · exact nomatch htail
          cases hrec : checkNativeRecFast (consSumCtors _ ctorsA env₁) _ cvTa ctorsA natOps with
          | error _ => rw [hrec] at htail; exact nomatch htail
          | ok pr3 =>
            obtain ⟨cvRa, rhss⟩ := pr3
            rw [hrec] at htail; dsimp only at htail
            obtain ⟨hnR, hrR, hpR, hFrR2⟩ := checkNativeRecFast_props hrec
            split at htail; · exact nomatch htail
            obtain ⟨cxs, hcxsEq, hcxsMem⟩ := consSumCtors_append (p₀.complete p₁ |>.withKinds kinds).nP ctorsA env₁
            have hCtInBlock : ∀ k ∈ p₀.ctors.map (fun q => q.1.name), k ∈ block.map ConstantInfo.name := by
              intro k hk
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
              obtain ⟨_, hmem⟩ := hCmem c hc
              exact List.mem_map.mpr ⟨_, hmem, rfl⟩
            have hFrBlock : ∀ ci ∈ block, env.find? ci.name = none := by
              intro ci hci
              rcases hBlockMem ci hci with h1 | h2 | h3
              · rw [h1]; exact hFrT
              · obtain ⟨c, hc, hce⟩ := List.mem_map.mp h2
                have hfr1 := hCtFr c (by simp only [NativeParts.complete, hpctors]; exact hc)
                rw [mkTrieOfEnv_agree env₁ c.1.name, he1, Env.find?_cons] at hfr1
                by_cases hEq : cvTa.name = c.1.name
                · rw [hce.symm, ← hEq, hnT]; exact hFrT
                · simp only [ConstantInfo.name, ConstantInfo.toConstantVal, hEq, ↓reduceIte] at hfr1
                  rw [← hce]
                  cases hf : env.find? c.1.name with
                  | none => rfl
                  | some _ => rw [hf] at hfr1; exact nomatch hfr1
              · rw [h3]
                have hR2 : (consSumCtors (p₀.complete p₁ |>.withKinds kinds).nP ctorsA env₁).find? p₀.cvR.name = none := by
                  simpa [NativeParts.complete, NativeParts.withKinds, hpcvR, hpnP] using hFrR2
                rw [hcxsEq] at hR2
                cases hf : env.find? p₀.cvR.name with
                | none => rfl
                | some x =>
                  have hSub : ∀ ys : List (ConstantInfo .anon),
                      (⟨ys ++ env₁.consts⟩ : Env .anon).find? p₀.cvR.name = none →
                      env₁.find? p₀.cvR.name = none := by
                    intro ys hy
                    induction ys with
                    | nil => exact hy
                    | cons y yr ih =>
                      rw [List.cons_append, Env.find?_cons] at hy
                      by_cases hyE : y.name = p₀.cvR.name
                      · simp only [hyE, ↓reduceIte] at hy; exact nomatch hy
                      · simp only [hyE, ↓reduceIte] at hy; exact ih hy
                  have h1 := hSub cxs hR2
                  rw [he1, Env.find?_cons] at h1
                  by_cases hTR : cvTa.name = p₀.cvR.name
                  · simp only [ConstantInfo.name, ConstantInfo.toConstantVal, hTR, ↓reduceIte] at h1
                    exact nomatch h1
                  · simp only [ConstantInfo.name, ConstantInfo.toConstantVal, hTR, ↓reduceIte] at h1
                    rw [hf] at h1; exact nomatch h1
            let p2 := (p₀.complete p₁).withKinds kinds
            let indCi : ConstantInfo .anon := .indInfo cvTa (nativeCapsAtFO p₁ isRec)
            let recCi : ConstantInfo .anon := .recInfo cvRa p2.majorIdx p2.rulePrefix
              (sumRulesIdx (mkTrieOfEnv (consSumCtors p2.nP ctorsA env₁)) cvRa.name p2.nP p2.majorIdx p2.rulePrefix cvRa.type ctorsA rhss)
            let baseAdded : List (ConstantInfo .anon) := recCi :: (cxs ++ [indCi])
            have hBaseEq : (⟨recCi :: (consSumCtors p2.nP ctorsA env₁).consts⟩ : Env .anon) =
                ⟨baseAdded ++ env.consts⟩ := by
              rw [hcxsEq, he1]; simp only [baseAdded, indCi, recCi, List.cons_append, List.append_assoc, List.nil_append]
            have hBaseMem : ∀ c ∈ baseAdded,
                c.name ∈ block.map ConstantInfo.name ∧
                keyListContainsFO reservedBasisNames c.name = false ∧
                keyIsProjFnShapeFO c.name = false := by
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc1
              · refine ⟨by dsimp [recCi, ConstantInfo.name, ConstantInfo.toConstantVal]; rw [hnR]; simpa [NativeParts.complete, NativeParts.withKinds, hpcvR] using hRIn,
                  by dsimp [recCi, ConstantInfo.name, ConstantInfo.toConstantVal]; rw [hnR]; exact hrR,
                  by dsimp [recCi, ConstantInfo.name, ConstantInfo.toConstantVal]; rw [hnR]; exact hpR⟩
              · rcases List.mem_append.mp hc1 with hc2 | hc3
                · obtain ⟨q, hq, rfl⟩ := hcxsMem c hc2
                  obtain ⟨hm, hr, hp⟩ := hCtMem q hq
                  have hm' : q.1.name ∈ p₀.ctors.map (fun x => x.1.name) := by
                    simpa [NativeParts.complete, hpctors] using hm
                  exact ⟨hCtInBlock q.1.name hm', hr, hp⟩
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc3
                  subst hc3
                  refine ⟨by dsimp [indCi, ConstantInfo.name, ConstantInfo.toConstantVal]; rw [hnT]; exact hTIn,
                    by dsimp [indCi, ConstantInfo.name, ConstantInfo.toConstantVal]; rw [hnT]; exact hrT,
                    by dsimp [indCi, ConstantInfo.name, ConstantInfo.toConstantVal]; rw [hnT]; exact hpT⟩
            have hBaseInd : ∀ c ∈ baseAdded, ∀ cv caps, c = .indInfo cv caps → cv.name ∈ block.map ConstantInfo.name := by
              intro c hc cv caps hEq
              have ⟨hm, _, _⟩ := hBaseMem c hc
              rw [hEq] at hm; exact hm
            rcases checkNativeTableFast_props htail with rfl | ⟨tbl, hTblName, rfl⟩
            · exact ⟨baseAdded, hBaseEq, hFrBlock, fun c hc => Or.inl (hBaseMem c hc), hBaseInd⟩
            · refine ⟨.projInfo tbl :: baseAdded, ?_, hFrBlock, ?_, ?_⟩
              · rw [hBaseEq]; rfl
              · intro c hc
                rcases List.mem_cons.mp hc with rfl | hInB
                · right
                  refine ⟨p₀.cvT.name, hTIn, hrT, ?_, ⟨tbl, rfl⟩, indCi, ?_, ?_⟩
                  · change projTableName tbl.structName = projTableName p₀.cvT.name
                    have hT2 : tbl.structName = p₀.cvT.name := by simpa [NativeParts.complete, NativeParts.withKinds, hpcvT] using hTblName
                    rw [hT2]
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
                  · dsimp only [indCi, ConstantInfo.name, ConstantInfo.toConstantVal]; exact hnT
                · exact Or.inl (hBaseMem c hInB)
              · intro c hc cv caps hEq
                rcases List.mem_cons.mp hc with rfl | hInB
                · exact nomatch hEq
                · exact hBaseInd c hInB cv caps hEq
  unfold checkNativeFast at h
  split at h; · exact nomatch h
  cases hp1 : checkNativePassFast env p₀ (nativeRawRecFO p₀) natOps with
  | error _ => rw [hp1] at h; exact nomatch h
  | ok r1 =>
    obtain ⟨q1, s1⟩ := r1
    rw [hp1] at h; dsimp only at h
    cases s1 with
    | true => simp only [↓reduceIte] at h; exact hPassTail q1 _ hp1 h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hp2 : checkNativePassFast env p₀ (nativeIsRecFO q1.p.kinds) natOps with
      | error _ => rw [hp2] at h; exact nomatch h
      | ok r2 =>
        obtain ⟨q2, s2⟩ := r2
        rw [hp2] at h; dsimp only at h
        cases s2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
        | true => simp only [↓reduceIte] at h; exact hPassTail q2 _ hp2 h

private theorem checkIndMembersFast_added_props {blockNames : List (Key .anon)}
    {caps : IndCaps .anon} {natOps : Bool} :
    ∀ (xs : List (ConstantInfo .anon)) (env env' : Env .anon),
      checkIndMembersFast blockNames caps natOps env xs = .ok env' →
      ∃ added, env' = ⟨added ++ env.consts⟩ ∧
        (∀ x ∈ xs, env.find? x.name = none) ∧
        (∀ c ∈ added,
          c.name ∈ xs.map ConstantInfo.name ∧
          keyListContainsFO reservedBasisNames c.name = false ∧
          keyIsProjFnShapeFO c.name = false)
  | [], env, env', h => by
    unfold checkIndMembersFast at h
    obtain rfl := SilentM.ok.inj h
    exact ⟨[], rfl, (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | ci :: rest, env, env', h => by
    unfold checkIndMembersFast at h
    cases h1 : checkIndMemberFast blockNames caps env ci natOps with
    | error _ => rw [h1] at h; exact nomatch h
    | ok env1 =>
      rw [h1] at h
      obtain ⟨adR, hEqR, hFrR, hMemR⟩ := checkIndMembersFast_added_props rest env1 env' h
      unfold checkIndMemberFast at h1
      cases hmv : checkMemberValFast blockNames (mkTrieOfEnv env) ci.toConstantVal natOps with
      | error _ => rw [hmv] at h1; exact nomatch h1
      | ok cvA =>
        rw [hmv] at h1; dsimp only at h1
        have hCvProps : cvA.name = ci.name ∧ env.find? ci.name = none ∧
            keyListContainsFO reservedBasisNames ci.name = false ∧
            keyIsProjFnShapeFO ci.name = false := by
          unfold checkMemberValFast at hmv
          cases hcv : checkConstantValFast (mkTrieOfEnv env) ci.toConstantVal natOps with
          | error _ => rw [hcv] at hmv; exact nomatch hmv
          | ok cvA0 =>
            rw [hcv] at hmv; dsimp only at hmv
            obtain ⟨hn, hfr, hr, hp⟩ := checkConstantValFast_props hcv
            have hEqA : cvA = cvA0 := by
              split at hmv; · exact nomatch hmv
              split at hmv; · exact nomatch hmv
              split at hmv
              · split at hmv
                · exact (SilentM.ok.inj hmv).symm
                · exact nomatch hmv
              all_goals exact nomatch hmv
            subst hEqA
            have hEnvNone : env.find? ci.name = none := by
              change (indexedFind? (mkTrieOfEnv env) 0 ci.name).isSome = false at hfr
              rw [mkTrieOfEnv_agree env ci.name] at hfr
              cases hf : env.find? ci.name with
              | none => rfl
              | some _ => rw [hf] at hfr; exact nomatch hfr
            exact ⟨hn, hEnvNone, hr, hp⟩
        obtain ⟨hnA, hFr0, hr0, hp0⟩ := hCvProps
        have hStep1 : ∃ ci1, env1 = ⟨ci1 :: env.consts⟩ ∧ ci1.name = ci.name := by
          cases ci with
          | indInfo _ _ => obtain rfl := SilentM.ok.inj h1; exact ⟨_, rfl, hnA⟩
          | ctorInfo _ _ _ => obtain rfl := SilentM.ok.inj h1; exact ⟨_, rfl, hnA⟩
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ | projInfo _ => exact nomatch h1
        obtain ⟨ci1, rfl, hci1Name⟩ := hStep1
        refine ⟨adR ++ [ci1], ?_, ?_, ?_⟩
        · rw [hEqR, List.append_assoc, List.singleton_append]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hInR
          · exact hFr0
          · have h1' := hFrR x hInR
            rw [Env.find?_cons] at h1'
            by_cases hEq : ci1.name = x.name
            · simp only [hEq, ↓reduceIte] at h1'; exact nomatch h1'
            · simp only [hEq, ↓reduceIte] at h1'; exact h1'
        · intro c hc
          rcases List.mem_append.mp hc with hL | hR
          · obtain ⟨hm, hr, hp⟩ := hMemR c hL
            exact ⟨List.mem_cons_of_mem _ hm, hr, hp⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
            subst hR
            exact ⟨by rw [hci1Name]; exact List.mem_cons_self, by rw [hci1Name]; exact hr0, by rw [hci1Name]; exact hp0⟩

private theorem provisionRecsFast_props {blockNames : List (Key .anon)} {natOps : Bool} :
    ∀ (recs : List (ConstantInfo .anon)) (env envSelf : Env .anon)
      (checked : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))),
      provisionRecsFast blockNames natOps env recs = .ok (envSelf, checked) →
      (∀ r ∈ recs, env.find? r.name = none) ∧
      (∀ item ∈ checked,
        item.1.name ∈ recs.map ConstantInfo.name ∧
        keyListContainsFO reservedBasisNames item.1.name = false ∧
        keyIsProjFnShapeFO item.1.name = false)
  | [], env, envSelf, checked, h => by
    unfold provisionRecsFast at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
    exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | ci :: rest, env, envSelf, checked, h => by
    unfold provisionRecsFast at h
    cases ci with
    | recInfo cvR mI rP rules =>
      dsimp only [ConstantInfo.toConstantVal] at h
      cases hmv : checkMemberValFast blockNames (mkTrieOfEnv env) cvR natOps with
      | error _ => rw [hmv] at h; exact nomatch h
      | ok cvA =>
        rw [hmv] at h; dsimp only at h
        have hCvProps : cvA.name = cvR.name ∧ env.find? cvR.name = none ∧
            keyListContainsFO reservedBasisNames cvR.name = false ∧
            keyIsProjFnShapeFO cvR.name = false := by
          unfold checkMemberValFast at hmv
          cases hcv : checkConstantValFast (mkTrieOfEnv env) cvR natOps with
          | error _ => rw [hcv] at hmv; exact nomatch hmv
          | ok cvA0 =>
            rw [hcv] at hmv; dsimp only at hmv
            obtain ⟨hn, hfr, hr, hp⟩ := checkConstantValFast_props hcv
            have hEqA : cvA = cvA0 := by
              split at hmv; · exact nomatch hmv
              split at hmv; · exact nomatch hmv
              split at hmv
              · split at hmv
                · exact (SilentM.ok.inj hmv).symm
                · exact nomatch hmv
              all_goals exact nomatch hmv
            subst hEqA
            have hEnvNone : env.find? cvR.name = none := by
              rw [mkTrieOfEnv_agree env cvR.name] at hfr
              cases hf : env.find? cvR.name with
              | none => rfl
              | some _ => rw [hf] at hfr; exact nomatch hfr
            exact ⟨hn, hEnvNone, hr, hp⟩
        obtain ⟨hnA, hFr0, hr0, hp0⟩ := hCvProps
        cases hrest : provisionRecsFast blockNames natOps ⟨.recInfo cvA mI rP [] :: env.consts⟩ rest with
        | error _ => rw [hrest] at h; exact nomatch h
        | ok pr =>
          obtain ⟨envS, others⟩ := pr
          rw [hrest] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
          obtain ⟨hFrR, hMemR⟩ := provisionRecsFast_props rest _ envS others hrest
          refine ⟨?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hInR
            · exact hFr0
            · have h1 := hFrR r hInR
              rw [Env.find?_cons] at h1
              split at h1
              · exact nomatch h1
              · exact h1
          · intro item hitem
            rcases List.mem_cons.mp hitem with rfl | hInR
            · exact ⟨by rw [hnA]; exact List.mem_cons_self, by rw [hnA]; exact hr0, by rw [hnA]; exact hp0⟩
            · obtain ⟨hm, hr, hp⟩ := hMemR item hInR
              exact ⟨List.mem_cons_of_mem _ hm, hr, hp⟩
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
      exact nomatch h

private theorem installModeledRecsFast_added_props {trie₂ trieSelf : FinalTrie .anon}
    {blockNames : List (Key .anon)} {natOps : Bool} :
    ∀ (checked : List (ConstantVal .anon × Nat × Nat × List (RecRule .anon))) (acc env' : Env .anon),
      installModeledRecsFast trie₂ trieSelf blockNames natOps acc checked = .ok env' →
      ∃ added, env' = ⟨added ++ acc.consts⟩ ∧
        ∀ c ∈ added, ∃ item ∈ checked, c.name = item.1.name
  | [], acc, env', h => by
    unfold installModeledRecsFast at h
    obtain rfl := SilentM.ok.inj h
    exact ⟨[], rfl, fun _ hm => nomatch hm⟩
  | item :: rest, acc, env', h => by
    unfold installModeledRecsFast at h
    cases hio : checkIotaRulesFast trie₂ trieSelf blockNames item.1.name item.1.levelParams
        item.1.type item.2.1 item.2.2.1 natOps 0 item.2.2.2 with
    | error _ => rw [hio] at h; exact nomatch h
    | ok rules' =>
      rw [hio] at h
      obtain ⟨adR, hEqR, hMemR⟩ := installModeledRecsFast_added_props rest _ env' h
      refine ⟨adR ++ [.recInfo item.1 item.2.1 item.2.2.1 rules'], ?_, ?_⟩
      · rw [hEqR, List.append_assoc, List.singleton_append]
      · intro c hc
        rcases List.mem_append.mp hc with hL | hR
        · obtain ⟨it, hit, hEq⟩ := hMemR c hL
          exact ⟨it, List.mem_cons_of_mem _ hit, hEq⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
          subst hR; exact ⟨item, List.mem_cons_self, rfl⟩

/-- Modeled inductive checker added-slice characterization (zero `SetTheory`). -/
private theorem checkModeledFO_added_props {env env' : Env .anon}
    {block : List (ConstantInfo .anon)} {natOps : Bool}
    (h : checkModeledFO env block natOps = .ok env') :
    ∃ added, env' = ⟨added ++ env.consts⟩ ∧
      (∀ ci ∈ block, env.find? ci.name = none) ∧
      (∀ c ∈ added,
        c.name ∈ block.map ConstantInfo.name ∧
        keyListContainsFO reservedBasisNames c.name = false ∧
        keyIsProjFnShapeFO c.name = false) := by
  unfold checkModeledFO at h; dsimp only at h
  split at h; · exact nomatch h
  cases hm : checkIndMembersFast (mapConstNames block) {} natOps env (filterNonRecs block) with
  | error _ => rw [hm] at h; exact nomatch h
  | ok env₂ =>
    rw [hm] at h
    obtain ⟨ad1, hEq1, hFr1, hMem1⟩ := checkIndMembersFast_added_props (filterNonRecs block) env env₂ hm
    have hSubNonRec : ∀ (blk : List (ConstantInfo .anon)) (x : ConstantInfo .anon),
        x ∈ filterNonRecs blk → x ∈ blk := by
      intro blk
      induction blk with
      | nil => intro x hx; exact nomatch hx
      | cons y ys ih =>
        intro x hx
        cases y with
        | recInfo _ _ _ _ => exact List.mem_cons_of_mem _ (ih x hx)
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
          rcases List.mem_cons.mp hx with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih x h')
    have hSubRec : ∀ (blk : List (ConstantInfo .anon)) (x : ConstantInfo .anon),
        x ∈ filterRecs blk → x ∈ blk := by
      intro blk
      induction blk with
      | nil => intro x hx; exact nomatch hx
      | cons y ys ih =>
        intro x hx
        cases y with
        | recInfo _ _ _ _ =>
          rcases List.mem_cons.mp hx with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih x h')
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
          exact List.mem_cons_of_mem _ (ih x hx)
    have hPart : ∀ (blk : List (ConstantInfo .anon)) (x : ConstantInfo .anon),
        x ∈ blk → x ∈ filterNonRecs blk ∨ x ∈ filterRecs blk := by
      intro blk
      induction blk with
      | nil => intro x hx; exact nomatch hx
      | cons y ys ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · cases x with
          | recInfo _ _ _ _ => exact Or.inr List.mem_cons_self
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
            exact Or.inl List.mem_cons_self
        · rcases ih x htl with h1 | h2
          · cases y with
            | recInfo _ _ _ _ => exact Or.inl h1
            | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
              exact Or.inl (List.mem_cons_of_mem _ h1)
          · cases y with
            | recInfo _ _ _ _ => exact Or.inr (List.mem_cons_of_mem _ h2)
            | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
              exact Or.inr h2
    have hEnvNoneOfAppend : ∀ (ys : List (ConstantInfo .anon)) (k : Key .anon),
        (⟨ys ++ env.consts⟩ : Env .anon).find? k = none → env.find? k = none := by
      intro ys
      induction ys with
      | nil => intro _ hk; exact hk
      | cons a ar ih =>
        intro k hk
        rw [List.cons_append, Env.find?_cons] at hk
        by_cases ha : a.name = k
        · simp only [ha, ↓reduceIte] at hk; exact nomatch hk
        · simp only [ha, ↓reduceIte] at hk; exact ih k hk
    have hEnvNoneOfEnv2 : ∀ k, env₂.find? k = none → env.find? k = none := fun k hk =>
      hEnvNoneOfAppend ad1 k (hEq1 ▸ hk)
    unfold checkIndRecsFast at h
    cases hrecList : filterRecs block with
    | nil =>
      rw [hrecList] at h
      obtain rfl := SilentM.ok.inj h
      refine ⟨ad1, hEq1, fun ci hci => ?_, fun c hc => ?_⟩
      · rcases hPart block ci hci with h1 | h2
        · exact hFr1 ci h1
        · rw [hrecList] at h2; exact nomatch h2
      · obtain ⟨hm1, hr1, hp1⟩ := hMem1 c hc
        obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm1
        exact ⟨List.mem_map.mpr ⟨x, hSubNonRec block x hx, hxn⟩, hr1, hp1⟩
    | cons r0 rs =>
      rw [hrecList] at h; dsimp only at h
      split at h; · exact nomatch h
      cases hpr : provisionRecsFast (mapConstNames block) natOps env₂ (r0 :: rs) with
      | error _ => rw [hpr] at h; exact nomatch h
      | ok pr =>
        obtain ⟨envSelf, checked⟩ := pr
        rw [hpr] at h
        obtain ⟨hFr2, hChProps⟩ := provisionRecsFast_props (r0 :: rs) env₂ envSelf checked hpr
        obtain ⟨ad2, hEq2, hMem2⟩ := installModeledRecsFast_added_props checked env₂ env' h
        refine ⟨ad2 ++ ad1, ?_, fun ci hci => ?_, fun c hc => ?_⟩
        · rw [hEq2, hEq1, List.append_assoc]
        · rcases hPart block ci hci with h1 | h2
          · exact hFr1 ci h1
          · rw [hrecList] at h2
            exact hEnvNoneOfEnv2 ci.name (hFr2 ci h2)
        · rcases List.mem_append.mp hc with hL | hR
          · obtain ⟨item, hitem, hcn⟩ := hMem2 c hL
            obtain ⟨hm, hr, hp⟩ := hChProps item hitem
            obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
            have hxB : x ∈ block := hSubRec block x (hrecList ▸ hx)
            exact ⟨by rw [hcn]; exact List.mem_map.mpr ⟨x, hxB, hxn⟩,
              by rw [hcn]; exact hr, by rw [hcn]; exact hp⟩
          · obtain ⟨hm1, hr1, hp1⟩ := hMem1 c hR
            obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm1
            exact ⟨List.mem_map.mpr ⟨x, hSubNonRec block x hx, hxn⟩, hr1, hp1⟩

/-- Helper: `installBasisListFinal` prepends `xs.reverse` onto `env.consts`. -/
private theorem installBasisListFinal_env_eq {trie : FinalTrie .anon} :
    ∀ (xs : List (ConstantInfo .anon)) {limit limit1 : Nat} {env env1 : Env .anon},
      installBasisListFinal trie (limit, env) xs = .ok (limit1, env1) →
      env1 = ⟨xs.reverse ++ env.consts⟩
  | [], _, _, _, _, h => by
    unfold installBasisListFinal at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h); rfl
  | ci :: rest, limit, limit1, env, env1, h => by
    unfold installBasisListFinal installBasisDeclFinal at h; dsimp only at h
    cases hfr : (indexedFind? trie limit ci.name).isNone with
    | false => simp only [hfr, Bool.false_eq_true, ↓reduceIte] at h; exact nomatch h
    | true =>
      simp only [hfr, ↓reduceIte] at h
      cases hs : slotAdvance? trie limit ci with
      | none => rw [hs] at h; exact nomatch h
      | some l1 =>
        rw [hs] at h; dsimp only at h
        have hR := installBasisListFinal_env_eq rest h
        rw [hR, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem checkBasisDeclFinal_env_eq {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat}
    {env env1 : Env .anon} {bk : BasisKind}
    (h : checkBasisDeclFinal (ctx, limit, env) bk = .ok (ctx1, limit1, env1)) :
    env1 = ⟨(bk.declsA (md := .anon)).reverse ++ env.consts⟩ := by
  unfold checkBasisDeclFinal at h; dsimp only at h
  cases hq : basisKindIsQuotFO bk with
  | false =>
    simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
    cases hi : installBasisListFinal ctx.trie (limit, env) bk.declsA with
    | error _ => rw [hi] at h; exact nomatch h
    | ok pr =>
      obtain ⟨l1, e1⟩ := pr
      rw [hi] at h
      simp only [SilentM.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact installBasisListFinal_env_eq bk.declsA hi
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
        simp only [SilentM.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, rfl⟩ := h
        exact installBasisListFinal_env_eq bk.declsA hi

/-- **Exhaustive 4-way pure-kernel characterization of `addedSlice envLeaf env1` for EVERY
accepted `checkDeclTrieFinal` step (zero `SetTheory`, universe-free).** -/
inductive CheckDeclAddedCase (envLeaf env1 : Env .anon) (d : Declaration .anon) : Prop where
  | noop (hEq : env1 = envLeaf)
  | basis (bk : BasisKind)
      (hEnv : env1 = ⟨(bk.declsA (md := .anon)).reverse ++ envLeaf.consts⟩)
      (hDecl : d = .basisDecl bk ∨ (bk = .quotK ∧ ∃ cv, d = .quotDecl .type cv) ∨
        ∃ block nP, d = .indDecl block nP ∧ basisPinHit block = some bk)
  | singleton (cv : ConstantVal .anon) (ci : ConstantInfo .anon)
      (hEnv : env1 = ⟨ci :: envLeaf.consts⟩)
      (hName : ci.name = cv.name)
      (hNotRes : keyListContainsFO reservedBasisNames cv.name = false)
      (hNotAux : keyIsProjFnShapeFO cv.name = false)
      (hFreshLeaf : envLeaf.find? cv.name = none)
      (hNoInd : ∀ cv' caps, ci ≠ .indInfo cv' caps)
      (hNoProj : ∀ tbl, ci ≠ .projInfo tbl)
      (hDecl : (∃ val hint, d = .defnDecl cv val hint) ∨ (∃ val, d = .thmDecl cv val) ∨
        (∃ val, d = .opaqueDecl cv val) ∨ d = .axiomDecl cv)
  | nonBasisInd (block : List (ConstantInfo .anon)) (nP : Nat)
      (hDecl : d = .indDecl block nP)
      (hNoPin : basisPinHit block = none)
      (hEnv : env1 = ⟨addedSlice envLeaf env1 ++ envLeaf.consts⟩)
      (hFreshLeaf : ∀ ci ∈ block, envLeaf.find? ci.name = none)
      (hAdded : ∀ c ∈ addedSlice envLeaf env1,
        (c.name ∈ block.map ConstantInfo.name ∧
          keyListContainsFO reservedBasisNames c.name = false ∧
          keyIsProjFnShapeFO c.name = false) ∨
        (∃ T ∈ block.map ConstantInfo.name,
          keyListContainsFO reservedBasisNames T = false ∧
          c.name = projTableName T ∧
          (∃ tbl, c = .projInfo tbl) ∧
          ∃ cT ∈ addedSlice envLeaf env1, cT.name = T))
      (hIndMem : ∀ c ∈ addedSlice envLeaf env1, ∀ cv caps, c = .indInfo cv caps →
        cv.name ∈ block.map ConstantInfo.name)

theorem checkDeclTrieFinal_added_characterization
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {envLeaf env1 : Env .anon}
    {d : Declaration .anon}
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1)) :
    CheckDeclAddedCase envLeaf env1 d := by
  unfold checkDeclTrieFinal at hchk
  cases hanc : declAnchorOkFO d with
  | false => simp only [hanc, Bool.not_false, ↓reduceIte] at hchk; exact nomatch hchk
  | true =>
    simp only [hanc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hLeafNone : ∀ k, (indexedFind? ctx.trie limit k).isSome = false → envLeaf.find? k = none := by
      intro k hk
      rw [hag k] at hk
      cases hf : envLeaf.find? k with
      | none => rfl
      | some _ => rw [hf] at hk; exact nomatch hk
    cases d with
    | defnDecl cv value hint =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hcv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => rw [hcv] at hchk; exact nomatch hchk
      | ok cvA =>
        rw [hcv] at hchk; dsimp only at hchk
        obtain ⟨hnA, hfrA, hrA, hpA⟩ := checkConstantValFinal_props hcv
        cases hdv : checkDefnValFinal fuel pre ctx limit envLeaf cvA value hint with
        | error _ => rw [hdv] at hchk; exact nomatch hchk
        | ok res =>
          obtain ⟨c0, l0, e0, v0⟩ := res
          rw [hdv] at hchk; dsimp only at hchk
          have he0 : e0 = ⟨.defnInfo cvA v0 hint :: envLeaf.consts⟩ := by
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
                      have hvEq : v0 = val' := (congrArg (fun x => x.2.2.2) hinj).symm
                      have heEq : e0 = ⟨.defnInfo cvA val' hint :: envLeaf.consts⟩ :=
                        (congrArg (fun x => x.2.2.1) hinj).symm
                      rw [hvEq]; exact heEq
          have hEnv1 : env1 = e0 := by
            split at hchk; · exact nomatch hchk
            split at hchk
            · cases hce : checkDivModEvidenceFinal fuel pre ev ctx limit l0 cvA.name v0 with
              | error _ => rw [hce] at hchk; exact nomatch hchk
              | ok _ =>
                rw [hce] at hchk
                exact (congrArg (fun x => x.2.2) (SilentM.ok.inj hchk)).symm
            · exact (congrArg (fun x => x.2.2) (SilentM.ok.inj hchk)).symm
          exact .singleton cv (.defnInfo cvA v0 hint) (hEnv1.trans he0) hnA hrA hpA
            (hLeafNone cv.name hfrA) (fun _ _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
            (Or.inl ⟨value, hint, rfl⟩)
    | thmDecl cv value =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hcv : checkConstantValFinal fuel pre ctx limit cv with
      | error _ => rw [hcv] at hchk; exact nomatch hchk
      | ok cvA =>
        rw [hcv] at hchk; dsimp only at hchk
        obtain ⟨hnA, hfrA, hrA, hpA⟩ := checkConstantValFinal_props hcv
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
                      obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                      exact .singleton cv (.thmInfo cvA val') rfl hnA hrA hpA
                        (hLeafNone cv.name hfrA) (fun _ _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
                        (Or.inr (Or.inl ⟨value, rfl⟩))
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
          obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
          exact .noop rfl
      · split at hchk; · exact nomatch hchk
        cases hcv : checkConstantValFinal fuel pre ctx limit cv with
        | error _ => rw [hcv] at hchk; exact nomatch hchk
        | ok cvA =>
          rw [hcv] at hchk; dsimp only at hchk
          obtain ⟨hnA, hfrA, hrA, hpA⟩ := checkConstantValFinal_props hcv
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
                    obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                    exact .singleton cv (.axiomInfo cvA) rfl hnA hrA hpA
                      (hLeafNone cv.name hfrA) (fun _ _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
                      (Or.inr (Or.inr (Or.inl ⟨value, rfl⟩)))
    | axiomDecl cv =>
      dsimp only at hchk
      split at hchk
      · split at hchk
        · obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk); exact .noop rfl
        · exact nomatch hchk
      · split at hchk
        · split at hchk
          · split at hchk; · exact nomatch hchk
            split at hchk
            · cases hcv : checkConstantValFinal fuel pre ctx limit cv with
              | error _ => rw [hcv] at hchk; exact nomatch hchk
              | ok _ => rw [hcv] at hchk; obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk); exact .noop rfl
            · split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              split at hchk; · exact nomatch hchk
              obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk); exact .noop rfl
          · exact nomatch hchk
        · split at hchk; · exact nomatch hchk
          cases hcv : checkConstantValFinal fuel pre ctx limit cv with
          | error _ => rw [hcv] at hchk; exact nomatch hchk
          | ok cvA =>
            rw [hcv] at hchk; dsimp only at hchk
            obtain ⟨hnA, hfrA, hrA, hpA⟩ := checkConstantValFinal_props hcv
            split at hchk
            · cases hsl : slotAdvance? ctx.trie limit (.axiomInfo cvA) with
              | none => rw [hsl] at hchk; exact nomatch hchk
              | some l' =>
                rw [hsl] at hchk
                obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
                exact .singleton cv (.axiomInfo cvA) rfl hnA hrA hpA
                  (hLeafNone cv.name hfrA) (fun _ _ h0 => nomatch h0) (fun _ h0 => nomatch h0)
                  (Or.inr (Or.inr (Or.inr rfl)))
            · split at hchk; · exact nomatch hchk
              split at hchk
              · obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk); exact .noop rfl
              · exact nomatch hchk
    | basisDecl bk =>
      exact .basis bk (checkBasisDeclFinal_env_eq hchk) (Or.inl rfl)
    | quotDecl k cv =>
      dsimp only at hchk
      split at hchk
      · cases k with
        | type =>
          exact .basis .quotK (checkBasisDeclFinal_env_eq hchk) (Or.inr (Or.inl ⟨rfl, cv, rfl⟩))
        | ctor | lift | ind | sound =>
          obtain ⟨_, _, rfl⟩ := Prod.mk.inj (SilentM.ok.inj hchk)
          exact .noop rfl
      · exact nomatch hchk
    | indDecl block nP =>
      dsimp only at hchk
      split at hchk; · exact nomatch hchk
      cases hpin : basisPinHitFO block with
      | some bk =>
        rw [hpin] at hchk
        have hpin' : basisPinHit block = some bk := by rwa [← basisPinHitFO_eq]
        exact .basis bk (checkBasisDeclFinal_env_eq hchk) (Or.inr (Or.inr ⟨block, nP, rfl, hpin'⟩))
      | none =>
        rw [hpin] at hchk; dsimp only at hchk
        have hpin' : basisPinHit block = none := by rwa [← basisPinHitFO_eq]
        split at hchk
        · have hFinish : ∀ (envP : Env .anon),
              (if constantInfoListEqFO (envP.consts.drop (envP.consts.length - envLeaf.consts.length)) envLeaf.consts then
                 if !addedNoBackAuxIdx ctx.trie limit (envP.consts.take (envP.consts.length - envLeaf.consts.length)) ||
                     (ctx.prim.any && constListTouchesPrimOpFO ctx.prim (envP.consts.take (envP.consts.length - envLeaf.consts.length))) then
                   SilentM.error ()
                 else
                   match slotAdvanceRev? ctx.trie limit (envP.consts.take (envP.consts.length - envLeaf.consts.length)) with
                   | some l1 =>
                     if addedRecCtorsOkIdx ctx.trie l1 (envP.consts.take (envP.consts.length - envLeaf.consts.length)) then
                       SilentM.ok (refreshFinalEnvCaps ctx l1, l1, envP)
                     else SilentM.error ()
                   | none => SilentM.error ()
               else SilentM.error ()) = (SilentM.ok (ctx1, limit1, env1) : SilentM .anon _) →
              env1 = envP := by
            intro envP hc
            split at hc; swap; · exact nomatch hc
            split at hc; · exact nomatch hc
            cases hs : slotAdvanceRev? ctx.trie limit (envP.consts.take (envP.consts.length - envLeaf.consts.length)) with
            | none => rw [hs] at hc; exact nomatch hc
            | some l1 =>
              rw [hs] at hc
              cases hrc : addedRecCtorsOkIdx ctx.trie l1 (envP.consts.take (envP.consts.length - envLeaf.consts.length)) with
              | false => simp only [hrc, Bool.false_eq_true, ↓reduceIte] at hc; exact nomatch hc
              | true =>
                simp only [hrc, ↓reduceIte] at hc
                exact (congrArg (fun x => x.2.2) (SilentM.ok.inj hc)).symm
          cases hnp : nativeParts?FO nP block with
          | none =>
            rw [hnp] at hchk; dsimp only at hchk
            cases hres : checkModeledFO envLeaf block ctx.natOps with
            | error _ => rw [hres] at hchk; exact nomatch hchk
            | ok envP =>
              rw [hres] at hchk
              have hEq1 := hFinish envP hchk; subst hEq1
              obtain ⟨ad, hadEq, hFr, hMem⟩ := checkModeledFO_added_props hres
              have hSl : addedSlice envLeaf env1 = ad := by rw [hadEq, addedSlice_append]
              rw [← hSl] at hadEq hMem
              exact .nonBasisInd block nP rfl hpin' hadEq hFr
                (fun c hc => Or.inl (hMem c hc))
                (fun c hc cv caps hEq => by have h1 := (hMem c hc).1; rw [hEq] at h1; exact h1)
          | some p₀ =>
            rw [hnp] at hchk; dsimp only at hchk
            cases hm : (indexedFind? ctx.trie limit (auxKey p₀.cvT.name .model)).isSome with
            | true =>
              simp only [hm, ↓reduceIte] at hchk
              cases hres : checkModeledFO envLeaf block ctx.natOps with
              | error _ => rw [hres] at hchk; exact nomatch hchk
              | ok envP =>
                rw [hres] at hchk
                have hEq1 := hFinish envP hchk; subst hEq1
                obtain ⟨ad, hadEq, hFr, hMem⟩ := checkModeledFO_added_props hres
                have hSl : addedSlice envLeaf env1 = ad := by rw [hadEq, addedSlice_append]
                rw [← hSl] at hadEq hMem
                exact .nonBasisInd block nP rfl hpin' hadEq hFr
                  (fun c hc => Or.inl (hMem c hc))
                  (fun c hc cv caps hEq => by have h1 := (hMem c hc).1; rw [hEq] at h1; exact h1)
            | false =>
              simp only [hm, Bool.false_eq_true, ↓reduceIte] at hchk
              cases hres : checkNativeFast envLeaf p₀ ctx.natOps with
              | error _ => rw [hres] at hchk; exact nomatch hchk
              | ok envP =>
                rw [hres] at hchk
                have hEq1 := hFinish envP hchk; subst hEq1
                obtain ⟨ad, hadEq, hFr, hMem, hIndM⟩ := checkNativeFast_added_props hnp hres
                have hSl : addedSlice envLeaf env1 = ad := by rw [hadEq, addedSlice_append]
                rw [← hSl] at hadEq hMem hIndM
                exact .nonBasisInd block nP rfl hpin' hadEq hFr hMem hIndM
        · exact nomatch hchk

/-- **Basis-family fresh step preserves `AuxOwnedByInd`, `BasisClosed`, `EnvExt`, and `EnvExtCoherent`.** -/
theorem basis_fresh_preserves_invariants {envLeaf X : Env .anon} {bk : BasisKind}
    (hx : EnvExtCoherent envLeaf X)
    (hAux : AuxOwnedByInd X) (hBas : BasisClosed X)
    (hAbsent : ∀ c ∈ (bk.declsA (md := .anon)), X.find? c.name = none) :
    let added := (bk.declsA (md := .anon)).reverse
    let X' : Env .anon := ⟨added ++ X.consts⟩
    EnvExt X X' ∧
    EnvExtCoherent ⟨added ++ envLeaf.consts⟩ X' ∧
    AuxOwnedByInd X' ∧
    BasisClosed X' := by
  intro added X'
  have hAddedMem : ∀ c ∈ added, c ∈ (bk.declsA (md := .anon)) := fun c hc => List.mem_reverse.mp hc
  have hExt : EnvExt X X' :=
    envExt_append_of_fresh_noBackTable
      (fun c hc => hAbsent c (hAddedMem c hc))
      (fun c hc T _ _ _ => basisKind_declsA_no_projTableName bk c (hAddedMem c hc) T)
  have hCoh : EnvExtCoherent ⟨added ++ envLeaf.consts⟩ X' :=
    hx.append_same (fun c hc cv caps hEq => by
      have hNone := hBas.noProjTable bk c (hAddedMem c hc)
      rw [hEq] at hNone; exact hNone)
  have hAux' : AuxOwnedByInd X' := by
    refine ⟨fun T hNone => ?_, fun T j => ?_, fun T c hc => ?_⟩
    · have hXT : X.find? T = none := by
        cases hf : X.find? T with
        | none => rfl
        | some c => rw [hExt.find hf] at hNone; exact nomatch hNone
      rw [env_find?_append_eq_right (fun c hc => basisKind_declsA_no_projTableName bk c (hAddedMem c hc) T)]
      exact hAux.projTable T hXT
    · rw [env_find?_append_eq_right (fun c hc =>
        ne_projFnName_of_keyIsProjFnShapeFO_false (basisKind_declsA_keyIsProjFnShapeFO_false bk c (hAddedMem c hc)) T j)]
      exact hAux.noProjFn T j
    · rw [env_find?_append_eq_right (fun a ha => basisKind_declsA_no_projTableName bk a (hAddedMem a ha) T)] at hc
      exact hAux.onlyProj T c hc
  have hBas' : BasisClosed X' := by
    refine ⟨fun bk2 => ?_, fun bk2 c hc => ?_⟩
    · by_cases hEq : bk2 = bk
      · subst hEq; left
        intro c hc
        have hnd : (added.map ConstantInfo.name).Nodup := by
          simp only [added, List.map_reverse, List.nodup_reverse]
          exact basisKind_declsA_nodup bk2
        exact env_find?_append_of_mem_left_nodup hnd (List.mem_reverse.mpr hc)
      · rcases hBas.allOrNone bk2 with hIn | hOut
        · left; intro c hc; exact hExt.find (hIn c hc)
        · right; intro c hc
          rw [env_find?_append_eq_right (fun a ha =>
            basisKind_declsA_disjoint (Ne.symm hEq) a (hAddedMem a ha) c hc)]
          exact hOut c hc
    · rw [env_find?_append_eq_right (fun a ha =>
        basisKind_declsA_no_projTableName bk a (hAddedMem a ha) c.name)]
      exact hBas.noProjTable bk2 c hc
  exact ⟨hExt, hCoh, hAux', hBas'⟩

/-- **Automatic `OwnedDeclFreshMove1` + invariant preservation for EVERY fresh non-basis declaration**:
under `AuxOwnedByInd X` and `BasisClosed X`, pure member-key freshness (`X.find? k = none`)
AUTOMATICALLY discharges `OwnedDeclFreshMove1` (including `IndBlockFreshNonTwin` AND `hfreshPt`!)
and preserves `EnvExt`, `EnvExtCoherent`, `AuxOwnedByInd`, and `BasisClosed`! -/
theorem nonBasis_fresh_preserves_invariants
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {envLeaf env1 X : Env .anon}
    {d : Declaration .anon}
    (hag : EnvAgree ctx.trie limit envLeaf)
    (hx : EnvExtCoherent envLeaf X)
    (hAux : AuxOwnedByInd X) (hBas : BasisClosed X)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d = .ok (ctx1, limit1, env1))
    (hFreshNonBasis :
      env1 ≠ envLeaf →
      (∀ cv val hint, d = .defnDecl cv val hint → X.find? cv.name = none) ∧
      (∀ cv val, d = .thmDecl cv val → X.find? cv.name = none) ∧
      (∀ cv val, d = .opaqueDecl cv val → X.find? cv.name = none) ∧
      (∀ cv, d = .axiomDecl cv → X.find? cv.name = none) ∧
      (∀ block nP, d = .indDecl block nP → basisPinHit block = none → ∀ ci ∈ block, X.find? ci.name = none)) :
    (env1 = envLeaf ∧ CoherentAdded envLeaf X (addedSlice envLeaf env1)) ∨
    (∃ bk : BasisKind, addedSlice envLeaf env1 = (bk.declsA (md := .anon)).reverse ∧
      CoherentAdded envLeaf X (addedSlice envLeaf env1)) ∨
    (OwnedDeclFreshMove1 X d (addedSlice envLeaf env1) ∧
     EnvExt X ⟨addedSlice envLeaf env1 ++ X.consts⟩ ∧
     EnvExtCoherent env1 ⟨addedSlice envLeaf env1 ++ X.consts⟩ ∧
     AuxOwnedByInd ⟨addedSlice envLeaf env1 ++ X.consts⟩ ∧
     BasisClosed ⟨addedSlice envLeaf env1 ++ X.consts⟩) := by
  rcases checkDeclTrieFinal_added_characterization hag hchk with
    ⟨rfl⟩
    | ⟨bk, hEnv, hDecl⟩
    | ⟨cv, ci, hEnv, hName, hNotRes, hNotAux, _, hNoInd, hNoProj, hDecl⟩
    | ⟨block, nP, hDecl, hNoPin, hEnv, _, hAdded, hIndMem⟩
  · left
    refine ⟨rfl, ?_⟩
    rw [addedSlice_self]
    exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  · have hSl : addedSlice envLeaf env1 = (bk.declsA (md := .anon)).reverse := by
      rw [hEnv, addedSlice_append]
    rcases hBas.allOrNone bk with hIn | hOut
    · right; left
      refine ⟨bk, hSl, ?_⟩
      rw [hSl]
      exact basisKind_declsA_coherentAdded bk hx hIn (hBas.noProjTable bk)
    · right; right
      obtain ⟨hExt, hCoh, hAux', hBas'⟩ := basis_fresh_preserves_invariants hx hAux hBas hOut
      rw [← hEnv] at hCoh
      rw [← hSl] at hExt hCoh hAux' hBas'
      refine ⟨?_, hExt, hCoh, hAux', hBas'⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases hDecl with rfl | ⟨rfl, cv, rfl⟩ | ⟨block, nP, rfl, hpin⟩
        · exact hOut
        · exact hOut
        · unfold DeclFresh; dsimp only; rw [hpin]; exact hOut
      · intro block nP hEq hNoPin
        rcases hDecl with rfl | ⟨_, _, rfl⟩ | ⟨b', n', rfl, hpin⟩
        · exact nomatch hEq
        · exact nomatch hEq
        · cases hEq; rw [hpin] at hNoPin; exact nomatch hNoPin
      · intro c hc cv' caps' hEq
        rw [hSl] at hc
        have hNone := hBas.noProjTable bk c (List.mem_reverse.mp hc)
        rw [hEq] at hNone; exact hNone
  · right; right
    have hNe : env1 ≠ envLeaf := by
      intro hEq
      have hLen := congrArg (fun e : Env .anon => e.consts.length) (hEq.symm.trans hEnv)
      simp only [List.length_cons] at hLen; omega
    obtain ⟨hFD, hFT, hFO, hFA, _⟩ := hFreshNonBasis hNe
    have hSl : addedSlice envLeaf env1 = [ci] := by
      rw [hEnv]; exact addedSlice_append envLeaf [ci]
    have hXNone : X.find? cv.name = none := by
      rcases hDecl with ⟨val, hint, rfl⟩ | ⟨val, rfl⟩ | ⟨val, rfl⟩ | rfl
      · exact hFD cv val hint rfl
      · exact hFT cv val rfl
      · exact hFO cv val rfl
      · exact hFA cv rfl
    have hFresh : OwnedDeclFreshMove1 X d [ci] := by
      refine ⟨?_, ?_, ?_⟩
      · rcases hDecl with ⟨val, hint, rfl⟩ | ⟨val, rfl⟩ | ⟨val, rfl⟩ | rfl
        · exact hXNone
        · exact hXNone
        · exact hXNone
        · intro _; exact hXNone
      · intro block nP hEq _
        rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> exact nomatch hEq
      · intro c hc cv' caps' hEq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact absurd hEq (hNoInd cv' caps')
    have hExt : EnvExt X ⟨[ci] ++ X.consts⟩ :=
      envExt_append_of_fresh_noBackTable
        (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rw [hName]; exact hXNone)
        (fun c hc T _ _ _ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          rw [hName]; exact ne_projTableName_of_keyIsProjFnShapeFO_false hNotAux T)
    have hCoh : EnvExtCoherent env1 ⟨[ci] ++ X.consts⟩ := by
      rw [hEnv]
      exact hx.append_same (added := [ci]) (fun c hc cv' caps' hEq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc; exact absurd hEq (hNoInd cv' caps'))
    have hAux' : AuxOwnedByInd ⟨[ci] ++ X.consts⟩ := by
      refine ⟨fun T hNone => ?_, fun T j => ?_, fun T c hc => ?_⟩
      · have hXT : X.find? T = none := by
          cases hf : X.find? T with
          | none => rfl
          | some c => rw [hExt.find hf] at hNone; exact nomatch hNone
        rw [env_find?_append_eq_right (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          rw [hName]; exact ne_projTableName_of_keyIsProjFnShapeFO_false hNotAux T)]
        exact hAux.projTable T hXT
      · rw [env_find?_append_eq_right (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          rw [hName]; exact ne_projFnName_of_keyIsProjFnShapeFO_false hNotAux T j)]
        exact hAux.noProjFn T j
      · rw [env_find?_append_eq_right (fun a ha => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; subst ha
          rw [hName]; exact ne_projTableName_of_keyIsProjFnShapeFO_false hNotAux T)] at hc
        exact hAux.onlyProj T c hc
    have hBas' : BasisClosed ⟨[ci] ++ X.consts⟩ := by
      refine ⟨fun bk => ?_, fun bk b hb => ?_⟩
      · rcases hBas.allOrNone bk with hIn | hOut
        · left; intro b hb; exact hExt.find (hIn b hb)
        · right; intro b hb
          rw [env_find?_append_eq_right (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
            rw [hName]; exact ne_basis_of_not_reserved hNotRes bk b hb)]
          exact hOut b hb
      · rw [env_find?_append_eq_right (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
          rw [hName]; exact ne_projTableName_of_keyIsProjFnShapeFO_false hNotAux b.name)]
        exact hBas.noProjTable bk b hb
    rw [hSl]; exact ⟨hFresh, hExt, hCoh, hAux', hBas'⟩
  · by_cases hEq : env1 = envLeaf
    · left
      refine ⟨hEq, ?_⟩
      rw [hEq, addedSlice_self]
      exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
    · right; right
      obtain ⟨_, _, _, _, hFI⟩ := hFreshNonBasis hEq
      subst hDecl
      have hBlkNone : ∀ ci ∈ block, X.find? ci.name = none := hFI block nP rfl hNoPin
      have hNameNone : ∀ k ∈ block.map ConstantInfo.name, X.find? k = none := by
        intro k hk
        obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hk
        exact hBlkNone ci hci
      have hFresh : OwnedDeclFreshMove1 X (.indDecl block nP) (addedSlice envLeaf env1) := by
        refine ⟨by unfold DeclFresh; dsimp only; rw [hNoPin]; trivial, ?_, ?_⟩
        · intro b' n' hEq0 _
          cases hEq0
          refine ⟨hBlkNone, fun ci hci _ => hAux.projTable ci.name (hBlkNone ci hci),
            fun p₀ _ _ _ _ j _ => hAux.noProjFn p₀.cvT.name j⟩
        · intro c hc cv caps hEq0
          exact hAux.projTable cv.name (hNameNone cv.name (hIndMem c hc cv caps hEq0))
      have hExt : EnvExt X ⟨addedSlice envLeaf env1 ++ X.consts⟩ :=
        envExt_append_of_fresh_noBackTable
          (fun c hc => by
            rcases hAdded c hc with ⟨hm, _, _⟩ | ⟨T, hT, _, hPt, _⟩
            · exact hNameNone c.name hm
            · rw [hPt]; exact hAux.projTable T (hNameNone T hT))
          (fun c hc T cv caps hT => by
            rcases hAdded c hc with ⟨_, _, hna⟩ | ⟨T', hT', _, hPt, _⟩
            · exact ne_projTableName_of_keyIsProjFnShapeFO_false hna T
            · rw [hPt]
              intro hEq0
              have hEqT : T' = T := projTableName_inj hEq0
              subst hEqT
              have hn := hNameNone T' hT'
              rw [hT] at hn; exact nomatch hn)
      have hCoh : EnvExtCoherent env1 ⟨addedSlice envLeaf env1 ++ X.consts⟩ := by
        have h1 := hx.append_same hFresh.2.2
        rwa [← hEnv] at h1
      have hAux' : AuxOwnedByInd ⟨addedSlice envLeaf env1 ++ X.consts⟩ := by
        refine ⟨fun T hNone => ?_, fun T j => ?_, fun T c hc => ?_⟩
        · have hXT : X.find? T = none := by
            cases hf : X.find? T with
            | none => rfl
            | some c => rw [hExt.find hf] at hNone; exact nomatch hNone
          rw [env_find?_append_eq_right]
          · exact hAux.projTable T hXT
          · intro c hc hEq0
            rcases hAdded c hc with ⟨_, _, hna⟩ | ⟨T', _, _, hPt, _, cT, hcT, hcTn⟩
            · exact ne_projTableName_of_keyIsProjFnShapeFO_false hna T hEq0
            · have hEqT : T' = T := projTableName_inj (hPt.symm.trans hEq0)
              subst hEqT
              have hSome := env_find?_append_isSome_of_mem (X := X) hcT
              rw [hcTn, hNone] at hSome; exact nomatch hSome
        · rw [env_find?_append_eq_right]
          · exact hAux.noProjFn T j
          · intro c hc
            rcases hAdded c hc with ⟨_, _, hna⟩ | ⟨T', _, _, hPt, _⟩
            · exact ne_projFnName_of_keyIsProjFnShapeFO_false hna T j
            · rw [hPt]; exact projTableName_ne_projFnName T' T j
        · have hFindMem : ∀ (ys : List (ConstantInfo .anon)),
              (⟨ys ++ X.consts⟩ : Env .anon).find? (projTableName T) = some c →
              (c ∈ ys ∧ c.name = projTableName T) ∨ X.find? (projTableName T) = some c := by
            intro ys hy
            induction ys with
            | nil => exact Or.inr hy
            | cons y yr ihy =>
              rw [List.cons_append, Env.find?_cons] at hy
              split at hy
              · rename_i hye
                obtain rfl := Option.some.inj hy
                exact Or.inl ⟨List.mem_cons_self, hye⟩
              · rcases ihy hy with ⟨hm, hn⟩ | hR
                · exact Or.inl ⟨List.mem_cons_of_mem _ hm, hn⟩
                · exact Or.inr hR
          rcases hFindMem (addedSlice envLeaf env1) hc with ⟨hcIn, hcN⟩ | hcOld
          · rcases hAdded c hcIn with ⟨_, _, hna⟩ | ⟨_, _, _, _, hProj, _⟩
            · exact absurd hcN (ne_projTableName_of_keyIsProjFnShapeFO_false hna T)
            · exact hProj
          · exact hAux.onlyProj T c hcOld
      have hBas' : BasisClosed ⟨addedSlice envLeaf env1 ++ X.consts⟩ := by
        refine ⟨fun bk => ?_, fun bk b hb => ?_⟩
        · rcases hBas.allOrNone bk with hIn | hOut
          · left; intro b hb; exact hExt.find (hIn b hb)
          · right; intro b hb
            rw [env_find?_append_eq_right]
            · exact hOut b hb
            · intro c hc
              rcases hAdded c hc with ⟨_, hnr, _⟩ | ⟨T', _, _, hPt, _⟩
              · exact ne_basis_of_not_reserved hnr bk b hb
              · rw [hPt]; exact (basisKind_declsA_no_projTableName bk b hb T').symm
        · rw [env_find?_append_eq_right]
          · exact hBas.noProjTable bk b hb
          · intro c hc
            rcases hAdded c hc with ⟨_, _, hna⟩ | ⟨T', _, hnr, hPt, _⟩
            · exact ne_projTableName_of_keyIsProjFnShapeFO_false hna b.name
            · rw [hPt]
              intro hEq0
              have hEqT : T' = b.name := projTableName_inj hEq0
              exact ne_basis_of_not_reserved hnr bk b hb hEqT
      exact ⟨hFresh, hExt, hCoh, hAux', hBas'⟩

/-- Every `checkDeclTrieFinal` step preserves `AuxOwnedByInd` and `BasisClosed`
on the leaf environment itself (purely syntactic, zero `SetTheory`). -/
private theorem checkDeclTrieFinal_self_auxOwned_basisClosed {fuel : Nat} {pre : Bool}
    {ev : Evidences .anon}
    {ctx ctx1 : FinalEnv .anon} {limit limit1 : Nat} {env env1 : Env .anon} {d : Declaration .anon}
    (hag : EnvAgree ctx.trie limit env)
    (hAux : AuxOwnedByInd env) (hBas : BasisClosed env)
    (hchk : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d = .ok (ctx1, limit1, env1)) :
    AuxOwnedByInd env1 ∧ BasisClosed env1 := by
  have hFreshSelf :
      env1 ≠ env →
      (∀ cv val hint, d = .defnDecl cv val hint → env.find? cv.name = none) ∧
      (∀ cv val, d = .thmDecl cv val → env.find? cv.name = none) ∧
      (∀ cv val, d = .opaqueDecl cv val → env.find? cv.name = none) ∧
      (∀ cv, d = .axiomDecl cv → env.find? cv.name = none) ∧
      (∀ block nP, d = .indDecl block nP → basisPinHit block = none → ∀ ci ∈ block, env.find? ci.name = none) := by
    intro hNe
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
    · refine ⟨(fun cv' _ _ h => by rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h; exact hFrL),
              (fun cv' _ h => by rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h; exact hFrL),
              (fun cv' _ h => by rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h; exact hFrL),
              (fun cv' h => by rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> cases h; exact hFrL),
              (fun _ _ h _ => by rcases hDecl with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> exact nomatch h)⟩
    · refine ⟨(fun _ _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h),
              (fun b n h _ => by cases h; exact hFrL)⟩
  rcases nonBasis_fresh_preserves_invariants hag (EnvExtCoherent.refl env) hAux hBas hchk hFreshSelf with
    ⟨rfl, _⟩ | ⟨bk, hSl, _⟩ | ⟨_, _, _, hAux', hBas'⟩
  · exact ⟨hAux, hBas⟩
  · -- Basis decl prepends `bk.declsA.reverse`: even if `bk` was already present, both invariants hold!
    have hEnv1 : env1 = ⟨(bk.declsA (md := .anon)).reverse ++ env.consts⟩ := by
      rcases checkDeclTrieFinal_added_characterization hag hchk with
        ⟨rfl⟩ | ⟨bk', hEnv, _⟩ | ⟨_, ci, hEnv, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, hEnv, _, _, _⟩
      · rw [addedSlice_self] at hSl
        cases bk <;> simp [BasisKind.declsA] at hSl
      · rw [hEnv, addedSlice_append] at hSl
        rw [hEnv, hSl]
      · have hSl1 : addedSlice env env1 = [ci] := by rw [hEnv]; exact addedSlice_append env [ci]
        rw [hSl1] at hSl
        cases bk <;> simp [BasisKind.declsA] at hSl
      · rw [hEnv, hSl]
    rw [hEnv1]
    have hAddedMem : ∀ c ∈ (bk.declsA (md := .anon)).reverse, c ∈ (bk.declsA (md := .anon)) :=
      fun c hc => List.mem_reverse.mp hc
    refine ⟨⟨fun T hNone => ?_, fun T j => ?_, fun T c hc => ?_⟩, ⟨fun bk2 => ?_, fun bk2 c hc => ?_⟩⟩
    · have hEnvT : env.find? T = none := by
        cases hf : env.find? T with
        | none => rfl
        | some c =>
          by_cases hIn : ∃ b ∈ (bk.declsA (md := .anon)).reverse, b.name = T
          · obtain ⟨b, hb, rfl⟩ := hIn
            have hS := env_find?_append_isSome_of_mem (X := env) hb
            rw [hNone] at hS; exact nomatch hS
          · rw [env_find?_append_eq_right (fun a ha hEq => hIn ⟨a, ha, hEq⟩), hf] at hNone
            exact nomatch hNone
      rw [env_find?_append_eq_right (fun c hc => basisKind_declsA_no_projTableName bk c (hAddedMem c hc) T)]
      exact hAux.projTable T hEnvT
    · rw [env_find?_append_eq_right (fun c hc =>
        ne_projFnName_of_keyIsProjFnShapeFO_false (basisKind_declsA_keyIsProjFnShapeFO_false bk c (hAddedMem c hc)) T j)]
      exact hAux.noProjFn T j
    · rw [env_find?_append_eq_right (fun a ha => basisKind_declsA_no_projTableName bk a (hAddedMem a ha) T)] at hc
      exact hAux.onlyProj T c hc
    · by_cases hEq : bk2 = bk
      · subst hEq; left
        intro c hc
        have hnd : (((bk2.declsA (md := .anon)).reverse).map ConstantInfo.name).Nodup := by
          simp only [List.map_reverse, List.nodup_reverse]; exact basisKind_declsA_nodup bk2
        exact env_find?_append_of_mem_left_nodup hnd (List.mem_reverse.mpr hc)
      · rcases hBas.allOrNone bk2 with hIn | hOut
        · left; intro c hc
          rw [env_find?_append_eq_right (fun a ha => basisKind_declsA_disjoint (Ne.symm hEq) a (hAddedMem a ha) c hc)]
          exact hIn c hc
        · right; intro c hc
          rw [env_find?_append_eq_right (fun a ha => basisKind_declsA_disjoint (Ne.symm hEq) a (hAddedMem a ha) c hc)]
          exact hOut c hc
    · rw [env_find?_append_eq_right (fun a ha => basisKind_declsA_no_projTableName bk a (hAddedMem a ha) c.name)]
      exact hBas.noProjTable bk2 c hc
  · have hEnv1 : env1 = ⟨addedSlice env env1 ++ env.consts⟩ := by
      rcases checkDeclTrieFinal_added_characterization hag hchk with
        ⟨rfl⟩ | ⟨bk, hEnv, _⟩ | ⟨_, ci, hEnv, _, _, _, _, _, _, _⟩ | ⟨_, _, _, _, hEnv, _, _, _⟩
      · rw [addedSlice_self]; rfl
      · rw [hEnv, addedSlice_append]
      · have hSl1 : addedSlice env env1 = [ci] := by rw [hEnv]; exact addedSlice_append env [ci]
        rw [hSl1]; exact hEnv
      · exact hEnv
    rw [← hEnv1] at hAux' hBas'
    exact ⟨hAux', hBas'⟩

/-- Every `checkDeclsTrieFinalLoop` run preserves `EnvAgree`, `StoreInv`, `RecCtorsResolved`,
`NatOpGuardInv`, `AuxOwnedByInd`, and `BasisClosed` (100% universe-free, zero `SetTheory`!). -/
private theorem checkDeclsTrieFinalLoop_universeFree_invariants {fuel : Nat} {pre : Bool}
    {ev : Evidences .anon} :
    ∀ (ds : List (Declaration .anon)) {ctx ctx' : FinalEnv .anon} {limit limit' : Nat}
      {env env' : Env .anon},
      FinalTrieInv ctx.trie →
      ctx.trie.WF →
      EnvAgree ctx.trie limit env →
      NoLateAux ctx.trie limit' →
      FinalCapsMatch ctx env →
      StoreInv env →
      RecCtorsResolved env →
      NatOpGuardInv env →
      ctx.prim = PrimEnable.none →
      AuxOwnedByInd env →
      BasisClosed env →
      checkDeclsTrieFinalLoop fuel pre ev (ctx, limit, env) ds = .ok (ctx', limit', env') →
      ctx'.trie = ctx.trie ∧
      ctx'.prim = PrimEnable.none ∧
      EnvAgree ctx'.trie limit' env' ∧
      StoreInv env' ∧
      NatOpGuardInv env' ∧
      AuxOwnedByInd env' ∧
      BasisClosed env'
  | [], ctx, ctx', limit, limit', env, env', _, _, hag, _, _, hS, _, hnop, hprim, hAux, hBas, h => by
    unfold checkDeclsTrieFinalLoop at h
    have ht := SilentM.ok.inj h
    have hcEq : ctx = ctx' := congrArg Prod.fst ht
    have hlEq : limit = limit' := congrArg (fun p => p.2.1) ht
    have heEq : env = env' := congrArg (fun p => p.2.2) ht
    subst hcEq; subst hlEq; subst heEq
    exact ⟨rfl, hprim, hag, hS, hnop, hAux, hBas⟩
  | d :: rest, ctx, ctx', limit, limit', env, env', hinv, hwfT, hag, hnlaEnd, hcaps, hS, hrc,
      hnop, hprim, hAux, hBas, h => by
    unfold checkDeclsTrieFinalLoop at h
    cases h1 : checkDeclTrieFinal fuel pre ev (ctx, limit, env) d with
    | error _ => rw [h1] at h; exact nomatch h
    | ok st1 =>
      obtain ⟨ctx1, limit1, env1⟩ := st1
      rw [h1] at h
      obtain ⟨ht1, _, hnla1⟩ := checkDeclTrieFinal_noLateAux hinv h1
      have hinv1 : FinalTrieInv ctx1.trie := ht1 ▸ hinv
      have hwfT1 : ctx1.trie.WF := ht1 ▸ hwfT
      obtain ⟨_, _, hnlaRest⟩ := checkDeclsTrieFinalLoop_noLateAux hinv1 h
      have hnlaLim0 : NoLateAux ctx.trie limit := hnla1 (ht1 ▸ hnlaRest (ht1.symm ▸ hnlaEnd))
      have hPrimND : PrimEnableValidND ctx.prim env := by rw [hprim]; exact PrimEnableValidND.none env
      obtain ⟨_, hp1, _, hag1, hcaps1, hrc1, _, hstep1⟩ :=
        checkDeclTrieFinal_step_rulesJND hinv hwfT hag hnlaLim0 hcaps hS.wf hrc hnop hPrimND h1
      have hS1 : StoreInv env1 := by
        rcases hstep1 with rfl | hrun
        · exact hS
        · exact declRunJ_preserves_storeInv_rulesJND hS hrun
      have hnop1 : NatOpGuardInv env1 := by
        rcases hstep1 with rfl | hrun
        · exact hnop
        · exact declRunJ_preserves_natOpGuardInv hnop hrun
      obtain ⟨hAux1, hBas1⟩ := checkDeclTrieFinal_self_auxOwned_basisClosed hag hAux hBas h1
      obtain ⟨htR, hpR, hagR, hSR, hnopR, hAuxR, hBasR⟩ :=
        checkDeclsTrieFinalLoop_universeFree_invariants rest hinv1 hwfT1 (ht1.symm ▸ hag1)
          (ht1.symm ▸ hnlaEnd) hcaps1 hS1 hrc1 hnop1 (hp1.trans hprim) hAux1 hBas1 h
      exact ⟨htR.trans ht1, hpR, hagR, hSR, hnopR, hAuxR, hBasR⟩

/-- **Universe-free `BindingLeafWitness` structural invariants (`bindingLeaf_universeFree_invariants`)**:
extracts `AuxOwnedByInd resB.2`, `BasisClosed resB.2`, `NatOpGuardInv resB.2`, `StoreInv resB.2`,
and `∀ k, (k ∈ natOpNames ∨ k ∈ natDivModNames) → natOpGuard resB.2 k = true` directly from
`BindingLeafWitness` with ZERO `[SetTheory V]`! -/
theorem bindingLeaf_universeFree_invariants
    {pB : VerifyParams} {b : Address} {rtB : WRoleTable} {stB : LoadedEnv}
    {dsB : List (Declaration .anon)} {evB : Evidences .anon} {preB : Bool}
    {resB : FinalEnv .anon × Env .anon}
    (hBindW : BindingLeafWitness pB b rtB stB dsB evB preB resB) :
    AuxOwnedByInd resB.2 ∧
    BasisClosed resB.2 ∧
    StoreInv resB.2 ∧
    NatOpGuardInv resB.2 ∧
    (∀ k, finalFind? resB.1.trie k = resB.2.find? k) ∧
    (∀ k, (k ∈ natOpNames ∨ k ∈ natDivModNames) → natOpGuard resB.2 k = true) := by
  rcases resB with ⟨ctxB, envB⟩
  obtain ⟨_, _, _, _, hrun, ⟨_, _, hshFO⟩, _⟩ := hBindW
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
          have hwfT0 : (mkFinalTrie planned).WF := mkFinalTrie_wf planned
          have hag0 : EnvAgree (mkFinalTrie planned) 0 Env.empty := mkFinalTrie_agree planned
          have hnlaEnd : NoLateAux (mkFinalTrie planned) limitEnd :=
            NoLateAux.of_bound (fun _ _ _ hf => hLimEq ▸ mkFinalTrie_bound planned hf)
          have hcaps0 : FinalCapsMatch (mkFinalEnv (mkFinalTrie planned) 0) Env.empty :=
            FinalCapsMatch.mkFinalEnv hag0
          obtain ⟨htEq, _, hagEnd, hSEnd, hnopEnd, hAuxEnd, hBasEnd⟩ :=
            checkDeclsTrieFinalLoop_universeFree_invariants dsB hinv0 hwfT0 hag0 hnlaEnd hcaps0
              StoreInv.empty RecCtorsResolved.empty NatOpGuardInv.empty rfl
              auxOwnedByInd_empty basisClosed_empty hloop
          have hFindEq : ∀ k, finalFind? ctxEnd.trie k = envEnd.find? k := fun k => by
            rw [htEq] at hagEnd; rw [htEq]; exact finalFind?_eq_env_find?_of_bound hagEnd hLimEq k
          have hNatAll : ∀ k, (k ∈ natOpNames ∨ k ∈ natDivModNames) → natOpGuard envEnd k = true := by
            intro k hk
            apply hnopEnd k hk
            unfold checkBindingRoleShapesFO at hshFO
            simp only [Bool.and_eq_true] at hshFO
            have hAllOps := hshFO.1.1.1.1.1.2
            unfold checkAllNatOpsStoredOkFO at hAllOps
            simp only [Bool.and_eq_true] at hAllOps
            have hStored : ∀ n, checkNatOpStoredOkFinalFO ctxEnd n = true → natOpStored envEnd n = true := by
              intro n hn
              unfold checkNatOpStoredOkFinalFO at hn
              rw [hFindEq n] at hn
              unfold natOpStored
              cases hf : envEnd.find? n with
              | none => rw [hf] at hn; exact nomatch hn
              | some ci =>
                rw [hf] at hn
                cases ci with
                | defnInfo _ _ _ => rfl
                | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
                  exact nomatch hn
            rcases hk with hOp | hDm
            · simp only [natOpNames, List.mem_cons, List.not_mem_nil, or_false] at hOp
              rcases hOp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hStored _ hAllOps.1.1.1.1.1.1.1.1.1.1.1.1.1.1
              · exact hStored _ hAllOps.1.1.1.1.1.1.1.1.1.1.1.1.1.2
              · exact hStored _ hAllOps.1.1.1.1.1.1.1.1.1.1.1.1.2
              · exact hStored _ hAllOps.1.1.1.1.1.1.1.1.1.1.1.2
              · exact hStored _ hAllOps.1.1.1.1.1.1.1.1.1.1.2
              · exact hStored _ hAllOps.1.1.1.1.1.1.1.1.1.2
              · exact hStored _ hAllOps.1.1.1.1.1.1.1.1.2
            · simp only [natDivModNames, List.mem_cons, List.not_mem_nil, or_false] at hDm
              rcases hDm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hStored _ hAllOps.1.1.1.1.1.1.1.2
              · exact hStored _ hAllOps.1.1.1.1.1.1.2
              · exact hStored _ hAllOps.1.1.1.1.1.2
              · exact hStored _ hAllOps.1.1.1.1.2
              · exact hStored _ hAllOps.1.1.1.2
              · exact hStored _ hAllOps.1.1.2
              · exact hStored _ hAllOps.1.2
              · exact hStored _ hAllOps.2
          exact ⟨hAuxEnd, hBasEnd, hSEnd, hnopEnd, hFindEq, hNatAll⟩
        · simp only [hlen] at hchk; exact nomatch hchk

end Move1ConstructiveDischarge


/-! ### 8.6.3 Concrete Non-Circular Cross-Shard Predicates & Canonical F42 Pre-Annotation Discharge -/

private theorem listAppendWorkItem_mkWorkItems (b : Bool) :
    ∀ (xs ys : List DigestWords),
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
    (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon)))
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

/-- Non-hashed channel consistency (Channel 3 `hintTag` + Channel 7 `addrModelLookup`) on
every wire address loaded by both `st₁` and `st₂`. -/
def LoadedChannelsAgree (st₁ st₂ : LoadedEnv) : Prop :=
  (∀ addr lc₁ lc₂,
    constTrieLookup st₁.consts addr = some lc₁ →
    constTrieLookup st₂.consts addr = some lc₂ →
    lc₁.hintTag = lc₂.hintTag) ∧
  (∀ addr,
    (constTrieLookup st₁.consts addr).isSome = true →
    (constTrieLookup st₂.consts addr).isSome = true →
    addrModelLookup st₁.modelKeys addr = addrModelLookup st₂.modelKeys addr)

/-- Partition-wide Channel-3 (`hintTag`) and Channel-7 (`modelKeys`) consistency on shared
wire addresses (Channels 0/1/2/4/6 are content-addressed and unified by `¬ PartitionLoadedCollision`). -/
def PartitionChannelConsistent (pBind : VerifyParams) (b : Address)
    (shards : List ShardLeafInput) : Prop :=
  ∀ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
    (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon)
    (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))),
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    (∀ ex ∈ execs, LoadedChannelsAgree stB ex.1) ∧
    (∀ ex₁ ∈ execs, ∀ ex₂ ∈ execs, LoadedChannelsAgree ex₁.1 ex₂.1)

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
    (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon)))
    (i : Fin execs.length) : Prop :=
  let st := (execs[i.1]'i.2).1
  let seeds := (execs[i.1]'i.2).2.1
  let res := (execs[i.1]'i.2).2.2
  (∃ ds ev preOk,
    buildDeclsFromLoaded rtB blake3PureWords st = some (ds, ev, preOk) ∧
    runCertifiedKernelTrie preOk ev ds = some res ∧
    seedsStored rtB blake3PureWords st res.1.trie seeds = true ∧
    ∀ d ∈ ds, ∀ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn →
      DeclNonBasisFreshIn envOwn d) ∨
  (∃ allowNativePrims planned steps,
    planInterleavedLoop rtB blake3PureWords st
      (resolveEvEntries rtB blake3PureWords st rtB.evidence).2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := allowNativePrims } [] st.order =
      some (planned, steps) ∧
    runInterleavedWith allowNativePrims rtB blake3PureWords st = some res ∧
    seedsStored rtB blake3PureWords st res.1.trie seeds = true ∧
    (allowNativePrims = true →
      ∀ k, (k ∈ natOpNames ∨ k ∈ natDivModNames) → natOpGuard envB k = true) ∧
    (∀ ds effPre, InterleavedStep.owned ds effPre ∈ steps →
      ∀ d ∈ ds, ∀ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn →
        DeclNonBasisFreshIn envOwn d) ∧
    (∀ acc0 acc1 cis,
      StepPlanRecord rtB blake3PureWords st (.assumed cis) acc0 acc1 →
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
    (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))) : Prop :=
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
    (execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))) : Prop :=
  ∀ (i : Fin execs.length) (allowNativePrims : Bool)
    (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep),
    let st := (execs[i.1]'i.2).1
    planInterleavedLoop rtB blake3PureWords st
      (resolveEvEntries rtB blake3PureWords st rtB.evidence).2 .empty
      { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
        natOps := true, natAssumed := allowNativePrims } [] st.order =
      some (planned, steps) →
    ∀ acc0 acc1 cis,
      StepPlanRecord rtB blake3PureWords st (.assumed cis) acc0 acc1 →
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

theorem checkPreSlotDefVal_eq_of_true {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords}
    {st : LoadedEnv} {preTrie postTrie : FinalTrie .anon} {natOps : Bool}
    {c : WConstant} {wd : WDef} {selfKey : Key .anon}
    {valPre : Ix.Kernel.Expr .anon} {cvA : ConstantVal .anon} {valA : Ix.Kernel.Expr .anon}
    {hint : ReducibilityHint}
    (hChk : checkPreSlotDefVal rt hashWordsFn st preTrie postTrie natOps c wd selfKey (.okPre valPre) = true)
    (hFind : indexedFind? postTrie 0 selfKey = some (.defnInfo cvA valA hint))
    (hNotMod : isModeledProjDefn st c wd = false) :
    valA = zetaElimIfHasLet valPre := by
  unfold checkPreSlotDefVal at hChk
  rw [hFind] at hChk; dsimp only at hChk
  rw [hNotMod] at hChk
  exact beq_iff_eq.mp (by simpa only [exprEqFO_eq] using hChk)

private theorem buildRefKeysTreeAux_eq_with_empty (rt : WRoleTable) (i : Nat) (acc : IdxKeyTree) :
    ∀ (rs : List DigestWords),
      buildRefKeysTreeAux rt i acc rs = buildRefKeysTreeWithAux rt .empty i acc rs
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: rest => by
    unfold buildRefKeysTreeAux buildRefKeysTreeWithAux keyOfAddrWith
    dsimp only [addrModelLookup]
    exact buildRefKeysTreeAux_eq_with_empty rt (Nat.succ i) _ rest

private theorem buildRefKeysTreeWithAux_congr (rt : WRoleTable) (mk₁ mk₂ : AddrModelTrie)
    (i : Nat) (acc : IdxKeyTree) :
    ∀ (rs : List DigestWords),
      (∀ r ∈ rs, addrModelLookup mk₁ r = addrModelLookup mk₂ r) →
      buildRefKeysTreeWithAux rt mk₁ i acc rs = buildRefKeysTreeWithAux rt mk₂ i acc rs
  | [], _ => rfl
  | [a0], hR => by
    have h0 : keyOfAddrWith rt mk₁ a0 = keyOfAddrWith rt mk₂ a0 := by
      unfold keyOfAddrWith; rw [hR a0 (by simp)]
    simp only [buildRefKeysTreeWithAux, h0]
  | [a0, a1], hR => by
    have h0 : keyOfAddrWith rt mk₁ a0 = keyOfAddrWith rt mk₂ a0 := by
      unfold keyOfAddrWith; rw [hR a0 (by simp)]
    have h1 : keyOfAddrWith rt mk₁ a1 = keyOfAddrWith rt mk₂ a1 := by
      unfold keyOfAddrWith; rw [hR a1 (by simp)]
    simp only [buildRefKeysTreeWithAux, h0, h1]
  | [a0, a1, a2], hR => by
    have h0 : keyOfAddrWith rt mk₁ a0 = keyOfAddrWith rt mk₂ a0 := by
      unfold keyOfAddrWith; rw [hR a0 (by simp)]
    have h1 : keyOfAddrWith rt mk₁ a1 = keyOfAddrWith rt mk₂ a1 := by
      unfold keyOfAddrWith; rw [hR a1 (by simp)]
    have h2 : keyOfAddrWith rt mk₁ a2 = keyOfAddrWith rt mk₂ a2 := by
      unfold keyOfAddrWith; rw [hR a2 (by simp)]
    simp only [buildRefKeysTreeWithAux, h0, h1, h2]
  | a0 :: a1 :: a2 :: a3 :: rest, hR => by
    have h0 : keyOfAddrWith rt mk₁ a0 = keyOfAddrWith rt mk₂ a0 := by
      unfold keyOfAddrWith; rw [hR a0 (by simp)]
    have h1 : keyOfAddrWith rt mk₁ a1 = keyOfAddrWith rt mk₂ a1 := by
      unfold keyOfAddrWith; rw [hR a1 (by simp)]
    have h2 : keyOfAddrWith rt mk₁ a2 = keyOfAddrWith rt mk₂ a2 := by
      unfold keyOfAddrWith; rw [hR a2 (by simp)]
    have h3 : keyOfAddrWith rt mk₁ a3 = keyOfAddrWith rt mk₂ a3 := by
      unfold keyOfAddrWith; rw [hR a3 (by simp)]
    simp only [buildRefKeysTreeWithAux, h0, h1, h2, h3]
    exact buildRefKeysTreeWithAux_congr rt mk₁ mk₂ (Nat.succ i) _ rest
      (fun x hx => hR x (by simp [hx]))

theorem buildRefKeysTreeWith_eq_of_modelKeys_eq (rt : WRoleTable) (mk₁ mk₂ : AddrModelTrie)
    (refs : List DigestWords)
    (hEq : ∀ r ∈ refs, addrModelLookup mk₁ r = addrModelLookup mk₂ r) :
    buildRefKeysTreeWith rt mk₁ refs = buildRefKeysTreeWith rt mk₂ refs := by
  have hUnfold : ∀ (mk : AddrModelTrie),
      buildRefKeysTreeWith rt mk refs = buildRefKeysTreeWithAux rt mk 0 .empty refs := by
    intro mk
    cases mk with
    | empty => exact buildRefKeysTreeAux_eq_with_empty rt 0 .empty refs
    | leaf _ _ | branch _ _ _ | bucket _ => rfl
  rw [hUnfold mk₁, hUnfold mk₂]
  exact buildRefKeysTreeWithAux_congr rt mk₁ mk₂ 0 .empty refs hEq

/-- Under `¬ PartitionLoadedCollision`, any `.axio` or `d.kind = .defn` constant loaded in two
authenticated stores of the partition has identical `WConstant` payload (`lc₁.c = lc₂.c`). -/
theorem constTrieLookup_c_eq_of_noCollision
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hNoCol : ¬ PartitionLoadedCollision pBind bindRef b shards)
    {p₁ p₂ : VerifyParams} {st₁ st₂ : LoadedEnv} {addr : DigestWords} {lc₁ lc₂ : LoadedConst}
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

/-- Direct F42 extraction for a canonical pre-annotated `.defn` (`d.kind = .defn`,
`wProjDefnTarget? = none`, `c.binders ≠ []`, non-modeled `addrModelLookup = none`):
`checkOwnedPreSlotsAt = true` pins BOTH `cvA.type` and `valA` to `zetaElimIfHasLet` of the
converted `.okPre` wire slots! -/
theorem checkOwnedPreSlotsAt_defn_eq
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {preTrie postTrie : FinalTrie .anon} {natOps : Bool} {addr : DigestWords}
    {lc : LoadedConst} {wd : WDef} {tyPre valPre : Ix.Kernel.Expr .anon}
    {cvA : ConstantVal .anon} {valA : Ix.Kernel.Expr .anon} {hint : ReducibilityHint}
    (hChk : checkOwnedPreSlotsAt rt hashWordsFn st preTrie postTrie natOps addr = true)
    (hlk : constTrieLookup st.consts addr = some lc)
    (hBind : lc.c.binders ≠ [])
    (hInfo : lc.c.info = .defn wd)
    (hNoMod : addrModelLookup st.modelKeys addr = none)
    (hNoProj : wProjDefnTarget? lc.c wd = none)
    (hFind : indexedFind? postTrie 0 (keyOfAddr rt addr) = some (.defnInfo cvA valA hint))
    (hTyp :
      let selfKey := keyOfAddr rt addr
      let conv : ConvCtx :=
        { refsTree := buildIdxDigestTree lc.c.refs
          refKeysTree := buildRefKeysTreeWith rt st.modelKeys lc.c.refs
          recurKeysTree := idxKeyInsert .empty 0 selfKey
          univsTree := buildIdxLevelTree (mapWUnivs lc.c.univs)
          blobs := st.blobs }
      let rctx := mkRootConvCtx conv lc.c.binders false 0 lc.c.sharing
      convertRootSlotCtx rctx 0 wd.typ = .okPre tyPre)
    (hVal :
      let selfKey := keyOfAddr rt addr
      let conv : ConvCtx :=
        { refsTree := buildIdxDigestTree lc.c.refs
          refKeysTree := buildRefKeysTreeWith rt st.modelKeys lc.c.refs
          recurKeysTree := idxKeyInsert .empty 0 selfKey
          univsTree := buildIdxLevelTree (mapWUnivs lc.c.univs)
          blobs := st.blobs }
      let rctx := mkRootConvCtx conv lc.c.binders false 0 lc.c.sharing
      convertRootSlotCtx rctx 1 wd.value = .okPre valPre) :
    cvA.type = zetaElimIfHasLet tyPre ∧ valA = zetaElimIfHasLet valPre := by
  unfold checkOwnedPreSlotsAt at hChk
  rw [hlk] at hChk; dsimp only at hChk
  cases hb : lc.c.binders with
  | nil => exact absurd hb hBind
  | cons b0 bs =>
    rw [hb] at hChk hTyp hVal; dsimp only at hChk hTyp hVal
    rw [hInfo] at hChk; dsimp only at hChk
    rw [hNoMod] at hChk; dsimp only at hChk
    rw [hTyp, hVal, Bool.and_eq_true] at hChk
    have hNotModProj : isModeledProjDefn st lc.c wd = false := by
      unfold isModeledProjDefn; rw [hNoProj]
    exact ⟨checkPreSlotType_eq_of_true hChk.1 hFind,
           checkPreSlotDefVal_eq_of_true hChk.2 hFind hNotModProj⟩

/-- Direct F42 extraction for a canonical pre-annotated `.axio` (`a.isUnsafe = false`,
`isQuotSoundKey = false`, `c.binders ≠ []`). -/
theorem checkOwnedPreSlotsAt_axio_eq
    {rt : WRoleTable} {hashWordsFn : ByteList → DigestWords} {st : LoadedEnv}
    {preTrie postTrie : FinalTrie .anon} {natOps : Bool} {addr : DigestWords}
    {lc : LoadedConst} {wa : WAxiom} {tyPre : Ix.Kernel.Expr .anon}
    {cvA : ConstantVal .anon}
    (hChk : checkOwnedPreSlotsAt rt hashWordsFn st preTrie postTrie natOps addr = true)
    (hlk : constTrieLookup st.consts addr = some lc)
    (hBind : lc.c.binders ≠ [])
    (hInfo : lc.c.info = .axio wa)
    (hSafe : wa.isUnsafe = false)
    (hNoQS : isQuotSoundKey (keyOfAddrWith rt st.modelKeys addr) = false)
    (hFind : indexedFind? postTrie 0 (keyOfAddrWith rt st.modelKeys addr) = some (.axiomInfo cvA))
    (hTyp :
      let selfKey := keyOfAddrWith rt st.modelKeys addr
      let conv : ConvCtx :=
        { refsTree := buildIdxDigestTree lc.c.refs
          refKeysTree := buildRefKeysTreeWith rt st.modelKeys lc.c.refs
          recurKeysTree := idxKeyInsert .empty 0 selfKey
          univsTree := buildIdxLevelTree (mapWUnivs lc.c.univs)
          blobs := st.blobs }
      let rctx := mkRootConvCtx conv lc.c.binders false 0 lc.c.sharing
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
(handled unconditionally by `BasisClosed`) or a pre-annotated non-modeled `.defn` (`d.kind = .defn`,
`wProjDefnTarget? = none`, `addrModelLookup = none`) whose earlier owner `(stOwn, envOwn)` in
`OwnerLeafBefore` loaded `addr` (with consistent ref/blob environment) and verified it via F42
`checkOwnedPreSlotsAt` (when `c.binders ≠ []`) or `preAnnotated = true` with `hasLetFO = false`.
Under `VerifiedPartition` + `¬ PartitionLoadedCollision` + `PartitionChannelConsistent`, this
constructively DISCHARGES `CrossEnvKernelEvalAgree` in full! -/
def PartitionCanonicalPreAnnot (pBind : VerifyParams) (b : Address)
    (shards : List ShardLeafInput) : Prop :=
  ∀ rtB stB dsB evB preB resB execs,
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    List.Forall₂ (fun s ex => ShardPreparedAt rtB b s ex.1 ex.2.1 ex.2.2) shards execs →
    ∀ (i : Fin execs.length) (allowNativePrims : Bool)
      (planned : List (ConstantInfo .anon)) (steps : List InterleavedStep),
      let st := (execs[i.1]'i.2).1
      planInterleavedLoop rtB blake3PureWords st
        (resolveEvEntries rtB blake3PureWords st rtB.evidence).2 .empty
        { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
          natOps := true, natAssumed := allowNativePrims } [] st.order =
        some (planned, steps) →
      ∀ addr emitted emitted' (acc0 : PlanAcc) cis,
        addr ∈ st.order →
        isAssumedStepNode blake3PureWords st addr = true →
        stepAssumedAt rtB blake3PureWords st emitted addr acc0.trie acc0.natOps acc0.natAssumed =
          some (emitted', cis) →
        cis ≠ [] →
        (∀ bk : BasisKind, cis ≠ bk.declsA) →
        ∃ lc wd stOwn envOwn lcOwn tyPre valPre,
          constTrieLookup st.consts addr = some lc ∧
          lc.c.info = .defn wd ∧
          wd.kind = .defn ∧
          wProjDefnTarget? lc.c wd = none ∧
          addrModelLookup st.modelKeys addr = none ∧
          OwnerLeafBefore stB resB.2 execs i.1 stOwn envOwn ∧
          constTrieLookup stOwn.consts addr = some lcOwn ∧
          (∀ d', lcOwn.c.info = .defn d' → d'.kind = .defn) ∧
          (∀ r ∈ lc.c.refs, (constTrieLookup st.consts r).isSome = true ∧
                            (constTrieLookup stOwn.consts r).isSome = true) ∧
          stOwn.blobs = st.blobs ∧
          (let selfKey := keyOfAddr rtB addr
           let conv : ConvCtx :=
             { refsTree := buildIdxDigestTree lc.c.refs
               refKeysTree := buildRefKeysTreeWith rtB st.modelKeys lc.c.refs
               recurKeysTree := idxKeyInsert .empty 0 selfKey
               univsTree := buildIdxLevelTree (mapWUnivs lc.c.univs)
               blobs := st.blobs }
           let rctx := mkRootConvCtx conv lc.c.binders false 0 lc.c.sharing
           convertRootSlotCtx rctx 0 wd.typ = .okPre tyPre ∧
           convertRootSlotCtx rctx 1 wd.value = .okPre valPre) ∧
          ((∃ preTrie postTrie natOps cvOwn valOwn,
              lc.c.binders ≠ [] ∧
              checkOwnedPreSlotsAt rtB blake3PureWords stOwn preTrie postTrie natOps addr = true ∧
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

/-- **Constructive F42 + BLAKE3 + Channel-Consistency Discharge of `CrossEnvKernelEvalAgree`**:
on any canonical pre-annotated partition with no loaded BLAKE3 collision and consistent Channels 3/7,
`CrossEnvKernelEvalAgree` is PROVED constructively (ZERO evaluation oracle)! -/
theorem crossEnvKernelEvalAgree_of_canonical
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hNoCol : ¬ PartitionLoadedCollision pBind bindRef b shards)
    (hChan : PartitionChannelConsistent pBind b shards)
    (hCanon : PartitionCanonicalPreAnnot pBind b shards) :
    CrossEnvKernelEvalAgree pBind b shards := by
  intro rtB stB dsB evB preB resB execs hBindW hF2
  obtain ⟨hChanB, hChanS⟩ := hChan rtB stB dsB evB preB resB execs hBindW hF2
  obtain ⟨hLen, hGet⟩ := forall₂_getElem hF2
  have hAuthB : ConstTrieAuthBoth pBind.index stB.consts := bindingLeafWitness_constTrieAuthBoth hBindW
  dsimp only [CrossEnvKernelEvalAgreeExec]
  intro i allowNativePrims planned steps hplan acc0 acc1 cis hrec hNoBasis ci hci
  cases hrec with
  | @assumed addr emitted emitted' _ _ _ hmem his hstep hacc' =>
    have hCisNe : cis ≠ [] := by intro h; rw [h] at hci; exact nomatch hci
    obtain ⟨lc, wd, stOwn, envOwn, lcOwn, tyPre, valPre,
      hlk, hInfo, hKind, hNoProj, hNoMod, hOwnBef, hlkOwn, hNotTOOwn, hRefsBoth, hBlobsEq,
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
    have hOwnAuthAndChan :
        (∃ pOwn, pOwn ∈ pBind :: shards.map (·.params) ∧ ParamsByteListOk pOwn ∧
          ConstTrieAuthBoth pOwn.index stOwn.consts) ∧
        LoadedChannelsAgree stOwn (execs[i.1]'i.2).1 := by
      rcases hOwnBef with ⟨rfl, rfl⟩ | ⟨j, hj, _, rfl, rfl⟩
      · exact ⟨⟨pBind, List.mem_cons_self, hPart.bindOk, hAuthB⟩,
               hChanB _ (List.getElem_mem i.2)⟩
      · have hjS : j < shards.length := hLen.symm ▸ hj
        have hPrepJ := hGet j hjS hj
        have hSjMem : shards[j]'hjS ∈ shards := List.getElem_mem hjS
        exact ⟨⟨(shards[j]'hjS).params,
                List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hSjMem, rfl⟩),
                (hPart.shardsValid _ hSjMem).1,
                hPrepJ.2.1⟩,
               hChanS _ (List.getElem_mem hj) _ (List.getElem_mem i.2)⟩
    obtain ⟨⟨pOwn, hpOwnMem, hOkOwn, hAuthOwn⟩, hChOwnI⟩ := hOwnAuthAndChan
    have hCEq : lc.c = lcOwn.c :=
      constTrieLookup_c_eq_of_noCollision hNoCol hPiMem hpOwnMem hOkI hOkOwn
        hPrepI.2.1 hAuthOwn hlk hlkOwn
        (fun d hd => by rw [hInfo] at hd; cases hd; exact hKind) hNotTOOwn
    have hHintEq : lcOwn.hintTag = lc.hintTag := hChOwnI.1 addr lcOwn lc hlkOwn hlk
    have hModAddrEq : addrModelLookup stOwn.modelKeys addr = addrModelLookup (execs[i.1]'i.2).1.modelKeys addr :=
      hChOwnI.2 addr (by rw [hlkOwn]; rfl) (by rw [hlk]; rfl)
    have hNoModOwn : addrModelLookup stOwn.modelKeys addr = none := hModAddrEq.trans hNoMod
    have hRefKeysEq :
        buildRefKeysTreeWith rtB stOwn.modelKeys lc.c.refs =
        buildRefKeysTreeWith rtB (execs[i.1]'i.2).1.modelKeys lc.c.refs :=
      buildRefKeysTreeWith_eq_of_modelKeys_eq rtB stOwn.modelKeys (execs[i.1]'i.2).1.modelKeys lc.c.refs
        (fun r hr => hChOwnI.2 r (hRefsBoth r hr).2 (hRefsBoth r hr).1)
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
        cases hb : buildAssumedSingletonCis rtB blake3PureWords (execs[i.1]'i.2).1 addr lc acc0.trie acc0.natOps with
        | none => rw [hb] at hstep; exact nomatch hstep
        | some cis0 =>
          rw [hb] at hstep; dsimp only at hstep
          cases hni : anyCiNeverInstalled cis0 with
          | true => rw [hni] at hstep; exact nomatch hstep
          | false =>
            rw [hni] at hstep
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
            unfold buildAssumedSingletonCis at hb; dsimp only at hb
            have hKey : keyOfAddrWith rtB (execs[i.1]'i.2).1.modelKeys addr = keyOfAddr rtB addr := by
              unfold keyOfAddrWith; rw [hNoMod]
            rw [hKey, hInfo] at hb; dsimp only at hb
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
                have hTry : tryProjRewriteDefn rtB blake3PureWords (execs[i.1]'i.2).1 acc0.trie lc.c wd
                    ⟨keyOfAddr rtB addr, levelParamsRange wd.lvls, zetaElimIfHasLet tyPre⟩ valPre acc0.natOps = none := by
                  unfold tryProjRewriteDefn; rw [hNoProj]
                rw [hFinT] at hb; dsimp only [RootConvRes.toExpr?] at hb
                rw [hTry] at hb
                rw [hNoProj] at hb; dsimp only [Option.isSome] at hb
                rw [hFinV] at hb
                exact (Option.some.inj hb).symm
    rw [hCisEq] at hci
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hci
    subst hci
    right
    rcases hF42OrPre with ⟨preTrie, postTrie, natOpsOwn, cvOwn, valOwn, hBindNe, hF42, hPostFind, hEnvFind, hCvN, hCvL⟩ | ⟨hNoLetT, hNoLetV, hEnvFind⟩
    · have hTypOwn :
          let selfKey := keyOfAddr rtB addr
          let conv : ConvCtx :=
            { refsTree := buildIdxDigestTree lcOwn.c.refs
              refKeysTree := buildRefKeysTreeWith rtB stOwn.modelKeys lcOwn.c.refs
              recurKeysTree := idxKeyInsert .empty 0 selfKey
              univsTree := buildIdxLevelTree (mapWUnivs lcOwn.c.univs)
              blobs := stOwn.blobs }
          let rctx := mkRootConvCtx conv lcOwn.c.binders false 0 lcOwn.c.sharing
          convertRootSlotCtx rctx 0 wd.typ = .okPre tyPre := by
        dsimp only
        rw [← hCEq, hRefKeysEq, hBlobsEq]
        exact hTyp
      have hValOwn :
          let selfKey := keyOfAddr rtB addr
          let conv : ConvCtx :=
            { refsTree := buildIdxDigestTree lcOwn.c.refs
              refKeysTree := buildRefKeysTreeWith rtB stOwn.modelKeys lcOwn.c.refs
              recurKeysTree := idxKeyInsert .empty 0 selfKey
              univsTree := buildIdxLevelTree (mapWUnivs lcOwn.c.univs)
              blobs := stOwn.blobs }
          let rctx := mkRootConvCtx conv lcOwn.c.binders false 0 lcOwn.c.sharing
          convertRootSlotCtx rctx 1 wd.value = .okPre valPre := by
        dsimp only
        rw [← hCEq, hRefKeysEq, hBlobsEq]
        exact hVal
      obtain ⟨hTyEq, hValEq⟩ := checkOwnedPreSlotsAt_defn_eq hF42 hlkOwn
        (by rw [← hCEq]; exact hBindNe) (by rw [← hCEq]; exact hInfo) hNoModOwn
        (by rw [← hCEq]; exact hNoProj) hPostFind hTypOwn hValOwn
      refine ⟨stOwn, envOwn, .defnInfo cvOwn valOwn (hintOfTag lcOwn.hintTag), hOwnBef, hEnvFind, ?_⟩
      have hCvEq : cvOwn = ⟨keyOfAddr rtB addr, levelParamsRange wd.lvls, zetaElimIfHasLet tyPre⟩ := by
        cases cvOwn with
        | mk nm lp ty =>
          simp only at hCvN hCvL hTyEq
          rw [hCvN, hCvL, hTyEq]
      rw [hCvEq, hValEq, hHintEq]
      exact ConstCoherent.refl _
    · have hZT : zetaElimIfHasLet tyPre = tyPre := by unfold zetaElimIfHasLet; rw [hNoLetT]
      have hZV : zetaElimIfHasLet valPre = valPre := by unfold zetaElimIfHasLet; rw [hNoLetV]
      refine ⟨stOwn, envOwn,
        .defnInfo ⟨keyOfAddr rtB addr, levelParamsRange wd.lvls, tyPre⟩ valPre (hintOfTag lcOwn.hintTag),
        hOwnBef, hEnvFind, ?_⟩
      rw [hZT, hZV, hHintEq]
      exact ConstCoherent.refl _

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
          cases hnp : nativeParts?FO nP block with
          | none =>
            rw [hnp] at hchk; dsimp only at hchk
            cases hres : checkModeledFO env block ctx.natOps with
            | error _ => rw [hres] at hchk; exact nomatch hchk
            | ok envP =>
              rw [hres] at hchk
              obtain ⟨ad, hadEq, _, _⟩ := checkModeledFO_added_props hres
              exact hFinish envP ⟨ad, hadEq⟩ hchk
          | some p₀ =>
            rw [hnp] at hchk; dsimp only at hchk
            cases hm : (indexedFind? ctx.trie limit (auxKey p₀.cvT.name .model)).isSome with
            | true =>
              simp only [hm, ↓reduceIte] at hchk
              cases hres : checkModeledFO env block ctx.natOps with
              | error _ => rw [hres] at hchk; exact nomatch hchk
              | ok envP =>
                rw [hres] at hchk
                obtain ⟨ad, hadEq, _, _⟩ := checkModeledFO_added_props hres
                exact hFinish envP ⟨ad, hadEq⟩ hchk
            | false =>
              simp only [hm, Bool.false_eq_true, ↓reduceIte] at hchk
              cases hres : checkNativeFast env p₀ ctx.natOps with
              | error _ => rw [hres] at hchk; exact nomatch hchk
              | ok envP =>
                rw [hres] at hchk
                obtain ⟨ad, hadEq, _, _, _⟩ := checkNativeFast_added_props hnp hres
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
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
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
    (hSync : ExecStepSync rtB blake3PureWords (execs[i.1]'i.2).1 ev (.assumed cis)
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
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    {i : Fin execs.length} {ev : Evidences .anon} {stepsAll : List InterleavedStep}
    {X_start : Env .anon}
    (hOwnCoh0 : ∀ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn → EnvExtCoherent envOwn X_start)
    (hStartOrig : ∀ k, (X_start.find? k).isSome = true →
      ∃ stOwn envOwn, OwnerLeafBefore stB envB execs i.1 stOwn envOwn ∧ (envOwn.find? k).isSome = true)
    (hExtB0 : EnvExt envB X_start)
    (hOwnedFresh : ∀ ds effPre, InterleavedStep.owned ds effPre ∈ stepsAll → ∀ d ∈ ds, DeclNonBasisFreshIn X_start d)
    (hDagStep : ∀ acc0 acc1 cis,
      StepPlanRecord rtB blake3PureWords (execs[i.1]'i.2).1 (.assumed cis) acc0 acc1 →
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
      StepPlanRecord rtB blake3PureWords (execs[i.1]'i.2).1 (.assumed cis) acc0 acc1 →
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
      ExecPlanSync rtB blake3PureWords (execs[i.1]'i.2).1 ev steps s0 sEnd acc0 accEnd →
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
    (prefixExecs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon)))
    (X : Env .anon) : Prop where
  dag : PartitionMove1DAG rtB envB prefixExecs X
  ext0 : EnvExt envB X
  prevCoh : ∀ ex ∈ prefixExecs, EnvExtCoherent ex.2.2.2 X
  origin : ∀ k, (X.find? k).isSome = true →
    (envB.find? k).isSome = true ∨ ∃ ex ∈ prefixExecs, (ex.2.2.2.find? k).isSome = true
  auxOwned : AuxOwnedByInd X
  basisClosed : BasisClosed X

private theorem partitionMove1DAG_append {rtB : WRoleTable} {X₀ X₁ X₂ : Env .anon}
    {xs ys : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
    (h1 : PartitionMove1DAG rtB X₀ xs X₁) (h2 : PartitionMove1DAG rtB X₁ ys X₂) :
    PartitionMove1DAG rtB X₀ (xs ++ ys) X₂ := by
  induction h1 with
  | nil _ => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

/-- Core universe-free constructive DAG discharge returning both `PartitionMove1DAG` and the
exact key-origin characterization of `X_fin` (`origin`). -/
private theorem partitionMove1DAG_of_dagClosed_with_origin
    {rtB : WRoleTable} {stB : LoadedEnv} {envB : Env .anon}
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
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
            cases hexec : execInterleavedFinalLoop (resolveEvEntries rtB blake3PureWords ex.1 rtB.evidence).1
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
            cases hexec : execInterleavedFinalLoop (resolveEvEntries rtB blake3PureWords ex.1 rtB.evidence).1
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
    {execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon))}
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
  obtain ⟨hAux0, hBas0, _, _, _, _⟩ := bindingLeaf_universeFree_invariants hBindW
  exact partitionMove1DAG_of_dagClosed hAux0 hBas0
    (hDag rtB stB dsB evB preB resB execs hBindW hF2)
    (hAgree rtB stB dsB evB preB resB execs hBindW hF2)

/-- **Zero-`CrossEnvKernelEvalAgree` Canonical Pre-Annotated Discharge of `PartitionMove1Closed`
(`partitionMove1Closed_of_verifiedPartition_canonical`)**:
DERIVES `PartitionMove1Closed pBind b shards` directly from `VerifiedPartition` +
`¬ PartitionLoadedCollision` + `PartitionChannelConsistent` + `PartitionDagClosed` +
`PartitionCanonicalPreAnnot`, discharging `CrossEnvKernelEvalAgree` constructively via F42! -/
theorem partitionMove1Closed_of_verifiedPartition_canonical
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hNoCol : ¬ PartitionLoadedCollision pBind bindRef b shards)
    (hChan : PartitionChannelConsistent pBind b shards)
    (hDag : PartitionDagClosed pBind b shards)
    (hCanon : PartitionCanonicalPreAnnot pBind b shards) :
    PartitionMove1Closed pBind b shards :=
  partitionMove1Closed_of_verifiedPartition hDag
    (crossEnvKernelEvalAgree_of_canonical hPart hNoCol hChan hCanon)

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
          SeedSingletonByteTied rtB (leafSts j) (shards[j.1]'j.2).params X_final a) :=
  gluePartition_move1_sound V hPart (partitionMove1Closed_of_verifiedPartition hDag hAgree)

/-- **Discharged Move 1 `CompiledPartitionCoherence` (`compiledPartitionCoherence_move1_of_verifiedPartition`)**:
takes ZERO `PartitionMove1Closed` / `PartitionOrderedCoherent`! -/
theorem compiledPartitionCoherence_move1_of_verifiedPartition (V0 : Type w) [SetTheory V0]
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
                wSingletonToDeclPreWith rtB (leafSts j).modelKeys a lc.c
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
`PartitionChannelConsistent` + `PartitionDagClosed` + `PartitionCanonicalPreAnnot` (with explicit
`PartitionLoadedCollision` disjunct)! -/
theorem gluePartition_move1_VSet_canonical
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
                wSingletonToDeclPreWith rtB (leafSts j).modelKeys a lc.c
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
  · have hClosed := partitionMove1Closed_of_verifiedPartition_canonical hPart hCol hChan hDag hCanon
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
      SeedStoredInEnv default blake3PureWords witnessStDefn X_fin witnessAddr1 ∧
      SeedStoredInEnv default blake3PureWords witnessStAssumedAndOwned X_fin witnessAddr4 := by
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
  have hrun1 : runInterleavedWith false default blake3PureWords witnessStDefn = some res1 := by
    have hev : resolveEvEntries default blake3PureWords witnessStDefn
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
  have hrun2 : runInterleavedWith false default blake3PureWords witnessStAssumedAndOwned = some res2 := by
    have hev : resolveEvEntries default blake3PureWords witnessStAssumedAndOwned
        (default : WRoleTable).evidence = ([], true) := rfl
    unfold runInterleavedWith; dsimp only; rw [hev]; dsimp only
    rw [plan_witnessAssumedAndOwned]
    unfold execInterleavedFinalLoop; dsimp only
    rw [hadv1]
    unfold execInterleavedFinalLoop; dsimp only
    rw [hloop4]; rfl
  let execs : List (LoadedEnv × List DigestWords × (FinalEnv .anon × Env .anon)) :=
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
      StepPlanRecord default blake3PureWords witnessStAssumedAndOwned (.assumed cis) acc0 acc1 →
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
        rw [show keyOfAddrWith default witnessStAssumedAndOwned.modelKeys witnessAddr1 = witnessKey1 from rfl] at hstep
        cases hidx : indexedFind? acc0.trie 0 witnessKey1 with
        | some _ =>
          rw [hidx] at hstep; dsimp only at hstep
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
          exact Or.inr rfl
        | none =>
          rw [hidx] at hstep; dsimp only at hstep
          rw [hSortEq _ 0 1 (.succ .zero) rfl rfl] at hstep
          rw [hSortEq _ 1 0 .zero rfl rfl] at hstep
          dsimp only [finalizeAssumedExpr, hasLetFO, tryProjRewriteDefn, wProjDefnTarget?] at hstep
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
          exact Or.inl rfl
      · change isAssumedStepNode blake3PureWords witnessStAssumedAndOwned witnessAddr4 = true at his
        rw [show isAssumedStepNode blake3PureWords witnessStAssumedAndOwned witnessAddr4 = false from rfl] at his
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
          rw [show isAssumedStepNode blake3PureWords witnessStDefn witnessAddr1 = false from rfl] at his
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
        rw [show isAssumedStepNode blake3PureWords witnessStDefn witnessAddr1 = false from rfl] at his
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
        obtain ⟨_, hM1, _, hS1, _, _⟩ :=
          shardMove1Step_advance Ix.Kernel.VSet.{u} (EnvModelT.empty (V := Ix.Kernel.VSet.{u}))
            (hPrimOfNoRole Env.empty hNR0) hStep1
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
        obtain ⟨hX12, hM2, _, hS2, _, _⟩ :=
          shardMove1Step_advance Ix.Kernel.VSet.{u} hM1 (hPrimOfNoRole X1 hNoRoleX1) hStep2
        have hCons2 : Ix.Kernel.Consistent X_fin := by
          obtain ⟨⟨mp, _⟩, _⟩ := hM2
          exact fun c hc hty => no_constant_of_False mp c hc hty
        exact ⟨res1, res2, X_fin, hDAG', hM2, hCons2,
          (hS1 witnessAddr1 List.mem_cons_self).weaken hX12,
          hS2 witnessAddr4 List.mem_cons_self⟩

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionMove1Closed_of_verifiedPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partitionMove1Closed_of_verifiedPartition

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionMove1Closed_of_verifiedPartition_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partitionMove1Closed_of_verifiedPartition_canonical

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_of_verifiedPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gluePartition_move1_of_verifiedPartition

/-- info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_move1_of_verifiedPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledPartitionCoherence_move1_of_verifiedPartition

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_VSet_of_verifiedPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gluePartition_move1_VSet_of_verifiedPartition

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_VSet_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gluePartition_move1_VSet_canonical

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionMove1DAG_of_dagClosed_two_shard_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partitionMove1DAG_of_dagClosed_two_shard_witness

end IxCCAiur.IxVM.PartitionGlue
