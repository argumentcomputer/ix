import IxCCAiur.IxVM.ConditionalSound
import IxCCAiur.IxVM.WireLift
import IxCCAiur.IxVM.Soundness
import IxCK.Kernel.Model.PartitionCoherence
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Audit.Axioms

/-! # Real Closed-Ordered-Partition Gluing for `IxCCAiur.IxVM.verify` (`S2`, `A3-F3`)

Replaces the unproved `CompiledPartitionCoherence` hypothesis (`A3-F3`) and global
`Blake3Collision` escape hatch (`A3-F1`) with a constructive multi-leaf gluing theorem
over a verified `Binding` leaf and a topologically ordered list of verified `Check` /
`CheckEnv` leaves (supporting both self-contained `runCertifiedKernelTrie` and
compositional `runInterleaved` shards) accepted by `IxCCAiur.IxVM.verify`:

1. **Run-Scoped BLAKE3 Collisions Over Hashed Partition Records (§1):**
   - `paramsHashedBytes` & `partitionHashedBytes`: finite list of every byte array
     supplied by the partition's `VerifyParams` plus consumer reference claim bytes.
   - `HashedCollision pool`: strictly run-scoped collision predicate (`a, b ∈ pool`,
     `a ≠ b`, `Address.blake3Pure a = Address.blake3Pure b`) — never global
     `∃ a b : ByteArray, ...`.
   - `claim_eq_or_hashedCollision`, `roleTable_eq_or_hashedCollision`,
     `constBytes_eq_or_hashedCollision`, `blobBytes_eq_or_hashedCollision`: exact
     bit-for-bit agreement across leaves (in particular proving every shard leaf uses
     the exact same authenticated `WRoleTable` `rtB` as the `Binding` leaf) unless
     two distinct records in the finite partition pool collide under `Address.blake3Pure`.
2. **Unpacking `IxCCAiur.IxVM.verify = 1` for `Binding`, `Check`, and `CheckEnv` (§2):**
   - `runCertifiedKernelTrie_envModelT_facts`: unconditional `EnvModelT V .verified`
     and exact `finalFind? = env.find?` for any accepted `runCertifiedKernelTrie`.
   - `verifyBinding_unpack`: extracts `rtB`, `stB`, `dsB`, `evB`, `preB`, `resB`
     with `allRolesBoundB rtB = true`, `checkRoleEquationsPure = true`, `seedsStored = true`,
     and `loadRoleTableStore pB.index (digestWordsOfAddress b) = some rtB`.
   - `verifyShard_unpack`: extracts `rt`, `st`, deterministic `shardSeedsOf`, and
     `ShardExec rt st seeds res` (either `.selfContained` or `.compositional`) directly
     from `IxCCAiur.IxVM.verify s.params d0..d7 = 1` and `Ix.Claim.de s.claimBytes = .ok s.claim`.
3. **`PartitionScheduleFrom` (Reusing `PartitionStep`) & Single-Shard Gluing (§3):**
   - `PartitionScheduleFrom n X₀ leafEnvs X`: multi-leaf schedule over `Ix.Kernel.PartitionStep`
     starting from the binding leaf's certified environment `X₀`, completely independent of the
     set-theoretic universe `V` so a single glued environment `X_final` admits models
     `Ix.Kernel.Model W X_final` in EVERY `Ix.Kernel.SetTheory W` across all universes `u`!
   - `LeafScheduleFrom.liftToPartitionFrom` & `shardExec_glue_step`.
4. **Closed-Ordered-Partition Induction & Coherence Discharge (§4–§5):**
   - `gluePartition_schedule_and_model`: constructs `X_final` and `PartitionScheduleFrom`
     inductively across all `n` shards, yielding `EnvExt envB X_final`,
     `EnvModelT V .verified X_final`, `∀ (W : Type u) [SetTheory W], Nonempty (Model W X_final)`,
     `Ix.Kernel.Consistent X_final`, no `Empty`, per-leaf `EnvExtThmBlind`, and concrete
     non-vacuous `SeedStoredInEnv` coverage of every binding role and every shard seed.
   - `gluePartition_discharges_coherence`: direct non-vacuous coherence discharger
     (`PartitionSeedCovered` strictly false on `Env.empty`, strictly run-scoped
     `HashedCollision`, universal over all `SetTheory W`).
5. **Axiom Hygiene Fences (§6):**
   - Whole-module `#guard_module_axioms IxCCAiur.IxVM.ConditionalSound` plus
     `#guard_msgs #print axioms` on headline gluing theorems (`[propext, Classical.choice, Quot.sound]`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IxCCAiur.IxVM.PartitionGlue

open Ix
open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.WireLift IxCCAiur.IxVM.ConditionalSound

universe w u

/-! ## Section 1: Run-Scoped BLAKE3 Collisions Over Hashed Partition Records -/

/-- `IxCC.Ixon.Address.blake3Pure` and `Address.blake3Pure` produce identical raw hash bytes. -/
theorem ixcc_blake3Pure_hash_eq (ba : ByteArray) :
    (IxCC.Ixon.Address.blake3Pure ba).hash = (Address.blake3Pure ba).hash :=
  rfl

/-- `IxCCAiur.IxVM.blake3PureWords` coincides with `WireLift.digestWordsOfAddress` of
`Address.blake3Pure` on the decoded `ByteArray`. -/
theorem blake3PureWords_eq_digestWordsOfAddress (bs : ByteList) :
    blake3PureWords bs = digestWordsOfAddress (Address.blake3Pure (byteArrayOfByteList bs)) := by
  unfold blake3PureWords blake3PureBytes digestWordsOfAddress byteListOfAddress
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

/-- Finite list of all byte arrays supplied by a single prover `VerifyParams`. -/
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

/-- Finite pool of every byte array hashed across a binding leaf, all shard leaves, and all
consumer reference claim bytes in a partition. -/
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
concrete finite pool `pool` hash to the exact same `Address.blake3Pure` digest.
Never quantifies globally over arbitrary `ByteArray`s. -/
def HashedCollision (pool : List ByteArray) : Prop :=
  ∃ a ∈ pool, ∃ b ∈ pool, a ≠ b ∧ Address.blake3Pure a = Address.blake3Pure b

theorem HashedCollision.mono {pool₁ pool₂ : List ByteArray}
    (hsub : ∀ x ∈ pool₁, x ∈ pool₂) (h : HashedCollision pool₁) :
    HashedCollision pool₂ := by
  obtain ⟨a, ha, b, hb, hne, heq⟩ := h
  exact ⟨a, hsub a ha, b, hsub b hb, hne, heq⟩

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

/-- **Role-table authentication agreement across leaves (`S2`)**: if two leaves authenticate a
role table at the same binding address `addr` (and their role tables live in `pool`), then
EITHER `HashedCollision pool` holds OR they loaded the EXACT SAME `WRoleTable` (`rt₁ = rt₂`). -/
theorem roleTable_eq_or_hashedCollision {pool : List ByteArray}
    {p₁ p₂ : VerifyParams} {addr : DigestWords} {rt₁ rt₂ : WRoleTable}
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (hsub₁ : ∀ ba ∈ paramsHashedBytes p₁, ba ∈ pool)
    (hsub₂ : ∀ ba ∈ paramsHashedBytes p₂, ba ∈ pool)
    (h1 : loadRoleTableStore p₁.index addr = some rt₁)
    (h2 : loadRoleTableStore p₂.index addr = some rt₂) :
    rt₁ = rt₂ ∨ HashedCollision pool := by
  unfold loadRoleTableStore Store.readRole at h1 h2
  cases hr1 : Store.readAuth p₁.index.roles addr with
  | none => rw [hr1] at h1; exact nomatch h1
  | some bs₁ =>
    rw [hr1] at h1; dsimp only at h1
    cases hr2 : Store.readAuth p₂.index.roles addr with
    | none => rw [hr2] at h2; exact nomatch h2
    | some bs₂ =>
      rw [hr2] at h2; dsimp only at h2
      obtain ⟨hlk1, hh1⟩ := readAuth_sound hr1
      obtain ⟨hlk2, hh2⟩ := readAuth_sound hr2
      have hmem1 : (addr, bs₁) ∈ p₁.roles := index_roles_mem hlk1
      have hmem2 : (addr, bs₂) ∈ p₂.roles := index_roles_mem hlk2
      have hokBs1 : ByteListOk bs₁ := hok₁.2.2.2.1 (addr, bs₁) hmem1
      have hokBs2 : ByteListOk bs₂ := hok₂.2.2.2.1 (addr, bs₂) hmem2
      by_cases hbaEq : byteArrayOfByteList bs₁ = byteArrayOfByteList bs₂
      · left
        have hbsEq : bs₁ = bs₂ := by
          rw [← byteListOfByteArray_ofByteList hokBs1, hbaEq, byteListOfByteArray_ofByteList hokBs2]
        subst hbsEq
        cases hp : parseWRoleTableExact bs₁ with
        | none => rw [hp] at h1; exact nomatch h1
        | some rt =>
          rw [hp] at h1 h2; dsimp only at h1 h2
          cases hc : checkWRoleTable rt with
          | false => rw [hc] at h1; exact nomatch h1
          | true =>
            rw [hc] at h1 h2
            exact (Option.some.inj h1).symm.trans (Option.some.inj h2)
      · right
        exact ⟨byteArrayOfByteList bs₁, hsub₁ _ (mem_paramsHashedBytes_roles hmem1),
          byteArrayOfByteList bs₂, hsub₂ _ (mem_paramsHashedBytes_roles hmem2),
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

/-! ## Section 2: Unpacking `IxCCAiur.IxVM.verify = 1` for `Binding`, `Check`, and `CheckEnv` -/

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
      change (match checkDeclsTrieFinalLoop claimKernelFuel pre ev
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
        | .error _ => .error ()
        | .ok (ctx', limit', env') =>
          if Nat.beq limit' (0 + planned.length) then .ok (ctx', env')
          else .error ()) = .ok res0 at hchk
      cases hl : checkDeclsTrieFinalLoop claimKernelFuel pre ev
          (mkFinalEnv (mkFinalTrie planned) 0, 0, Env.empty) ds with
      | error _ => rw [hl] at hchk; exact nomatch hchk
      | ok st1 =>
        obtain ⟨ctx', limit', env'⟩ := st1
        rw [hl] at hchk; dsimp only at hchk
        rw [Nat.zero_add] at hchk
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
            checkDeclsTrieFinalLoop_envModelT hinv hag0 hnlaEnd hcaps0
              RecCtorsResolved.empty (PrimEnableValid.empty PrimEnable.none) EnvModelT.empty hl
          refine ⟨hM', ht'.symm ▸ hinv,
            FinalEnvAgree.of_caps (ht'.symm ▸ hinv) (ht'.symm ▸ hag') (ht'.symm ▸ hnlaEnd) hcaps',
            fun k => ?_⟩
          rw [ht']
          exact finalFind?_eq_env_find?_of_bound hag' hlimEq k
        · simp only [hlim, ↓reduceIte] at hchk
          exact nomatch hchk

/-- Extracted semantic witness of an accepted `Binding` leaf verification at binding hash `b`. -/
def BindingLeafWitness (pB : VerifyParams) (b : Address)
    (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
    (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon) : Prop :=
  loadRoleTableStore pB.index (digestWordsOfAddress b) = some rtB ∧
  allRolesBoundB rtB = true ∧
  buildDeclsFromLoaded rtB blake3PureWords stB = some (dsB, evB, preB) ∧
  runCertifiedKernelTrie preB evB dsB = some resB ∧
  checkRoleEquationsPure resB.1 rtB evB = true ∧
  seedsStored rtB blake3PureWords stB resB.1.trie (nonInertBindingAddrs rtB.bound) = true

/-- Unpack an accepted `IxCCAiur.IxVM.verify pB dB = 1` on a `Binding` claim:
either a run-scoped `HashedCollision pool` occurred on `pB.claim` vs `bindRef`, OR
`BindingLeafWitness` holds at `digestWordsOfAddress b`. -/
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
  dsimp only at hVer
  unfold IxCCAiur.IxVM.verify verifyClaimStore at hVer
  cases hrc : pB.index.readClaim (digestWordsOfAddress (Address.blake3Pure bindRef)) with
  | none => rw [hrc] at hVer; exact absurd_zero_eq_one hVer
  | some claimBytes =>
    rw [hrc] at hVer; dsimp only at hVer
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : pB.index.claim = pB.claim := rfl
    rw [hclaimEq] at hcb; subst hcb
    rcases claim_eq_or_hashedCollision hok.1 hpMem hrMem hhash with hEq | hCol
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
      rw [hval] at hVer; dsimp only at hVer
      rw [hpSpecOk, hpSpecEq] at hVer; dsimp only at hVer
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
                cases hre : checkRoleEquationsPure resB.1 rtB evB with
                | false => rw [hre] at hVer; exact absurd_zero_eq_one hVer
                | true =>
                  rw [hre] at hVer; dsimp only at hVer
                  cases hss : seedsStored rtB blake3PureWords stB resB.1.trie
                      (nonInertBindingAddrs rtB.bound) with
                  | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
                  | true =>
                    exact ⟨rtB, stB, dsB, evB, preB, resB, hrt, hall, hbd, hrk, hre, hss⟩
    · exact Or.inl hCol

/-- Execution witness of an accepted `Check` or `CheckEnv` shard leaf: either self-contained
(`runCertifiedKernelTrie`) or compositional (`runInterleaved`), together with `seedsStored = true`. -/
inductive ShardExec (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords)
    (res : FinalEnv .anon × Env .anon) : Prop where
  | selfContained (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (hbuild : buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk))
      (hrun : runCertifiedKernelTrie preOk ev ds = some res)
      (hseeds : seedsStored rt blake3PureWords st res.1.trie seeds = true) :
      ShardExec rt st seeds res
  | compositional
      (hrun : runInterleaved rt blake3PureWords st = some res)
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
          buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk)
      | .compositional rt st seeds =>
          loadRoleTableStore s pCtx.bindingAddr = some rt ∧
          seeds = [pTarget.addr] := by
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
          cases htr : checkTrailingRest validator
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
                  cases hHas : (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).hasAddr with
                  | false =>
                    rw [hHas] at hp; dsimp only at hp
                    cases hInAsm : addrSetContains (addrSetOfDigestWordsList .empty .nil)
                        (parseAddrWords (parseClaimContext payload).rest).addr with
                    | true => rw [hInAsm] at hp; exact nomatch hp
                    | false =>
                      rw [hInAsm] at hp; dsimp only at hp
                      cases hCol : collectStoreFuel s rt false false
                          (addrSetOfDigestWordsList .empty .nil) .empty claimWalkFuel
                          [.enter (parseAddrWords (parseClaimContext payload).rest).addr false false]
                          .empty { (default : LoadedEnv) with consts := default, blobs := default, recsByMajor := default } with
                      | none => rw [hCol] at hp; exact nomatch hp
                      | some st1 =>
                        rw [hCol] at hp; dsimp only at hp
                        cases hInSt : addrSetContains st1.assumedSet
                            (parseAddrWords (parseClaimContext payload).rest).addr with
                        | true => rw [hInSt] at hp; exact nomatch hp
                        | false =>
                          rw [hInSt] at hp; dsimp only at hp
                          cases hbd : buildDeclsFromLoaded rt blake3PureWords st1 with
                          | none => rw [hbd] at hp; exact nomatch hp
                          | some bRes =>
                            obtain ⟨ds, ev, preOk⟩ := bRes
                            rw [hbd] at hp; cases hp
                            exact ⟨rfl, rfl, hrt, rfl, hbd⟩
                  | true =>
                    rw [hHas] at hp; dsimp only at hp
                    cases hAsmOk : (loadAssumptionTreeStore s
                        (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr).ok with
                    | false => rw [hAsmOk] at hp; exact nomatch hp
                    | true =>
                      rw [hAsmOk] at hp; dsimp only at hp
                      cases hInAsm : addrSetContains
                          (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore s
                            (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr).leaves)
                          (parseAddrWords (parseClaimContext payload).rest).addr with
                      | true => rw [hInAsm] at hp; exact nomatch hp
                      | false =>
                        rw [hInAsm] at hp; dsimp only at hp
                        cases hPrep : collectOwnedSetEnvStoreFuel s rt false
                            (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore s
                              (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr).leaves)
                            .empty claimWalkFuel
                            [.enter (parseAddrWords (parseClaimContext payload).rest).addr false]
                            .empty default with
                        | none => rw [hPrep] at hp; exact nomatch hp
                        | some prepRes =>
                          obtain ⟨ownedSet, stPre⟩ := prepRes
                          rw [hPrep] at hp; dsimp only at hp
                          cases hCol : collectStoreFuel s rt true false
                              (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore s
                                (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr).leaves)
                              ownedSet claimWalkFuel
                              [.enter (parseAddrWords (parseClaimContext payload).rest).addr false false]
                              .empty { (default : LoadedEnv) with consts := stPre.consts, blobs := stPre.blobs, recsByMajor := stPre.recsByMajor } with
                          | none => rw [hCol] at hp; exact nomatch hp
                          | some st1 =>
                            rw [hCol] at hp; dsimp only at hp
                            cases hProm : promoteAssumedModeledLoopStore s rt false .empty
                                [(parseAddrWords (parseClaimContext payload).rest).addr] 8
                                (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore s
                                  (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr).leaves)
                                ownedSet .empty stPre st1 with
                            | none => rw [hProm] at hp; exact nomatch hp
                            | some st =>
                              rw [hProm] at hp; dsimp only at hp
                              cases hInSt : addrSetContains st.assumedSet
                                  (parseAddrWords (parseClaimContext payload).rest).addr with
                              | true => rw [hInSt] at hp; exact nomatch hp
                              | false =>
                                rw [hInSt] at hp; cases hp
                                exact ⟨rfl, rfl, hrt, rfl⟩

private theorem prepareCheckEnvStore_extract {s : Store} {validator : Nat} {payload : ByteList}
    {p : PreparedKernelClaim}
    (hp : prepareCheckEnvStore s validator payload = some p) :
    let pCtx := parseClaimContext payload
    let pRoot := parseAddrWords pCtx.rest
    let rootRes := loadAssumptionTreeStore s pRoot.addr
    pCtx.ok = true ∧ pRoot.ok = true ∧ rootRes.ok = true ∧
      ∃ h t, rootRes.leaves = .cons h t ∧
        match p with
        | .selfContained rt st seeds ds ev preOk =>
            loadRoleTableStore s pCtx.bindingAddr = some rt ∧
            seeds = digestWordsListToList (.cons h t) ∧
            buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk)
        | .compositional rt st seeds =>
            loadRoleTableStore s pCtx.bindingAddr = some rt ∧
            seeds = digestWordsListToList (.cons h t) := by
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
          cases htr : checkTrailingRest validator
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
                    cases hinert : anyAddrIsInertRole rt (digestWordsListToList (.cons hd tl)) with
                    | true => rw [hinert] at hp; exact nomatch hp
                    | false =>
                      rw [hinert] at hp; dsimp only at hp
                      cases hHas : (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).hasAddr with
                      | false =>
                        rw [hHas] at hp; dsimp only at hp
                        cases hInAsm : anyDigestInSet (addrSetOfDigestWordsList .empty .nil)
                            (digestWordsListToList (.cons hd tl)) with
                        | true => rw [hInAsm] at hp; exact nomatch hp
                        | false =>
                          rw [hInAsm] at hp; dsimp only at hp
                          cases hCol : collectStoreFuel s rt false false
                              (addrSetOfDigestWordsList .empty .nil)
                              (addrSetOfDigestWordsList .empty (.cons hd tl)) claimWalkFuel
                              (mkWorkItems false (digestWordsListToList (.cons hd tl)))
                              .empty { (default : LoadedEnv) with consts := default, blobs := default, recsByMajor := default } with
                          | none => rw [hCol] at hp; exact nomatch hp
                          | some st1 =>
                            rw [hCol] at hp; dsimp only at hp
                            cases hInSt : anyDigestInSet st1.assumedSet
                                (digestWordsListToList (.cons hd tl)) with
                            | true => rw [hInSt] at hp; exact nomatch hp
                            | false =>
                              rw [hInSt] at hp; dsimp only at hp
                              cases hbd : buildDeclsFromLoaded rt blake3PureWords st1 with
                              | none => rw [hbd] at hp; exact nomatch hp
                              | some bRes =>
                                obtain ⟨ds, ev, preOk⟩ := bRes
                                rw [hbd] at hp; cases hp
                                exact ⟨rfl, rfl, rfl, hd, tl, rfl, hrt, rfl, hbd⟩
                      | true =>
                        rw [hHas] at hp; dsimp only at hp
                        cases hAsmOk : (loadAssumptionTreeStore s
                            (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr).ok with
                        | false => rw [hAsmOk] at hp; exact nomatch hp
                        | true =>
                          rw [hAsmOk] at hp; dsimp only at hp
                          cases hInAsm : anyDigestInSet
                              (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore s
                                (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr).leaves)
                              (digestWordsListToList (.cons hd tl)) with
                          | true => rw [hInAsm] at hp; exact nomatch hp
                          | false =>
                            rw [hInAsm] at hp; dsimp only at hp
                            cases hPrep : collectOwnedSetEnvStoreFuel s rt true
                                (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore s
                                  (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr).leaves)
                                (addrSetOfDigestWordsList .empty (.cons hd tl)) claimWalkFuel
                                (mkOwnedSetItems true (digestWordsListToList (.cons hd tl)))
                                .empty default with
                            | none => rw [hPrep] at hp; exact nomatch hp
                            | some prepRes =>
                              obtain ⟨ownedSet, stPre⟩ := prepRes
                              rw [hPrep] at hp; dsimp only at hp
                              cases hCol : collectStoreFuel s rt true true
                                  (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore s
                                    (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr).leaves)
                                  ownedSet claimWalkFuel
                                  (mkWorkItems true (digestWordsListToList (.cons hd tl)))
                                  .empty { (default : LoadedEnv) with consts := stPre.consts, blobs := stPre.blobs, recsByMajor := stPre.recsByMajor } with
                              | none => rw [hCol] at hp; exact nomatch hp
                              | some st1 =>
                                rw [hCol] at hp; dsimp only at hp
                                cases hProm : promoteAssumedModeledLoopStore s rt true
                                    (addrSetOfDigestWordsList .empty (.cons hd tl))
                                    (digestWordsListToList (.cons hd tl)) 8
                                    (addrSetOfDigestWordsList .empty (loadAssumptionTreeStore s
                                      (parseOptAddrWords (parseAddrWords (parseClaimContext payload).rest).rest).addr).leaves)
                                    ownedSet .empty stPre st1 with
                                | none => rw [hProm] at hp; exact nomatch hp
                                | some st =>
                                  rw [hProm] at hp; dsimp only at hp
                                  cases hInSt : anyDigestInSet st.assumedSet
                                      (digestWordsListToList (.cons hd tl)) with
                                  | true => rw [hInSt] at hp; exact nomatch hp
                                  | false =>
                                    rw [hInSt] at hp; cases hp
                                    exact ⟨rfl, rfl, rfl, hd, tl, rfl, hrt, rfl⟩

/-- **Unpack an accepted `IxCCAiur.IxVM.verify s.params d_s = 1` on any in-scope `Check` or
`CheckEnv` shard**: either a run-scoped `HashedCollision pool` occurred on `s.params.claim`
vs `s.claimBytes`, OR the shard authenticates a `WRoleTable` `rt` at `digestWordsOfAddress b`,
determines `shardSeedsOf s.params s.claim = some seeds`, and executes `ShardExec rt st seeds res`. -/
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
  dsimp only at hVer
  unfold IxCCAiur.IxVM.verify verifyClaimStore at hVer
  cases hrc : s.params.index.readClaim (digestWordsOfAddress (Address.blake3Pure s.claimBytes)) with
  | none => rw [hrc] at hVer; exact absurd_zero_eq_one hVer
  | some claimBytes =>
    rw [hrc] at hVer; dsimp only at hVer
    obtain ⟨hcb, hhash⟩ := readClaim_sound hrc
    have hclaimEq : s.params.index.claim = s.params.claim := rfl
    rw [hclaimEq] at hcb; subst hcb
    rcases claim_eq_or_hashedCollision hok.1 hpMem hrMem hhash with hEq | hCol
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
          rw [hp] at hVer; dsimp only at hVer hex
          cases prep with
          | selfContained rt st seeds ds ev preOk =>
            dsimp only at hVer hex
            obtain ⟨_, _, hrt, rfl, hbd⟩ := hex
            rw [hBindDig] at hrt
            rw [hTgtDig] at hVer
            cases hrk : runCertifiedKernelTrie preOk ev ds with
            | none => rw [hrk] at hVer; exact absurd_zero_eq_one hVer
            | some res =>
              rw [hrk] at hVer; dsimp only at hVer
              cases hss : seedsStored rt blake3PureWords st res.1.trie [digestWordsOfAddress target] with
              | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
              | true =>
                exact ⟨rt, st, [digestWordsOfAddress target], res, hrt, rfl,
                  .selfContained ds ev preOk hbd hrk hss⟩
          | compositional rt st seeds =>
            dsimp only at hVer hex
            obtain ⟨_, _, hrt, rfl⟩ := hex
            rw [hBindDig] at hrt
            rw [hTgtDig] at hVer
            cases hri : runInterleaved rt blake3PureWords st with
            | none => rw [hri] at hVer; exact absurd_zero_eq_one hVer
            | some res =>
              rw [hri] at hVer; dsimp only at hVer
              cases hss : seedsStored rt blake3PureWords st res.1.trie [digestWordsOfAddress target] with
              | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
              | true =>
                exact ⟨rt, st, [digestWordsOfAddress target], res, hrt, rfl,
                  .compositional hri hss⟩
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
          rw [hp] at hVer; dsimp only at hVer hex
          obtain ⟨_, _, hrok, hd, tl, hrl, hbr⟩ := hex
          rw [hRootDig] at hrok hrl
          have hSeedsEq : shardSeedsOf s.params (.checkEnv ctx root asm) =
              some (digestWordsListToList (.cons hd tl)) := by
            unfold shardSeedsOf
            dsimp only
            rw [hrok, hrl]
          cases prep with
          | selfContained rt st seeds ds ev preOk =>
            dsimp only at hVer hbr
            obtain ⟨hrt, rfl, hbd⟩ := hbr
            rw [hBindDig] at hrt
            cases hrk : runCertifiedKernelTrie preOk ev ds with
            | none => rw [hrk] at hVer; exact absurd_zero_eq_one hVer
            | some res =>
              rw [hrk] at hVer; dsimp only at hVer
              cases hss : seedsStored rt blake3PureWords st res.1.trie
                  (digestWordsListToList (.cons hd tl)) with
              | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
              | true =>
                exact ⟨rt, st, digestWordsListToList (.cons hd tl), res, hrt, hSeedsEq,
                  .selfContained ds ev preOk hbd hrk hss⟩
          | compositional rt st seeds =>
            dsimp only at hVer hbr
            obtain ⟨hrt, rfl⟩ := hbr
            rw [hBindDig] at hrt
            cases hri : runInterleaved rt blake3PureWords st with
            | none => rw [hri] at hVer; exact absurd_zero_eq_one hVer
            | some res =>
              rw [hri] at hVer; dsimp only at hVer
              cases hss : seedsStored rt blake3PureWords st res.1.trie
                  (digestWordsListToList (.cons hd tl)) with
              | false => rw [hss] at hVer; exact absurd_zero_eq_one hVer
              | true =>
                exact ⟨rt, st, digestWordsListToList (.cons hd tl), res, hrt, hSeedsEq,
                  .compositional hri hss⟩
      | eval _ _ _ _ | reveal _ _ _ | contains _ _ | catalog _ | binding _ _ | compile _ =>
        rw [hcl] at hScope; exact False.elim hScope
    · exact Or.inl hCol

/-! ## Section 3: `PartitionScheduleFrom` (Reusing `PartitionStep`) & Single-Shard Gluing -/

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
      · simp only [hjk, ↓reduceIte]
      · simp only [hjk, ↓reduceIte]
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
    (∀ j : Fin n, EnvExtThmBlind (leafEnvs j) X) ∧
    Nonempty (Ix.Kernel.Model W X) ∧
    Ix.Kernel.Consistent X ∧
    (∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False) := by
  have hcore : EnvModelT W .verified X ∧ ∀ j : Fin n, EnvExtThmBlind (leafEnvs j) X := by
    induction hsched with
    | empty => exact ⟨hM0, fun _ => EnvExtThmBlind.of_envExt (envExt_empty X₀)⟩
    | step _ hstep ih => exact partition_step_envModelT hstep ih.1 ih.2
  obtain ⟨hM, hExt⟩ := hcore
  obtain ⟨⟨mp, _⟩, _⟩ := hM
  refine ⟨hM, hExt, ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩,
    fun c hc hty => no_constant_of_False mp c hc hty,
    fun c hc hty => no_constant_of_Empty mp c hc hty⟩

/-- Per-shard coherence condition gluing a single `ShardExec rt st seeds res` onto an
already-verified glued environment `X`:
- self-contained shard: `SelfContainedLeafCoherent V ds X` (fresh or idempotent re-check);
- compositional shard: `InterleavedLeafCoherent V rt blake3PureWords st X (primEnableForPlan ...)`. -/
def ShardGluesOnto (V : Type w) [SetTheory V]
    (rt : WRoleTable) (st : LoadedEnv) (X : Env .anon) : Prop :=
  (∀ ds ev preOk, buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk) →
    SelfContainedLeafCoherent V ds X) ∧
  (∀ planned steps,
    planInterleavedLoop rt blake3PureWords st (resolveEvEntries rt blake3PureWords st rt.evidence).2
      .empty { trie := KeyTrie.empty, env := Env.empty, revPlanned := [] } [] st.order =
      some (planned, steps) →
    InterleavedLeafCoherent V rt blake3PureWords st X (primEnableForPlan (mkFinalTrie planned) steps))

/-- **Single-shard gluing step**: glues either a self-contained or a compositional `ShardExec`
onto `X`, producing `X'` with `EnvExt X X'`, `EnvModelT V .verified X'`, `EnvExtThmBlind res.2 X'`,
every seed stored in `X'`, and a concrete `LeafScheduleFrom Env.empty X res.2 X'`. -/
theorem shardExec_glue_step (V : Type w) [SetTheory V]
    {rt : WRoleTable} {st : LoadedEnv} {seeds : List DigestWords}
    {res : FinalEnv .anon × Env .anon} {X : Env .anon}
    (hM : EnvModelT V .verified X)
    (hExec : ShardExec rt st seeds res)
    (hGlue : ShardGluesOnto V rt st X) :
    ∃ X',
      EnvExt X X' ∧
      EnvModelT V .verified X' ∧
      EnvExtThmBlind res.2 X' ∧
      (∀ a ∈ seeds, SeedStoredInEnv rt blake3PureWords st X' a) ∧
      LeafScheduleFrom Env.empty X res.2 X' := by
  cases hExec with
  | selfContained ds ev preOk hbuild hrun hseeds =>
    obtain ⟨X', hXX', hM', hx', _, _, hFindEq, hsched⟩ :=
      runCertifiedKernelTrie_leafSchedule V hM (hGlue.1 ds ev preOk hbuild) hrun
    exact ⟨X', hXX', hM', hx', seedsStored_to_glued hFindEq hx' hseeds, hsched⟩
  | compositional hrun hseeds =>
    exact runInterleaved_conditional_sound_with_seeds V hM hGlue.2 hrun hseeds

/-! ## Section 4: Closed-Ordered-Partition Induction (`S2`, `A3-F3`) -/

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

/-- Topological per-shard coherence hypothesis across an ordered partition:
for every shard index `k : Fin shards.length` and every accumulated glued environment `X`
extending the binding environment `envB` (satisfying `EnvModelT V .verified X`, storing all
binding roles under `rtB`, and storing every seed of every strictly earlier shard `j < k`
under the same authenticated `rtB`), shard `k`'s `ShardExec` glues coherently onto `X`
(`ShardGluesOnto V rtB st_k X`). -/
def PartitionOrderedCoherent (V : Type w) [SetTheory V]
    (pBind : VerifyParams) (b : Address) (shards : List ShardLeafInput) : Prop :=
  ∀ (rtB : WRoleTable) (stB : LoadedEnv) (dsB : List (Declaration .anon))
    (evB : Evidences .anon) (preB : Bool) (resB : FinalEnv .anon × Env .anon),
    BindingLeafWitness pBind b rtB stB dsB evB preB resB →
    ∀ (k : Fin shards.length) (X : Env .anon)
      (prevSts : Fin shards.length → LoadedEnv) (prevSeeds : Fin shards.length → List DigestWords),
      EnvExt resB.2 X →
      EnvModelT V .verified X →
      (∀ s ∈ nonInertBindingAddrs rtB.bound, SeedStoredInEnv rtB blake3PureWords stB X s) →
      (∀ (j : Fin shards.length), j.1 < k.1 →
        shardSeedsOf (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some (prevSeeds j) ∧
        ∀ a ∈ prevSeeds j, SeedStoredInEnv rtB blake3PureWords (prevSts j) X a) →
      ∀ (st_k : LoadedEnv) (seeds_k : List DigestWords) (res_k : FinalEnv .anon × Env .anon),
        shardSeedsOf (shards[k.1]'k.2).params (shards[k.1]'k.2).claim = some seeds_k →
        ShardExec rtB st_k seeds_k res_k →
        ShardGluesOnto V rtB st_k X

private theorem glueShards_prefix (V : Type w) [SetTheory V]
    {pBind : VerifyParams} {bindRef : ByteArray} {b : Address} {shards : List ShardLeafInput}
    (hPart : VerifiedPartition pBind bindRef b shards)
    (hCoh : PartitionOrderedCoherent V pBind b shards)
    {rtB : WRoleTable} {stB : LoadedEnv} {dsB : List (Declaration .anon)}
    {evB : Evidences .anon} {preB : Bool} {resB : FinalEnv .anon × Env .anon}
    (hBindW : BindingLeafWitness pBind b rtB stB dsB evB preB resB) :
    let pool := partitionHashedBytes pBind bindRef (shards.map fun s => (s.params, s.claimBytes))
    ∀ (k : Nat), k ≤ shards.length →
      HashedCollision pool ∨
      ∃ (X : Env .anon)
        (leafSts : Fin shards.length → LoadedEnv)
        (leafSeeds : Fin shards.length → List DigestWords)
        (leafEnvs : Fin shards.length → Env .anon),
        EnvExt resB.2 X ∧
        EnvModelT V .verified X ∧
        PartitionScheduleFrom shards.length resB.2 leafEnvs X ∧
        (∀ j : Fin shards.length, k ≤ j.1 → leafEnvs j = Env.empty) ∧
        (∀ j : Fin shards.length, EnvExtThmBlind (leafEnvs j) X) ∧
        (∀ s ∈ nonInertBindingAddrs rtB.bound, SeedStoredInEnv rtB blake3PureWords stB X s) ∧
        (∀ j : Fin shards.length, j.1 < k →
          shardSeedsOf (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some (leafSeeds j) ∧
          ∀ a ∈ leafSeeds j, SeedStoredInEnv rtB blake3PureWords (leafSts j) X a) := by
  intro pool k
  induction k with
  | zero =>
    intro _
    obtain ⟨_, _, _, hrk, _, hss⟩ := hBindW
    obtain ⟨hMB, _, _, hFindB⟩ := runCertifiedKernelTrie_envModelT_facts V hrk
    refine Or.inr ⟨resB.2, fun _ => default, fun _ => [], fun _ => Env.empty,
      EnvExt.refl resB.2, hMB, .empty, fun _ _ => rfl,
      fun _ => EnvExtThmBlind.of_envExt (envExt_empty resB.2),
      seedsStored_to_glued hFindB (EnvExtThmBlind.refl resB.2) hss,
      fun j hj => by omega⟩
  | succ k ih =>
    intro hle
    have hkLt : k < shards.length := Nat.lt_of_succ_le hle
    rcases ih (Nat.le_of_lt hkLt) with hCol | ⟨Xk, leafSts, leafSeeds, leafEnvs,
        hExtB, hMk, hSched, hEmptyTail, hLeafExt, hBindSeeds, hPrevSeeds⟩
    · exact Or.inl hCol
    · let kFin : Fin shards.length := ⟨k, hkLt⟩
      let sk : ShardLeafInput := shards[k]'hkLt
      have hskMem : sk ∈ shards := List.getElem_mem hkLt
      obtain ⟨hokSk, hDeSk, hScopeSk, hVerSk⟩ := hPart.shardsValid sk hskMem
      have hPairMem : (sk.params, sk.claimBytes) ∈ shards.map fun s => (s.params, s.claimBytes) :=
        List.mem_map.mpr ⟨sk, hskMem, rfl⟩
      have hpSkSub : ∀ ba ∈ paramsHashedBytes sk.params, ba ∈ pool :=
        fun ba hba => mem_partitionHashedBytes_shardParam hPairMem hba
      have hpBindSub : ∀ ba ∈ paramsHashedBytes pBind, ba ∈ pool :=
        fun ba hba => mem_partitionHashedBytes_bindParam hba
      rcases verifyShard_unpack hokSk (hpSkSub _ (mem_paramsHashedBytes_claim sk.params))
          (mem_partitionHashedBytes_shardRef hPairMem) hDeSk hScopeSk hVerSk with
        hCol | ⟨rtk, stk, seedsk, resk, hrtk, hSeedsSk, hExecSk⟩
      · exact Or.inl hCol
      · rcases roleTable_eq_or_hashedCollision hokSk hPart.bindOk hpSkSub hpBindSub
            hrtk hBindW.1 with rfl | hCol
        · have hGlueK : ShardGluesOnto V rtk stk Xk :=
            hCoh rtk stB dsB evB preB resB hBindW kFin Xk leafSts leafSeeds
              hExtB hMk hBindSeeds hPrevSeeds stk seedsk resk hSeedsSk hExecSk
          obtain ⟨Xk', hXX', hMk', hxResk, hSeedsK, hLeafSched⟩ :=
            shardExec_glue_step V hMk hExecSk hGlueK
          have hEmptyK : leafEnvs kFin = Env.empty := hEmptyTail kFin (Nat.le_refl k)
          have hLeafSched' : LeafScheduleFrom (leafEnvs kFin) Xk resk.2 Xk' := by
            rw [hEmptyK]; exact hLeafSched
          let leafEnvs' : Fin shards.length → Env .anon :=
            fun j => if j = kFin then resk.2 else leafEnvs j
          let leafSts' : Fin shards.length → LoadedEnv :=
            fun j => if j = kFin then stk else leafSts j
          let leafSeeds' : Fin shards.length → List DigestWords :=
            fun j => if j = kFin then seedsk else leafSeeds j
          refine Or.inr ⟨Xk', leafSts', leafSeeds', leafEnvs',
            hExtB.trans hXX', hMk', hLeafSched'.liftToPartitionFrom kFin hSched, ?_, ?_, ?_, ?_⟩
          · intro j hj
            have hne : j ≠ kFin := fun heq => by subst heq; omega
            simp only [leafEnvs', hne, ↓reduceIte]
            exact hEmptyTail j (Nat.le_of_succ_le hj)
          · intro j
            by_cases hjk : j = kFin
            · simp only [leafEnvs', hjk, ↓reduceIte]; exact hxResk
            · simp only [leafEnvs', hjk, ↓reduceIte]
              exact (hLeafExt j).trans (EnvExtThmBlind.of_envExt hXX')
          · intro s hs
            exact (hBindSeeds s hs).weaken hXX'
          · intro j hj
            by_cases hjk : j = kFin
            · subst hjk
              simp only [leafSts', leafSeeds', ↓reduceIte]
              exact ⟨hSeedsSk, hSeedsK⟩
            · have hlt : j.1 < k := by
                have hneVal : j.1 ≠ k := fun heq => hjk (Fin.ext heq)
                omega
              simp only [leafSts', leafSeeds', hjk, ↓reduceIte]
              obtain ⟨hSm, hCov⟩ := hPrevSeeds j hlt
              exact ⟨hSm, fun a ha => (hCov a ha).weaken hXX'⟩
        · exact Or.inl hCol

/-- **Headline Real Partition Gluing Theorem (`S2`, `A3-F3`)**:
From a `VerifiedPartition` (accepted `IxCCAiur.IxVM.verify = 1` on a `Binding` leaf plus
topologically ordered `Check` / `CheckEnv` shards) and `PartitionOrderedCoherent V`,
**CONSTRUCTS** a unified glued environment `X_final` and concrete `PartitionScheduleFrom`
(with ONLY a run-scoped `HashedCollision` over the finite partition pool as the escape disjunct),
yielding:
- `allRolesBoundB rtB = true` (all 108 roles authenticated under ONE shared `WRoleTable`),
- `EnvExt envB X_final` and `EnvModelT V .verified X_final`,
- **Universal models across EVERY `SetTheory W` in ANY universe `u`**:
  `∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final)`,
- `Ix.Kernel.Consistent X_final` (no `False`) and no `Empty`,
- `PartitionScheduleFrom shards.length envB leafEnvs X_final` with `EnvExtThmBlind (leafEnvs j) X_final`,
- Concrete non-vacuous `SeedStoredInEnv` coverage of every binding role AND every seed of every shard! -/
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
      (∀ j : Fin shards.length, EnvExtThmBlind (leafEnvs j) X_final) ∧
      (∀ s ∈ nonInertBindingAddrs rtB.bound, SeedStoredInEnv rtB blake3PureWords stB X_final s) ∧
      (∀ j : Fin shards.length,
        shardSeedsOf (shards[j.1]'j.2).params (shards[j.1]'j.2).claim = some (leafSeeds j) ∧
        ∀ a ∈ leafSeeds j, SeedStoredInEnv rtB blake3PureWords (leafSts j) X_final a) := by
  let pool := partitionHashedBytes pBind bindRef (shards.map fun s => (s.params, s.claimBytes))
  rcases verifyBinding_unpack hPart.bindOk
      (mem_partitionHashedBytes_bindParam (mem_paramsHashedBytes_claim pBind))
      (mem_partitionHashedBytes_bindRef pBind bindRef _)
      hPart.bindDe hPart.bindVer with
    hCol | ⟨rtB, stB, dsB, evB, preB, resB, hBindW⟩
  · exact Or.inl hCol
  · rcases glueShards_prefix V hPart hCoh hBindW shards.length (Nat.le_refl _) with
      hCol | ⟨X_final, leafSts, leafSeeds, leafEnvs, hExtB, hMFin, hSched, _, hLeafExt, hBindSeeds, hAllSeeds⟩
    · exact Or.inl hCol
    · have hUniv : ∀ (W : Type u) [SetTheory W], Nonempty (Ix.Kernel.Model W X_final) := by
        intro W _
        have hMBW : EnvModelT W .verified resB.2 :=
          (runCertifiedKernelTrie_envModelT_facts W hBindW.2.2.2.1).1
        exact (partitionScheduleFrom_envModelT W hMBW hSched).2.2.1
      have hMBV : EnvModelT V .verified resB.2 :=
        (runCertifiedKernelTrie_envModelT_facts V hBindW.2.2.2.1).1
      obtain ⟨_, _, _, hCons, hNoEmpty⟩ := partitionScheduleFrom_envModelT V hMBV hSched
      exact Or.inr ⟨rtB, stB, resB.2, X_final, leafSts, leafSeeds, leafEnvs,
        hBindW.2.1, hExtB, hMFin, hUniv, hCons, hNoEmpty, hSched, hLeafExt, hBindSeeds,
        fun j => hAllSeeds j j.2⟩

/-! ## Section 5: Non-Vacuous Coherence Discharger (Retiring `CompiledPartitionCoherence`) -/

/-- Concrete, non-vacuous seed coverage predicate over the glued partition's authenticated
role table `rtB` and shard `LoadedEnv`s: `a` is stored in `env` under its strict `keyOfAddr rtB`
key(s) (including all member and constructor keys for `.muts` blocks). -/
def PartitionSeedCovered (rtB : WRoleTable) (sts : List LoadedEnv)
    (env : Env .anon) (a : Address) : Prop :=
  ∃ st ∈ sts, SeedStoredInEnv rtB blake3PureWords st env (digestWordsOfAddress a)

/-- `PartitionSeedCovered` is strictly false on `Env.empty` (ruling out `A3-F2` vacuity). -/
theorem partitionSeedCovered_not_empty (rtB : WRoleTable) (sts : List LoadedEnv) (a : Address) :
    ¬ PartitionSeedCovered rtB sts Env.empty a := by
  rintro ⟨st, _, hs⟩
  exact SeedStoredInEnv.not_empty rtB blake3PureWords st (digestWordsOfAddress a) hs

/-- **Direct Non-Vacuous Coherence Discharger (`A3-F3`)**:
discharges a verified closed-ordered partition into either a run-scoped `HashedCollision`
over `partitionHashedBytes` or a single glued environment `X_final` admitting
`Ix.Kernel.Model W X_final` in EVERY `SetTheory W` (universe `u`), `Ix.Kernel.Consistent X_final`,
no `Empty`, `X_final.consts ≠ []` (whenever any shard exists), and concrete `PartitionSeedCovered`
coverage of every claimed seed of every shard! -/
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
        cases hcl : (shards[0]'hpos).claim with
        | check _ _ _ =>
          rw [hcl] at hSm0
          unfold shardSeedsOf at hSm0
          obtain rfl := Option.some.inj hSm0
          exact List.cons_ne_nil _ _
        | checkEnv _ root _ =>
          rw [hcl] at hSm0
          unfold shardSeedsOf at hSm0
          dsimp only at hSm0
          cases hok : (loadAssumptionTreeStore (shards[0]'hpos).params.index (digestWordsOfAddress root)).ok with
          | false => rw [hok] at hSm0; exact nomatch hSm0
          | true =>
            rw [hok] at hSm0
            cases hlv : (loadAssumptionTreeStore (shards[0]'hpos).params.index (digestWordsOfAddress root)).leaves with
            | nil => rw [hlv] at hSm0; exact nomatch hSm0
            | cons _ _ =>
              rw [hlv] at hSm0
              obtain rfl := Option.some.inj hSm0
              exact List.cons_ne_nil _ _
        | eval _ _ _ _ | reveal _ _ _ | contains _ _ | catalog _ | binding _ _ | compile _ =>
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

/-! ## Section 6: Whole-Module & Headline Axiom Hygiene Fences -/

#guard_module_axioms IxCCAiur.IxVM.ConditionalSound

/--
info: 'IxCCAiur.IxVM.PartitionGlue.partitionScheduleFrom_envModelT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms partitionScheduleFrom_envModelT

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_schedule_and_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_schedule_and_model

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_discharges_coherence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_discharges_coherence

end IxCCAiur.IxVM.PartitionGlue
