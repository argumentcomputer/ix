import IxCCAiur.IxVM.ConditionalSound
import IxCCAiur.IxVM.WireLift
import Ix.Cert.Aggr.CompiledLeaf

/-! # PartitionGlue Core: Strictly Verifier-Hashed Collisions & Collector Provenance
(`IxCCAiur.IxVM.PartitionGlue.Core`)

Sections 1, 2.1, and 2.2 of `IxCCAiur.IxVM.PartitionGlue`:
- Verifier-hashed run-scoped BLAKE3 collisions (`ActuallyHashedCollision`, `ParamsByteListOk`,
  anti-padding invariance);
- `ConstTrie` and `AddrNatTrie` lookup/insert lemmas;
- Parameterized collector constant-authentication provenance (`ConstTrieAuthBoth`,
  `collectStoreFuel_owned_seed_provenance`). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IxCCAiur.IxVM.PartitionGlue

open Ix
open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open IxCCAiur.IxVM IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.WireLift IxCCAiur.IxVM.ConditionalSound

universe w u

/-! ## Section 1: Strictly Verifier-Hashed & Run-Scoped BLAKE3 Collisions (`A4`) -/

/-- `IxCCAiur.IxVM.b2m16PureAddr64` coincides with `WireLift.addr64OfAddress` of
`Address.blake3Pure` (`Address.b2m16Pure`, 64 B) on the decoded `ByteArray`. -/
theorem b2m16PureAddr64_eq_addr64OfAddress (bs : ByteList) :
    b2m16PureAddr64 bs = addr64OfAddress (Address.blake3Pure (byteArrayOfByteList bs)) :=
  b2m16PureAddr64_eq_addr64OfAddr bs

/-- Matching `b2m16PureAddr64 bs` against a 64-byte `Address` yields exact
`Address.blake3Pure` (`B2M16`) equality on `byteArrayOfByteList bs`. -/
theorem addressBlake3_eq_of_b2m16PureAddr64_eq {bs : ByteList} {a : Address}
    (hsz : a.hash.size = 64)
    (heq : b2m16PureAddr64 bs = addr64OfAddress a) :
    Address.blake3Pure (byteArrayOfByteList bs) = a := by
  change Address.b2m16Pure (byteArrayOfByteList bs) = a
  rw [← addressOfAddr64_b2m16PureAddr64 bs, heq, addressOfAddr64_ofAddress hsz]

/-- Equal `b2m16PureAddr64` digests imply equal 64-byte `Address.blake3Pure` digests on the
decoded `ByteArray`s. -/
theorem addressBlake3_eq_of_b2m16PureAddr64_eq_words {bs₁ bs₂ : ByteList}
    (heq : b2m16PureAddr64 bs₁ = b2m16PureAddr64 bs₂) :
    Address.blake3Pure (byteArrayOfByteList bs₁) =
      Address.blake3Pure (byteArrayOfByteList bs₂) := by
  change Address.b2m16Pure (byteArrayOfByteList bs₁) = Address.b2m16Pure (byteArrayOfByteList bs₂)
  rw [← addressOfAddr64_b2m16PureAddr64 bs₁, ← addressOfAddr64_b2m16PureAddr64 bs₂, heq]

private theorem byteArray_data_append (x y : ByteArray) :
    (x ++ y).data = x.data ++ y.data := by
  apply Array.ext
  · rw [Array.size_append]; exact ByteArray.size_append
  · intro i hi1 hi2
    by_cases hlt : i < x.size
    · exact (ByteArray.getElem_append_left hlt).trans (Array.getElem_append_left hlt).symm
    · have hge : x.size ≤ i := Nat.le_of_not_lt hlt
      have hi2' : i < x.data.size + y.data.size := by rw [← Array.size_append]; exact hi2
      have hy : i - x.size < y.data.size := by
        change i - x.data.size < y.data.size
        change x.data.size ≤ i at hge
        omega
      have hL : (x ++ y).data[i]'hi1 = y.data[i - x.size]'hy :=
        ByteArray.getElem_append_right hge
      have hR : (x.data ++ y.data)[i]'hi2 = y.data[i - x.size]'hy :=
        Array.getElem_append_right hge
      exact hL.trans hR.symm

private theorem byteArray_append_getD_left (x y : ByteArray) {k : Nat} (hk : k < x.size) :
    (x ++ y).data.getD k 0 = x.data.getD k 0 := by
  rw [byteArray_data_append]
  have hkLo : k < x.data.size := hk
  have hkBoth : k < (x.data ++ y.data).size := by rw [Array.size_append]; omega
  simp only [Array.getD, hkBoth, hkLo, ↓reduceDIte]
  exact Array.getElem_append_left hkLo

private theorem addrHash_getD_lt32 {a : Address} (hsz : a.hash.size = 64) {k : Nat} (hk : k < 32) :
    a.hash.data.getD k 0 =
      (byteArrayOfByteList (digestWordsToByteList (digestWordsOfAddress a))).data.getD k 0 := by
  have hEq : a.hash = (addressOfAddr64 (addr64OfAddress a)).hash :=
    (congrArg Address.hash (addressOfAddr64_ofAddress hsz)).symm
  have hSplit : (addressOfAddr64 (addr64OfAddress a)).hash =
      byteArrayOfByteList (digestWordsToByteList (addr64OfAddress a).lo) ++
        byteArrayOfByteList (digestWordsToByteList (addr64OfAddress a).hi) := by
    unfold addressOfAddr64 addressOfByteList addr64ToByteList prependAddr64
    exact byteArrayOfByteList_append (digestWordsToByteList (addr64OfAddress a).lo)
      (digestWordsToByteList (addr64OfAddress a).hi)
  have hLo : (addr64OfAddress a).lo = digestWordsOfAddress a :=
    (digestWordsOfAddress_eq_addr64_lo hsz).symm
  have hSzLo : (byteArrayOfByteList (digestWordsToByteList (digestWordsOfAddress a))).size = 32 := by
    rw [byteArrayOfByteList_size]; rfl
  rw [hEq, hSplit, hLo]
  exact byteArray_append_getD_left _ _ (hSzLo.symm ▸ hk)

/-- Two 64-byte `Address`es whose first 32 bytes (`digestWordsOfAddress`) match produce the exact
same 8-field `packDigest8F` public claim digest. -/
theorem packDigest8F_eq_of_digestWordsOfAddress_eq {a b : Address}
    (ha : a.hash.size = 64) (hb : b.hash.size = 64)
    (heq : digestWordsOfAddress a = digestWordsOfAddress b) :
    Ix.Cert.Aggr.CompiledLeaf.packDigest8F a = Ix.Cert.Aggr.CompiledLeaf.packDigest8F b := by
  unfold Ix.Cert.Aggr.CompiledLeaf.packDigest8F
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.size_map, Array.size_range] at hi1
    simp only [Array.getElem_map, Array.getElem_range]
    have h0 : a.hash.data.getD (4 * i) 0 = b.hash.data.getD (4 * i) 0 := by
      rw [addrHash_getD_lt32 ha (by omega), addrHash_getD_lt32 hb (by omega), heq]
    have h1 : a.hash.data.getD (4 * i + 1) 0 = b.hash.data.getD (4 * i + 1) 0 := by
      rw [addrHash_getD_lt32 ha (by omega), addrHash_getD_lt32 hb (by omega), heq]
    have h2 : a.hash.data.getD (4 * i + 2) 0 = b.hash.data.getD (4 * i + 2) 0 := by
      rw [addrHash_getD_lt32 ha (by omega), addrHash_getD_lt32 hb (by omega), heq]
    have h3 : a.hash.data.getD (4 * i + 3) 0 = b.hash.data.getD (4 * i + 3) 0 := by
      rw [addrHash_getD_lt32 ha (by omega), addrHash_getD_lt32 hb (by omega), heq]
    rw [h0, h1, h2, h3]

/-- Matching `(b2m16PureAddr64 bs).lo` against `digestWordsOfAddress (Address.blake3Pure ref)`
yields exact `packDigest8F` equality on the 256-bit public claim digest prefix. -/
theorem packDigest8F_eq_of_b2m16Lo_eq {bs : ByteList} {ref : ByteArray}
    (heq : (b2m16PureAddr64 bs).lo = digestWordsOfAddress (Address.blake3Pure ref)) :
    Ix.Cert.Aggr.CompiledLeaf.packDigest8F (Address.blake3Pure (byteArrayOfByteList bs)) =
      Ix.Cert.Aggr.CompiledLeaf.packDigest8F (Address.blake3Pure ref) := by
  apply packDigest8F_eq_of_digestWordsOfAddress_eq (Address.b2m16Pure_size _) (Address.b2m16Pure_size _)
  rw [digestWordsOfAddress_b2m16Pure bs]
  exact heq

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

/-- **Run-scoped `B2M16` collision predicate (`A3-F1`)**: two distinct byte arrays inside the
concrete finite pool `pool` hash to the same full 512-bit `packDigest16F (Address.blake3Pure _)`
public claim digest (equivalent to a full 64-byte `B2M16` `Address.blake3Pure` collision). -/
def HashedCollision (pool : List ByteArray) : Prop :=
  ∃ a ∈ pool, ∃ b ∈ pool, a ≠ b ∧
    Ix.Cert.Aggr.CompiledLeaf.packDigest16F (Address.blake3Pure a) =
      Ix.Cert.Aggr.CompiledLeaf.packDigest16F (Address.blake3Pure b)

theorem HashedCollision.mono {pool₁ pool₂ : List ByteArray}
    (hsub : ∀ x ∈ pool₁, x ∈ pool₂) (h : HashedCollision pool₁) :
    HashedCollision pool₂ := by
  obtain ⟨a, ha, b, hb, hne, heq⟩ := h
  exact ⟨a, hsub a ha, b, hsub b hb, hne, heq⟩

/-- **Strictly verifier-hashed byte arrays for one leaf `(p, b)` (`A4`)**:
contains ONLY `p.claim` (hashed by `Store.readClaim`) and, when authenticated at
`addr64OfAddress b`, the role-table bytes (hashed by `Store.readRole` inside
`loadRoleTableStore`). NEVER includes `p.advice`, `p.trees`, `p.hints`, `p.consts`, `p.blobs`,
or unread entries in `p.roles`! -/
def leafClaimRoleHashedBytes (p : VerifyParams) (b : Address) : List ByteArray :=
  match p.index.readRole (addr64OfAddress b) with
  | some bs => [byteArrayOfByteList p.claim, byteArrayOfByteList bs]
  | none => [byteArrayOfByteList p.claim]

theorem mem_leafClaimRoleHashedBytes_claim (p : VerifyParams) (b : Address) :
    byteArrayOfByteList p.claim ∈ leafClaimRoleHashedBytes p b := by
  unfold leafClaimRoleHashedBytes
  cases p.index.readRole (addr64OfAddress b) <;> exact List.mem_cons_self

theorem mem_leafClaimRoleHashedBytes_role {p : VerifyParams} {b : Address} {bs : ByteList}
    (h : p.index.readRole (addr64OfAddress b) = some bs) :
    byteArrayOfByteList bs ∈ leafClaimRoleHashedBytes p b := by
  unfold leafClaimRoleHashedBytes
  rw [h]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem leafClaimRoleHashedBytes_subset_paramsHashedBytes (p : VerifyParams) (b : Address) :
    ∀ ba ∈ leafClaimRoleHashedBytes p b, ba ∈ paramsHashedBytes p := by
  intro ba hba
  unfold leafClaimRoleHashedBytes at hba
  cases hr : p.index.readRole (addr64OfAddress b) with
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
via `b2m16PureAddr64`, against consumer reference claims `bindRef :: shards.map Prod.snd`.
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

/-- Strictly verifier-hashed claim agreement: if `b2m16PureAddr64 p.claim` matches
`addr64OfAddress (Address.blake3Pure refBytes)` with `byteArrayOfByteList p.claim ∈ hashed`
and `refBytes ∈ refs`, then either `p.claim = byteListOfByteArray refBytes` or
`CompiledLeaf.RunHashedCollision hashed refs`. -/
theorem claim_eq_or_runHashedCollision {hashed refs : List ByteArray} {p : VerifyParams}
    {refBytes : ByteArray}
    (hok : ByteListOk p.claim)
    (hpMem : byteArrayOfByteList p.claim ∈ hashed)
    (hrMem : refBytes ∈ refs)
    (hhash : b2m16PureAddr64 p.claim = addr64OfAddress (Address.blake3Pure refBytes)) :
    p.claim = byteListOfByteArray refBytes ∨
      Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashed refs := by
  by_cases hEq : byteArrayOfByteList p.claim = refBytes
  · left
    rw [← byteListOfByteArray_ofByteList hok, hEq]
  · right
    exact Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision.of_address_eq hpMem
      (List.mem_append_right hashed hrMem) hEq
      (addressBlake3_eq_of_b2m16PureAddr64_eq (Address.b2m16Pure_size refBytes) hhash)

/-- Unpack the authenticated raw role-table bytes from `loadRoleTableStore p.index addr = some rt`. -/
theorem loadRoleTableStore_bytes {p : VerifyParams} {addr : Addr64} {rt : WRoleTable}
    (hok : ParamsByteListOk p)
    (h : loadRoleTableStore p.index addr = some rt) :
    ∃ bs : ByteList,
      p.index.readRole addr = some bs ∧
      ByteListOk bs ∧
      b2m16PureAddr64 bs = addr ∧
      parseWRoleTableExact bs = some rt ∧
      checkWRoleTable rt = true := by
  unfold loadRoleTableStore Store.readRole at h
  cases hr : Store.readAuth p.index.roles addr with
  | none => rw [hr] at h; exact nomatch h
  | some bs =>
    rw [hr] at h; dsimp only at h
    obtain ⟨hlk, hh⟩ := readAuth_sound hr
    have hmem : (addr.lo, bs) ∈ p.roles := index_roles_mem hlk
    have hokBs : ByteListOk bs := hok.2.2.2.1 (addr.lo, bs) hmem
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
    (h1 : loadRoleTableStore p₁.index (addr64OfAddress b) = some rt₁)
    (h2 : loadRoleTableStore p₂.index (addr64OfAddress b) = some rt₂) :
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
    exact Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision.of_address_eq
      (hsub₁ _ (mem_leafClaimRoleHashedBytes_role hr1))
      (List.mem_append_left refs (hsub₂ _ (mem_leafClaimRoleHashedBytes_role hr2)))
      hbaEq (addressBlake3_eq_of_b2m16PureAddr64_eq_words (hh1.trans hh2.symm))

/-- If `b2m16PureAddr64 p.claim` hashes to `addr64OfAddress (Address.blake3Pure refBytes)`
and both byte arrays lie in `pool`, then either `p.claim = byteListOfByteArray refBytes` or
`HashedCollision pool`. -/
theorem claim_eq_or_hashedCollision {pool : List ByteArray} {p : VerifyParams}
    {refBytes : ByteArray}
    (hok : ByteListOk p.claim)
    (hpMem : byteArrayOfByteList p.claim ∈ pool)
    (hrMem : refBytes ∈ pool)
    (hhash : b2m16PureAddr64 p.claim = addr64OfAddress (Address.blake3Pure refBytes)) :
    p.claim = byteListOfByteArray refBytes ∨ HashedCollision pool := by
  by_cases hEq : byteArrayOfByteList p.claim = refBytes
  · left
    rw [← byteListOfByteArray_ofByteList hok, hEq]
  · right
    exact ⟨byteArrayOfByteList p.claim, hpMem, refBytes, hrMem, hEq,
      congrArg Ix.Cert.Aggr.CompiledLeaf.packDigest16F
        (addressBlake3_eq_of_b2m16PureAddr64_eq (Address.b2m16Pure_size refBytes) hhash)⟩

/-- Role-table authentication agreement over legacy `HashedCollision pool`. -/
theorem roleTable_eq_or_hashedCollision {pool : List ByteArray}
    {p₁ p₂ : VerifyParams} {addr : Addr64} {rt₁ rt₂ : WRoleTable}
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
      hbaEq, congrArg Ix.Cert.Aggr.CompiledLeaf.packDigest16F
        (addressBlake3_eq_of_b2m16PureAddr64_eq_words (hh1.trans hh2.symm))⟩

/-- Authenticated constant-byte agreement across leaves: either the exact same `ByteList` was
loaded at `addr` or `HashedCollision pool`. -/
theorem constBytes_eq_or_hashedCollision {pool : List ByteArray}
    {p₁ p₂ : VerifyParams} {addr : Addr64} {bs₁ bs₂ : ByteList}
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (hsub₁ : ∀ ba ∈ paramsHashedBytes p₁, ba ∈ pool)
    (hsub₂ : ∀ ba ∈ paramsHashedBytes p₂, ba ∈ pool)
    (h1 : p₁.index.readConst addr = some bs₁)
    (h2 : p₂.index.readConst addr = some bs₂) :
    bs₁ = bs₂ ∨ HashedCollision pool := by
  obtain ⟨hlk1, hh1⟩ := readAuth_sound h1
  obtain ⟨hlk2, hh2⟩ := readAuth_sound h2
  have hmem1 : (addr.lo, bs₁) ∈ p₁.consts := index_consts_mem hlk1
  have hmem2 : (addr.lo, bs₂) ∈ p₂.consts := index_consts_mem hlk2
  have hokBs1 : ByteListOk bs₁ := hok₁.2.1 (addr.lo, bs₁) hmem1
  have hokBs2 : ByteListOk bs₂ := hok₂.2.1 (addr.lo, bs₂) hmem2
  by_cases hbaEq : byteArrayOfByteList bs₁ = byteArrayOfByteList bs₂
  · left
    rw [← byteListOfByteArray_ofByteList hokBs1, hbaEq, byteListOfByteArray_ofByteList hokBs2]
  · right
    exact ⟨byteArrayOfByteList bs₁, hsub₁ _ (mem_paramsHashedBytes_consts hmem1),
      byteArrayOfByteList bs₂, hsub₂ _ (mem_paramsHashedBytes_consts hmem2),
      hbaEq, congrArg Ix.Cert.Aggr.CompiledLeaf.packDigest16F
        (addressBlake3_eq_of_b2m16PureAddr64_eq_words (hh1.trans hh2.symm))⟩

/-- Authenticated blob-byte agreement across leaves: either the exact same `ByteList` was
loaded at `addr` or `HashedCollision pool`. -/
theorem blobBytes_eq_or_hashedCollision {pool : List ByteArray}
    {p₁ p₂ : VerifyParams} {addr : Addr64} {bs₁ bs₂ : ByteList}
    (hok₁ : ParamsByteListOk p₁) (hok₂ : ParamsByteListOk p₂)
    (hsub₁ : ∀ ba ∈ paramsHashedBytes p₁, ba ∈ pool)
    (hsub₂ : ∀ ba ∈ paramsHashedBytes p₂, ba ∈ pool)
    (h1 : p₁.index.readBlob addr = some bs₁)
    (h2 : p₂.index.readBlob addr = some bs₂) :
    bs₁ = bs₂ ∨ HashedCollision pool := by
  obtain ⟨hlk1, hh1⟩ := readAuth_sound h1
  obtain ⟨hlk2, hh2⟩ := readAuth_sound h2
  have hmem1 : (addr.lo, bs₁) ∈ p₁.blobs := index_blobs_mem hlk1
  have hmem2 : (addr.lo, bs₂) ∈ p₂.blobs := index_blobs_mem hlk2
  have hokBs1 : ByteListOk bs₁ := hok₁.2.2.1 (addr.lo, bs₁) hmem1
  have hokBs2 : ByteListOk bs₂ := hok₂.2.2.1 (addr.lo, bs₂) hmem2
  by_cases hbaEq : byteArrayOfByteList bs₁ = byteArrayOfByteList bs₂
  · left
    rw [← byteListOfByteArray_ofByteList hokBs1, hbaEq, byteListOfByteArray_ofByteList hokBs2]
  · right
    exact ⟨byteArrayOfByteList bs₁, hsub₁ _ (mem_paramsHashedBytes_blobs hmem1),
      byteArrayOfByteList bs₂, hsub₂ _ (mem_paramsHashedBytes_blobs hmem2),
      hbaEq, congrArg Ix.Cert.Aggr.CompiledLeaf.packDigest16F
        (addressBlake3_eq_of_b2m16PureAddr64_eq_words (hh1.trans hh2.symm))⟩

/-! ## Section 2: Collector Provenance, Owned-Seed Full Wire Parse & `verify = 1` Unpacking (`A3`) -/

private theorem addr64Eq_refl (a : Addr64) : addr64Eq a a = true := by
  cases a with
  | mk lo hi =>
    cases lo; cases hi
    unfold addr64Eq digestWordsEq
    simp [Nat.beq_refl]

private theorem digestWordsEq_false_of_ne {a b : Addr64} (hne : a ≠ b) :
    addr64Eq a b = false := by
  cases h : addr64Eq a b with
  | false => rfl
  | true => exact absurd (addr64Eq_eq_true h) hne

/-! ### 2.1 `ConstTrie` and `AddrNatTrie` Lookup/Insert Lemmas -/

private theorem constBucketLookup_insert_mem (k k' : Addr64) (v' : LoadedConst) :
    ∀ (es : ConstBucket) {v : LoadedConst},
      constBucketLookup k (constBucketInsert k' v' es) = some v →
      (k = k' ∧ v = v') ∨ constBucketLookup k es = some v
  | .nil, _, h => by
    unfold constBucketInsert constBucketLookup at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | .cons ek ev rest, _, h => by
    unfold constBucketInsert at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      unfold constBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
      | false =>
        rw [h2] at h
        exact Or.inr h
    | false =>
      rw [h1] at h; dsimp only at h
      unfold constBucketLookup at h ⊢
      cases h2 : addr64Eq ek k with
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

private theorem constTrieLookupAux_eq_descendRem (k : Addr64) (t : ConstTrie) :
    constTrieLookupAux k.lo.w0 t = constTrieDescendRem (mkRadixKey k) 6 t := by
  rw [constTriePick_step _ 5 _ _ rfl,
      constTriePick_step _ 4 _ _ rfl,
      constTriePick_step _ 3 _ _ rfl,
      constTriePick_step _ 2 _ _ rfl]
  unfold constTrieLookupAux
  dsimp only
  cases ht4 : constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c3
      (constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c2
        (constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c1
          (constTriePick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c0 t))) with
  | empty | leaf _ _ | bucket _ =>
    exact (constTrieDescendRem_nonBranch _ 2 _ trivial).symm
  | branch a0 a1 a2 a3 =>
    rw [constTriePick_step _ 1 _ _ rfl, constTriePick_step _ 0 _ _ rfl]
    rfl

private theorem constTrieLookup_eq_descendRem (t : ConstTrie) (k : Addr64) :
    constTrieLookup t k = constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) 6 t) k := by
  cases t with
  | empty => rfl
  | leaf _ _ => rfl
  | bucket _ => rfl
  | branch _ _ _ _ =>
    unfold constTrieLookup
    rw [constTrieLookupAux_eq_descendRem]

private theorem constTrieSplitLeaf_mem
    (k k' ek : Addr64) (v' ev : LoadedConst) :
    ∀ (rem : Nat) {v : LoadedConst},
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieSplitLeaf (mkRadixKey k') (mkRadixKey ek) v' ev (.leaf k' v') (.leaf ek ev) rem)) k = some v →
      (k = k' ∧ v = v') ∨ constTrieLookupLeaf (.leaf ek ev) k = some v
  | 0, _, h => by
    simp only [constTrieSplitLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf, constBucketLookup] at h
    cases h1 : addr64Eq k' k with
    | true => rw [h1] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true h1).symm, rfl⟩
    | false =>
      rw [h1] at h; dsimp only at h
      cases h2 : addr64Eq ek k with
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
         cases h1 : addr64Eq k' k with
         | false => rw [h1] at h; exact nomatch h
         | true => rw [h1] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true h1).symm, rfl⟩)

private theorem constTrieDescendRem_insertAux_mem
    (k k' : Addr64) (v' : LoadedConst) :
    ∀ (rem : Nat) (t : ConstTrie) {v : LoadedConst},
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieInsertAux (mkRadixKey k') v' rem t)) k = some v →
      (k = k' ∧ v = v') ∨ constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem t) k = some v
  | 0, .empty, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf] at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | 0, .leaf ek ev, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem] at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; simp only [constTrieLookupLeaf] at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
    | false =>
      rw [h1] at h; simp only [constTrieLookupLeaf, constBucketLookup] at h
      cases h2 : addr64Eq k' k with
      | true => rw [h2] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true h2).symm, rfl⟩
      | false =>
        rw [h2] at h; dsimp only at h
        cases h3 : addr64Eq ek k with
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
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | rem + 1, .leaf ek ev, _, h => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey] at h
    cases h1 : addr64Eq ek k' with
    | true =>
      rw [h1] at h; dsimp only at h
      rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf ek v') trivial] at h
      simp only [constTrieLookupLeaf] at h
      cases h2 : addr64Eq ek k with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; cases h
        exact Or.inl ⟨(addr64Eq_eq_true h2).symm.trans (addr64Eq_eq_true h1), rfl⟩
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

theorem constTrieLookup_insert_mem (t : ConstTrie) (k k' : Addr64) (v' : LoadedConst)
    {v : LoadedConst}
    (h : constTrieLookup (constTrieInsert t k' v') k = some v) :
    (k = k' ∧ v = v') ∨ constTrieLookup t k = some v := by
  cases t with
  | empty =>
    unfold constTrieInsert constTrieLookup constTrieLookupLeaf at h; dsimp only at h
    cases heq : addr64Eq k' k with
    | false => rw [heq] at h; exact nomatch h
    | true => rw [heq] at h; cases h; exact Or.inl ⟨(addr64Eq_eq_true heq).symm, rfl⟩
  | leaf ek ev =>
    rw [constTrieLookup_eq_descendRem] at h ⊢
    exact constTrieDescendRem_insertAux_mem k k' v' 6 (.leaf ek ev) h
  | branch c0 c1 c2 c3 =>
    rw [constTrieLookup_eq_descendRem] at h ⊢
    exact constTrieDescendRem_insertAux_mem k k' v' 6 (.branch c0 c1 c2 c3) h
  | bucket es =>
    rw [constTrieLookup_eq_descendRem] at h ⊢
    exact constTrieDescendRem_insertAux_mem k k' v' 6 (.bucket es) h

def ConstTrieDepthLe (n : Nat) : ConstTrie → Prop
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

private theorem constTrieInsertAux_depthLe (k : Addr64) (v : LoadedConst) :
    ∀ (rem : Nat) (t : ConstTrie),
      ConstTrieDepthLe rem t → ConstTrieDepthLe rem (constTrieInsertAux (mkRadixKey k) v rem t)
  | 0, .empty, _ => trivial
  | 0, .leaf ek ev, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    cases addr64Eq ek k <;> trivial
  | 0, .bucket _, _ => trivial
  | 0, .branch _ _ _ _, h => h
  | rem + 1, .empty, _ => trivial
  | rem + 1, .leaf ek ev, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    cases addr64Eq ek k with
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

theorem constTrieInsert_depthLe {t : ConstTrie} (hd : ConstTrieDepthLe 6 t)
    (k : Addr64) (v : LoadedConst) :
    ConstTrieDepthLe 6 (constTrieInsert t k v) := by
  unfold constTrieInsert
  cases t with
  | empty => trivial
  | leaf _ _ | branch _ _ _ _ | bucket _ =>
    exact constTrieInsertAux_depthLe k v 6 _ hd

private theorem constBucketLookup_insert_self (k : Addr64) (v : LoadedConst) :
    ∀ (es : ConstBucket), constBucketLookup k (constBucketInsert k v es) = some v
  | .nil => by unfold constBucketInsert constBucketLookup; rw [addr64Eq_refl]
  | .cons ek ev rest => by
    unfold constBucketInsert
    cases h : addr64Eq ek k with
    | true => unfold constBucketLookup; rw [h]
    | false => unfold constBucketLookup; rw [h]; exact constBucketLookup_insert_self k v rest

private theorem constBucketLookup_insert_ne {k k' : Addr64} (hne : k ≠ k') (v : LoadedConst) :
    ∀ (es : ConstBucket),
      constBucketLookup k (constBucketInsert k' v es) = constBucketLookup k es
  | .nil => by
    unfold constBucketInsert constBucketLookup
    rw [digestWordsEq_false_of_ne hne.symm]
    rfl
  | .cons ek ev rest => by
    unfold constBucketInsert
    cases h1 : addr64Eq ek k' with
    | true =>
      have hek : ek = k' := addr64Eq_eq_true h1
      subst hek
      unfold constBucketLookup
      rw [digestWordsEq_false_of_ne hne.symm]
    | false =>
      unfold constBucketLookup
      cases h2 : addr64Eq ek k with
      | true => rfl
      | false => exact constBucketLookup_insert_ne hne v rest

private theorem constTrieSplitLeaf_self (k ek : Addr64) (v ev : LoadedConst) :
    ∀ (rem : Nat),
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieSplitLeaf (mkRadixKey k) (mkRadixKey ek) v ev (.leaf k v) (.leaf ek ev) rem)) k = some v
  | 0 => by
    simp only [constTrieSplitLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf, constBucketLookup,
      addr64Eq_refl]
  | rem + 1 => by
    unfold constTrieSplitLeaf; dsimp only
    cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      cases heq : radixKeyQuadAtRem (mkRadixKey ek) rem <;>
      simp only [constTrieDescendRem, hq]
    all_goals
      first
      | exact constTrieSplitLeaf_self k ek v ev rem
      | (rw [constTrieDescendRem_nonBranch _ rem (.leaf k v) trivial];
         simp only [constTrieLookupLeaf, addr64Eq_refl])

private theorem constTrieSplitLeaf_ne {k k' : Addr64} (hne : k ≠ k') (ek : Addr64)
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
         cases hekk : addr64Eq ek k with
         | false => rfl
         | true =>
           have hEq : ek = k := addr64Eq_eq_true hekk
           subst hEq; rw [hq] at heq; cases heq)

private theorem constTrieDescendRem_insertAux_self (k : Addr64) (v : LoadedConst) :
    ∀ (rem : Nat) (t : ConstTrie),
      ConstTrieDepthLe rem t →
      constTrieLookupLeaf (constTrieDescendRem (mkRadixKey k) rem
        (constTrieInsertAux (mkRadixKey k) v rem t)) k = some v
  | 0, .empty, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf,
      addr64Eq_refl]
  | 0, .leaf ek ev, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem]
    cases h1 : addr64Eq ek k with
    | true => simp only [constTrieLookupLeaf, h1]
    | false => simp only [constTrieLookupLeaf, constBucketLookup, addr64Eq_refl]
  | 0, .bucket es, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey, constTrieDescendRem, constTrieLookupLeaf]
    exact constBucketLookup_insert_self k v es
  | 0, .branch _ _ _ _, h => False.elim h
  | rem + 1, .empty, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    rw [constTrieDescendRem_nonBranch _ (rem + 1) (.leaf k v) trivial]
    simp only [constTrieLookupLeaf, addr64Eq_refl]
  | rem + 1, .leaf ek ev, _ => by
    simp only [constTrieInsertAux, constTrieInsertLeaf, mkRadixKey]
    cases h1 : addr64Eq ek k with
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

private theorem constTrieDescendRem_insertAux_ne {k k' : Addr64} (hne : k ≠ k')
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
    cases h1 : addr64Eq ek k' with
    | true =>
      have hek : ek = k' := addr64Eq_eq_true h1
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
    cases h1 : addr64Eq ek k' with
    | true =>
      have hek : ek = k' := addr64Eq_eq_true h1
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

theorem constTrieLookup_insert_self {t : ConstTrie} (hd : ConstTrieDepthLe 6 t)
    (k : Addr64) (v : LoadedConst) :
    constTrieLookup (constTrieInsert t k v) k = some v := by
  unfold constTrieInsert
  cases t with
  | empty => dsimp only; unfold constTrieLookup constTrieLookupLeaf; dsimp only; rw [addr64Eq_refl]
  | leaf ek ev =>
    rw [constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_self k v 6 (.leaf ek ev) hd
  | branch c0 c1 c2 c3 =>
    rw [constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_self k v 6 (.branch c0 c1 c2 c3) hd
  | bucket es =>
    rw [constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_self k v 6 (.bucket es) hd

theorem constTrieLookup_insert_ne (t : ConstTrie) {k k' : Addr64} (hne : k ≠ k')
    (v : LoadedConst) :
    constTrieLookup (constTrieInsert t k' v) k = constTrieLookup t k := by
  unfold constTrieInsert
  cases t with
  | empty =>
    dsimp only; unfold constTrieLookup constTrieLookupLeaf; dsimp only
    rw [digestWordsEq_false_of_ne hne.symm]
  | leaf ek ev =>
    rw [constTrieLookup_eq_descendRem, constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_ne hne v 6 (.leaf ek ev)
  | branch c0 c1 c2 c3 =>
    rw [constTrieLookup_eq_descendRem, constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_ne hne v 6 (.branch c0 c1 c2 c3)
  | bucket es =>
    rw [constTrieLookup_eq_descendRem, constTrieLookup_eq_descendRem]
    exact constTrieDescendRem_insertAux_ne hne v 6 (.bucket es)

/-- Depth invariant for `AddrNatTrie` (always ≤ 6 for any trie built from `.empty` via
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

private theorem addrNatInsertAux_depthLe (k : Addr64) (v : Nat) :
    ∀ (rem : Nat) (t : AddrNatTrie),
      AddrTrieDepthLe rem t → AddrTrieDepthLe rem (addrNatInsertAux (mkRadixKey k) v rem t)
  | 0, .empty, _ => trivial
  | 0, .leaf ek ev, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    cases addr64Eq ek k <;> trivial
  | 0, .bucket _, _ => trivial
  | 0, .branch _ _ _ _, h => h
  | rem + 1, .empty, _ => trivial
  | rem + 1, .leaf ek ev, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    cases addr64Eq ek k with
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

private theorem addrSetInsert_depthLe {t : AddrNatTrie} (h : AddrTrieDepthLe 6 t) (k : Addr64) :
    AddrTrieDepthLe 6 (addrSetInsert t k) := by
  unfold addrSetInsert addrNatInsert
  cases t with
  | empty => trivial
  | leaf _ _ | branch _ _ _ _ | bucket _ =>
    exact addrNatInsertAux_depthLe k 1 6 _ h

private theorem addrNatBucketLookup_insert_self (k : Addr64) (v : Nat) :
    ∀ (es : AddrNatBucket), addrNatBucketLookup k (addrNatBucketInsert k v es) = v
  | .nil => by unfold addrNatBucketInsert addrNatBucketLookup; rw [addr64Eq_refl]
  | .cons ek ev rest => by
    unfold addrNatBucketInsert
    cases h : addr64Eq ek k with
    | true => unfold addrNatBucketLookup; rw [h]
    | false =>
      unfold addrNatBucketLookup; rw [h]
      exact addrNatBucketLookup_insert_self k v rest

private theorem addrNatBucketLookup_insert_ne {k k' : Addr64} (hne : k ≠ k') (v : Nat) :
    ∀ (es : AddrNatBucket),
      addrNatBucketLookup k (addrNatBucketInsert k' v es) = addrNatBucketLookup k es
  | .nil => by
    unfold addrNatBucketInsert addrNatBucketLookup
    rw [digestWordsEq_false_of_ne hne.symm]
    rfl
  | .cons ek ev rest => by
    unfold addrNatBucketInsert
    cases h1 : addr64Eq ek k' with
    | true =>
      have hek : ek = k' := addr64Eq_eq_true h1
      subst hek
      unfold addrNatBucketLookup
      rw [digestWordsEq_false_of_ne hne.symm]
    | false =>
      unfold addrNatBucketLookup
      cases h2 : addr64Eq ek k with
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

private theorem addrNatLookupAux_eq_descendRem (k : Addr64) (t : AddrNatTrie) :
    addrNatLookupAux k.lo.w0 t = addrNatDescendRem (mkRadixKey k) 6 t := by
  rw [addrNatPick_step _ 5 _ _ rfl,
      addrNatPick_step _ 4 _ _ rfl,
      addrNatPick_step _ 3 _ _ rfl,
      addrNatPick_step _ 2 _ _ rfl]
  unfold addrNatLookupAux
  dsimp only
  cases ht4 : addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c3
      (addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c2
        (addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c1
          (addrNatPick (Ix.Kernel.byteCrumbs4 (UInt8.ofNat k.lo.w0)).c0 t))) with
  | empty | leaf _ _ | bucket _ =>
    exact (addrNatDescendRem_nonBranch _ 2 _ trivial).symm
  | branch a0 a1 a2 a3 =>
    rw [addrNatPick_step _ 1 _ _ rfl, addrNatPick_step _ 0 _ _ rfl]
    rfl

private theorem addrNatLookup_eq_descendRem (t : AddrNatTrie) (k : Addr64) :
    addrNatLookup t k = addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) 6 t) k := by
  cases t with
  | empty => rfl
  | leaf _ _ => rfl
  | bucket _ => rfl
  | branch _ _ _ _ =>
    unfold addrNatLookup
    rw [addrNatLookupAux_eq_descendRem]

private theorem addrNatSplitLeaf_self (k ek : Addr64) (v ev : Nat) :
    ∀ (rem : Nat),
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem
        (addrNatSplitLeaf (mkRadixKey k) (mkRadixKey ek) v ev (.leaf k v) (.leaf ek ev) rem)) k = v
  | 0 => by
    simp only [addrNatSplitLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf, addrNatBucketLookup,
      addr64Eq_refl]
  | rem + 1 => by
    unfold addrNatSplitLeaf; dsimp only
    cases hq : radixKeyQuadAtRem (mkRadixKey k) rem <;>
      cases heq : radixKeyQuadAtRem (mkRadixKey ek) rem <;>
      simp only [addrNatDescendRem, hq]
    all_goals
      first
      | exact addrNatSplitLeaf_self k ek v ev rem
      | (rw [addrNatDescendRem_nonBranch _ rem (.leaf k v) trivial];
         simp only [addrNatLookupLeaf, addr64Eq_refl])

private theorem addrNatSplitLeaf_ne {k k' : Addr64} (hne : k ≠ k') (ek : Addr64)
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
         cases hekk : addr64Eq ek k with
         | false => rfl
         | true =>
           have hEq : ek = k := addr64Eq_eq_true hekk
           subst hEq; rw [hq] at heq; cases heq)

private theorem addrNatDescendRem_insertAux_self (k : Addr64) (v : Nat) :
    ∀ (rem : Nat) (t : AddrNatTrie),
      AddrTrieDepthLe rem t →
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem
        (addrNatInsertAux (mkRadixKey k) v rem t)) k = v
  | 0, .empty, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf,
      addr64Eq_refl]
  | 0, .leaf ek ev, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem]
    cases h1 : addr64Eq ek k with
    | true => simp only [addrNatLookupLeaf, h1]
    | false => simp only [addrNatLookupLeaf, addrNatBucketLookup, addr64Eq_refl]
  | 0, .bucket es, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf]
    exact addrNatBucketLookup_insert_self k v es
  | 0, .branch _ _ _ _, h => False.elim h
  | rem + 1, .empty, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    rw [addrNatDescendRem_nonBranch _ (rem + 1) (.leaf k v) trivial]
    simp only [addrNatLookupLeaf, addr64Eq_refl]
  | rem + 1, .leaf ek ev, _ => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey]
    cases h1 : addr64Eq ek k with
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

private theorem addrNatDescendRem_insertAux_ne {k k' : Addr64} (hne : k ≠ k') (v : Nat) :
    ∀ (rem : Nat) (t : AddrNatTrie),
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem
        (addrNatInsertAux (mkRadixKey k') v rem t)) k =
      addrNatLookupLeaf (addrNatDescendRem (mkRadixKey k) rem t) k
  | 0, .empty => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem, addrNatLookupLeaf]
    rw [digestWordsEq_false_of_ne hne.symm]
  | 0, .leaf ek ev => by
    simp only [addrNatInsertAux, addrNatInsertLeaf, mkRadixKey, addrNatDescendRem]
    cases h1 : addr64Eq ek k' with
    | true =>
      have hek : ek = k' := addr64Eq_eq_true h1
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
    cases h1 : addr64Eq ek k' with
    | true =>
      have hek : ek = k' := addr64Eq_eq_true h1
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

private theorem addrSetContains_insert_self {t : AddrNatTrie} (hd : AddrTrieDepthLe 6 t)
    (k : Addr64) :
    addrSetContains (addrSetInsert t k) k = true := by
  unfold addrSetContains addrSetInsert addrNatInsert
  cases t with
  | empty => dsimp only; unfold addrNatLookup addrNatLookupLeaf; dsimp only; rw [addr64Eq_refl]; rfl
  | leaf ek ev =>
    rw [addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_self k 1 6 (.leaf ek ev) hd]
    rfl
  | branch c0 c1 c2 c3 =>
    rw [addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_self k 1 6 (.branch c0 c1 c2 c3) hd]
    rfl
  | bucket es =>
    rw [addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_self k 1 6 (.bucket es) hd]
    rfl

private theorem addrSetContains_insert_ne (t : AddrNatTrie) {k k' : Addr64} (hne : k ≠ k') :
    addrSetContains (addrSetInsert t k') k = addrSetContains t k := by
  unfold addrSetContains addrSetInsert addrNatInsert
  cases t with
  | empty =>
    dsimp only; unfold addrNatLookup addrNatLookupLeaf; dsimp only
    rw [digestWordsEq_false_of_ne hne.symm]
  | leaf ek ev =>
    rw [addrNatLookup_eq_descendRem, addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_ne hne 1 6 (.leaf ek ev)]
  | branch c0 c1 c2 c3 =>
    rw [addrNatLookup_eq_descendRem, addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_ne hne 1 6 (.branch c0 c1 c2 c3)]
  | bucket es =>
    rw [addrNatLookup_eq_descendRem, addrNatLookup_eq_descendRem]
    rw [addrNatDescendRem_insertAux_ne hne 1 6 (.bucket es)]

private theorem addrSetContains_insert_mono {t : AddrNatTrie} (hd : AddrTrieDepthLe 6 t)
    {k k' : Addr64} (h : addrSetContains t k = true) :
    addrSetContains (addrSetInsert t k') k = true := by
  by_cases heq : k = k'
  · subst heq; exact addrSetContains_insert_self hd k
  · rw [addrSetContains_insert_ne t heq]; exact h

namespace Internal
theorem addrSetContains_insert_mem {t : AddrNatTrie} {k k' : Addr64}
    (h : addrSetContains (addrSetInsert t k') k = true) :
    k = k' ∨ addrSetContains t k = true := by
  by_cases heq : k = k'
  · exact Or.inl heq
  · rw [addrSetContains_insert_ne t heq] at h
    exact Or.inr h
end Internal
open Internal

private theorem parseRoleEvItems_evSet_spec :
    ∀ (n : Nat) (evSet : AddrNatTrie) (s : ByteList),
      AddrTrieDepthLe 6 evSet →
      (parseRoleEvItems evSet n s).ok = true →
      AddrTrieDepthLe 6 (parseRoleEvItems evSet n s).evSet ∧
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
        cases hAOk : (parseAddr64 (parseU8 s).rest).ok with
        | false => rw [hAOk] at hok; cases hok
        | true =>
          rw [hAOk] at hok; dsimp only at hok ⊢
          cases hRestOk : (parseRoleEvItems (addrSetInsert evSet (parseAddr64 (parseU8 s).rest).addr) n
              (parseAddr64 (parseU8 s).rest).rest).ok with
          | false => rw [hRestOk] at hok; cases hok
          | true =>
            rw [hRestOk] at hok; dsimp only at hok ⊢
            have hd1 : AddrTrieDepthLe 6 (addrSetInsert evSet (parseAddr64 (parseU8 s).rest).addr) :=
              addrSetInsert_depthLe hd (parseAddr64 (parseU8 s).rest).addr
            obtain ⟨hd', heq⟩ := parseRoleEvItems_evSet_spec n
              (addrSetInsert evSet (parseAddr64 (parseU8 s).rest).addr)
              (parseAddr64 (parseU8 s).rest).rest hd1 hRestOk
            refine ⟨hd', fun addr => ?_⟩
            rw [heq addr]
            dsimp only [evItemsContainAddr]
            cases hdeq : addr64Eq addr (parseAddr64 (parseU8 s).rest).addr with
            | true =>
              have hEqA : addr = (parseAddr64 (parseU8 s).rest).addr := addr64Eq_eq_true hdeq
              rw [hEqA]
              simp [addrSetContains_insert_self hd]
            | false =>
              have hNeA : addr ≠ (parseAddr64 (parseU8 s).rest).addr := fun h => by
                rw [h, addr64Eq_refl] at hdeq; cases hdeq
              simp [addrSetContains_insert_ne evSet hNeA]
      · rw [hTagV] at hok; cases hok

private theorem parseRoleEvEntries_evSet_spec :
    ∀ (n : Nat) (evSet : AddrNatTrie) (s : ByteList),
      AddrTrieDepthLe 6 evSet →
      (parseRoleEvEntries evSet n s).ok = true →
      AddrTrieDepthLe 6 (parseRoleEvEntries evSet n s).evSet ∧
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
    (hp : parseWRoleTableExact raw = some rt) (addr : Addr64) :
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
def ConstTrieAuthPred (s : Store) (P : Addr64 → Prop) (consts : ConstTrie) : Prop :=
  ∀ addr lc, constTrieLookup consts addr = some lc →
    ∃ raw pc, s.readConst addr = some raw ∧ lc.c = pc.c ∧
      (parseWConstantWithRefs raw = some pc ∨
        (P addr ∧ parseWConstantAssumedWithRefs raw = some pc))

/-- Unconditional `ConstTrie` authentication provenance across all collector modes (`A3`). -/
abbrev ConstTrieAuthBoth (s : Store) (consts : ConstTrie) : Prop :=
  ConstTrieAuthPred s (fun _ => True) consts

theorem ConstTrieAuthPred.weaken {s : Store} {P Q : Addr64 → Prop} {consts : ConstTrie}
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

private theorem constTrieAuthPred_recordLoadedConst {s : Store} {P : Addr64 → Prop}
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
    (hd : ConstTrieDepthLe 6 st.consts) :
    ConstTrieDepthLe 6 (recordLoadedConst lc st).consts := by
  unfold recordLoadedConst
  cases constTrieLookup st.consts lc.addr with
  | some _ => exact hd
  | none => exact constTrieInsert_depthLe hd lc.addr lc

private theorem recordLoadedConst_lookup_mono (lc : LoadedConst) {st : LoadedEnv}
    {a : Addr64} (h : (constTrieLookup st.consts a).isSome = true) :
    (constTrieLookup (recordLoadedConst lc st).consts a).isSome = true := by
  unfold recordLoadedConst
  cases hcur : constTrieLookup st.consts lc.addr with
  | some _ => exact h
  | none =>
    have hne : a ≠ lc.addr := fun heq => by subst heq; rw [hcur] at h; exact nomatch h
    rw [constTrieLookup_insert_ne st.consts hne lc]
    exact h

private theorem recordLoadedConst_lookup_self (lc : LoadedConst) {st : LoadedEnv}
    (hd : ConstTrieDepthLe 6 st.consts) :
    (constTrieLookup (recordLoadedConst lc st).consts lc.addr).isSome = true := by
  unfold recordLoadedConst
  cases hcur : constTrieLookup st.consts lc.addr with
  | some _ => rw [hcur]; rfl
  | none => rw [constTrieLookup_insert_self hd lc.addr lc]; rfl

namespace Internal
/-- `target` is already loaded in `consts` AND parsed by full `parseWConstantWithRefs`, while
every other entry in `consts` is authenticated by `ConstTrieAuthBoth`. Once established, this
invariant is preserved by EVERY `recordLoadedConst` across ALL collector/promotion loops regardless
of how `asmSet` grows! -/
def TargetPinnedFull (s : Store) (target : Addr64) (consts : ConstTrie) : Prop :=
  ConstTrieAuthPred s (fun a => a ≠ target) consts ∧
  (constTrieLookup consts target).isSome = true
end Internal

private theorem targetPinnedFull_recordLoadedConst {s : Store} {target : Addr64}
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

private theorem targetPinnedFull_not_absent {s : Store} {target : Addr64} {consts : ConstTrie}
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

namespace Internal
theorem mkOwnedSetItems_enter_mem (cs : Bool) {xs : List Addr64} {a : Addr64}
    (h : a ∈ xs) : OwnedSetItem.enter a cs ∈ mkOwnedSetItems cs xs := by
  induction xs with
  | nil => exact nomatch h
  | cons _ rest ih =>
    rcases List.mem_cons.mp h with rfl | hRest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hRest)
end Internal

private theorem listAppendWorkItem_mem (xs ys : List WorkItem) (w : WorkItem) :
    w ∈ listAppendWorkItem xs ys ↔ w ∈ xs ∨ w ∈ ys := by
  induction xs with
  | nil => simp [listAppendWorkItem]
  | cons x rest ih => simp only [listAppendWorkItem, List.mem_cons, ih, or_assoc]

private theorem mkWorkItems_no_exit (enf : Bool) (xs : List Addr64) (a : Addr64) (b : Bool) :
    WorkItem.exit a b ∉ mkWorkItems enf xs := by
  induction xs with
  | nil => intro h; exact nomatch h
  | cons _ rest ih =>
    intro h
    rcases List.mem_cons.mp h with hEq | hRest
    · exact nomatch hEq
    · exact ih hRest

private theorem mkAssumedWorkItems_no_exit (xs : List Addr64) (a : Addr64) (b : Bool) :
    WorkItem.exit a b ∉ mkAssumedWorkItems xs := by
  induction xs with
  | nil => intro h; exact nomatch h
  | cons _ rest ih =>
    intro h
    rcases List.mem_cons.mp h with hEq | hRest
    · exact nomatch hEq
    · exact ih hRest

private theorem mkWorkItems_enter_mem (enf : Bool) {xs : List Addr64} {a : Addr64}
    (h : a ∈ xs) : WorkItem.enter a enf false ∈ mkWorkItems enf xs := by
  induction xs with
  | nil => exact nomatch h
  | cons _ rest ih =>
    rcases List.mem_cons.mp h with rfl | hRest
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hRest)

private theorem listRevAppendDigestWords_mem (xs acc : List Addr64) (a : Addr64) :
    a ∈ listRevAppendAddr64 xs acc ↔ a ∈ xs ∨ a ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [listRevAppendAddr64]
  | cons x rest ih =>
    simp only [listRevAppendAddr64, ih, List.mem_cons]
    tauto

private theorem listReverseDigestWords_mem (xs : List Addr64) (a : Addr64) :
    a ∈ listReverseAddr64 xs ↔ a ∈ xs := by
  unfold listReverseAddr64
  rw [listRevAppendDigestWords_mem]
  simp

private theorem loadOneEvConstStore_authPred {s : Store} {rt : WRoleTable} {addr : Addr64}
    {st : LoadedEnv} {P : Addr64 → Prop}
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

private theorem loadEvProofsStore_authPred {s : Store} {rt : WRoleTable} {P : Addr64 → Prop} :
    ∀ (ps : List Addr64) (st : LoadedEnv),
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

private theorem loadBlockCachedStore_authPred {s : Store} {st : LoadedEnv} {blk : Addr64}
    {P : Addr64 → Prop} {c : WConstant} {st' : LoadedEnv}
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

private theorem loadOneEvConstStore_mono (s : Store) (rt : WRoleTable) (addr : Addr64)
    (st : LoadedEnv) :
    (ConstTrieDepthLe 6 st.consts → ConstTrieDepthLe 6 (loadOneEvConstStore s rt addr st).st.consts) ∧
    (∀ a, (constTrieLookup st.consts a).isSome = true →
      (constTrieLookup (loadOneEvConstStore s rt addr st).st.consts a).isSome = true) := by
  have hrec : ∀ (lc : LoadedConst) (s0 : LoadedEnv),
      (ConstTrieDepthLe 6 s0.consts → ConstTrieDepthLe 6 (recordLoadedConst lc s0).consts) ∧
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
    ∀ (ps : List Addr64) (st : LoadedEnv),
      (ConstTrieDepthLe 6 st.consts → ConstTrieDepthLe 6 (loadEvProofsStore s rt ps st).st.consts) ∧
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

namespace Internal
theorem collectOwnedSetEnvStoreFuel_target {s : Store} {rt : WRoleTable}
    {strictOwned : Bool} {asmSet origOwnedSet : AddrNatTrie} {target : Addr64} :
    ∀ (fuel : Nat) (todo : List OwnedSetItem) (ownedSet : AddrNatTrie) (st : LoadedEnv)
      {ownedOut : AddrNatTrie} {stOut : LoadedEnv},
      ConstTrieAuthPred s (fun a => a ≠ target) st.consts →
      ConstTrieDepthLe 6 st.consts →
      AddrTrieDepthLe 6 ownedSet →
      (addrSetContains asmSet target = false ∨ (constTrieLookup st.consts target).isSome = true) →
      ((constTrieLookup st.consts target).isSome = true ∨
        (addrSetContains asmSet target = false ∧
         (∃ cs, OwnedSetItem.enter target cs ∈ todo) ∧
         (addrSetContains ownedSet target = true → (constTrieLookup st.consts target).isSome = true))) →
      collectOwnedSetEnvStoreFuel s rt strictOwned asmSet origOwnedSet fuel todo ownedSet st =
        some (ownedOut, stOut) →
      TargetPinnedFull s target stOut.consts ∧ ConstTrieDepthLe 6 stOut.consts
  | 0, _, _, _, _, _, _, _, _, _, _, h => nomatch h
  | _ + 1, [], _, _, _, _, hP, hdC, _, _, hTrack, h => by
    cases h
    rcases hTrack with hSome | ⟨_, ⟨_, hMem⟩, _⟩
    · exact ⟨⟨hP, hSome⟩, hdC⟩
    · exact nomatch hMem
  | fuel + 1, item :: todo, ownedSet, st, _, _, hP, hdC, hdO, hCan, hTrack, h => by
    unfold collectOwnedSetEnvStoreFuel at h
    cases item with
    | enter addr checkStrict =>
      dsimp only at h
      split at h
      · exact nomatch h
      · cases hskip : (addrSetContains ownedSet addr || addrSetContains asmSet addr) with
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
                rcases (Bool.or_eq_true _ _).mp hskip with hOwn | hA
                · exact Or.inl (hImp hOwn)
                · rw [hNA] at hA; exact nomatch hA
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
                        ConstTrieDepthLe 6 st1.consts →
                        (constTrieLookup st1.consts addr).isSome = true →
                        (∀ x, (constTrieLookup st.consts x).isSome = true →
                          (constTrieLookup st1.consts x).isSome = true) →
                        let st2 := (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) st1).st
                        ConstTrieAuthPred s (fun a => a ≠ target) st2.consts ∧
                        ConstTrieDepthLe 6 st2.consts ∧
                        (constTrieLookup st2.consts addr).isSome = true ∧
                        (∀ x, (constTrieLookup st.consts x).isSome = true →
                          (constTrieLookup st2.consts x).isSome = true) := by
                      intro st1 hP1 hdC1 hAddr1 hMono1
                      have hEvA := loadEvProofsStore_authPred (s := s) (rt := rt) (evProofAddrsForDivMod rt addr) st1 hP1
                      have hEvM := loadEvProofsStore_mono s rt (evProofAddrsForDivMod rt addr) st1
                      exact ⟨hEvA.1, hEvM.1 hdC1, hEvM.2 addr hAddr1, fun x hx => hEvM.2 x (hMono1 x hx)⟩
                    split at h
                    · exact nomatch h
                    · rcases hMainSelf with ⟨rfl, hSome⟩ | ⟨rfl, cBytes, hrc, hp⟩
                      · dsimp only at h
                        have hSt2 := hStep { st with blobs := blobs' } hP hdC hSome (fun _ => id)
                        obtain ⟨hP2, hdC2, hAddr2, hMono2⟩ := hSt2
                        have hCan2 : addrSetContains asmSet target = false ∨
                            (constTrieLookup (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr)
                              { st with blobs := blobs' }).st.consts target).isSome = true :=
                          hCan.imp_right (hMono2 target)
                        refine collectOwnedSetEnvStoreFuel_target fuel _ (addrSetInsert ownedSet addr) _
                          hP2 hdC2 (addrSetInsert_depthLe hdO addr) hCan2 ?_ h
                        by_cases hat : target = addr
                        · subst hat; exact Or.inl hAddr2
                        · rcases hTrack with hSome' | ⟨hNA, ⟨cs, hMem⟩, hImp⟩
                          · exact Or.inl (hMono2 target hSome')
                          · rcases List.mem_cons.mp hMem with hEq | hRest
                            · injection hEq with ha _; exact absurd ha hat
                            · refine Or.inr ⟨hNA, ⟨cs, ?_⟩, fun ho => ?_⟩
                              · rw [listAppendOwnedSetItem_mem]; right
                                rw [listAppendOwnedSetItem_mem]; right
                                rw [listAppendOwnedSetItem_mem]; right
                                rw [listAppendOwnedSetItem_mem]; right
                                exact hRest
                              · rw [addrSetContains_insert_ne ownedSet hat] at ho
                                exact hMono2 target (hImp ho)
                      · dsimp only at h
                        let lc1 : LoadedConst :=
                          { addr := addr, c := pc.c, hintTag := constHintTagStore s addr pc.c.info,
                            usedRefs := match pc.refsExact with | true => pc.usedRefs | false => usedRefIdxsOfWConst pc.c,
                            refsExact := true }
                        let st1 := recordLoadedConst lc1 { st with blobs := blobs' }
                        have hP1 : ConstTrieAuthPred s (fun a => a ≠ target) st1.consts :=
                          constTrieAuthPred_recordLoadedConst (lc := lc1) (st := { st with blobs := blobs' })
                            hP ⟨cBytes, pc, hrc, rfl, Or.inl hp⟩
                        have hSt2 := hStep st1 hP1 (recordLoadedConst_depthLe lc1 hdC)
                          (recordLoadedConst_lookup_self lc1 hdC)
                          (fun _ hx => recordLoadedConst_lookup_mono lc1 (st := { st with blobs := blobs' }) hx)
                        obtain ⟨hP2, hdC2, hAddr2, hMono2⟩ := hSt2
                        have hCan2 : addrSetContains asmSet target = false ∨
                            (constTrieLookup (loadEvProofsStore s rt (evProofAddrsForDivMod rt addr) st1).st.consts target).isSome = true :=
                          hCan.imp_right (hMono2 target)
                        refine collectOwnedSetEnvStoreFuel_target fuel _ (addrSetInsert ownedSet addr) _
                          hP2 hdC2 (addrSetInsert_depthLe hdO addr) hCan2 ?_ h
                        by_cases hat : target = addr
                        · subst hat; exact Or.inl hAddr2
                        · rcases hTrack with hSome' | ⟨hNA, ⟨cs, hMem⟩, hImp⟩
                          · exact Or.inl (hMono2 target hSome')
                          · rcases List.mem_cons.mp hMem with hEq | hRest
                            · injection hEq with ha _; exact absurd ha hat
                            · refine Or.inr ⟨hNA, ⟨cs, ?_⟩, fun ho => ?_⟩
                              · rw [listAppendOwnedSetItem_mem]; right
                                rw [listAppendOwnedSetItem_mem]; right
                                rw [listAppendOwnedSetItem_mem]; right
                                rw [listAppendOwnedSetItem_mem]; right
                                exact hRest
                              · rw [addrSetContains_insert_ne ownedSet hat] at ho
                                exact hMono2 target (hImp ho)
end Internal

private theorem cacheAssumedSelf_authPred {s : Store} {P : Addr64 → Prop}
    {ac : Bool} {addr : Addr64} {c : WConstant} {st : LoadedEnv}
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

private theorem finishAssumedRefsStore_invs {s : Store} {rt : WRoleTable} {P : Addr64 → Prop}
    {addr : Addr64} {c : WConstant} {ac : Bool} {refInfo : WConstRefs}
    {refs ownerDeps : List Addr64} {st : LoadedEnv} {todo : List WorkItem}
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

private theorem collectAssumedNodeStore_invs {s : Store} {rt : WRoleTable} {ownedSet : AddrNatTrie}
    {P : Addr64 → Prop} {addr : Addr64} {pc : ParsedWConst} {ac : Bool}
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
    have hEnterExit : ∀ (bAddr : Addr64),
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
    have hAsmExit : ∀ (ds : List Addr64),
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
                        (refs := blkC.refs) (ownerDeps := [blk]) (st := st0) (todo := todo)
                        (usedShare := some (collectWRecFollowShare (buildRawWExprTree blkC.sharing)
                          { refs := emptyWConstRefs, visitedShare := .empty } r).visitedShare) hP0 hSelf
                      exact ⟨hf.1, hf.2.1.trans ho0, hf.2.2.1.trans hos0,
                        hf.2.2.2.1.trans ha0, hf.2.2.2.2 hok⟩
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
        cases hown : addrSetContains ownedSet blk with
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
                            cases h4 : resolveRecurSiblingAddrs b2m16PureAddr64 blk idx ms _ with
                            | none => rw [h4] at hok; exact nomatch hok
                            | some recurDeps =>
                              rw [h4] at hok; dsimp only at hok ⊢
                              have hNext : ∀ (implDeps : List Addr64),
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
          cases hbk : basisKindOfKey? (keyOfAddr rt (mutMemberProjAddr b2m16PureAddr64 addr firstPos (.indc firstInd))) with
          | some bk =>
            rw [hbk] at hok; dsimp only at hok ⊢
            cases hcb : isCanonicalBasisMutsBlock rt b2m16PureAddr64 bk addr pc.c ms with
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
            have hf := finishAssumedRefsStore_invs (s := s) (rt := rt) (addr := addr) (c := pc.c)
              (ac := ac) (refInfo := (collectWIndMutsOnlyRefs (buildRawWExprTree pc.c.sharing)
                { refs := emptyWConstRefs, visitedShare := .empty } ms).refs)
              (refs := pc.c.refs) (ownerDeps := []) (todo := todo)
              (usedShare := some (collectWIndMutsOnlyRefs (buildRawWExprTree pc.c.sharing)
                { refs := emptyWConstRefs, visitedShare := .empty } ms).visitedShare) hP hSelf
            exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2 hok⟩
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
    {asmSet ownedSet : AddrNatTrie} {P : Addr64 → Prop} {addr : Addr64}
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
          have hWrap : ∀ (implDeps childDeps : List Addr64) (tailTodo : List WorkItem),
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
              refine ⟨hEv.1, hEv.2.1, hEv.2.2.1, hEv.2.2.2,
                hWrap _ _ _ List.mem_cons_self (fun w hw => List.mem_cons_of_mem _ hw) (fun a b hm => ?_)⟩
              rcases List.mem_cons.mp hm with hEq | hT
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
                  hWrap _ _ _ List.mem_cons_self (fun w hw => List.mem_cons_of_mem _ hw) (fun a b hm => ?_)⟩
                rcases List.mem_cons.mp hm with hEq | hT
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
                  hWrap _ _ _ List.mem_cons_self (fun w hw => List.mem_cons_of_mem _ hw) (fun a b hm => ?_)⟩
                rcases List.mem_cons.mp hm with hEq | hT
                · injection hEq with ha hb; exact Or.inl ⟨ha, hb⟩
                · exact Or.inr hT

/-- Exit-uniqueness invariant for a single target in `collectStoreFuel`. -/
private def TargetExitInv (target : Addr64) (todo : List WorkItem) (visiting : AddrNatTrie) : Prop :=
  (∀ b, WorkItem.exit target b ∈ todo → addrSetContains visiting target = true) ∧
  ¬ (WorkItem.exit target false ∈ todo ∧ WorkItem.exit target true ∈ todo)

/-- Either `target` is full-parsed (`parseWConstantWithRefs`) in `st.consts`, OR `target` is
already marked assumed, OR `.exit target true` is queued while `target` is not yet in `orderSet`. -/
private def TargetFullOrAssumed (s : Store) (target : Addr64)
    (todo : List WorkItem) (st : LoadedEnv) : Prop :=
  ConstTrieAuthPred s (fun a => a ≠ target) st.consts ∨
  addrSetContains st.assumedSet target = true ∨
  (WorkItem.exit target true ∈ todo ∧ addrSetContains st.orderSet target = false)

/-- Order-tracking invariant proving `target ∈ stFinal.order` whenever `s.absent target = false`. -/
private def TargetOrderTracked (target : Addr64) (todo : List WorkItem)
    (visiting : AddrNatTrie) (st : LoadedEnv) : Prop :=
  (target ∈ st.order ∨ (∃ e f, WorkItem.enter target e f ∈ todo) ∨ (∃ b, WorkItem.exit target b ∈ todo)) ∧
  (addrSetContains st.orderSet target = true → target ∈ st.order) ∧
  (addrSetContains visiting target = true → target ∈ st.order ∨ ∃ b, WorkItem.exit target b ∈ todo)

private theorem collectStoreFuel_both_invs {s : Store} {rt : WRoleTable}
    {useAssumed strictOwned : Bool} {asmSet ownedSet : AddrNatTrie} {target : Addr64} :
    ∀ (fuel : Nat) (todo : List WorkItem) (visiting : AddrNatTrie) (st st' : LoadedEnv),
      ConstTrieAuthBoth s st.consts →
      AddrTrieDepthLe 6 visiting →
      AddrTrieDepthLe 6 st.orderSet →
      AddrTrieDepthLe 6 st.assumedSet →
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
        have hdA' : AddrTrieDepthLe 6 assumed' := by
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
              have hdV' : AddrTrieDepthLe 6 visiting' := addrSetInsert_depthLe hdV addr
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
                                  rw [hA0] at hIsAsm
                                  exact nomatch hIsAsm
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

namespace Internal
theorem collectStoreFuel_from_empty_selfContained {s : Store} {rt : WRoleTable}
    {strictOwned : Bool} {asmSet ownedSet : AddrNatTrie} {roots : List Addr64} {fuel : Nat}
    {st' : LoadedEnv}
    (hNe : roots ≠ [])
    (hCol : collectStoreFuel s rt false strictOwned asmSet ownedSet fuel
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
end Internal

namespace Internal
theorem collectStoreFuel_from_pinned {s : Store} {rt : WRoleTable}
    {useAssumed strictOwned : Bool} {asmSet ownedSet : AddrNatTrie}
    {roots : List Addr64} {fuel : Nat}
    {consts0 : ConstTrie} {blobs0 : BlobTrie} {recs0 : RecsTrie}
    {st' : LoadedEnv}
    (hNe : roots ≠ [])
    (hPin : ∀ target ∈ roots, TargetPinnedFull s target consts0)
    (hCol : collectStoreFuel s rt useAssumed strictOwned asmSet ownedSet fuel
      (mkWorkItems strictOwned roots) .empty
      { (default : LoadedEnv) with consts := consts0, blobs := blobs0, recsByMajor := recs0 } =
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
      { (default : LoadedEnv) with consts := consts0, blobs := blobs0, recsByMajor := recs0 }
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
end Internal

namespace Internal
theorem anyDigestInSet_false_iff (set : AddrNatTrie) (xs : List Addr64) :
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
end Internal


end IxCCAiur.IxVM.PartitionGlue
