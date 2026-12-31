import IxCCAiur.Compression.Oracle.Wb.AcceptG
import IxCCAiur.Compression.Oracle.Wb.StructG
import IxCCAiur.Compression.Oracle.Wb.EntryBuffersG
import IxCCAiur.Compression.Oracle.Wb.CoreSpecG
import IxCCAiur.Compression.WireBridge.FixedChild
import IxCCAiur.Compression.WireBridge.AggrChildPolicy
import Ix.Cert.Aggr.MultiStarkAggrPcd
import Ix.Cert.Aggr.KeyCanonical
import Ix.Cert.ProgramBridge.MultiStarkPrograms

/-! # Oracle-Parametric `FixedChild` Domain, Policy, Entry, and Weak-to-Strong Bridge

Lifts every `.v6Batch`-oracle-touching declaration across `WireBridge.FixedChild*`,
`WireBridge.ChildPolicy`, `WireBridge.AggrChildPolicy`, and the `Refine`-free domain/gate
layer of `Refine.Aggr.FixedChildBridge` to an arbitrary keyed byte-level oracle
`G : CompressWrapPureG.ByteOracleFn`, staying strictly inside `IxCCAiurCompression`
(no `Refine.*` or `IxCCAiur.CompiledSourceLink` imports).

## Structure

1. **Weak-to-strong quotient-domain and log-degree upgrades** (`verifyBatchBytesPinnedWeakOf`,
   `shapeOkWith_strong_of_domain`, `verifyBatchPinnedWithOf_mono`,
   `verifyBatchPinnedWithOf_strong_of_domain`, `pinnedBatchCheckOf_strong_of_weak_domain`,
   `verifyBytesPinnedOf_strong_of_weak_domain`, `verifyBytesPinnedOf_strong_of_weak_log23`,
   `verifyBatchBytesPinnedQOf_strong_of_weak_domain`, `verifyBatchBytesPinnedOf_of_weak_domain`,
   `verifyBatchBytesPinnedOf_of_weak_log23`, and `shardCoreBQG` / `restDerivedAtBQG` /
   `restDerivedBQG` with `restDerivedBQG_strong_of_domain` and `restDerivedBQG_strong_of_log23`).
2. **Verifier gates for arbitrary `G`** (`familyGate_of_pinnedOf`, `familyGateWeak_of_weakOf`,
   `entryCheckG_of_bound_weakOf`, `RecursiveChildGatesG`, `LeafChildGatesG`,
   `recursiveChildGatesG_of_weak`, `recursiveChildGatesG_of_childAcceptedG`,
   `leafChildGatesG_of_weak`), mirroring `Refine.Aggr.FixedChildBridge` with
   definitionally matching claim-binding and collision predicates.
3. **Child and aggregator policy** (`MirrorAcceptsG`, `batchPolicyOk_of_mirrorAcceptsG`,
   `AggrMirrorRefinesG`, `AggrChildBytesRefinesG`, `aggrMirrorRefinesG_of_childBytesG`,
   `keyDigest_of_childBytesG`).
4. **Fixed-child common batch run** (`challengeG`, `initialG`, `totalG`, `RunG`,
   `RunG.decoded`, `RunG.covered`, `ShardTransferG`, `RunG.core`, `RunG.pow`, `RunG.logHeight`).
5. **Fixed-child runnable checks and input layout** (`inputLayoutOk_of_shardG`,
   `MirrorPcsShardG`, `MirrorRunnableAtQG`, `MirrorInputShardG`, `MirrorRunnableFullAtQG`,
   `mirrorRunnableFullAtQG_of_fixed`).
6. **Fixed-child weak shard checks** (`zetaOk_of_verifyShardG`,
   `shapeOkWeak_of_verifyShardG`, `shardMirrorShapeOk_of_verifyShardG`, `RunG.weakRest`),
   proved unconditionally by reusing the hash-free private helpers of `WireBridge.ChildWeak`.
7. **Fixed-child shard obligations, policy, and entry** (`pins_fixedActive_of_fixedG`,
   `ShardTensorOkG`, `FixedChildPcsBridge`, `FixedChildPcsRunBridge`,
   `shardObligations_of_fixedG`, `shardObligations_of_fixedG_of_pcsRun`, `RunG.pinned`,
   `RunG.pinned_of_pcsRun`, `checkEntryG`, `checkEntryG_iff`, `checkEntryG_spec`, negative
   controls, `acceptsG`, `runG_of_acceptsG`, `pinnedWeak_of_acceptsG`, `pinned_of_domainG`,
   `pinned_of_log23G`).

## Reused oracle-free modules and remaining seam

`WireBridge.FixedChildRows` is `.v6Batch`-oracle-free (its `fixedWeightsCoverBytes` uses only
unkeyed `Address.blake3Pure` on the raw key bytes, which remains concrete alongside
`readSystem` and `packDigest (blake3HashBytes _)` in `CompressWrapPureG`). Likewise
`shardQuotientDomainOk`, `batchQuotientDomainOk`, `batchQuotientDomainOk_of_logCap`,
`WireBridge.FixedChild.{sys,proof,claims,keyChecks,tableFor,checkKey,checkKey_spec,TableChecks}`,
and the key-family lemmas of `WireBridge.ChildPolicy` are reused directly.

The single unlifted hypothesis remaining in `shardObligations_of_fixedG`, `RunG.pinned`, and
`pinned{Weak,_of_domain,_of_log23}_of_acceptsG` is the per-shard PCS-tail bridge
(`FixedChildPcsBridge`, or `FixedChildPcsRunBridge` targeting `AcceptG.PcsRunOf G`), corresponding
to `WireBridge.pcs_of_mirror_tail` / `WireBridge.pcsTail_of_shard`. All declarations use explicit
binders (no section `variable`s).
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace WireBridgeG.FixedChild

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8 claimFp8 batchClaimsFp)
open Ix.Cert.ProgramBridge (ClaimsForOf tupleWords claimFpOf digestPair claimFpOf_digestPair)
open Ix.Cert.Aggr (ixAggrEntry)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.MultiStarkAggrPcd (familyGateWeak familyGateWeak_eq_true_iff)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open WireBridge
open WireBridge.FixedChild (sys proof claims keyChecks tableFor checkKey checkKey_spec TableChecks)

open private WireBridge.cw_readBatchProof_bytesOk WireBridge.cw_keyOk_params
  WireBridge.cw_ite_one_nat WireBridge.cw_oodLoop_lengths WireBridge.cw_oodLoop_zeta_pow
  WireBridge.cw_oodLoop_openedWidths WireBridge.cw_oodLoop_shapeAt
  WireBridge.cw_openedRoundLen_eq' WireBridge.cw_rankedCount_eq_filter_isSome
  WireBridge.cw_toPinnedSystem_prepCommit_isNone WireBridge.cw_toPinnedSystem_maxLogDegree
  WireBridge.cw_mem_zipIdx_spec WireBridge.cw_natInList_of_mem'
  WireBridge.cw_prepRows_extRel_ranked WireBridge.cw_rowsOk_of_extListListRel_two
  WireBridge.CwOpened3Widths WireBridge.cw_appendPinRows_opened3Widths
  WireBridge.cw_queryLoop_rowWidths WireBridge.cw_bitListListLen_dropIndexBits'
  WireBridge.cw_queryLoop_siblingsBinary WireBridge.cw_openedRoundToList_extractStepSibs
  WireBridge.cw_stepsBinaryOk_of_forall WireBridge.cw_queryLoop_logGmax_mem
  WireBridge.cw_pinningPointOk_of_pinnedOpenings
  from IxCCAiur.Compression.WireBridge.ChildWeak

open private WireBridgeG.pcs_of_checksG
  from IxCCAiur.Compression.Oracle.Wb.AcceptG

/-! ## Section 1: Weak-to-strong quotient-domain and log-degree upgrades -/

/-- Oracle-parameterized `Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak`:
`WireBridgeG.verifyBatchBytesPinnedQOf` at `fun _ => 0` and the proof's own messages. -/
def verifyBatchBytesPinnedWeakOf (G : ByteOracleFn)
    (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  verifyBatchBytesPinnedQOf (fun _ => 0) G vkBytes claimsBytes
    (proofMessagesBytes proofBytes) proofBytes

theorem verifyBatchBytesPinnedWeakOf_keyedDigest
    (vkBytes claimsBytes proofBytes : ByteArray) :
    verifyBatchBytesPinnedWeakOf Encoding.keyedDigest vkBytes claimsBytes proofBytes =
      verifyBatchBytesPinnedWeak vkBytes claimsBytes proofBytes :=
  verifyBatchBytesPinnedQOf_keyedDigest (fun _ => 0) vkBytes claimsBytes
    (proofMessagesBytes proofBytes) proofBytes

theorem verifyBatchBytesPinnedWeakOf_to_profile {G : ByteOracleFn}
    {vkBytes claimsBytes proofBytes : ByteArray} {k : Key}
    (hk : decodeKey vkBytes = some k)
    (h : verifyBatchBytesPinnedWeakOf G vkBytes claimsBytes proofBytes = true) :
    (aiurProfile k).verifyBytesPinnedWeakOf G vkBytes claimsBytes
      (proofMessagesBytes proofBytes) proofBytes = true :=
  verifyBatchBytesPinnedQOf_to_profile hk h

theorem verifyBatchBytesPinnedWeakOf_to_batchPolicy {G : ByteOracleFn}
    {vkBytes claimsBytes proofBytes : ByteArray} {k : Key}
    (hk : decodeKey vkBytes = some k)
    (h : verifyBatchBytesPinnedWeakOf G vkBytes claimsBytes proofBytes = true) :
    batchPolicyOk k (proofMessagesBytes proofBytes) proofBytes = true := by
  unfold verifyBatchBytesPinnedWeakOf verifyBatchBytesPinnedQOf at h
  simp only [hk, Bool.and_eq_true] at h
  exact h.1.2

theorem verifyBatchBytesPinnedWeakOf_to_pinnedBatchCheck {G : ByteOracleFn}
    {vkBytes claimsBytes proofBytes : ByteArray} {k : Key} {S : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some k) (hS : k.toPinnedSystem = some S)
    (h : verifyBatchBytesPinnedWeakOf G vkBytes claimsBytes proofBytes = true) :
    (aiurProfile k).pinnedBatchCheckWeakOf k S G (pinnedBatchOf proofBytes) = true := by
  have hv := verifyBatchBytesPinnedWeakOf_to_profile hk h
  obtain ⟨-, -, k', S', -, -, pb, hk', hS', -, -, -, hb, -, hchk, -, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hv
  cases Option.some.inj (hk'.symm.trans hk)
  cases Option.some.inj (hS'.symm.trans hS)
  simpa [pinnedBatchOf, hb] using hchk

theorem verifyBatchBytesPinnedOf_to_pinnedBatchCheck {G : ByteOracleFn}
    {vkBytes claimsBytes proofBytes : ByteArray} {k : Key} {S : System Goldilocks Digest}
    (hk : decodeKey vkBytes = some k) (hS : k.toPinnedSystem = some S)
    (h : verifyBatchBytesPinnedOf G vkBytes claimsBytes proofBytes = true) :
    (aiurProfile k).pinnedBatchCheckOf k S G (pinnedBatchOf proofBytes) = true := by
  have hv := verifyBatchBytesPinnedOf_to_profile hk h
  obtain ⟨-, -, k', S', -, -, pb, hk', hS', -, -, -, hb, -, hchk, -, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := quotientLog) hv
  cases Option.some.inj (hk'.symm.trans hk)
  cases Option.some.inj (hS'.symm.trans hS)
  simp only [pinnedBatchOf, hb]
  exact hchk

/-- Upgrade `shapeOkWith (fun _ => 0)` to `shapeOkWith quotientLog` using
`WireBridge.shardQuotientDomainOk`. -/
theorem shapeOkWith_strong_of_domain {S : System Goldilocks Digest} {P : Wire.ShardProof}
    (hweak : shapeOkWith (fun _ => 0) S P = true)
    (hdom : shardQuotientDomainOk S P = true) :
    shapeOkWith quotientLog S P = true := by
  simp only [shapeOkWith, shardQuotientDomainOk, Bool.and_eq_true, List.all_eq_true]
    at hweak hdom ⊢
  refine ⟨hweak.1, fun x hx => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨ht, -⟩, hp⟩, hs1⟩, hs2⟩, hpr⟩, hq⟩ := hweak.2 x hx
  exact ⟨⟨⟨⟨⟨⟨ht, hdom x hx⟩, hp⟩, hs1⟩, hs2⟩, hpr⟩, hq⟩

/-- Pointwise monotonicity of `ByteOracle.verifyBatchPinnedOfWith` in `qlog` (smaller bound
accepts more batches), for every arity, domain separator, and oracle `G`. -/
theorem verifyBatchPinnedWithOf_mono {qlog qlog' : Circuit Goldilocks → Nat}
    (hq : ∀ c, qlog' c ≤ qlog c) {multiArity : Bool} {sep : DomainSep} {G : ByteOracleFn}
    {init : Cryptix.CertiFRI.P3.ChallengerState} {S : System Goldilocks Digest} {pb : PinnedBatch}
    (h : verifyBatchPinnedOfWith qlog multiArity sep G init S pb = true) :
    verifyBatchPinnedOfWith qlog' multiArity sep G init S pb = true := by
  unfold verifyBatchPinnedOfWith Stark.verifyBatchPinnedWith at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨h.1, ⟨⟨h.2.1.1, fun x hx => ?_⟩, h.2.2⟩⟩
  have hsh := h.2.1.2 x hx
  unfold shardOkPinnedWith at hsh ⊢
  simp only [Bool.and_eq_true] at hsh ⊢
  refine ⟨⟨⟨⟨?_, hsh.1.1.1.2⟩, hsh.1.1.2⟩, hsh.1.2⟩, hsh.2⟩
  have hs := hsh.1.1.1.1
  simp only [shapeOkWith, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs ⊢
  refine ⟨hs.1, fun y hy => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨ht, hdom⟩, hp⟩, hs1⟩, hs2⟩, hpr⟩, hqt⟩ := hs.2 y hy
  exact ⟨⟨⟨⟨⟨⟨ht, Nat.le_trans (Nat.add_le_add_left (hq _) _) hdom⟩, hp⟩, hs1⟩, hs2⟩, hpr⟩, hqt⟩

/-- Upgrade `verifyBatchPinnedOfWith (fun _ => 0)` to `verifyBatchPinnedOfWith quotientLog`
when every shard satisfies `shardQuotientDomainOk S`, for arbitrary arity, domain separator,
and oracle `G`. -/
theorem verifyBatchPinnedWithOf_strong_of_domain {multiArity : Bool} {sep : DomainSep}
    {G : ByteOracleFn} {init : Cryptix.CertiFRI.P3.ChallengerState} {S : System Goldilocks Digest}
    {pb : PinnedBatch}
    (hweak : verifyBatchPinnedOfWith (fun _ => 0) multiArity sep G init S pb = true)
    (hdom : pb.batch.proofs.all (shardQuotientDomainOk S) = true) :
    verifyBatchPinnedOfWith quotientLog multiArity sep G init S pb = true := by
  have hall : ∀ p ∈ pb.batch.proofs.toList, shardQuotientDomainOk S p = true :=
    fun p hp => Array.all_eq_true'.mp hdom p (Array.mem_toList_iff.mp hp)
  unfold verifyBatchPinnedOfWith Stark.verifyBatchPinnedWith at hweak ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hweak ⊢
  refine ⟨hweak.1, ⟨⟨hweak.2.1.1, fun x hx => ?_⟩, hweak.2.2⟩⟩
  have hsh := hweak.2.1.2 x hx
  unfold shardOkPinnedWith at hsh ⊢
  simp only [Bool.and_eq_true] at hsh ⊢
  have hmem : x.1.2 ∈ pb.batch.proofs.toList := by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    simp only [List.getElem_zipIdx, List.getElem_zip]
    exact List.getElem_mem _
  exact ⟨⟨⟨⟨shapeOkWith_strong_of_domain hsh.1.1.1.1 (hall _ hmem), hsh.1.1.1.2⟩,
    hsh.1.1.2⟩, hsh.1.2⟩, hsh.2⟩

/-- Upgrade `Profile.pinnedBatchCheckWeakOf` to `Profile.pinnedBatchCheckOf` under
`shardQuotientDomainOk`, for arbitrary oracle `G`. -/
theorem pinnedBatchCheckOf_strong_of_weak_domain {P : Profile} {k : Key}
    {S : System Goldilocks Digest} {G : ByteOracleFn} {pb : PinnedBatch}
    (hweak : P.pinnedBatchCheckWeakOf k S G pb = true)
    (hdom : pb.batch.proofs.all (shardQuotientDomainOk S) = true) :
    P.pinnedBatchCheckOf k S G pb = true := by
  simp only [Profile.pinnedBatchCheckWeakOf, Profile.pinnedBatchCheckOfWith,
    Profile.pinnedBatchCheckOf, Bool.and_eq_true] at hweak ⊢
  exact ⟨hweak.1, verifyBatchPinnedWithOf_strong_of_domain hweak.2 hdom⟩

/-- Upgrade `Profile.verifyBytesPinnedWeakOf` to `Profile.verifyBytesPinnedOf` under
`batchQuotientDomainOk`, for arbitrary oracle `G`. -/
theorem verifyBytesPinnedOf_strong_of_weak_domain {P : Profile} {G : ByteOracleFn}
    {vk cb mb pb : ByteArray} {k : Key}
    (hd : decodeKey vk = some k)
    (hweak : P.verifyBytesPinnedWeakOf G vk cb mb pb = true)
    (hdom : batchQuotientDomainOk k pb = true) :
    P.verifyBytesPinnedOf G vk cb mb pb = true := by
  rw [Profile.verifyBytesPinnedOf_eq_with]
  unfold Profile.verifyBytesPinnedWeakOf Profile.verifyBytesPinnedOfWith at hweak
  unfold Profile.verifyBytesPinnedOfWith
  by_cases hzp : P.zk || !P.stage1Pinning
  · simp [hzp] at hweak
  simp only [hzp, Bool.false_eq_true, ↓reduceIte, hd] at hweak ⊢
  cases hs : k.toPinnedSystem with
  | none => simp [hs] at hweak
  | some S =>
    simp only [hs] at hweak ⊢
    by_cases hf : S.fri ≠ P.fri
    · simp [hf] at hweak
    simp only [hf, ↓reduceIte] at hweak ⊢
    cases hc : decodeClaims cb with
    | none => simp [hc] at hweak
    | some expected =>
      cases hm : decodeMessages mb with
      | none => simp [hc, hm] at hweak
      | some msgs =>
        cases hb : decodeBatchPinned pb with
        | none => simp [hc, hm, hb] at hweak
        | some batch =>
          simp only [hc, hm, hb, Bool.and_eq_true] at hweak ⊢
          simp only [batchQuotientDomainOk, hb, hs] at hdom
          exact ⟨⟨⟨hweak.1.1.1, verifyBatchPinnedWithOf_strong_of_domain hweak.1.1.2 hdom⟩,
            hweak.1.2⟩, hweak.2⟩

/-- Upgrade `Profile.verifyBytesPinnedWeakOf` to `Profile.verifyBytesPinnedOf` under
`batchLogDegLeB 23`, for arbitrary oracle `G`. -/
theorem verifyBytesPinnedOf_strong_of_weak_log23 {P : Profile} {G : ByteOracleFn}
    {vk cb mb pb : ByteArray} {k : Key}
    (hd : decodeKey vk = some k) (hkey : keyOk k = true)
    (hweak : P.verifyBytesPinnedWeakOf G vk cb mb pb = true)
    (hdeg : batchLogDegLeB 23 pb = true) :
    P.verifyBytesPinnedOf G vk cb mb pb = true := by
  have hblow := logBlowup_le_of_keyOk hkey
  exact verifyBytesPinnedOf_strong_of_weak_domain hd hweak
    (batchQuotientDomainOk_of_logCap hd hkey (by omega) hdeg)

/-- Upgrade `verifyBatchBytesPinnedQOf (fun _ => 0)` to `verifyBatchBytesPinnedQOf quotientLog`
under `batchQuotientDomainOk`, for arbitrary message bytes and oracle `G`. -/
theorem verifyBatchBytesPinnedQOf_strong_of_weak_domain {G : ByteOracleFn}
    {vk cb mb pb : ByteArray} {k : Key}
    (hd : decodeKey vk = some k)
    (hweak : verifyBatchBytesPinnedQOf (fun _ => 0) G vk cb mb pb = true)
    (hdom : batchQuotientDomainOk k pb = true) :
    verifyBatchBytesPinnedQOf quotientLog G vk cb mb pb = true := by
  unfold verifyBatchBytesPinnedQOf at hweak ⊢
  simp only [hd, Bool.and_eq_true] at hweak ⊢
  exact ⟨hweak.1, verifyBytesPinnedOf_strong_of_weak_domain hd hweak.2 hdom⟩

/-- Upgrade `verifyBatchBytesPinnedWeakOf G` to `verifyBatchBytesPinnedOf G` under
`batchQuotientDomainOk`, for arbitrary oracle `G`. -/
theorem verifyBatchBytesPinnedOf_of_weak_domain {G : ByteOracleFn}
    {vk cb pb : ByteArray} {k : Key}
    (hd : decodeKey vk = some k)
    (hweak : verifyBatchBytesPinnedWeakOf G vk cb pb = true)
    (hdom : batchQuotientDomainOk k pb = true) :
    verifyBatchBytesPinnedOf G vk cb pb = true :=
  verifyBatchBytesPinnedQOf_strong_of_weak_domain hd hweak hdom

/-- Upgrade `verifyBatchBytesPinnedWeakOf G` to `verifyBatchBytesPinnedOf G` under
`batchLogDegLeB 23`, for arbitrary oracle `G`. -/
theorem verifyBatchBytesPinnedOf_of_weak_log23 {G : ByteOracleFn}
    {vk cb pb : ByteArray} {k : Key}
    (hd : decodeKey vk = some k)
    (hweak : verifyBatchBytesPinnedWeakOf G vk cb pb = true)
    (hdeg : batchLogDegLeB 23 pb = true) :
    verifyBatchBytesPinnedOf G vk cb pb = true := by
  have hkey : keyOk k = true := by
    unfold verifyBatchBytesPinnedWeakOf verifyBatchBytesPinnedQOf at hweak
    simp only [hd, Bool.and_eq_true] at hweak
    exact hweak.1.1
  have hblow := logBlowup_le_of_keyOk hkey
  exact verifyBatchBytesPinnedOf_of_weak_domain hd hweak
    (batchQuotientDomainOk_of_logCap hd hkey (by omega) hdeg)

/-- Strong `verifyBatchBytesPinnedOf G` implies weak `verifyBatchBytesPinnedWeakOf G`. -/
theorem verifyBatchBytesPinnedWeakOf_of_strong {G : ByteOracleFn}
    {vk cb pb : ByteArray}
    (h : verifyBatchBytesPinnedOf G vk cb pb = true) :
    verifyBatchBytesPinnedWeakOf G vk cb pb = true := by
  unfold verifyBatchBytesPinnedOf verifyBatchBytesPinnedQOf at h
  unfold verifyBatchBytesPinnedWeakOf verifyBatchBytesPinnedQOf
  cases hd : decodeKey vk with
  | none => simp [hd] at h
  | some k =>
    simp only [hd, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have hv := h.2
    unfold Profile.verifyBytesPinnedOfWith at hv ⊢
    by_cases hzp : (aiurProfile k).zk || !(aiurProfile k).stage1Pinning
    · simp [hzp] at hv
    simp only [hzp, Bool.false_eq_true, ↓reduceIte, hd] at hv ⊢
    cases hs : k.toPinnedSystem with
    | none => simp [hs] at hv
    | some S =>
      simp only [hs] at hv ⊢
      by_cases hf : S.fri ≠ (aiurProfile k).fri
      · simp [hf] at hv
      simp only [hf, ↓reduceIte] at hv ⊢
      cases hc : decodeClaims cb with
      | none => simp [hc] at hv
      | some _ =>
        cases hm : decodeMessages (proofMessagesBytes pb) with
        | none => simp [hc, hm] at hv
        | some _ =>
          cases hb : decodeBatchPinned pb with
          | none => simp [hc, hm, hb] at hv
          | some _ =>
            simp only [hc, hm, hb, Bool.and_eq_true] at hv ⊢
            exact ⟨⟨⟨hv.1.1.1, verifyBatchPinnedWithOf_mono (fun _ => Nat.zero_le _) hv.1.1.2⟩,
              hv.1.2⟩, hv.2⟩

/-- Oracle-parameterized `WireBridge.shardCoreBQ`. -/
def shardCoreBQG (qlog : Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (a : PinnedBatch) (i : Nat)
    (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Bool :=
  decide (((challengerOf .v6Batch G).observeAll (shardStateG G k S a i)
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    && shapeOkWith qlog S P
    && zetaOk P (mainChallenges (challengerOf .v6Batch G) (shardStateG G k S a i) P).zeta
    && pinningPointOk S.fri.logBlowup P (zOfG G (v6BatchInit k) S a).1
    && shardMirrorShapeOk m p
    && witnessBytesOk p.openingProof
    && pcsBufferOk (mainChallenges (challengerOf .v6Batch G) (shardStateG G k S a i) P).state S.fri
      (shardClaimsG G k S a i P) P.openingProof
    && openedBytesOk p.openingProof

theorem shardCoreBQG_keyedDigest (qlog : Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (a : PinnedBatch) (i : Nat)
    (p : StarkWire.ShardProof) (P : Wire.ShardProof) :
    shardCoreBQG qlog Encoding.keyedDigest k m S a i p P = shardCoreBQ qlog k m S a i p P :=
  rfl

/-- Oracle-parameterized `WireBridge.restDerivedAtBQ`. -/
def restDerivedAtBQG (qlog : Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Bool :=
  decide (((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    && decide (((challengerOf .v6Batch G).observeAll (zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    && (shardProofListToList mb.proofs).length == a.batch.proofs.size
    && (List.range (shardProofListToList mb.proofs).length).all fun i =>
      match (shardProofListToList mb.proofs)[i]?, a.batch.proofs[i]? with
      | some p, some P => shardCoreBQG qlog G k m S a i p P
      | _, _ => false

theorem restDerivedAtBQG_keyedDigest (qlog : Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) :
    restDerivedAtBQG qlog Encoding.keyedDigest k m S mb a = restDerivedAtBQ qlog k m S mb a :=
  rfl

/-- Oracle-parameterized `WireBridge.restDerivedBQ`. -/
def restDerivedBQG (qlog : Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (kb pb : ByteArray) (k : Key) : Bool :=
  match decodeBatchPinned pb, k.toPinnedSystem with
  | some a, some S => restDerivedAtBQG qlog G k (sys kb) S (proof pb) a
  | _, _ => false

theorem restDerivedBQG_keyedDigest (qlog : Circuit Goldilocks → Nat)
    (kb pb : ByteArray) (k : Key) :
    restDerivedBQG qlog Encoding.keyedDigest kb pb k = restDerivedBQ qlog kb pb k :=
  rfl

private theorem shardCoreBQG_strong {G : ByteOracleFn} {k : Key} {m : SysKey}
    {S : System Goldilocks Digest} {a : PinnedBatch} {i : Nat}
    {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (h : shardCoreBQG (fun _ => 0) G k m S a i p P = true)
    (hq : shardQuotientDomainOk S P = true) :
    shardCoreBQG quotientLog G k m S a i p P = true := by
  simp only [shardCoreBQG, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hweak⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨h1, shapeOkWith_strong_of_domain hweak hq⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩

/-- Upgrade `restDerivedBQG (fun _ => 0)` to `restDerivedBQG quotientLog` using
`batchQuotientDomainOk`, for arbitrary oracle `G`. -/
theorem restDerivedBQG_strong_of_domain {G : ByteOracleFn} {kb pb : ByteArray} {k : Key}
    (hweak : restDerivedBQG (fun _ => 0) G kb pb k = true)
    (hdom : batchQuotientDomainOk k pb = true) :
    restDerivedBQG quotientLog G kb pb k = true := by
  unfold restDerivedBQG at hweak ⊢
  unfold batchQuotientDomainOk at hdom
  split at hweak
  · rename_i a S ha hS
    simp only [ha, hS, restDerivedAtBQG, Bool.and_eq_true, List.all_eq_true,
      Array.all_eq_true'] at hweak hdom ⊢
    refine ⟨hweak.1, fun i hi => ?_⟩
    have hcore := hweak.2 i hi
    split at hcore
    · rename_i p P hp hP
      exact shardCoreBQG_strong hcore (hdom P (Array.mem_of_getElem? hP))
    · contradiction
  · contradiction

/-- Upgrade `restDerivedBQG (fun _ => 0)` to `restDerivedBQG quotientLog` using
`batchLogDegLeB 23`, for arbitrary oracle `G`. -/
theorem restDerivedBQG_strong_of_log23 {G : ByteOracleFn} {kb pb : ByteArray} {k : Key}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hdeg : batchLogDegLeB 23 pb = true)
    (hweak : restDerivedBQG (fun _ => 0) G kb pb k = true) :
    restDerivedBQG quotientLog G kb pb k = true := by
  have hb := logBlowup_le_of_keyOk hkey
  exact restDerivedBQG_strong_of_domain hweak
    (batchQuotientDomainOk_of_logCap hk hkey (by omega) hdeg)

/-! ## Section 2: Verifier gates for arbitrary `G` (`Refine`-free) -/

/-- Oracle-parametric analogue of
`MultiStarkAggrPcd.verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak`. -/
theorem verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeakOf {G : ByteOracleFn}
    {vk claimsBytes proofBytes : ByteArray} {k : Key}
    (hdec : decodeKey vk = some k)
    (h : verifyBatchBytesPinnedWeakOf G vk claimsBytes proofBytes = true) :
    (aiurProfile k).verifyBytesPinnedWeakOf G (encodeKey k) claimsBytes
      (proofMessagesBytes proofBytes) proofBytes = true := by
  rw [encodeKey_of_decodeKey hdec]
  exact verifyBatchBytesPinnedWeakOf_to_profile hdec h

/-- Strong `Profile.verifyBytesPinnedOf G` acceptance plus `batchPolicyOk` yields `familyGate`. -/
theorem familyGate_of_verifyBytesPinnedOf {G : ByteOracleFn} {vk cb pb : ByteArray} {k : Key}
    {root : Digest} (hd : decodeKey vk = some k) (hr : k.preprocessedCommit = some #[root])
    (hstrong : (aiurProfile k).verifyBytesPinnedOf G vk cb (proofMessagesBytes pb) pb = true)
    (hpol : batchPolicyOk k (proofMessagesBytes pb) pb = true) :
    familyGate (aiurProfile k) k proofMessagesBytes (vk, cb, pb) = true := by
  rw [familyGate_eq_true_iff]
  exact ⟨⟨root, by rw [VerifyBytesPinnedImported.keyWith_eq_self hr, encodeKey_of_decodeKey hd]⟩,
    ⟨G, hstrong⟩, hpol⟩

/-- Strong `verifyBatchBytesPinnedOf G` acceptance yields `familyGate`. -/
theorem familyGate_of_pinnedOf {G : ByteOracleFn} {vk cb pb : ByteArray} {k : Key}
    {root : Digest} (hd : decodeKey vk = some k) (hr : k.preprocessedCommit = some #[root])
    (hstrong : verifyBatchBytesPinnedOf G vk cb pb = true) :
    familyGate (aiurProfile k) k proofMessagesBytes (vk, cb, pb) = true := by
  have hpol : batchPolicyOk k (proofMessagesBytes pb) pb = true := by
    unfold verifyBatchBytesPinnedOf verifyBatchBytesPinnedQOf at hstrong
    simp only [hd, Bool.and_eq_true] at hstrong
    exact hstrong.1.2
  exact familyGate_of_verifyBytesPinnedOf hd hr (verifyBatchBytesPinnedOf_to_profile hd hstrong) hpol

/-- Weak `Profile.verifyBytesPinnedWeakOf G` acceptance plus `batchPolicyOk` yields
`familyGateWeak`. -/
theorem familyGateWeak_of_verifyBytesPinnedWeakOf {G : ByteOracleFn} {vk cb pb : ByteArray}
    {k : Key} {root : Digest} (hd : decodeKey vk = some k)
    (hr : k.preprocessedCommit = some #[root])
    (hweak : (aiurProfile k).verifyBytesPinnedWeakOf G vk cb (proofMessagesBytes pb) pb = true)
    (hpol : batchPolicyOk k (proofMessagesBytes pb) pb = true) :
    familyGateWeak (aiurProfile k) k proofMessagesBytes (vk, cb, pb) = true := by
  rw [familyGateWeak_eq_true_iff]
  exact ⟨⟨root, by rw [VerifyBytesPinnedImported.keyWith_eq_self hr, encodeKey_of_decodeKey hd]⟩,
    ⟨G, hweak⟩, hpol⟩

/-- Weak `verifyBatchBytesPinnedWeakOf G` acceptance yields `familyGateWeak` and
`batchPolicyOk`. -/
theorem familyGateWeak_of_weakOf {G : ByteOracleFn} {vk cb pb : ByteArray} {k : Key}
    {root : Digest} (hd : decodeKey vk = some k) (hr : k.preprocessedCommit = some #[root])
    (hweak : verifyBatchBytesPinnedWeakOf G vk cb pb = true) :
    familyGateWeak (aiurProfile k) k proofMessagesBytes (vk, cb, pb) = true ∧
    batchPolicyOk k (proofMessagesBytes pb) pb = true := by
  have hpol := verifyBatchBytesPinnedWeakOf_to_batchPolicy hd hweak
  exact ⟨familyGateWeak_of_verifyBytesPinnedWeakOf hd hr
    (verifyBatchBytesPinnedWeakOf_to_profile hd hweak) hpol, hpol⟩

/-- Unpack an 8-word Goldilocks digest into `Digest32Words` (definitionally equal to
`IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8`). -/
def digest32OfDigest8G (d : Digest8) : Digest32Words :=
  { w0 := (d 0).val, w1 := (d 1).val, w2 := (d 2).val, w3 := (d 3).val,
    w4 := (d 4).val, w5 := (d 5).val, w6 := (d 6).val, w7 := (d 7).val }

/-- Packed unkeyed BLAKE3 digest of bytes (definitionally equal to `Refine.Aggr.Dec.keyDigest`). -/
def keyDigestG (kb : List UInt8) : Digest32Words :=
  packDigest (blake3HashBytes (ofBytes kb))

/-- A plain BLAKE3 collision among a list of byte streams (definitionally equal to
`Refine.Range.Collision`). -/
def ByteCollision (xs : List ByteList) : Prop :=
  ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ blake3HashBytes a = blake3HashBytes b

/-- Entry-row shape check on a decoded pinned proof (definitionally equal to
`Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry`). -/
def entryCheckG (idx : Nat) (n : ByteNode) : Bool :=
  match batchClaimsFp (pinnedBatchOf n.2.2).batch.preamble with
  | [tag :: i :: ws] => tag == 1 && i == (idx : Fp) && ws.length == 16
  | _ => false

/-- Exact public-input binding at a fixed entry index (definitionally equal to
`Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim`). -/
def BoundClaimG (idx : Nat) (n : ByteNode) (ad od : Digest32Words) : Prop :=
  ∃ a b : Digest8, ClaimsForOf idx (tupleWords (digestPair a b)) n.2.1 ∧
    digest32OfDigest8G a = ad ∧ digest32OfDigest8G b = od

private theorem packDigest_inj' {x y : Digest32} (h : packDigest x = packDigest y) : x = y := by
  cases x; cases y
  simp only [packDigest, Digest32Words.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [Digest32.mk.injEq]
  exact ⟨UInt32.toNat_inj.mp h0, UInt32.toNat_inj.mp h1, UInt32.toNat_inj.mp h2,
    UInt32.toNat_inj.mp h3, UInt32.toNat_inj.mp h4, UInt32.toNat_inj.mp h5,
    UInt32.toNat_inj.mp h6, UInt32.toNat_inj.mp h7⟩

private theorem byteArray_eq_of_ofBytes_eq {a b : ByteArray}
    (h : ofBytes a.data.toList = ofBytes b.data.toList) : a = b := by
  have hl : a.data.toList = b.data.toList := by
    have go : ∀ xs ys : List UInt8, ofBytes xs = ofBytes ys → xs = ys := by
      intro xs
      induction xs with
      | nil =>
        intro ys he
        cases ys with
        | nil => rfl
        | cons _ _ => cases he
      | cons x xs ih =>
        intro ys he
        cases ys with
        | nil => cases he
        | cons y ys =>
          simp only [ofBytes, ByteList.cons.injEq] at he
          exact congrArg₂ List.cons (UInt8.ext he.1) (ih ys he.2)
    exact go a.data.toList b.data.toList h
  exact ByteArray.ext (Array.ext' hl)

/-- Two distinct byte arrays with the same `keyDigestG` form a two-element BLAKE3 collision. -/
theorem keyDigestG_eq_of_ne_gives_collision {a b : ByteArray}
    (heq : keyDigestG a.data.toList = keyDigestG b.data.toList) (hne : a ≠ b) :
    ByteCollision [ofBytes a.data.toList, ofBytes b.data.toList] :=
  ⟨ofBytes a.data.toList, by simp, ofBytes b.data.toList, by simp,
    fun h => hne (byteArray_eq_of_ofBytes_eq h), packDigest_inj' heq⟩

/-- A weak-accepted proof (under any profile `P` and oracle `G`) whose claims satisfy
`BoundClaimG` passes `entryCheckG` at the same entry index. -/
theorem entryCheckG_of_bound_weakOf {P : Profile} {G : ByteOracleFn} {vk cb mb pb : ByteArray}
    {idx : Nat} {ad od : Digest32Words}
    (hweak : P.verifyBytesPinnedWeakOf G vk cb mb pb = true)
    (hclaim : BoundClaimG idx (vk, cb, pb) ad od) :
    entryCheckG idx (vk, cb, pb) = true := by
  obtain ⟨a, b, ⟨row, hdecode, hwords⟩, _, _⟩ := hclaim
  obtain ⟨-, -, _, _, _, _, batch, -, -, -, hcl, -, hb, -, -, hpre, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hweak
  have hpb : pinnedBatchOf pb = batch := by simp [pinnedBatchOf, hb]
  cases hcl.symm.trans hdecode
  simp [entryCheckG, hpb, Ix.Cert.IxVMBridge.batchClaimsFp_eq, hpre, hwords, claimFpOf_digestPair]

/-- Corollary of `entryCheckG_of_bound_weakOf` starting from `verifyBatchBytesPinnedWeakOf G`. -/
theorem entryCheckG_of_bound_batchWeakOf {G : ByteOracleFn} {vk cb pb : ByteArray} {k : Key}
    {idx : Nat} {ad od : Digest32Words}
    (hd : decodeKey vk = some k)
    (hweak : verifyBatchBytesPinnedWeakOf G vk cb pb = true)
    (hclaim : BoundClaimG idx (vk, cb, pb) ad od) :
    entryCheckG idx (vk, cb, pb) = true :=
  entryCheckG_of_bound_weakOf (verifyBatchBytesPinnedWeakOf_to_profile hd hweak) hclaim

/-- Oracle-parametric verifier-gate conclusion for a recursive aggregation child whose key bytes
match `vkA`. Lifts `Refine.Aggr.FixedChildBridge.RecursiveChildGates` to arbitrary `G`, exposing
both `Profile.verifyBytesPinned{Weak}Of G` and `Profile.pinnedBatchCheck{Weak}Of ... G`. -/
def RecursiveChildGatesG (G : ByteOracleFn) (kA kV : Key) (idxA : Nat) (vkA : ByteArray)
    (ad od : Digest32Words) (node : ByteNode) : Prop :=
  node.1 = vkA ∧ node.2.1.size = 160 ∧
  IsAggrNode kA kV node ∧
  BoundClaimG idxA node ad od ∧
  (node.2.2.size < 2 ^ 40 →
    verifyBatchBytesPinnedWeakOf G node.1 node.2.1 node.2.2 = true ∧
    (aiurProfile kA).verifyBytesPinnedWeakOf G node.1 node.2.1
      (proofMessagesBytes node.2.2) node.2.2 = true ∧
    (∀ sysA, kA.toPinnedSystem = some sysA →
      (aiurProfile kA).pinnedBatchCheckWeakOf kA sysA G (pinnedBatchOf node.2.2) = true) ∧
    familyGateWeak (aiurProfile kA) kA proofMessagesBytes node = true ∧
    batchPolicyOk kA (proofMessagesBytes node.2.2) node.2.2 = true ∧
    entryCheckG idxA node = true ∧
    ((batchQuotientDomainOk kA node.2.2 = true ∨ batchLogDegLeB 23 node.2.2 = true) →
      verifyBatchBytesPinnedOf G node.1 node.2.1 node.2.2 = true ∧
      (aiurProfile kA).verifyBytesPinnedOf G node.1 node.2.1
        (proofMessagesBytes node.2.2) node.2.2 = true ∧
      (∀ sysA, kA.toPinnedSystem = some sysA →
        (aiurProfile kA).pinnedBatchCheckOf kA sysA G (pinnedBatchOf node.2.2) = true) ∧
      familyGate (aiurProfile kA) kA proofMessagesBytes node = true))

/-- Oracle-parametric verifier-gate conclusion for a whole-batch IxVM leaf child. Lifts the
`Refine`-free gate payload of `Refine.Aggr.FixedChildBridge.LeafChildGates` to arbitrary `G`. -/
def LeafChildGatesG (G : ByteOracleFn) (kA kV : Key) (idxV : Nat) (kb : ByteArray)
    (od : Digest32Words) (node : ByteNode) : Prop :=
  node.1 = kb ∧ IsVmNode kA kV node ∧
  (node.2.2.size < 2 ^ 40 →
    verifyBatchBytesPinnedWeakOf G node.1 node.2.1 node.2.2 = true ∧
    (aiurProfile kV).verifyBytesPinnedWeakOf G node.1 node.2.1
      (proofMessagesBytes node.2.2) node.2.2 = true ∧
    (∀ sysV, kV.toPinnedSystem = some sysV →
      (aiurProfile kV).pinnedBatchCheckWeakOf kV sysV G (pinnedBatchOf node.2.2) = true) ∧
    familyGateWeak (aiurProfile kV) kV proofMessagesBytes node = true ∧
    batchPolicyOk kV (proofMessagesBytes node.2.2) node.2.2 = true ∧
    (∃ d : Digest8, ClaimsFor8 idxV d node.2.1 ∧ od = digest32OfDigest8G d ∧
      batchClaimsFp (pinnedBatchOf node.2.2).batch.preamble = [claimFp8 idxV d]) ∧
    ((batchQuotientDomainOk kV node.2.2 = true ∨ batchLogDegLeB 23 node.2.2 = true) →
      verifyBatchBytesPinnedOf G node.1 node.2.1 node.2.2 = true ∧
      (aiurProfile kV).verifyBytesPinnedOf G node.1 node.2.1
        (proofMessagesBytes node.2.2) node.2.2 = true ∧
      (∀ sysV, kV.toPinnedSystem = some sysV →
        (aiurProfile kV).pinnedBatchCheckOf kV sysV G (pinnedBatchOf node.2.2) = true) ∧
      familyGate (aiurProfile kV) kV proofMessagesBytes node = true))

/-- Build `ByteCollision ∨ RecursiveChildGatesG` from a recovered recursive child whose key
digest matches `vkA` and whose bounded proof satisfies `verifyBatchBytesPinnedWeakOf G`. -/
theorem recursiveChildGatesG_of_weak {G : ByteOracleFn} {vkA k c p : ByteArray}
    {ad od : Digest32Words} {kA kV : Key} {rootA : Digest} {idxA : Nat}
    (hdecA : decodeKey vkA = some kA) (hrA : kA.preprocessedCommit = some #[rootA])
    (haggr : IsAggrNode kA kV (vkA, c, p))
    (hdig : keyDigestG k.data.toList = keyDigestG vkA.data.toList)
    (hcsize : c.size = 160) (hclaim : BoundClaimG idxA (k, c, p) ad od)
    (hweak : p.size < 2 ^ 40 → verifyBatchBytesPinnedWeakOf G k c p = true) :
    ByteCollision [ofBytes k.data.toList, ofBytes vkA.data.toList] ∨
      RecursiveChildGatesG G kA kV idxA vkA ad od (k, c, p) := by
  by_cases hk : k = vkA
  · subst k
    right
    refine ⟨rfl, hcsize, haggr, hclaim, fun hp => ?_⟩
    have hw := hweak hp
    have hv := verifyBatchBytesPinnedWeakOf_to_profile hdecA hw
    obtain ⟨hfgw, hpol⟩ := familyGateWeak_of_weakOf hdecA hrA hw
    refine ⟨hw, hv, fun _ hS => verifyBatchBytesPinnedWeakOf_to_pinnedBatchCheck hdecA hS hw,
      hfgw, hpol, entryCheckG_of_bound_weakOf hv hclaim, ?_⟩
    rintro (hdom | hdeg)
    · have hs := verifyBatchBytesPinnedOf_of_weak_domain hdecA hw hdom
      exact ⟨hs, verifyBatchBytesPinnedOf_to_profile hdecA hs,
        fun _ hS => verifyBatchBytesPinnedOf_to_pinnedBatchCheck hdecA hS hs,
        familyGate_of_pinnedOf hdecA hrA hs⟩
    · have hs := verifyBatchBytesPinnedOf_of_weak_log23 hdecA hw hdeg
      exact ⟨hs, verifyBatchBytesPinnedOf_to_profile hdecA hs,
        fun _ hS => verifyBatchBytesPinnedOf_to_pinnedBatchCheck hdecA hS hs,
        familyGate_of_pinnedOf hdecA hrA hs⟩
  · exact .inl (keyDigestG_eq_of_ne_gives_collision hdig hk)

/-- Instantiate `recursiveChildGatesG_of_weak` from an accepting `aggrVerifyChildBytesG G 1`
call together with a single weak-child bridge hypothesis `hChildWeak`. -/
theorem recursiveChildGatesG_of_childAcceptedG {G : ByteOracleFn} {vkA k c p : ByteArray}
    {ixvmDig ad od : Digest32Words} {kA kV : Key} {rootA : Digest} {idxA : Nat}
    (hdecA : decodeKey vkA = some kA) (hrA : kA.preprocessedCommit = some #[rootA])
    (haggr : IsAggrNode kA kV (vkA, c, p))
    (hacc : aggrVerifyChildBytesG G 1 ixvmDig (keyDigestG vkA.data.toList)
      (ofBytes k.data.toList) (ofBytes c.data.toList) (ofBytes p.data.toList) = 1)
    (hcsize : c.size = 160) (hclaim : BoundClaimG idxA (k, c, p) ad od)
    (hChildWeak :
      aggrVerifyChildBytesG G 1 ixvmDig (keyDigestG vkA.data.toList)
        (ofBytes k.data.toList) (ofBytes c.data.toList) (ofBytes p.data.toList) = 1 →
      p.size < 2 ^ 40 → verifyBatchBytesPinnedWeakOf G k c p = true) :
    ByteCollision [ofBytes k.data.toList, ofBytes vkA.data.toList] ∨
      RecursiveChildGatesG G kA kV idxA vkA ad od (k, c, p) := by
  have hdig : keyDigestG k.data.toList = keyDigestG vkA.data.toList := by
    simpa [keyDigestG, childVkDigest] using (EntryBuffers.aggrVerifyChildBytesG_mirrorAccepts G hacc).1
  exact recursiveChildGatesG_of_weak hdecA hrA haggr hdig hcsize hclaim (hChildWeak hacc)

/-- Build `LeafChildGatesG` from a recovered leaf child whose bounded proof satisfies
`verifyBatchBytesPinnedWeakOf G` and carries the claimed output digest `od`. -/
theorem leafChildGatesG_of_weak {G : ByteOracleFn} {kb c p : ByteArray} {od : Digest32Words}
    {kA kV : Key} {rootV : Digest} {idxV : Nat}
    (hdecV : decodeKey kb = some kV) (hrV : kV.preprocessedCommit = some #[rootV])
    (hvm : IsVmNode kA kV (kb, c, p))
    (hweak : p.size < 2 ^ 40 →
      verifyBatchBytesPinnedWeakOf G kb c p = true ∧
      ∃ d : Digest8, ClaimsFor8 idxV d c ∧ od = digest32OfDigest8G d) :
    LeafChildGatesG G kA kV idxV kb od (kb, c, p) := by
  refine ⟨rfl, hvm, fun hp => ?_⟩
  obtain ⟨hw, d, ⟨row, hrow, hfp⟩, hod⟩ := hweak hp
  have hv := verifyBatchBytesPinnedWeakOf_to_profile hdecV hw
  obtain ⟨-, -, _, _, _, _, batch, -, -, -, hcl, -, hb, -, -, hpre, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hv
  cases hcl.symm.trans hrow
  have hbc : batchClaimsFp (pinnedBatchOf p).batch.preamble = [claimFp8 idxV d] := by
    simp [pinnedBatchOf, hb, Ix.Cert.IxVMBridge.batchClaimsFp_eq, hpre, hfp]
  obtain ⟨hfgw, hpol⟩ := familyGateWeak_of_weakOf hdecV hrV hw
  refine ⟨hw, hv, fun _ hS => verifyBatchBytesPinnedWeakOf_to_pinnedBatchCheck hdecV hS hw,
    hfgw, hpol, ⟨d, ⟨row, hrow, hfp⟩, hod, hbc⟩, ?_⟩
  rintro (hdom | hdeg)
  · have hs := verifyBatchBytesPinnedOf_of_weak_domain hdecV hw hdom
    exact ⟨hs, verifyBatchBytesPinnedOf_to_profile hdecV hs,
      fun _ hS => verifyBatchBytesPinnedOf_to_pinnedBatchCheck hdecV hS hs,
      familyGate_of_pinnedOf hdecV hrV hs⟩
  · have hs := verifyBatchBytesPinnedOf_of_weak_log23 hdecV hw hdeg
    exact ⟨hs, verifyBatchBytesPinnedOf_to_profile hdecV hs,
      fun _ hS => verifyBatchBytesPinnedOf_to_pinnedBatchCheck hdecV hS hs,
      familyGate_of_pinnedOf hdecV hrV hs⟩

/-- Extract `Profile.pinnedBatchCheckWeakOf` from `RecursiveChildGatesG`. -/
theorem pinnedBatchCheckWeakOf_of_recursiveChildGatesG {G : ByteOracleFn} {kA kV : Key}
    {sysA : System Goldilocks Digest} {idxA : Nat} {vkA : ByteArray} {ad od : Digest32Words}
    {node : ByteNode} (hS : kA.toPinnedSystem = some sysA) (hsize : node.2.2.size < 2 ^ 40)
    (hg : RecursiveChildGatesG G kA kV idxA vkA ad od node) :
    (aiurProfile kA).pinnedBatchCheckWeakOf kA sysA G (pinnedBatchOf node.2.2) = true :=
  (hg.2.2.2.2 hsize).2.2.1 sysA hS

/-- Extract strong `Profile.pinnedBatchCheckOf` from `RecursiveChildGatesG` when the quotient
domain bound or log-degree cap holds. -/
theorem pinnedBatchCheckOf_of_recursiveChildGatesG {G : ByteOracleFn} {kA kV : Key}
    {sysA : System Goldilocks Digest} {idxA : Nat} {vkA : ByteArray} {ad od : Digest32Words}
    {node : ByteNode} (hS : kA.toPinnedSystem = some sysA) (hsize : node.2.2.size < 2 ^ 40)
    (hg : RecursiveChildGatesG G kA kV idxA vkA ad od node)
    (hdom : batchQuotientDomainOk kA node.2.2 = true ∨ batchLogDegLeB 23 node.2.2 = true) :
    (aiurProfile kA).pinnedBatchCheckOf kA sysA G (pinnedBatchOf node.2.2) = true :=
  ((hg.2.2.2.2 hsize).2.2.2.2.2.2 hdom).2.2.1 sysA hS

/-! ## Section 3: Child and aggregator policy (`WireBridge.ChildPolicy`, `AggrChildPolicy`) -/

/-- Oracle-parameterized `WireBridge.MirrorAccepts`: `verifyRootBytesWithFloorG G 1` with zero
reserved limbs and the concrete statement digest of `kb` and `cb`. -/
def MirrorAcceptsG (G : ByteOracleFn) (kb cb pb : ByteArray) : Prop :=
  verifyRootBytesWithFloorG G 1 0 0 0 0 0 0 0 0
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w0
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w1
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w2
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w3
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w4
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w5
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w6
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w7
    (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1

theorem mirrorAcceptsG_keyedDigest (kb cb pb : ByteArray) :
    MirrorAcceptsG Encoding.keyedDigest kb cb pb = MirrorAccepts kb cb pb := by
  unfold MirrorAcceptsG MirrorAccepts
  rw [verifyRootBytesWithFloorG_keyedDigest]

/-- Oracle-parameterized `WireBridge.batchPolicyOk_of_mirrorAccepts`. -/
theorem batchPolicyOk_of_mirrorAcceptsG {G : ByteOracleFn} {k : Key} {r : Digest}
    (hroot : k.preprocessedCommit = some #[r]) (hkey : keyOk k = true)
    (hunseg : keyHasUnsegmentedRom k = false) (hwt : keyRowWeightsMirrorOk k = true)
    (hdec : ∀ e, decodeKey (encodeKey (keyWith k e)) = some (keyWith k e))
    {n : ByteNode} {d : Digest} (hd : n.1 = encodeKey (keyWith k d))
    (hacc : MirrorAcceptsG G n.1 n.2.1 n.2.2) :
    batchPolicyOk k (proofMessagesBytes n.2.2) n.2.2 = true := by
  have hk : decodeKey n.1 = some (keyWith k d) := hd ▸ hdec d
  obtain ⟨-, -, -, -, -, -, hpol⟩ :=
    Struct.verifyRootBytesWithFloorG_pinned_policy G hacc hk (keyOk_family hroot hkey d)
      (by rw [keyHasUnsegmentedRom_keyWith]; exact hunseg)
      (by rw [keyRowWeightsMirrorOk_keyWith]; exact hwt)
  rw [← batchPolicyOk_keyWith k d]
  exact hpol

/-- Oracle-parameterized `WireBridge.AggrMirrorRefines`. -/
def AggrMirrorRefinesG (G : ByteOracleFn)
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode)
    (kA kV : Key) : Prop :=
  ∀ (args : List (Aiur.SourceValue Fp)) (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
    (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
    preparedA.ObsFn ixAggrEntry args value heap cs →
      ∀ c ∈ childrenOf cs, IsVmNode kA kV c → MirrorAcceptsG G c.1 c.2.1 c.2.2

theorem aggrMirrorRefinesG_keyedDigest
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode)
    (kA kV : Key) :
    AggrMirrorRefinesG Encoding.keyedDigest preparedA childrenOf kA kV ↔
      AggrMirrorRefines preparedA childrenOf kA kV := by
  simp only [AggrMirrorRefinesG, AggrMirrorRefines, mirrorAcceptsG_keyedDigest]

theorem aggrMirrorRefinesG_of_noVm {G : ByteOracleFn}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram} {kA kV : Key}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    (h : ∀ cs, ∀ c ∈ childrenOf cs, ¬ IsVmNode kA kV c) :
    AggrMirrorRefinesG G preparedA childrenOf kA kV :=
  fun _ _ _ cs _ c hc hV => absurd hV (h cs c hc)

/-- Oracle-parameterized `WireBridge.AggrChildBytesRefines`. -/
def AggrChildBytesRefinesG (G : ByteOracleFn)
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode)
    (kA kV : Key) (ixvmDig selfDig : Digest32Words) : Prop :=
  ∀ (args : List (Aiur.SourceValue Fp)) (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
    (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
    preparedA.ObsFn ixAggrEntry args value heap cs →
      ∀ c ∈ childrenOf cs, IsVmNode kA kV c →
        aggrVerifyChildBytesG G 0 ixvmDig selfDig (ofBytes c.1.data.toList)
          (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1

theorem aggrChildBytesRefinesG_keyedDigest
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode)
    (kA kV : Key) (ixvmDig selfDig : Digest32Words) :
    AggrChildBytesRefinesG Encoding.keyedDigest preparedA childrenOf kA kV ixvmDig selfDig ↔
      AggrChildBytesRefines preparedA childrenOf kA kV ixvmDig selfDig := by
  simp only [AggrChildBytesRefinesG, AggrChildBytesRefines, aggrVerifyChildBytesG_keyedDigest]

theorem aggrMirrorRefinesG_of_childBytesG {G : ByteOracleFn}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode} {kA kV : Key}
    {ixvmDig selfDig : Digest32Words}
    (h : AggrChildBytesRefinesG G preparedA childrenOf kA kV ixvmDig selfDig) :
    AggrMirrorRefinesG G preparedA childrenOf kA kV :=
  fun args value heap cs hobs c hc hV =>
    (EntryBuffers.aggrVerifyChildBytesG_mirrorAccepts G (h args value heap cs hobs c hc hV)).2

theorem keyDigest_of_childBytesG {G : ByteOracleFn}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode} {kA kV : Key}
    {ixvmDig selfDig : Digest32Words}
    (h : AggrChildBytesRefinesG G preparedA childrenOf kA kV ixvmDig selfDig)
    {args : List (Aiur.SourceValue Fp)} {value : Aiur.SourceValue Fp} {heap : Aiur.Heap Fp}
    {cs : List (Aiur.Generic.SourceSemantics.Call Fp)}
    (hobs : preparedA.ObsFn ixAggrEntry args value heap cs) {c : ByteNode}
    (hc : c ∈ childrenOf cs) (hV : IsVmNode kA kV c) :
    packDigest (blake3HashBytes (ofBytes c.1.data.toList)) = ixvmDig :=
  (EntryBuffers.aggrVerifyChildBytesG_mirrorAccepts G (h args value heap cs hobs c hc hV)).1

theorem aggrChildBytesRefinesG_of_noVm {G : ByteOracleFn}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram} {kA kV : Key}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    (ixvmDig selfDig : Digest32Words) (h : ∀ cs, ∀ c ∈ childrenOf cs, ¬ IsVmNode kA kV c) :
    AggrChildBytesRefinesG G preparedA childrenOf kA kV ixvmDig selfDig :=
  fun _ _ _ cs _ c hc hV => absurd hV (h cs c hc)

/-! ## Section 4: Common batch run (`WireBridge.FixedChildCore`) -/

/-- Oracle-parameterized `WireBridge.FixedChild.challenge`. -/
abbrev challengeG (G : ByteOracleFn) (m : SysKey) (b : StarkWire.BatchProof) :=
  batchChallengesG G m b.headers b.messages b.pinned

/-- Oracle-parameterized `WireBridge.FixedChild.initial`. -/
abbrev initialG (G : ByteOracleFn) (m : SysKey) (b : StarkWire.BatchProof) :=
  messagesAcc extZero b.messages (challengeG G m b).lch (challengeG G m b).fch

/-- Oracle-parameterized `WireBridge.FixedChild.total`. -/
abbrev totalG (G : ByteOracleFn) (m : SysKey) (b : StarkWire.BatchProof) :=
  verifyShardsWithFloorG G 1 m b.headers b.proofs b.pinned 0 (challengeG G m b).input
    (challengeG G m b).lch (challengeG G m b).fch (challengeG G m b).z0 (initialG G m b).lastAcc

theorem challengeG_keyedDigest (m : SysKey) (b : StarkWire.BatchProof) :
    challengeG Encoding.keyedDigest m b = WireBridge.FixedChild.challenge m b :=
  batchChallengesG_keyedDigest m b.headers b.messages b.pinned

theorem initialG_keyedDigest (m : SysKey) (b : StarkWire.BatchProof) :
    initialG Encoding.keyedDigest m b = WireBridge.FixedChild.initial m b := by
  simp only [initialG, WireBridge.FixedChild.initial, challengeG_keyedDigest]

theorem totalG_keyedDigest (m : SysKey) (b : StarkWire.BatchProof) :
    totalG Encoding.keyedDigest m b = WireBridge.FixedChild.total m b := by
  simp only [totalG, WireBridge.FixedChild.total, verifyShardsWithFloorG_keyedDigest,
    challengeG_keyedDigest, initialG_keyedDigest]

/-- Oracle-parameterized `WireBridge.FixedChild.Run`. -/
structure RunG (G : ByteOracleFn) (kb cb pb : ByteArray) : Prop where
  keyRead : (readSystem (ofBytes kb.data.toList)).ok = 1
  claimRead : (readClaims (ofBytes cb.data.toList)).ok = 1
  batchRead : (readBatchProof 1 (ofBytes pb.data.toList)).ok = 1
  fit : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes cb.data.toList)
    (ofBytes pb.data.toList) = true
  nonempty : shardHeaderListLen (proof pb).headers ≠ 0
  cap : shardHeaderListLen (proof pb).headers ≤ 65536
  count : shardProofListLen (proof pb).proofs = shardHeaderListLen (proof pb).headers
  budget : rowBudgetOk (sys kb) (proof pb).headers = 1
  pairs : assertClosurePairs (proof pb).messages u64Zero u64Zero 0 = 1
  challenges : (challengeG G (sys kb) (proof pb)).ok = 1
  messages : (initialG G (sys kb) (proof pb)).ok = 1
  accepted : (totalG G (sys kb) (proof pb)).ok = 1
  balanced : extIsZero (totalG G (sys kb) (proof pb)).lastAcc = 1
  same : assertSameClaims (CompressWrapPure.batchClaims (proof pb).headers) (claims cb) = 1
  only : (AggregatePure.aggrOnlyClaim (claims cb)).ok = 1
  width : u64ListLen (AggregatePure.aggrOnlyClaim (claims cb)).claim = 10

theorem runG_keyedDigest_iff (kb cb pb : ByteArray) :
    RunG Encoding.keyedDigest kb cb pb ↔ WireBridge.FixedChild.Run kb cb pb := by
  constructor
  · intro r
    exact ⟨r.keyRead, r.claimRead, r.batchRead, r.fit, r.nonempty, r.cap, r.count, r.budget,
      r.pairs, by simpa [challengeG_keyedDigest] using r.challenges,
      by simpa [initialG_keyedDigest] using r.messages,
      by simpa [totalG_keyedDigest] using r.accepted,
      by simpa [totalG_keyedDigest] using r.balanced, r.same, r.only, r.width⟩
  · intro r
    exact ⟨r.keyRead, r.claimRead, r.batchRead, r.fit, r.nonempty, r.cap, r.count, r.budget,
      r.pairs, by simpa [challengeG_keyedDigest] using r.challenges,
      by simpa [initialG_keyedDigest] using r.messages,
      by simpa [totalG_keyedDigest] using r.accepted,
      by simpa [totalG_keyedDigest] using r.balanced, r.same, r.only, r.width⟩

theorem RunG.decoded {G : ByteOracleFn} {kb cb pb : ByteArray} (r : RunG G kb cb pb) :
    ∃ a, decodeBatchPinned pb = some a ∧ PinnedBatchRel (proof pb) a ∧
      Wire.decodeClaims cb = some (Cryptix.CertiFRI.P3.batchClaims a.batch) := by
  have htr : ∀ c, (sys kb).prepCommit = .someCommit c →
      rankedCount (sys kb).prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ r.keyRead
    rw [hc] at ht
    exact rankedCount_of_trailerOk ht
  have hcan : BatchCanonical (proof pb) :=
    Struct.verifyShardsWithFloorG_canonical G htr _ _ _ _ _ _ _ _ _
      (ne_of_eq_of_ne r.accepted (by decide))
  obtain ⟨x, ha, hr⟩ := readBatchProof_decodeBatchPinned pb r.batchRead hcan
  obtain ⟨cs, hd, hcl⟩ := readClaims_decodeClaims cb r.claimRead
  exact ⟨x, ha, hr, (batchClaims_eq (b := x.batch) hr.1.1 hcl
    ((assertSameClaims_eq_one_iff _ _).mp r.same)) ▸ hd⟩

theorem RunG.covered {G : ByteOracleFn} {kb cb pb : ByteArray} {k : Key} {a : PinnedBatch}
    (r : RunG G kb cb pb) (hrel : SysKeyRel (sys kb) k) (hrelB : PinnedBatchRel (proof pb) a)
    (hw : Ix.Cert.MultiStark.KeyBounds.claimLenOk k 10 = true) :
    preambleClaimsOk k a.batch.preamble = true := by
  have hone := claimsAtMostOneOk_of_onlyClaim hrel r.only r.width hw
  have heq := (assertSameClaims_eq_one_iff _ _).mp r.same
  have hflat := claimsRel_batchClaims _ _ hrelB.1.1
  rw [heq] at hflat
  obtain ⟨hA1, hAl⟩ := claimsRel_le hone hflat
  rw [messageLenMax_eq_maxLookupLen hrel] at hAl
  obtain ⟨hbS, hbC, hbM, hbL⟩ := aiurProfile_bounds k
  have hmlen := assertClosurePairs_len _ _ _ 0 (by decide) r.pairs
  have hargs := assertClosurePairs_args _ _ _ _ r.pairs
  simp only [preambleClaimsOk, Stark.Admissible.preambleCoveredOk, hbS, hbC, hbM, hbL,
    Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [← Array.length_toList, ← hrelB.1.1.length_eq, ← shardHeaderListLen_eq]
    simpa [Ix.Cert.MultiStark.MAX_BATCH_SHARDS] using r.cap
  · intro i hi
    have hx := headers_of_flatMap_le hA1 hAl _ (Array.getElem_mem_toList hi)
    exact ⟨hx.1, fun j hj => hx.2 _ (Array.getElem_mem_toList hj)⟩
  · rw [← Array.length_toList, ← hrelB.1.2.1.length_eq]
    simp only [Ix.Cert.MultiStark.MAX_CLOSURE_PAIRS]
    omega
  · intro i hi
    obtain ⟨m, hm, hmrel⟩ := lrel_mem hrelB.1.2.1 (Array.getElem_mem_toList hi)
    obtain ⟨x, y, z, hxyz⟩ := hargs m hm
    rw [wordsRel_size hmrel.1, hxyz]
    simp [u64ListToList]

/-- Oracle-parameterized `WireBridge.FixedChild.ShardTransfer`. -/
def ShardTransferG (qlog : Circuit Goldilocks → Nat) (G : ByteOracleFn) (k : Key) (m : SysKey)
    (S : System Goldilocks Digest) (b : StarkWire.BatchProof) (a : PinnedBatch) : Prop :=
  ∀ (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    ChallengerRel { input := (challengeG G m b).input, output := .nil }
      (lcOfG G (v6BatchInit k) S a).2.2 →
    ExtRel (challengeG G m b).z0 (zOfG G (v6BatchInit k) S a).1 →
    i < 2 ^ 32 →
    (shardHeaderListToList b.headers)[i]? = some h →
    (shardProofListToList b.proofs)[i]? = some p →
    a.batch.proofs[i]? = some P →
    (verifyShardWithFloorG G 1 m h i p (challengeG G m b).input (challengeG G m b).lch
      (challengeG G m b).fch (challengeG G m b).z0 (nextPins (restPinsN b.pinned i))).ok = 1 →
    ShardObligationsQG qlog G (aiurProfile k).multiArity m S p P
      (a.pinned.getD i #[]) (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i

/-- Assemble CertiFRI's pinned batch verifier check under oracle `G` from a fixed-child run and
per-shard transfer obligations. -/
theorem RunG.core {qlog : Circuit Goldilocks → Nat} {G : ByteOracleFn} {kb cb pb : ByteArray}
    {k : Key} {a : PinnedBatch} {S : System Goldilocks Digest}
    (r : RunG G kb cb pb) (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S)
    (hrelB : PinnedBatchRel (proof pb) a)
    (transfer : ShardTransferG qlog G k (sys kb) S (proof pb) a) :
    verifyBatchPinnedOfWith qlog (aiurProfile k).multiArity .v6Batch G (v6BatchInit k) S a =
      true := by
  have hrel := readSystem_decodeKey kb hk r.keyRead
  have hp1 : (sys kb).params.pinning = 1 := by
    change (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1
    rw [hrel.1.2.2.2.2.2.2.2, (keyOk_checks hkey).1]; rfl
  have hbch := r.challenges
  unfold challengeG at hbch
  obtain ⟨hpins, hbeq⟩ := batchChallengesG_pinned G hp1 hbch
  rw [hbeq] at hbch
  have hfs := pinnedFiatShamirG_of_bytes G kb pb hk hS r.keyRead r.batchRead hrelB
    (EntryBuffers.firstSize_of_streamsFitG G hk hS ha r.fit)
    (EntryBuffers.pinnedSize_of_streamsFitG G hk hS ha r.fit) hbch
  dsimp only at hfs
  unfold sys proof at hbeq
  rw [← hbeq] at hfs
  obtain ⟨hz, hlch, hfch, hch⟩ := hfs
  have hm := messagesAcc_bridge hlch hfch hrelB.1.2.1 r.messages
  have hshs := r.accepted
  have htot := r.balanced
  unfold totalG at hshs htot
  have hne := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hHlen := hrelB.1.1.length_eq
  have hPlen := hrelB.1.2.2.length_eq
  simp only [Array.length_toList] at hHlen hPlen
  rw [profile_verifyBatchPinnedOfWith]
  refine verifyBatchPinnedOf_of_parts G _ _ _ _ ?_ ?_ ?_ hm.1 ?_ ?_
  · rw [← hHlen, ← shardHeaderListLen_eq]
    exact r.nonempty
  · rw [← hHlen, ← hPlen, ← shardHeaderListLen_eq, ← shardProofListLen_eq, r.count]
  · refine pinsOk_bridge_preamble hrel (decodeKey_check hk) hS hrelB.1.1 hrelB.2 ?_ hpins
    refine Struct.verifyShardsWithFloorG_headers G _ (fun h _ _ _ _ _ _ _ hok => ?_)
      _ _ _ _ _ _ _ _ _ hne
    obtain ⟨-, -, -, -, -, hact, -, -, hlen⟩ := verifyShardG_ood G hok
    rw [hact]
    exact hlen
  · intro i H P hH hP
    have hi : i < (shardHeaderListToList (proof pb).headers).length := by
      rw [hHlen]; exact (Array.getElem?_eq_some_iff.mp hH).1
    have hj : i < (shardProofListToList (proof pb).proofs).length := by
      rw [hPlen]; exact (Array.getElem?_eq_some_iff.mp hP).1
    have hi' := List.getElem?_eq_getElem hi
    have hj' := List.getElem?_eq_getElem hj
    obtain ⟨H', ht, hh⟩ := lrel_getElem_some hrelB.1.1 hi'
    obtain ⟨P', hu, hp⟩ := lrel_getElem_some hrelB.1.2.2 hj'
    rw [Array.getElem?_toList, hH] at ht
    rw [Array.getElem?_toList, hP] at hu
    cases ht
    cases hu
    have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne i _ _ hi' hj'
    rw [Nat.zero_add] at hok
    have hsh : i < 2 ^ 32 := by
      have hc := r.cap
      rw [shardHeaderListLen_eq] at hc
      omega
    have o := transfer i _ _ _ hch hz hsh hi' hj' hP hok
    exact shardOkPinned_of_verifyShardG G _ hrel hS hok hh hp hlch hfch hch hsh o.bufSize
      (keyCircuits_of_keyOk hk hkey) o.prep o.shape o.zeta o.pinPoint o.tensorCap o.pcs
  · have hsum := verifyShardsG_lastAcc G _ _ _ _ _ _ _ _ _ a.batch.proofs.toList _
      hrelB.1.2.2 hm.2.symm hshs
    rw [(toF3_eq_zero_iff _).mpr htot, Array.foldl_toList] at hsum
    rw [GoldilocksExt3.beq_iff_toModel, GoldilocksExt3.toModel_zero]
    exact hsum.symm

theorem RunG.pow {G : ByteOracleFn} {kb cb pb : ByteArray} {k : Key} {a : PinnedBatch}
    (r : RunG G kb cb pb) (hrel : SysKeyRel (sys kb) k) (hrelB : PinnedBatchRel (proof pb) a) :
    powWitnessesOk k.params a.batch = true := by
  have he := r.count
  rw [shardProofListLen_eq, shardHeaderListLen_eq] at he
  exact powWitnessesOk_bridge hrel hrelB.1.2.2 (Struct.verifyShardsWithFloorG_proofs G _
    (fun _ _ _ _ _ _ _ _ hs => Struct.pow_of_shardG G hs) _ _ _ _ _ _ _ _ _ he
    (ne_of_eq_of_ne r.accepted (by decide)))

theorem RunG.logHeight {G : ByteOracleFn} {kb cb pb : ByteArray} (r : RunG G kb cb pb) :
    ∀ h ∈ shardHeaderListToList (proof pb).headers, ∀ ld, natInList h.logDegrees ld = 1 →
      ld + (sys kb).params.logBlowup ≤ 32 :=
  Struct.verifyShardsWithFloorG_headers G _
    (fun _ _ _ _ _ _ _ _ hs => Struct.verifyShardG_logDegrees G hs)
    _ _ _ _ _ _ _ _ _ (ne_of_eq_of_ne r.accepted (by decide))

/-! ## Section 5: Fixed-child runnable checks and input layout (`FixedChildChecks`) -/

open Cryptix.CertiFRI.Exec.Stark in
/-- Oracle-parameterized `WireBridge.inputLayoutOk_of_shard`. -/
theorem inputLayoutOk_of_shardG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {S : System Goldilocks Digest} (hrel : SysKeyRel m k) (hchk : k.check = true)
    (hs : k.toPinnedSystem = some S) (hrank : OptIdxRanked 0 m.prepIndices)
    (hfixed : S.FixedOk) (hp1 : m.params.pinning = 1)
    (hK : ∀ kc ∈ k.circuits.toList, kc.maxConstraintDegree ≤ 33)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) (hprep : PrepOk p.preprocessedOpened)
    {ζ z0 : GoldilocksExt3} {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Circuit Goldilocks → Nat} (hshape : shapeOkWith qlog S P = true)
    (hpins : Stark.shardPinsOk S P.active pins = true) (hfa : FixedActive S P.active)
    (hmshape : shardMirrorShapeOk m p = true)
    (hlay : proofLayoutOk (claimShape (openingClaimsPinned S P ζ z0 pins)) P.openingProof = true)
    {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hbuf : pcsBufferOk s S.fri (openingClaimsPinned S P ζ z0 pins) P.openingProof = true) :
    inputLayoutOk (Struct.shardPcsArgsG G m p input shard z0m pinsM) S.fri
      (openingClaimsPinned S P ζ z0 pins) P.openingProof = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G hok
  obtain ⟨hsc, hsp, -⟩ := Struct.verifyShardG_select G hok
  have hpo := hsa.pinned_openings_ok
  rw [hp1] at hpo
  obtain ⟨-, hnone, hsome⟩ := pinnedOpenings_parts hpo
  have hFix := fixedClaimsRel_of_pinnedWith hrel hchk hs hrank hP hshape hfa hsc hsp
    hsa.prep_presence_match hpr hpins hpo ζ z0
  have hcl := claimsShapeOk_of_layoutWith hshape hfixed hpins hfa hlay
  have hsd := shapeDegrees_of_claimsShapeOk hP hcl
  have hshapeEq := claimShape_openingClaimsPinnedWith S P hshape hfixed ζ z0 pins hpins
  have hdeg : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
  rw [hdeg] at hshapeEq
  obtain ⟨hiw, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hmshape
  have hlb : S.fri.logBlowup = m.params.logBlowup := by
    rw [toPinnedSystem_fri hs, hrel.1.1]; rfl
  have hLD : natListToList p.logDegrees = P.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  obtain ⟨hasz, hldsz, -, -⟩ := shapeOk_facts hshape
  have htl := toList_openingClaimsPinned S P ζ z0 pins
  have hsize3 : (openingClaimsPinned S P ζ z0 pins).size =
      3 + ((openingClaimsPinned S P ζ z0 pins).toList.drop 3).length := by
    have := congrArg List.length htl
    simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList] at this
    omega
  have hAlg : (Struct.shardPcsArgsG G m p input shard z0m pinsM).logGmax =
      proofNumRounds p.openingProof + m.params.logBlowup := logGmax_of_shape hsch hf
  have hAprep : (Struct.shardPcsArgsG G m p input shard z0m pinsM).prepOpt =
      (pinnedOpenings 1 z0m p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt := by
    show (pinnedOpenings m.params.pinning _ _ _ _ _ _ _ _).prepOpt = _
    rw [hp1]
  have hn : logMaxHeight S.fri.logBlowup (claimShape (openingClaimsPinned S P ζ z0 pins)) =
      (Struct.shardPcsArgsG G m p input shard z0m pinsM).logGmax := by
    rw [hlb, logMaxHeight_of_treeDepthOk hsd hd, hAlg]
  have hmax : (natListToList (heightsAll p.logDegrees m.params.logBlowup)).foldr max 0 =
      (Struct.shardPcsArgsG G m p input shard z0m pinsM).logGmax := by
    rw [← logMaxHeight_eq hsd, ← hlb, hn]
  have hall : ∀ x ∈ natListToList p.logDegrees,
      x + m.params.logBlowup ≤ (Struct.shardPcsArgsG G m p input shard z0m pinsM).logGmax := by
    intro x hx
    rw [← hmax, natListToList_heightsAll]
    exact le_foldr_max (List.mem_map_of_mem hx)
  have hprepD : prepDepth (Struct.shardPcsArgsG G m p input shard z0m pinsM) ≤
      (Struct.shardPcsArgsG G m p input shard z0m pinsM).logGmax := by
    show heightsMax (heightsPrep p.logDegrees m.params.logBlowup
      (selectActivePrep m.prepIndices p.active).prepIndices) ≤ _
    rw [heightsMax_eq_foldr, natListToList_heightsPrep]
    refine foldr_max_le fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hall y (prepLds_mem _ _ y hy)
  have hcount : (openingClaimsPinned S P ζ z0 pins).size =
      3 + prepCount (Struct.shardPcsArgsG G m p input shard z0m pinsM).prepOpt := by
    rw [hsize3, hAprep]
    rcases hsa.prep_presence_match with ⟨-, hpp⟩ | ⟨cm, r, -, hpp⟩
    · have h3 : (openingClaimsPinned S P ζ z0 pins).toList.drop 3 = [] := by
        have h := hFix; rw [hnone hpp] at h; exact h
      rw [h3, hnone hpp]; rfl
    · obtain ⟨-, hpo'⟩ := hsome r hpp
      have h := hFix; rw [hpo'] at h
      obtain ⟨c4, fl, h3, -⟩ := h
      rw [h3, hpo']; rfl
  have hio : P.openingProof.inputOpenings.size = (openingClaimsPinned S P ζ z0 pins).size := by
    have h := hlay
    simp only [proofLayoutOk, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1]; simp [claimShape]
  have hne : (activeIndices P.active).length ≠ 0 := by
    have hcl' := hcl
    simp only [claimsShapeOk, Bool.and_eq_true] at hcl'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcl'
    obtain ⟨x, hx⟩ : ∃ x, x ∈ (claimShape (openingClaimsPinned S P ζ z0 pins)).flatten := by
      cases hh : (claimShape (openingClaimsPinned S P ζ z0 pins)).flatten with
      | nil => rw [hh] at hfl; simp at hfl
      | cons x _ => exact ⟨x, List.mem_cons_self⟩
    have h1 := hsd.1 x hx
    rw [hLD] at h1
    have := List.length_pos_of_mem h1
    rw [Array.length_toList] at this
    omega
  have hF := hP.2.2.2.2.2.2.1
  have hW := (inputWidthsOk_spec _ _ _ _ _).mp hiw
  simp only [inputLayoutOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨hcount, hn⟩, hprepD⟩, fun b hb => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, (openingClaimsPinned S P ζ z0 pins)[b]? = some c :=
    ⟨_, Array.getElem?_eq_getElem hb⟩
  obtain ⟨o, ho⟩ : ∃ o, P.openingProof.inputOpenings[b]? = some o :=
    ⟨_, Array.getElem?_eq_getElem (hio ▸ hb)⟩
  rw [hc, ho]
  show batchLayoutOk _ _ _ b c o = true
  obtain ⟨bo, hbo, hrelo⟩ := LRel.getElem?_some_right hF.2.2.1
    (show P.openingProof.inputOpenings.toList[b]? = some o by rw [Array.getElem?_toList]; exact ho)
  obtain ⟨w, hwb, hwo⟩ : ∃ w,
      [keyMainWidths (selectActiveCircuits m.circuits p.active).circuits,
        keyStage2Widths (selectActiveCircuits m.circuits p.active).circuits,
        keyQuotientWidths (selectActiveCircuits m.circuits p.active).circuits,
        keyPrepWidths (selectActiveCircuits m.circuits p.active).circuits
          (selectActivePrep m.prepIndices p.active).prepIndices][b]? = some w ∧
        OpeningWidths bo w := by
    rcases hW with hW | hW
    · obtain ⟨w, hw1, hw2⟩ := LRel.getElem?_some hW hbo
      refine ⟨w, ?_, hw2⟩
      have hb3 : b < 3 := by simpa using (List.getElem?_eq_some_iff.mp hw1).1
      obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      all_goals simpa using hw1
    · exact LRel.getElem?_some hW hbo
  have hcomm : ∀ {j : Nat} {c' : CommitmentOpening GoldilocksExt3 Digest},
      (openingClaimsPinned S P ζ z0 pins)[j]? = some c' → j < 3 →
      c'.commitment = [P.stage1Commit, P.stage2Commit, P.quotientCommit].getD j default := by
    intro j c' h hj
    rw [← Array.getElem?_toList, htl] at h
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at h
      subst h; rfl
  obtain rfl | rfl | rfl | rfl | h4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b := by omega
  · have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hwb; subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.1
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_widths, keyMainWidths_eq]
      exact selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.mainWidth) fun _ _ _ h => h.1
  · have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb; subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.2.1
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_widths, keyStage2Widths_eq]
      exact selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.stage2Width)
        fun _ _ _ h => h.2.2.2.2.2.2.2.2.2
  · have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb; subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.2.2.1
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_widths, keyQuotientWidths_eq]
      refine selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.quotientDegree * 3)
        fun x y hy h => ?_
      rw [h.2.2.2.1, quotientDegreeOf_eq (hK y hy)]
      show _ = (max y.maxConstraintDegree 2 - 1).nextPowerOfTwo * 3
      omega
  · rcases hsa.prep_presence_match with ⟨-, hpp⟩ | ⟨cm, r, hmc, hpp⟩
    · exfalso
      rw [hcount, hAprep, hnone hpp] at hb
      simp [prepCount] at hb
    obtain ⟨happ, hpo'⟩ := hsome r hpp
    have h := hFix; rw [hpo'] at h
    obtain ⟨c4, fl, h3, hmat, hlds, hround⟩ := h
    obtain ⟨dg, hdg, hcm⟩ : ∃ dg, S.preprocessedCommit = some dg ∧
        cm = .cons (digestBytesOf dg) .nil := by
      have hcr := hrel.2.2.1; rw [hmc] at hcr
      rcases (pinnedSystem_spec hs).2 with ⟨hk0, -⟩ | ⟨cap, dg, hk0, hcap, hsys⟩
      · rw [hk0] at hcr; exact hcr.elim
      · rw [hk0] at hcr
        refine ⟨dg, hsys, ?_⟩
        simp only [CommitRel, hcap] at hcr
        cases cm with
        | nil => simp [digestBytesListToList, LRel] at hcr
        | cons x rest =>
          cases rest with
          | cons _ _ => simp [digestBytesListToList, LRel] at hcr
          | nil =>
            simp only [digestBytesListToList, LRel, DigestRel, and_true] at hcr
            rw [hcr]
    have hcc : c = c4 := by
      have h0 : ((openingClaimsPinned S P ζ z0 pins).toList.drop 3)[0]? = some c := by
        rw [List.getElem?_drop]; simpa using hc
      rw [h3] at h0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      exact h0.symm
    subst hcc
    have hc4 : c.commitment = dg := by
      have h := drop3_openingClaimsPinned P ζ z0 pins hdg
      rw [h3] at h
      simp only [List.cons.injEq, and_true] at h
      rw [h]
    have hfl : fl ≠ [] := by
      intro h0
      rw [h0] at hround
      have hr0 : r ≠ .nil := by rintro rfl; rw [hpp] at hprep; exact hprep
      have hne' := appendPinRows_round_ne hr0 happ
      cases hh : openedRoundToList (appendPinRows r (splitPins
          (selectActiveCircuits m.circuits p.active).circuits
          (selectActivePrep m.prepIndices p.active).prepIndices pinsM).fixeds).round with
      | nil => exact hne' hh
      | cons _ _ => rw [hh] at hround; exact hround
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb; subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · show optCommitCap m.prepCommit = _; rw [hmc, hc4]; exact hcm
    · rw [claimShape_getD hc, batchDims_size, List.length_map, hmat, List.length_map]
      exact fun h0 => hfl (List.eq_nil_of_length_eq_zero h0)
    · rw [claimShape_getD hc, batchDims_heights, List.map_map, hmat, List.map_map]
      show _ = natListToList (heightsPrep p.logDegrees m.params.logBlowup
        (selectActivePrep m.prepIndices p.active).prepIndices)
      rw [natListToList_heightsPrep, hlds, List.map_map, hlb]; rfl
    · show (natListToList (heightsPrep p.logDegrees m.params.logBlowup
        (selectActivePrep m.prepIndices p.active).prepIndices)).foldr max 0 =
          heightsMax (heightsPrep p.logDegrees m.params.logBlowup
            (selectActivePrep m.prepIndices p.active).prepIndices)
      exact (heightsMax_eq_foldr _).symm
    · rw [hshapeEq, starkShapePinned_getD3 _ _ _ _ hdg, batchDims_widths, fixedShapesPinned_widths,
        certSel_range_eq_active S hasz hfa, keyPrepWidths_eq,
        activeSel_eq hrel hchk hs hP.1 hsc hsp, List.filterMap_map]
      rfl
  · exfalso
    have : prepCount (Struct.shardPcsArgsG G m p input shard z0m pinsM).prepOpt ≤ 1 := by
      cases (Struct.shardPcsArgsG G m p input shard z0m pinsM).prepOpt <;> simp [prepCount]
    omega

/-- Oracle-parameterized `WireBridge.MirrorPcsShard`. -/
structure MirrorPcsShardG (G : ByteOracleFn) (k : Key) (m : SysKey)
    (S : System Goldilocks Digest) (mb : StarkWire.BatchProof) (a : PinnedBatch) (i : Nat)
    (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Prop where
  layout : pcsLayoutOk (Struct.mirrorShardArgsG G m mb i p) S.fri
    (shardClaimsG G k S a i P) = true
  witnessBytes : witnessBytesOk p.openingProof = true
  pcsBuffer : pcsBufferOk
    (mainChallenges (challengerOf .v6Batch G) (shardStateG G k S a i) P).state S.fri
    (shardClaimsG G k S a i P) P.openingProof = true

/-- Oracle-parameterized `WireBridge.MirrorRunnableAtQ`. -/
structure MirrorRunnableAtQG (qlog : Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  checks : RunnableChecksQG qlog G k m S mb a
  pcs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorPcsShardG G k m S mb a i p P

/-- Oracle-parameterized `WireBridge.MirrorInputShard`. -/
structure MirrorInputShardG (G : ByteOracleFn) (k : Key) (m : SysKey)
    (S : System Goldilocks Digest) (mb : StarkWire.BatchProof) (a : PinnedBatch) (i : Nat)
    (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Prop where
  inputLayout : inputLayoutOk (Struct.mirrorShardArgsG G m mb i p) S.fri
    (shardClaimsG G k S a i P) P.openingProof = true
  openedBytes : openedBytesOk p.openingProof = true

/-- Oracle-parameterized `WireBridge.MirrorRunnableFullAtQ`. -/
structure MirrorRunnableFullAtQG (qlog : Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  base : MirrorRunnableAtQG qlog G k m S mb a
  inputs : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    MirrorInputShardG G k m S mb a i p P

/-- Oracle-parameterized `WireBridge.mirrorRunnableFullAtQ_of_fixed`. -/
theorem mirrorRunnableFullAtQG_of_fixed {qlog : Circuit Goldilocks → Nat} {G : ByteOracleFn}
    {kb pb : ByteArray} {k : Key} {a : PinnedBatch} {S : System Goldilocks Digest}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S)
    (hrelB : PinnedBatchRel (proof pb) a)
    (hsys1 : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (hplen : shardProofListLen (proof pb).proofs = shardHeaderListLen (proof pb).headers)
    (hshs : (totalG G (sys kb) (proof pb)).ok = 1)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    (hcov : preambleClaimsOk k a.batch.preamble = true)
    (hpinsAt : ∀ (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof)
        (P : Wire.ShardProof),
      (shardHeaderListToList (proof pb).headers)[i]? = some h →
      (shardProofListToList (proof pb).proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      (verifyShardWithFloorG G 1 (sys kb) h i p (challengeG G (sys kb) (proof pb)).input
        (challengeG G (sys kb) (proof pb)).lch (challengeG G (sys kb) (proof pb)).fch
        (challengeG G (sys kb) (proof pb)).z0 (nextPins (restPinsN (proof pb).pinned i))).ok = 1 →
      Stark.shardPinsOk S P.active (a.pinned.getD i #[]) = true ∧ FixedActive S P.active)
    (hrest : restDerivedBQG qlog G kb pb k = true) :
    MirrorRunnableFullAtQG qlog G k (sys kb) S (proof pb) a := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, hmw⟩ := keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  obtain ⟨hfixed, hheight, -⟩ := System.admissible_sound hadm
  have hrel := readSystem_decodeKey kb hk hsys1
  have hp1 : (sys kb).params.pinning = 1 := by
    change (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hK : ∀ kc ∈ k.circuits.toList, kc.maxConstraintDegree ≤ 33 :=
    fun kc hkc => (keyCircuits_of_keyOk hk hkey kc hkc).2.2
  have hrank : OptIdxRanked 0 (sys kb).prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (sys kb).prepCommit = .someCommit c →
      rankedCount (sys kb).prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ hsys1
    rw [hc] at ht
    exact rankedCount_of_trailerOk ht
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hcan := Struct.verifyShardsWithFloorG_canonical G htr _ _ _ _ _ _ _ _ _ hne0
  simp only [Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk, hk, hS] at hbounds
  simp only [restDerivedBQG, ha, hS, restDerivedAtBQG, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, List.mem_range] at hrest
  obtain ⟨⟨⟨hfirst, hpinned⟩, -⟩, hall⟩ := hrest
  have hcoreAt : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      (shardProofListToList (proof pb).proofs)[i]? = some p → a.batch.proofs[i]? = some P →
      shardCoreBQG qlog G k (sys kb) S a i p P = true ∧
      proofLayoutOk (claimShape (shardClaimsG G k S a i P)) P.openingProof = true ∧
      pcsLayoutOk (Struct.mirrorShardArgsG G (sys kb) (proof pb) i p) S.fri
        (shardClaimsG G k S a i P) = true ∧
      inputLayoutOk (Struct.mirrorShardArgsG G (sys kb) (proof pb) i p) S.fri
        (shardClaimsG G k S a i P) P.openingProof = true ∧
      tensorCapOk S.fri (claimShape (shardClaimsG G k S a i P)) = true := by
    intro i p P hp hP
    have hi : i < (shardProofListToList (proof pb).proofs).length :=
      (List.getElem?_eq_some_iff.mp hp).1
    have hcore := hall i hi
    simp only [hp, hP] at hcore
    have hchecks := hcore
    simp only [shardCoreBQG, Bool.and_eq_true] at hchecks
    obtain ⟨⟨⟨⟨⟨⟨⟨-, hshape⟩, -⟩, -⟩, hms⟩, -⟩, hbuf⟩, -⟩ := hchecks
    have hih : i < (shardHeaderListToList (proof pb).headers).length := by
      rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hi
    have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
    rw [Nat.zero_add] at hok
    obtain ⟨hpins, hfa⟩ := hpinsAt i _ p P (List.getElem?_eq_getElem hih) hp hP hok
    obtain ⟨P', hP', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
    rw [Array.getElem?_toList, hP] at hP'; cases hP'
    have hprep : PrepOk p.preprocessedOpened := (hcan.2 p (List.mem_of_getElem? hp)).2.2
    have hpr := pins_rel hrelB.2 i
    have hcap : tensorCapOk S.fri (claimShape (shardClaimsG G k S a i P)) = true :=
      Ix.Cert.MultiStark.KeyBounds.tensorCapOk_of_keyOk S P hbounds hshape hfixed
        hheight _ _ _ hpins
    have hlay : proofLayoutOk (claimShape (shardClaimsG G k S a i P)) P.openingProof = true :=
      Struct.proofLayoutOk_of_shardG G hrel (decodeKey_check hk) hS hrank hfixed hp1
        hok hPrel hpr hshape hpins hfa _ _
    have hpcsLay : pcsLayoutOk (Struct.mirrorShardArgsG G (sys kb) (proof pb) i p) S.fri
        (shardClaimsG G k S a i P) = true :=
      Struct.pcsLayoutOk_of_shardG G hrel (decodeKey_check hk) hS hrank hp1 hmw
        hok hPrel hpr hshape hpins hfa _ _
    have hinLay := inputLayoutOk_of_shardG G hrel (decodeKey_check hk) hS hrank hfixed hp1 hK
      hok hPrel hprep hpr hshape hpins hfa hms hlay hbuf
    exact ⟨hcore, hlay, hpcsLay, hinLay, hcap⟩
  refine ⟨⟨⟨hcov, hfirst, hpinned, fun i p P hp hP => ?_⟩, fun i p P hp hP => ?_⟩,
    fun i p P hp hP => ?_⟩
  · obtain ⟨hcore, hlay, -, -, hcap⟩ := hcoreAt i p P hp hP
    simp only [shardCoreBQG, Bool.and_eq_true, decide_eq_true_eq] at hcore
    obtain ⟨⟨⟨⟨⟨⟨⟨hbuf, hshape⟩, hzeta⟩, hpp⟩, hms⟩, -⟩, -⟩, -⟩ := hcore
    exact ⟨hbuf, hshape, hzeta, hpp, hcap, hlay, hms⟩
  · obtain ⟨hcore, -, hpcsLay, -, -⟩ := hcoreAt i p P hp hP
    simp only [shardCoreBQG, Bool.and_eq_true] at hcore
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hwit⟩, hbuf⟩, -⟩ := hcore
    exact ⟨hpcsLay, hwit, hbuf⟩
  · obtain ⟨hcore, -, -, hinLay, -⟩ := hcoreAt i p P hp hP
    simp only [shardCoreBQG, Bool.and_eq_true] at hcore
    exact ⟨hinLay, hcore.2⟩

/-! ## Section 6: Fixed-child weak shard checks (`WireBridge.FixedChildWeak`) -/

private theorem shardPins_at {cs : SysCircuitList} {ps : OptIdxList}
    {hs : ShardHeaderList} {rs : OpenedRound} {i : Nat} {h : StarkWire.ShardHeader}
    (ok : CompressWrapPure.pinsOk cs ps hs rs = 1)
    (hh : (shardHeaderListToList hs)[i]? = some h) :
    CompressWrapPure.shardPinsOk cs ps h.active (nextPins (restPinsN rs i)) = 1 := by
  induction hs generalizing rs i with
  | nil => simp [shardHeaderListToList] at hh
  | cons a hs ih =>
    cases rs with
    | nil => simp [CompressWrapPure.pinsOk] at ok
    | cons r rs =>
      simp only [CompressWrapPure.pinsOk] at ok
      split at ok
      · contradiction
      next hn =>
        cases i with
        | zero =>
          simp only [shardHeaderListToList, List.getElem?_cons_zero, Option.some.injEq] at hh
          subst h
          exact (shardPinsOk_ok01 cs ps a.active r).resolve_left (fun e => hn (beq_iff_eq.mpr e))
        | succ i => exact ih (rs := rs) (i := i) ok hh

/-- Oracle-parameterized `WireBridge.pins_fixedActive_of_fixed`. -/
theorem pins_fixedActive_of_fixedG (G : ByteOracleFn)
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch} {i : Nat}
    {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hS : k.toPinnedSystem = some S)
    (hp1 : m.params.pinning = 1) (hrelB : PinnedBatchRel mb a)
    (hbch : (challengeG G m mb).ok = 1)
    (hh : (shardHeaderListToList mb.headers)[i]? = some h)
    (hp : (shardProofListToList mb.proofs)[i]? = some p) (hP : a.batch.proofs[i]? = some P)
    (hok : (verifyShardWithFloorG G 1 m h i p (challengeG G m mb).input (challengeG G m mb).lch
      (challengeG G m mb).fch (challengeG G m mb).z0 (nextPins (restPinsN mb.pinned i))).ok = 1) :
    Stark.shardPinsOk S P.active (a.pinned.getD i #[]) = true ∧ FixedActive S P.active := by
  obtain ⟨P', hP', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList, hP] at hP'; cases hP'
  obtain ⟨hsc, hsp, -, -, -, hact, -, -, hlen⟩ := verifyShardG_ood G hok
  have hpr := pins_rel hrelB.2 i
  have hcheck := shardPins_at (batchChallengesG_pinned G hp1 hbch).1 hh
  rw [hact] at hcheck
  have hpins := shardPinsOk_bridge hrel hchk hS hPrel.1 hlen hpr hcheck
  have hfa : FixedActive S P.active := by
    obtain ⟨H, -, -⟩ := lrel_getElem_some hrelB.1.1 hh
    have all := fixedActive_header hrel hS (h := { H with active := P.active }) hPrel.1 hsc hsp
    intro ci hci hsome
    have yes := List.all_eq_true.mp all ci (List.mem_range.mpr hci)
    simp only [Admissible.hasFixed, hsome, Bool.true_or, Bool.not_true, Bool.or_false] at yes
    exact yes
  exact ⟨hpins, hfa⟩

/-- `zetaOk` follows from an accepted `verifyShardG G` shard (arbitrary `G`). -/
theorem zetaOk_of_verifyShardG (G : ByteOracleFn) {m : SysKey} {header : StarkWire.ShardHeader}
    {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl}
    {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0 pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hch : ChallengerRel { input := input, output := .nil } s)
    (hsh : shard < 2 ^ 32)
    (hsz : ((challengerOf .v6Batch G).observeAll ((challengerOf .v6Batch G).observe s
      (observeNat shard)) (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    (hcount : (activeIndices P.active).length ≤ P.logDegrees.size) :
    zetaOk P (mainChallenges (challengerOf .v6Batch G)
      ((challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G hok
  obtain ⟨-, -, hfs, -, hood, -⟩ := verifyShardG_ood G hok
  obtain ⟨-, hze, -⟩ := shardFiatShamirG_bridge G hch hsh hP.2.2.1 hP.2.2.2.1
    hP.2.2.2.2.1 hsz hfs
  have hzm := toF3_of_extRel hze
  have hlds : natListToList p.logDegrees = P.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  unfold zetaOk
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range]
  refine ⟨?_, fun pos hpos => ?_⟩
  · cases hb : ((mainChallenges (challengerOf .v6Batch G)
        ((challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta == 0)
    · rfl
    · exfalso
      have h0 := (GoldilocksExt3.beq_iff_toModel _ 0).mp hb
      rw [toModel_zero_ext, ← hzm, toF3_eq_zero_iff] at h0
      exact hsa.zeta_not_zero h0
  · have hpos' : pos < P.logDegrees.size := lt_of_lt_of_le hpos hcount
    set k := P.logDegrees.getD pos 0 with hk
    have hkmem : k ∈ natListToList p.logDegrees := by
      rw [hlds, hk, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos', Option.getD_some]
      exact Array.getElem_mem_toList hpos'
    have hvan := WireBridge.cw_oodLoop_zeta_pow _ _ _ _ _ _ _ _ _ _ _ _ _ hood k hkmem
    cases hb : (fieldPowTwo (mainChallenges (challengerOf .v6Batch G)
        ((challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta k == 1)
    · rfl
    · exfalso
      have h1 := (GoldilocksExt3.beq_iff_toModel _ 1).mp hb
      rw [toModel_fieldPowTwo, toModel_one_ext, ← hzm, ← toF3_extExpPow2] at h1
      have hsub : toF3 (extSub (extExpPow2 (shardFiatShamirG G input shard p.commitments.stage2
          p.commitments.quotient p.intermediateAccs).zeta k) extOne) = 0 := by
        rw [toF3_extSub, h1, toF3_extOne, sub_self]
      exact hvan ((toF3_eq_zero_iff _).mp hsub)

/-- Weak shape check `shapeOkWith (fun _ => 0)` follows from an accepted `verifyShardWithFloorG G 1`
shard under a valid key (arbitrary `G`). -/
theorem shapeOkWeak_of_verifyShardG (G : ByteOracleFn) {m : SysKey} {k : Key}
    {S : System Goldilocks Digest} (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S)
    (hkc : k.check = true) (hkey : keyOk k = true) (hrank : OptIdxRanked 0 m.prepIndices)
    (htr : ∀ c, m.prepCommit = .someCommit c → rankedCount m.prepIndices ≠ 0)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0 pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) (hfa : FixedActive S P.active) :
    shapeOkWith (fun _ => 0) S P = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G hok
  obtain ⟨hsc, hsp, -, -, hood, -⟩ := verifyShardG_ood G hok
  obtain ⟨hpin, -, hfp, -, -, hlb4, -⟩ := WireBridge.cw_keyOk_params hkey
  have hK := keyCircuits_of_check hkc hlb4
  obtain ⟨hsysc, hsysi⟩ := toPinnedSystem_fields hS
  obtain ⟨hbl, -⟩ := fixedActive_of_select _ _ _ _ _ _ hrel.2.1 hrel.2.2.2 hP.1 hsc hsp
  have hactSize : P.active.size = S.circuits.size := by
    rw [hsysc, Array.size_map, ← Array.length_toList, hbl, Array.length_toList]
  have hsel := select_rel m.circuits p.active k.circuits.toList P.active.toList 0
    (by simpa using hrel.2.1) hP.1 hsc
  rw [← activeIndices_eq] at hsel
  have hactLen : sysCircuitListLen (selectActiveCircuits m.circuits p.active).circuits =
      (activeIndices P.active).length := by
    rw [sysCircuitListLen_eq, hsel.length_eq, List.length_map]
  obtain ⟨hldLen, haccLen, hs1Len, hs2Len, hqLen, hprepLen⟩ :=
    WireBridge.cw_oodLoop_lengths _ _ _ _ _ _ _ _ _ _ _ _ _ hood
  have hPacc : P.intermediateAccumulators.size = (activeIndices P.active).length := by
    rw [← extListRel_len hP.2.2.2.2.1, haccLen, hactLen]
  have hPld : P.logDegrees.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.1.length_eq, ← natListLen_eq, hldLen, hactLen]
  have hPs1 : P.stage1Opened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.2.2.1.length_eq, WireBridge.cw_openedRoundLen_eq', hs1Len,
      hactLen]
  have hPs2 : P.stage2Opened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.2.2.2.length_eq, WireBridge.cw_openedRoundLen_eq', hs2Len,
      hactLen]
  have hPq : P.quotientOpened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.1.length_eq, WireBridge.cw_openedRoundLen_eq', hqLen,
      hactLen]
  have hactNE : (activeIndices P.active).isEmpty = false := by
    have hpos : (activeIndices P.active).length ≠ 0 := by
      rw [← hactLen, ← haccLen]; exact hsa.numCircuits_pos
    cases hact : activeIndices P.active with
    | nil => simp [hact] at hpos
    | cons _ _ => rfl
  have hcircNE : S.circuits.size ≠ 0 := by
    intro hz
    have ha0 : P.active.size = 0 := hactSize.trans hz
    have : activeIndices P.active = [] := by simp [activeIndices, ha0]
    simp [this] at hactNE
  have hnumPrep : rankedCount m.prepIndices =
      (S.preprocessedIndices.toList.filter Option.isSome).length := by
    rw [hsysi]; exact WireBridge.cw_rankedCount_eq_filter_isSome m.prepIndices k.preprocessedIndices.toList hrel.2.2.2
  have hselRank : rankedCount (selectActivePrep m.prepIndices p.active).prepIndices =
      rankedCount m.prepIndices :=
    selectActivePrep_rankedCount m.prepIndices p.active (by rw [hsp]; decide)
  have hcommitEq : S.preprocessedCommit.isNone =
      ((S.preprocessedIndices.toList.filter Option.isSome).length == 0) := by
    rw [WireBridge.cw_toPinnedSystem_prepCommit_isNone hS, ← hnumPrep]
    rcases hsa.prep_presence_match with ⟨hmc, hpo⟩ | ⟨c, r, hmc, hpo⟩
    · have hkn : k.preprocessedCommit = none := by
        have hc := hrel.2.2.1; rw [hmc] at hc
        cases hkp : k.preprocessedCommit with
        | none => rfl
        | some _ => rw [hkp] at hc; exact absurd hc id
      rw [hpo] at hprepLen
      rw [hkn, ← hselRank, hprepLen]; rfl
    · have hks : ∃ cap, k.preprocessedCommit = some cap := by
        have hc := hrel.2.2.1; rw [hmc] at hc
        cases hkp : k.preprocessedCommit with
        | none => rw [hkp] at hc; exact absurd hc id
        | some cap => exact ⟨cap, rfl⟩
      obtain ⟨cap, hkp⟩ := hks
      have hne0 := htr c hmc
      rw [hkp]; simp [hne0]
  have hPprep : P.preprocessedOpened.size =
      (S.preprocessedIndices.toList.filter Option.isSome).length := by
    rw [← hnumPrep, ← hselRank]
    have hprel := hP.2.2.2.2.2.2.2.2.1
    cases hpo : p.preprocessedOpened with
    | noPreprocessed =>
      rw [hpo] at hprepLen hprel; simp [PrepRel] at hprel; rw [hprel, hprepLen]; rfl
    | somePreprocessed r =>
      rw [hpo] at hprepLen hprel; simp only [PrepRel] at hprel
      rw [← Array.length_toList, ← hprel.length_eq, WireBridge.cw_openedRoundLen_eq', hprepLen]
  have hmaxD : S.maxLogDegree = 32 - m.params.logBlowup := by
    rw [WireBridge.cw_toPinnedSystem_maxLogDegree hS, toPinnedSystem_fri hS, hrel.1.1]; rfl
  have hshapeAt := WireBridge.cw_oodLoop_shapeAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ P.stage1Opened P.stage2Opened
    P.quotientOpened P.logDegrees 0 hood hsel
    (by simpa using hP.2.2.2.2.2.1) (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.2.2.1)
    (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.2.2.2) (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.1)
  have hidxRel : LRel IdxRel (optIdxListToList m.prepIndices) S.preprocessedIndices.toList := by
    rw [hsysi]; exact hrel.2.2.2
  have hoOpt : OptAt p.preprocessedOpened (P.preprocessedOpened.toList.drop 0) := by
    have hprel := hP.2.2.2.2.2.2.2.2.1
    cases hpo : p.preprocessedOpened with
    | noPreprocessed => trivial
    | somePreprocessed r => rw [hpo] at hprel; simpa [OptAt, PrepRel, RoundRel] using hprel
  unfold shapeOkWith
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, decide_eq_true_eq, Nat.add_zero]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcircNE, hactSize⟩, hactNE⟩, hPld⟩, hcommitEq⟩, hPprep⟩, hPs1⟩, hPs2⟩,
    hPq⟩, hPacc⟩, ?_⟩, ?_⟩
  · intro ci hci
    cases hpi : S.preprocessedIndices.getD ci none with
    | none => simp
    | some slot =>
      have ha := hfa ci hci (by simp [hpi])
      simp [ha]
  · intro pair hmem
    rcases pair with ⟨ci, pos⟩
    obtain ⟨hposLt, hgetEq⟩ := WireBridge.cw_mem_zipIdx_spec hmem
    have hciLtA : ci < P.active.size := lt_of_mem_activeIndices' (List.mem_of_getElem? hgetEq)
    have hciLtK : ci < k.circuits.size := by
      rw [hactSize, hsysc, Array.size_map] at hciLtA; exact hciLtA
    have hkcGet : ((activeIndices P.active).map fun i => k.circuits.toList.getD i default).getD pos
        default = k.circuits.getD ci default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hgetEq, Option.map_some, Option.getD_some,
        Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
    have hSc : S.circuits.getD ci default = (k.circuits.getD ci default).toCircuit := by
      rw [hsysc, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_map, Array.getElem?_eq_getElem hciLtK, Option.map_some, Option.getD_some,
        Option.getD_some]
    have hKci : (k.circuits.getD ci default).maxConstraintDegree ≤ 33 := by
      apply (hK (k.circuits.getD ci default) ?_).2.2
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hciLtK, Option.getD_some]
      exact Array.getElem_mem_toList hciLtK
    obtain ⟨hph, hs1ok, hs2ok, hqok, hprok, hpw0, hpw1⟩ := hshapeAt pos (by simpa using hposLt)
    simp only [Nat.zero_add, hkcGet] at hph hs1ok hs2ok hqok hprok hpw0 hpw1
    have hkle : P.logDegrees.getD pos 0 ≤ S.maxLogDegree := by
      have hposP : pos < P.logDegrees.size := hPld ▸ hposLt
      have hkmem : P.logDegrees.getD pos 0 ∈ natListToList p.logDegrees := by
        rw [lrel_eq hP.2.2.2.2.2.1, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hposP, Option.getD_some]
        exact Array.getElem_mem_toList hposP
      have hfit := hsa.pcs_accepted.heights_fit _ (WireBridge.cw_natInList_of_mem' hkmem)
      have hle32 := hsa.pcs_accepted.logGmax_le_32
      omega
    have hdeg3 : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
    have hqdEq : (k.circuits.getD ci default).toCircuit.quotientDegree =
        quotientDegreeOf (k.circuits.getD ci default).maxConstraintDegree := by
      simp only [KeyCircuit.toCircuit]
      exact (quotientDegreeOf_eq hKci).symm
    refine ⟨⟨⟨⟨⟨⟨hkle, hkle⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hSc]; simp only [KeyCircuit.toCircuit, Bool.or_eq_true, beq_iff_eq]; exact hph
    · rw [hSc]; exact hs1ok
    · rw [hSc]; exact hs2ok
    · cases hpi : S.preprocessedIndices.getD ci none with
      | none => simp
      | some slot =>
        simp only [Option.isNone_some, Bool.false_or]
        have hgetCi : (activeList P.active.toList).getD pos 0 = ci := by
          rw [← activeIndices_eq_activeList, List.getD_eq_getElem?_getD, hgetEq]; rfl
        have hposAL : pos < (activeList P.active.toList).length := by
          rwa [← activeIndices_eq_activeList]
        have hselEq := sel_prepRowsAt m.prepIndices p.active P.active.toList p.preprocessedOpened
          pos hsp hP.1 hposAL
        rw [hgetCi] at hselEq
        have hprok' : (prepRowsAt p.preprocessedOpened m.prepIndices ci).ok ≠ 0 := hselEq ▸ hprok
        have hpiL : S.preprocessedIndices.toList.getD ci none = some slot := by
          rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
          exact hpi
        have hpreRel := WireBridge.cw_prepRows_extRel_ranked P.preprocessedOpened m.prepIndices
          S.preprocessedIndices.toList 0 p.preprocessedOpened ci hrank hidxRel hoOpt hprok' slot hpiL
        have hrowsEq : preprocessedRows S P ci = P.preprocessedOpened.getD slot #[] := by
          simp [preprocessedRows, hpi]
        rw [hrowsEq, hSc]
        exact WireBridge.cw_rowsOk_of_extListListRel_two hpreRel (by rw [← hselEq, hpw0]; rfl)
          (by rw [← hselEq, hpw1]; rfl)
    · rw [hSc, hdeg3, hqdEq]; exact hqok

private theorem verifyCommitMultiG_binary (G : ByteOracleFn) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (logCur : Nat),
      verifyCommitMultiG G steps comms allRows indices logCur 1 = 1 →
      ∀ st ∈ commitStepListToList steps,
        st.logArity = 1 ∧ extGlListListLen st.siblingValues = bitListListLen indices
  | .nil, _, _, _, _, _, _, h => by simp [commitStepListToList] at h
  | .cons st srest, comms, allRows, indices, logCur, h, x, hx => by
    cases comms with
    | nil => simp [verifyCommitMultiG] at h
    | cons c crest =>
      unfold verifyCommitMultiG at h
      dsimp only at h
      obtain ⟨hla, h⟩ := WireBridge.cw_ite_one_nat h
      obtain ⟨hsib, h⟩ := WireBridge.cw_ite_one_nat h
      obtain ⟨-, h⟩ := WireBridge.cw_ite_one_nat h
      obtain ⟨-, h⟩ := WireBridge.cw_ite_one_nat h
      have hla1 : st.logArity = 1 := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hla
        omega
      have hsib' : extGlListListLen st.siblingValues = bitListListLen indices := by
        simpa [bne_iff_ne] using hsib
      simp only [commitStepListToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨hla1, hsib'⟩
      · have := verifyCommitMultiG_binary G srest crest _ (dropIndexBits indices st.logArity)
          (logCur - st.logArity) h x hx
        rwa [WireBridge.cw_bitListListLen_dropIndexBits'] at this

/-- `shardMirrorShapeOk` follows from an accepted `verifyShardWithFloorG G 1` shard under a valid
key (arbitrary `G`). -/
theorem shardMirrorShapeOk_of_verifyShardG (G : ByteOracleFn) {m : SysKey} {k : Key}
    (hrel : SysKeyRel m k) (hkey : keyOk k = true)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0 pins).ok = 1) :
    shardMirrorShapeOk m p = true := by
  have hsa := CoreSpec.verifyShardG_core_sound G hok
  obtain ⟨-, -, -, -, hood, -⟩ := verifyShardG_ood G hok
  obtain ⟨hpinK, -, hfpK, hmaK, -, -, hnqK⟩ := WireBridge.cw_keyOk_params hkey
  have hpin : m.params.pinning = 1 := by rw [hrel.1.2.2.2.2.2.2.2, hpinK]; rfl
  have hfp : m.params.logFinalPolyLen = 0 := by rw [hrel.1.2.2.1, hfpK]
  have hma : m.params.maxLogArity = 1 := by rw [hrel.1.2.2.2.1, hmaK]
  have hnq : 0 < m.params.numQueries := by rw [hrel.1.2.2.2.2.1]; exact hnqK
  obtain ⟨hw1, hw2, hwQ, hwP⟩ := WireBridge.cw_oodLoop_openedWidths _ _ _ _ _ _ _ _ _ _ _ _ _ hood
  set ac := selectActiveCircuits m.circuits p.active
  set ap := selectActivePrep m.prepIndices p.active
  set po := pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
    ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened
  have hpoOk : po.ok = 1 := hsa.pinned_openings_ok
  have hpo1 : (pinnedOpenings 1 z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).ok = 1 := by
    simpa [po, hpin] using hpoOk
  have hpoStage1 : WireBridge.CwOpened3Widths (keyMainWidths ac.circuits) po.stage1 := by
    change WireBridge.CwOpened3Widths _ (pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).stage1
    rw [hpin]
    unfold pinnedOpenings at hpo1 ⊢
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpo1 ⊢
    split at hpo1; · cases hpo1
    · rename_i hpp; rw [ite_eq_right hpp]
      generalize hsp : splitPins ac.circuits ap.prepIndices pins = sp at hpo1 ⊢
      split at hpo1; · cases hpo1
      · rename_i hsp0; rw [ite_eq_right hsp0]
        generalize hs1 : appendPinRows p.stage1Opened sp.mains = s1 at hpo1 ⊢
        split at hpo1; · cases hpo1
        · rename_i hs10; rw [ite_eq_right hs10]
          have h3 := WireBridge.cw_appendPinRows_opened3Widths (keyMainWidths ac.circuits) p.stage1Opened
            sp.mains hw1 (by rw [hs1]; simpa [beq_iff_eq] using hs10)
          rw [hs1] at h3
          cases hpr : p.preprocessedOpened with
          | noPreprocessed =>
            cases hfx : sp.fixeds with
            | nil => exact h3
            | cons _ _ => simp [hpr, hfx] at hpo1
          | somePreprocessed r =>
            simp only [hpr] at hpo1 ⊢
            split at hpo1
            · cases hpo1
            · rename_i hpr0; rw [ite_eq_right hpr0]; exact h3
  have hpoPrep : ∀ r, po.prepOpt = .somePreprocessed r →
      WireBridge.CwOpened3Widths (keyPrepWidths ac.circuits ap.prepIndices) r := by
    intro r hr
    change (pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).prepOpt =
      .somePreprocessed r at hr
    rw [hpin] at hr
    unfold pinnedOpenings at hpo1 hr
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpo1 hr
    split at hpo1; · cases hpo1
    · rename_i hpp; rw [ite_eq_right hpp] at hr
      generalize hsp : splitPins ac.circuits ap.prepIndices pins = sp at hpo1 hr
      split at hpo1; · cases hpo1
      · rename_i hsp0; rw [ite_eq_right hsp0] at hr
        generalize hs1 : appendPinRows p.stage1Opened sp.mains = s1 at hpo1 hr
        split at hpo1; · cases hpo1
        · rename_i hs10; rw [ite_eq_right hs10] at hr
          cases hpr : p.preprocessedOpened with
          | noPreprocessed =>
            cases hfx : sp.fixeds with
            | nil => simp [hpr, hfx] at hr
            | cons _ _ => simp [hpr, hfx] at hpo1
          | somePreprocessed r0 =>
            simp only [hpr] at hpo1 hr hwP
            split at hpo1
            · cases hpo1
            · rename_i hpr0
              rw [ite_eq_right hpr0] at hr
              cases hr
              exact WireBridge.cw_appendPinRows_opened3Widths _ r0 sp.fixeds hwP
                (by simpa [beq_iff_eq] using hpr0)
  have hpcs := hsa.pcs_accepted
  have hraw := hpcs.raw_accepted
  rw [hpin, hfp, hma] at hraw
  unfold pcsFriVerifyG at hraw
  dsimp only at hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  cases hio : p.openingProof.inputOpenings with
  | nil => simp [hio] at hraw
  | cons boS1 io1 =>
  cases io1 with
  | nil => simp [hio] at hraw
  | cons boS2 io2 =>
  cases io2 with
  | nil => simp [hio] at hraw
  | cons boQ io3 =>
  simp only [hio] at hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨hpck, hraw⟩ := WireBridge.cw_ite_one_nat hraw
  obtain ⟨hqloop, hcomm⟩ := WireBridge.cw_ite_one_nat hraw
  have hqloopNe := hqloop
  simp only [beq_iff_eq] at hqloopNe
  have hstepBin := verifyCommitMultiG_binary G _ _ _ _ _ hcomm
  have harAll1 : ∀ a ∈ natListToList (extractStepArities p.openingProof.commitPhaseOpenings),
      a = 1 := by
    intro a ha
    have hmap : natListToList (extractStepArities p.openingProof.commitPhaseOpenings) =
        (commitStepListToList p.openingProof.commitPhaseOpenings).map (·.logArity) := by
      clear hstepBin
      induction p.openingProof.commitPhaseOpenings with
      | nil => rfl
      | cons st rest ih => simp [extractStepArities, natListToList, commitStepListToList, ih]
    rw [hmap] at ha
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp ha
    exact (hstepBin st hst).1
  have hsibBin := WireBridge.cw_queryLoop_siblingsBinary _ harAll1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun s hs => by
      rw [WireBridge.cw_openedRoundToList_extractStepSibs] at hs
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hs
      exact (hstepBin st hst).2)
    hqloopNe
  have hstepsOk : stepsBinaryOk p.openingProof.commitPhaseOpenings = true := by
    refine WireBridge.cw_stepsBinaryOk_of_forall _ fun st hst => ⟨(hstepBin st hst).1, ?_⟩
    exact hsibBin st.siblingValues (by
      rw [WireBridge.cw_openedRoundToList_extractStepSibs]
      exact List.mem_map.mpr ⟨st, hst, rfl⟩)
  have hfold : foldScheduleOk m.params.maxLogArity p.openingProof = true := by
    rw [hma]
    simp only [foldScheduleOk, proofNumRounds, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨trivial, hpcs.commitOpen_count⟩, hstepsOk⟩
  have hfin : finalPolyConstOk m.params.logFinalPolyLen p.openingProof = true := by
    rw [hfp]
    simp only [finalPolyConstOk, Bool.and_eq_true, beq_iff_eq]
    exact ⟨trivial, by simpa [hfp] using hpcs.finalPoly_len⟩
  have hpoEq : pinnedOpenings 1 z0 p.logDegrees m.params.logBlowup ac.circuits ap.prepIndices pins
      p.stage1Opened p.preprocessedOpened = po := by simp [po, hpin]
  have hdepth : treeDepthOk p.logDegrees m.params.logBlowup p.openingProof = true := by
    unfold treeDepthOk depthOk
    rw [beq_iff_eq]
    have hlogGmax : sumNatList (extractStepArities p.openingProof.commitPhaseOpenings) +
        (m.params.logBlowup + 0) = proofNumRounds p.openingProof + m.params.logBlowup := by
      have := logGmax_of_shape (logBlowup := m.params.logBlowup) hfold hfin
      simpa [hfp] using this
    apply Nat.le_antisymm
    · apply foldr_max_le
      intro h hm
      rw [natListToList_heightsAll] at hm
      obtain ⟨ld, hld, rfl⟩ := List.mem_map.mp hm
      have hfit := hpcs.heights_fit ld (WireBridge.cw_natInList_of_mem' hld)
      rw [hfp] at hfit
      omega
    · apply le_foldr_max
      rw [← hlogGmax]
      cases hnq' : m.params.numQueries with
      | zero => omega
      | succ n' =>
        simp only [hnq', sampleQueryIndicesG] at hqloopNe
        exact WireBridge.cw_queryLoop_logGmax_mem hqloopNe
  have hwidths : inputWidthsOk (keyMainWidths ac.circuits) (keyStage2Widths ac.circuits)
      (keyQuotientWidths ac.circuits) (keyPrepWidths ac.circuits ap.prepIndices)
      p.openingProof.inputOpenings = true := by
    rw [hpoEq] at hqloopNe hpck
    obtain ⟨hrw1, hrw2, hrwQ, hrwP⟩ := WireBridge.cw_queryLoop_rowWidths _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hpoStage1 hw2 hwQ hpoPrep _ _ _ _ _ _ hqloopNe
    rw [hio]
    cases hpo' : po.prepOpt with
    | noPreprocessed =>
      cases io3 with
      | nil => simp [inputWidthsOk, hrw1, hrw2, hrwQ]
      | cons _ _ => simp [hpo'] at hpck
    | somePreprocessed round =>
      cases io3 with
      | nil => simp [hpo'] at hpck
      | cons boP io4 =>
        cases io4 with
        | nil =>
          have h4 := hrwP round hpo'
          simp only [hpo'] at h4
          simp [inputWidthsOk, hrw1, hrw2, hrwQ, h4]
        | cons _ _ => simp [hpo'] at hpck
  unfold shardMirrorShapeOk mirrorShapeOk
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨hwidths, hdepth⟩, hfin⟩, hfold⟩

/-- A fixed-key run under arbitrary oracle `G` unconditionally discharges all weak shard checks
(`restDerivedBQG (fun _ => 0)`), including the PCS buffer bound. -/
theorem RunG.weakRest {G : ByteOracleFn} {kb cb pb : ByteArray} {k : Key}
    (r : RunG G kb cb pb) (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    restDerivedBQG (fun _ => 0) G kb pb k = true := by
  obtain ⟨hpin, -, S, hS, -, -, hadm, -, -⟩ := keyOk_checks hkey
  obtain ⟨hfixed, hheight, -⟩ := System.admissible_sound hadm
  have htb : Ix.Cert.MultiStark.KeyBounds.tensorKeyOk S 3 = true := by
    simpa only [Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk, hk, hS] using hbounds
  have hrel := readSystem_decodeKey kb hk r.keyRead
  have hp1 : (sys kb).params.pinning = 1 := by
    change (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hrank := (readSystem_sound _ r.keyRead).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (sys kb).prepCommit = .someCommit c →
      rankedCount (sys kb).prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ r.keyRead
    rw [hc] at ht
    exact rankedCount_of_trailerOk ht
  obtain ⟨a, ha, hrelB, -⟩ := r.decoded
  have hfirst := EntryBuffers.firstSize_of_streamsFitG G hk hS ha r.fit
  have hpinned := EntryBuffers.pinnedSize_of_streamsFitG G hk hS ha r.fit
  have hbch := r.challenges
  unfold challengeG at hbch
  obtain ⟨-, hbeq⟩ := batchChallengesG_pinned G hp1 hbch
  rw [hbeq] at hbch
  obtain ⟨hz0, -, -, hch⟩ := pinnedFiatShamirG_of_bytes G kb pb hk hS r.keyRead
    r.batchRead hrelB hfirst hpinned hbch
  unfold sys proof at hbeq
  rw [← hbeq] at hch hz0
  have hc : ChallengerRel { input := (challengeG G (sys kb) (proof pb)).input, output := .nil }
      (lcOfG G (v6BatchInit k) S a).2.2 := hch
  have hz : ExtRel (challengeG G (sys kb) (proof pb)).z0 (zOfG G (v6BatchInit k) S a).1 := hz0
  have hlen := hrelB.1.2.2.length_eq
  simp only [Array.length_toList] at hlen
  unfold restDerivedBQG
  rw [ha, hS]
  unfold restDerivedAtBQG
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hfirst, hpinned⟩, hlen⟩, fun i hi => ?_⟩
  have hp := List.getElem?_eq_getElem hi
  set p := (shardProofListToList (proof pb).proofs)[i]'hi
  obtain ⟨P, hP, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList] at hP
  simp only [hp, hP]
  have hih : i < (shardHeaderListToList (proof pb).headers).length := by
    rw [← shardHeaderListLen_eq, ← r.count, shardProofListLen_eq]; exact hi
  have hsh : i < 2 ^ 32 := by
    have hn := r.cap
    rw [shardHeaderListLen_eq] at hn
    omega
  have hh := List.getElem?_eq_getElem hih
  have hne := ne_of_eq_of_ne r.accepted (by decide : (1 : Nat) ≠ 0)
  have hok := verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne i _ _ hh hp
  rw [Nat.zero_add] at hok
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_fixedG G hrel (decodeKey_check hk) hS hp1 hrelB
    r.challenges hh hp hP hok
  have hshape := shapeOkWeak_of_verifyShardG G hrel hS (decodeKey_check hk) hkey hrank htr
    hok hPrel hfa
  have hmshape := shardMirrorShapeOk_of_verifyShardG G hrel hkey hok
  obtain ⟨hwit, hopen⟩ := WireBridge.cw_readBatchProof_bytesOk r.batchRead p (List.mem_of_getElem? hp)
  have hbuf := EntryBuffers.shardSize_of_streamsFitG G i hk hS ha (Array.mem_of_getElem? hP) r.fit
  have hcount : (activeIndices P.active).length ≤ P.logDegrees.size := by
    unfold shapeOkWith at hshape
    simp only [Bool.and_eq_true, beq_iff_eq] at hshape
    omega
  have hzeta := zetaOk_of_verifyShardG G hok hPrel hc hsh hbuf hcount
  have hpp : Stark.pinningPointOk S.fri.logBlowup P (zOfG G (v6BatchInit k) S a).1 = true := by
    have hsa := CoreSpec.verifyShardG_core_sound G hok
    have hpo := hsa.pinned_openings_ok
    rw [hp1] at hpo
    have hlb : S.fri.logBlowup = (sys kb).params.logBlowup := by
      unfold sys; rw [toPinnedSystem_fri hS, hrel.1.1]; rfl
    rw [hlb]
    exact pinningPointOk_bridge hz (lrel_eq hPrel.2.2.2.2.2.1) hcount
      (WireBridge.cw_pinningPointOk_of_pinnedOpenings hpo)
  have htc : tensorCapOk S.fri (claimShape (shardClaimsG G k S a i P)) = true :=
    Ix.Cert.MultiStark.KeyBounds.tensorCapOk_of_keyOk S P htb hshape hfixed hheight _ _ _ hpins
  have hpcs := EntryBuffers.pcsBufferOk_of_streamsFitG G hk hS ha hP r.fit hshape hfixed hpins htc
  unfold shardCoreBQG
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hbuf, hshape⟩, hzeta⟩, hpp⟩, hmshape⟩, hwit⟩, hpcs⟩, hopen⟩

/-! ## Section 7: Fixed-child shard obligations, policy, and entry -/

/-- The tensor-PCS conjunct of `ShardObligationsQG` for shard `i` under oracle `G`. -/
abbrev ShardTensorOkG (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest)
    (a : PinnedBatch) (i : Nat) (P : Wire.ShardProof) : Prop :=
  (if (aiurProfile k).multiArity then
      verifyClaimsFromTensorMultiArity (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (challengerOf .v6Batch G)
        (mainChallenges (challengerOf .v6Batch G) (shardStateG G k S a i) P).state S.fri
        (shardClaimsG G k S a i P) P.openingProof
    else
      verifyClaimsFromTensor (AcceptG.v6InputMmcsOf G) (AcceptG.v6FriMmcsOf G)
        (challengerOf .v6Batch G)
        (mainChallenges (challengerOf .v6Batch G) (shardStateG G k S a i) P).state S.fri
        (shardClaimsG G k S a i P) P.openingProof) = true

/-- Discharge `ShardTensorOkG` from `AcceptG.PcsRunOf G` and an accepted shard run. -/
theorem shardTensorOkG_of_pcsRunG {qlog : Circuit Goldilocks → Nat} {G : ByteOracleFn}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest} {mb : StarkWire.BatchProof}
    {a : PinnedBatch} {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof}
    {P : Wire.ShardProof}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S) (hfixed : S.FixedOk)
    (hp : (shardProofListToList mb.proofs)[i]? = some p) (hP : a.batch.proofs[i]? = some P)
    (hPrel : ShardRel p P) (hpins : Stark.shardPinsOk S P.active (a.pinned.getD i #[]) = true)
    (hfa : FixedActive S P.active)
    (hok : (verifyShardWithFloorG G 1 m h i p (challengeG G m mb).input (challengeG G m mb).lch
      (challengeG G m mb).fch (challengeG G m mb).z0 (nextPins (restPinsN mb.pinned i))).ok = 1)
    (hr : RunnableChecksQG qlog G k m S mb a)
    (hrun : AcceptG.PcsRunOf G
      (mainChallenges (challengerOf .v6Batch G) (shardStateG G k S a i) P).state S.fri
      (shardClaimsG G k S a i P) P.openingProof) :
    ShardTensorOkG G k S a i P := by
  have hs := hr.shards i p P hp hP
  exact WireBridgeG.pcs_of_checksG G hrel hS hok hPrel hs.mirrorShape hs.tensorCap
    (claimsShapeOk_of_layoutWith hs.shape hfixed hpins hfa hs.layout) hrun

/-- Oracle-parameterized `WireBridge.shardObligations_of_fixed`, parameterized by the shard's
tensor-PCS acceptance `ShardTensorOkG`. -/
theorem shardObligations_of_fixedG {qlog : Circuit Goldilocks → Nat} {G : ByteOracleFn}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch} {i : Nat}
    {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S)
    (hrank : OptIdxRanked 0 m.prepIndices) (hrelB : PinnedBatchRel mb a)
    (hp : (shardProofListToList mb.proofs)[i]? = some p) (hP : a.batch.proofs[i]? = some P)
    (hok : (verifyShardWithFloorG G 1 m h i p (challengeG G m mb).input (challengeG G m mb).lch
      (challengeG G m mb).fch (challengeG G m mb).z0 (nextPins (restPinsN mb.pinned i))).ok = 1)
    (hr : RunnableChecksQG qlog G k m S mb a)
    (hpcs : ShardTensorOkG G k S a i P) :
    ShardObligationsQG qlog G (aiurProfile k).multiArity m S p P
      (a.pinned.getD i #[]) (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i := by
  obtain ⟨P', hP', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList, hP] at hP'; cases hP'
  have hsp := (Struct.verifyShardG_select G hok).2.1
  have hidx : LRel IdxRel (optIdxListToList m.prepIndices) S.preprocessedIndices.toList := by
    rw [(toPinnedSystem_fields hS).2]; exact hrel.2.2.2
  have hprep := prepAligned_of_parts (m := m) (sys := S) (p := p) (P := P) hrank hidx hsp
    hPrel.1 hPrel.2.2.2.2.2.2.2.2.1
  have hs := hr.shards i p P hp hP
  exact ⟨hs.bufSize, hprep, hs.shape, hs.zeta, hs.pinPoint, hs.tensorCap, hpcs⟩

/-- Variant of `shardObligations_of_fixedG` taking `AcceptG.PcsRunOf G`. -/
theorem shardObligations_of_fixedG_of_pcsRun {qlog : Circuit Goldilocks → Nat} {G : ByteOracleFn}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch} {i : Nat}
    {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hS : k.toPinnedSystem = some S)
    (hrank : OptIdxRanked 0 m.prepIndices) (hfixed : S.FixedOk) (hp1 : m.params.pinning = 1)
    (hrelB : PinnedBatchRel mb a) (hbch : (challengeG G m mb).ok = 1)
    (hh : (shardHeaderListToList mb.headers)[i]? = some h)
    (hp : (shardProofListToList mb.proofs)[i]? = some p) (hP : a.batch.proofs[i]? = some P)
    (hok : (verifyShardWithFloorG G 1 m h i p (challengeG G m mb).input (challengeG G m mb).lch
      (challengeG G m mb).fch (challengeG G m mb).z0 (nextPins (restPinsN mb.pinned i))).ok = 1)
    (hr : RunnableChecksQG qlog G k m S mb a)
    (hrun : AcceptG.PcsRunOf G
      (mainChallenges (challengerOf .v6Batch G) (shardStateG G k S a i) P).state S.fri
      (shardClaimsG G k S a i P) P.openingProof) :
    ShardObligationsQG qlog G (aiurProfile k).multiArity m S p P
      (a.pinned.getD i #[]) (zOfG G (v6BatchInit k) S a).1 (lcOfG G (v6BatchInit k) S a).2.2 i := by
  obtain ⟨P', hP', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList, hP] at hP'; cases hP'
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_fixedG G hrel hchk hS hp1 hrelB hbch hh hp hP hok
  exact shardObligations_of_fixedG hrel hS hrank hrelB hp hP hok hr
    (shardTensorOkG_of_pcsRunG hrel hS hfixed hp hP hPrel hpins hfa hok hr hrun)

/-- Single per-shard PCS-tail hook for the fixed-child path: given the decoded batch and full
runnable checks `MirrorRunnableFullAtQG`, every accepted shard satisfies `ShardTensorOkG`. -/
def FixedChildPcsBridge (qlog : Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ (a : PinnedBatch) (S : System Goldilocks Digest),
    decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    PinnedBatchRel (proof pb) a →
    MirrorRunnableFullAtQG qlog G k (sys kb) S (proof pb) a →
    ∀ (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      ChallengerRel { input := (challengeG G (sys kb) (proof pb)).input, output := .nil }
        (lcOfG G (v6BatchInit k) S a).2.2 →
      ExtRel (challengeG G (sys kb) (proof pb)).z0 (zOfG G (v6BatchInit k) S a).1 →
      i < 2 ^ 32 →
      (shardHeaderListToList (proof pb).headers)[i]? = some h →
      (shardProofListToList (proof pb).proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      (verifyShardWithFloorG G 1 (sys kb) h i p (challengeG G (sys kb) (proof pb)).input
        (challengeG G (sys kb) (proof pb)).lch (challengeG G (sys kb) (proof pb)).fch
        (challengeG G (sys kb) (proof pb)).z0 (nextPins (restPinsN (proof pb).pinned i))).ok = 1 →
      ShardTensorOkG G k S a i P

/-- Single per-shard PCS-run hook targeting `AcceptG.PcsRunOf G`. -/
def FixedChildPcsRunBridge (qlog : Circuit Goldilocks → Nat) (G : ByteOracleFn)
    (kb pb : ByteArray) (k : Key) : Prop :=
  ∀ (a : PinnedBatch) (S : System Goldilocks Digest),
    decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
    PinnedBatchRel (proof pb) a →
    MirrorRunnableFullAtQG qlog G k (sys kb) S (proof pb) a →
    ∀ (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
      ChallengerRel { input := (challengeG G (sys kb) (proof pb)).input, output := .nil }
        (lcOfG G (v6BatchInit k) S a).2.2 →
      ExtRel (challengeG G (sys kb) (proof pb)).z0 (zOfG G (v6BatchInit k) S a).1 →
      i < 2 ^ 32 →
      (shardHeaderListToList (proof pb).headers)[i]? = some h →
      (shardProofListToList (proof pb).proofs)[i]? = some p →
      a.batch.proofs[i]? = some P →
      (verifyShardWithFloorG G 1 (sys kb) h i p (challengeG G (sys kb) (proof pb)).input
        (challengeG G (sys kb) (proof pb)).lch (challengeG G (sys kb) (proof pb)).fch
        (challengeG G (sys kb) (proof pb)).z0 (nextPins (restPinsN (proof pb).pinned i))).ok = 1 →
      AcceptG.PcsRunOf G
        (mainChallenges (challengerOf .v6Batch G) (shardStateG G k S a i) P).state S.fri
        (shardClaimsG G k S a i P) P.openingProof

/-- Convert `FixedChildPcsRunBridge` into `FixedChildPcsBridge` via `AcceptG`'s
`pcs_of_checksG`. -/
theorem fixedChildPcsBridge_of_run {qlog : Circuit Goldilocks → Nat} {G : ByteOracleFn}
    {kb cb pb : ByteArray} {k : Key} (r : RunG G kb cb pb) (hk : decodeKey kb = some k)
    (hkey : keyOk k = true) (hrun : FixedChildPcsRunBridge qlog G kb pb k) :
    FixedChildPcsBridge qlog G kb pb k := by
  intro a S ha hS hrelB hfull i h p P hch hz hsh hh hp hP hok
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, -⟩ := keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  have hfixed := (System.admissible_sound hadm).1
  have hrel := readSystem_decodeKey kb hk r.keyRead
  have hp1 : (sys kb).params.pinning = 1 := by
    change (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  obtain ⟨P', hP', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList, hP] at hP'; cases hP'
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_fixedG G hrel (decodeKey_check hk) hS hp1 hrelB
    r.challenges hh hp hP hok
  exact shardTensorOkG_of_pcsRunG hrel hS hfixed hp hP hPrel hpins hfa hok hfull.base.checks
    (hrun a S ha hS hrelB hfull i h p P hch hz hsh hh hp hP hok)

/-- Oracle-parameterized `WireBridge.FixedChild.Run.pinned`. -/
theorem RunG.pinned {qlog : Circuit Goldilocks → Nat} {G : ByteOracleFn}
    {kb cb pb : ByteArray} {k : Key} {tbl : FlatIxvmTables}
    (r : RunG G kb cb pb) (hk : decodeKey kb = some k)
    (checks : keyChecks tbl kb k = true) (t : TableChecks tbl pb)
    (rest : restDerivedBQG qlog G kb pb k = true)
    (hpcs : FixedChildPcsBridge qlog G kb pb k) :
    verifyBatchBytesPinnedQOf qlog G kb cb (proofMessagesBytes pb) pb = true := by
  simp only [keyChecks, Bool.and_eq_true, Bool.not_eq_true'] at checks
  obtain ⟨⟨⟨⟨⟨hkey, hunseg⟩, cover⟩, rom⟩, hbounds⟩, hwidth⟩ := checks
  obtain ⟨hpin, -, S, hS, hB, -, -, -, -⟩ := keyOk_checks hkey
  obtain ⟨a, ha, hr, hc⟩ := r.decoded
  have hrel := readSystem_decodeKey kb hk r.keyRead
  have hp1 : (sys kb).params.pinning = 1 := by
    change (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcov := r.covered hrel hr hwidth
  have hpow := r.pow hrel hr
  have hrank := (readSystem_sound _ r.keyRead).2.2.2.2.2.1.prepIndices_ranked
  have hfull := mirrorRunnableFullAtQG_of_fixed hk hkey ha hS hr r.keyRead r.count
    r.accepted hbounds hcov (fun _ _ _ _ hh hp hP hok =>
      pins_fixedActive_of_fixedG G hrel (decodeKey_check hk) hS hp1 hr r.challenges hh hp hP hok)
    rest
  have core := r.core hk hkey ha hS hr (qlog := qlog) fun i h p P hch hz hsh hh hp hP hok =>
    shardObligations_of_fixedG hrel hS hrank hr hp hP hok hfull.base.checks
      (hpcs a S ha hS hr hfull i h p P hch hz hsh hh hp hP hok)
  simp only [keyOk, Bool.and_eq_true, Bool.not_eq_true'] at hkey
  have hmsg : messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true := by
    refine messagesOk_of_fixed rom hkey.2 hunseg hr.1.2.1 (readBatchProof_messagesBytes 1 _)
      r.pairs t.widths ?_
    rw [← Array.length_toList, ← hr.1.1.length_eq, ← shardHeaderListLen_eq]
    exact t.count
  obtain ⟨ws, hw, hrows⟩ := t.rows
  have rows := batchRowsOk_of_fixed_with_rom (pre := a.batch.preamble) cover hw hr.1.1 hrows
  have budget := rowBudgetOk_of_weights (pre := a.batch.preamble) hrel hS hB hkey.1.1.2 hp1
    hr.1.1 (fixedRowWeightsWithRom_length cover hw) hrows r.budget r.logHeight
  have hfix : Admissible.fixedActiveOk S a.batch.preamble = true :=
    Struct.fixedActiveOk_of_verifyShardsG G hrel hS hr.1.1 r.accepted
  have hpre : (aiurProfile k).pinnedPreambleChecks S a.batch = true := by
    simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true]
    refine ⟨⟨hcov, ?_, hpow⟩, budget⟩
    show (!true || _) = true
    simpa using hfix
  have hm := decodeMessages_proofMessagesBytes ha (messagesWireOk_of hr.1.2.1 r.pairs)
  exact verifyBatchBytesPinnedQOf_of hk (by simpa only [keyOk, Bool.and_eq_true,
    Bool.not_eq_true'] using hkey) hS hc hm ha (by simp [hmsg, rows, hpow]) hpre core rfl rfl
    (by simp [Profile.statementAdmitted, aiurProfile])

/-- Variant of `RunG.pinned` taking `FixedChildPcsRunBridge`. -/
theorem RunG.pinned_of_pcsRun {qlog : Circuit Goldilocks → Nat} {G : ByteOracleFn}
    {kb cb pb : ByteArray} {k : Key} {tbl : FlatIxvmTables}
    (r : RunG G kb cb pb) (hk : decodeKey kb = some k)
    (checks : keyChecks tbl kb k = true) (t : TableChecks tbl pb)
    (rest : restDerivedBQG qlog G kb pb k = true)
    (hrun : FixedChildPcsRunBridge qlog G kb pb k) :
    verifyBatchBytesPinnedQOf qlog G kb cb (proofMessagesBytes pb) pb = true := by
  have hkey : keyOk k = true := by
    simp only [keyChecks, Bool.and_eq_true] at checks
    exact checks.1.1.1.1.1
  exact r.pinned hk checks t rest (fixedChildPcsBridge_of_run r hk hkey hrun)

private def checkRowsG (tbl : FlatIxvmTables) (headers : ShardHeaderList) : Bool :=
  match fixedRowWeightsWithRom tbl with
  | none => false
  | some ws => batchRowsOk ws headers 0 == 1

private def checkWidthsG (tbl : FlatIxvmTables) (b : StarkWire.BatchProof) : Bool :=
  let widths := fixedRomWidths tbl
  let checks := assertClosureWidthsLoop b.messages widths 0
  checks.fst != 0 && decide (checks.snd ≤ shardHeaderListLen b.headers * natListLen widths)

private def checkShardsG (G : ByteOracleFn) (m : SysKey) (b : StarkWire.BatchProof) : Bool :=
  let ch := challengeG G m b
  ch.ok == 1 &&
    let start := messagesAcc extZero b.messages ch.lch ch.fch
    start.ok == 1 &&
      let result := verifyShardsWithFloorG G 1 m b.headers b.proofs b.pinned 0
        ch.input ch.lch ch.fch ch.z0 start.lastAcc
      result.ok == 1 && extIsZero result.lastAcc == 1

private def checkBatchG (G : ByteOracleFn) (tbl : FlatIxvmTables) (m : SysKey) (cs : U64ListList)
    (b : StarkWire.BatchProof) : Bool :=
  let count := shardHeaderListLen b.headers
  let single := AggregatePure.aggrOnlyClaim cs
  count != 0 && decide (count ≤ 65536) && shardProofListLen b.proofs == count &&
    single.ok == 1 && u64ListLen single.claim == 10 &&
    assertSameClaims (CompressWrapPure.batchClaims b.headers) cs == 1 &&
    checkRowsG tbl b.headers && rowBudgetOk m b.headers == 1 &&
    assertClosurePairs b.messages u64Zero u64Zero 0 == 1 &&
    checkWidthsG tbl b && checkShardsG G m b

/-- Oracle-parameterized `WireBridge.FixedChild.checkEntry`. -/
def checkEntryG (G : ByteOracleFn) (tbl : FlatIxvmTables) (kb cb pb : ByteArray) : Bool :=
  let c := ofBytes cb.data.toList
  let cr := readClaims c
  cr.ok == 1 &&
    let p := ofBytes pb.data.toList
    let pr := readBatchProof 1 p
    pr.ok == 1 &&
      let k := ofBytes kb.data.toList
      let kr := readSystem k
      kr.ok == 1 && VerifierEntries.streamsFit k c p &&
        checkBatchG G tbl kr.val cr.val pr.val

theorem checkEntryG_keyedDigest (tbl : FlatIxvmTables) (kb cb pb : ByteArray) :
    checkEntryG Encoding.keyedDigest tbl kb cb pb = WireBridge.FixedChild.checkEntry tbl kb cb pb := by
  apply Bool.eq_iff_iff.mpr
  simp only [WireBridge.FixedChild.checkEntry_iff, checkEntryG, checkBatchG, checkWidthsG,
    checkShardsG, checkRowsG, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    and_assoc]
  have hrows : ∀ hs,
      (match fixedRowWeightsWithRom tbl with
        | none => false
        | some ws => batchRowsOk ws hs 0 == 1) = true ↔
      ∃ ws, fixedRowWeightsWithRom tbl = some ws ∧ batchRowsOk ws hs 0 = 1 := by
    intro hs; cases fixedRowWeightsWithRom tbl <;> simp
  simp only [hrows]
  constructor
  · rintro ⟨cr, pr, kr, fit, pos, cap, count, only, width, same, rows, budget, pairs,
      cw, bound, ch, init, done, zero⟩
    have r : RunG Encoding.keyedDigest kb cb pb :=
      ⟨kr, cr, pr, fit, pos, cap, count, budget, pairs, ch, init, done, zero, same, only, width⟩
    exact ⟨(runG_keyedDigest_iff kb cb pb).mp r, rows, cw, bound⟩
  · rintro ⟨r, rows, cw, bound⟩
    have r' := (runG_keyedDigest_iff kb cb pb).mpr r
    exact ⟨r'.claimRead, r'.batchRead, r'.keyRead, r'.fit, r'.nonempty, r'.cap, r'.count, r'.only,
      r'.width, r'.same, rows, r'.budget, r'.pairs, cw, bound, r'.challenges, r'.messages,
      r'.accepted, r'.balanced⟩

theorem checkEntryG_iff {G : ByteOracleFn} {tbl : FlatIxvmTables} {kb cb pb : ByteArray} :
    checkEntryG G tbl kb cb pb = true ↔
      RunG G kb cb pb ∧
        (∃ ws, fixedRowWeightsWithRom tbl = some ws ∧ batchRowsOk ws (proof pb).headers 0 = 1) ∧
        (assertClosureWidthsLoop (proof pb).messages (fixedRomWidths tbl) 0).fst ≠ 0 ∧
        (assertClosureWidthsLoop (proof pb).messages (fixedRomWidths tbl) 0).snd ≤
          shardHeaderListLen (proof pb).headers * natListLen (fixedRomWidths tbl) := by
  have hrows : ∀ hs, checkRowsG tbl hs = true ↔
      ∃ ws, fixedRowWeightsWithRom tbl = some ws ∧ batchRowsOk ws hs 0 = 1 := by
    intro hs; cases h : fixedRowWeightsWithRom tbl <;> simp [checkRowsG, h]
  simp only [checkEntryG, checkBatchG, checkWidthsG, checkShardsG, hrows, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨cr, pr, kr, fit, pos, cap, count, only, width, same, rows, budget, pairs,
      cw, bound, ch, init, done, zero⟩
    exact ⟨⟨kr, cr, pr, fit, pos, cap, count, budget, pairs, ch, init, done, zero,
      same, only, width⟩, rows, cw, bound⟩
  · rintro ⟨r, rows, cw, bound⟩
    exact ⟨r.claimRead, r.batchRead, r.keyRead, r.fit, r.nonempty, r.cap, r.count, r.only,
      r.width, r.same, rows, r.budget, r.pairs, cw, bound, r.challenges, r.messages,
      r.accepted, r.balanced⟩

theorem checkEntryG_spec {G : ByteOracleFn} {tbl : FlatIxvmTables} {kb cb pb : ByteArray}
    (ok : checkEntryG G tbl kb cb pb = true) :
    RunG G kb cb pb ∧
      (∃ ws, fixedRowWeightsWithRom tbl = some ws ∧ batchRowsOk ws (proof pb).headers 0 = 1) ∧
      (assertClosureWidthsLoop (proof pb).messages (fixedRomWidths tbl) 0).fst ≠ 0 ∧
      (assertClosureWidthsLoop (proof pb).messages (fixedRomWidths tbl) 0).snd ≤
        shardHeaderListLen (proof pb).headers * natListLen (fixedRomWidths tbl) :=
  checkEntryG_iff.mp ok

theorem reject_claim_changeG {G : ByteOracleFn} {tbl tbl' : FlatIxvmTables}
    {kb kb' cb cb' pb : ByteArray}
    (ok : checkEntryG G tbl kb cb pb = true)
    (changed : Wire.decodeClaims cb ≠ Wire.decodeClaims cb') :
    checkEntryG G tbl' kb' cb' pb = false := by
  apply Bool.eq_false_iff.mpr
  intro other
  obtain ⟨a, ha, _, hc⟩ := (checkEntryG_spec ok).1.decoded
  obtain ⟨b, hb, _, hd⟩ := (checkEntryG_spec other).1.decoded
  cases ha.symm.trans hb
  exact changed (hc.trans hd.symm)

theorem reject_empty_claimsG (G : ByteOracleFn) (tbl : FlatIxvmTables) (kb pb : ByteArray) :
    checkEntryG G tbl kb ByteArray.empty pb = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Nat.zero_ne_one ((rfl : (readClaims (ofBytes ByteArray.empty.data.toList)).ok = 0).symm.trans
    (checkEntryG_spec ok).1.claimRead)

theorem reject_empty_proofG (G : ByteOracleFn) (tbl : FlatIxvmTables) (kb cb : ByteArray) :
    checkEntryG G tbl kb cb ByteArray.empty = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Nat.zero_ne_one
    ((rfl : (readBatchProof 1 (ofBytes ByteArray.empty.data.toList)).ok = 0).symm.trans
      (checkEntryG_spec ok).1.batchRead)

theorem reject_zero_claimsG (G : ByteOracleFn) (tbl : FlatIxvmTables) (kb pb : ByteArray) :
    checkEntryG G tbl kb ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩ pb = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Nat.zero_ne_one
    ((rfl : (AggregatePure.aggrOnlyClaim (claims ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩)).ok = 0).symm.trans
      (checkEntryG_spec ok).1.only)

theorem reject_failed_weightsG {G : ByteOracleFn} {tbl : FlatIxvmTables} {kb cb pb : ByteArray}
    (failed : fixedRowWeightsWithRom tbl = none) :
    checkEntryG G tbl kb cb pb = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_, hw, _⟩ := (checkEntryG_spec ok).2.1
  cases failed.symm.trans hw

/-- Oracle-parameterized `WireBridge.FixedChild.accepts`. -/
def acceptsG (G : ByteOracleFn) (kb cb pb : ByteArray) : Bool :=
  match tableFor kb with
  | none => false
  | some tbl => checkEntryG G tbl kb cb pb

theorem acceptsG_keyedDigest (kb cb pb : ByteArray) :
    acceptsG Encoding.keyedDigest kb cb pb = WireBridge.FixedChild.accepts kb cb pb := by
  unfold acceptsG WireBridge.FixedChild.accepts
  cases tableFor kb with
  | none => rfl
  | some tbl => exact checkEntryG_keyedDigest tbl kb cb pb

theorem runG_of_acceptsG {G : ByteOracleFn} {kb cb pb : ByteArray}
    (acc : acceptsG G kb cb pb = true) : RunG G kb cb pb := by
  unfold acceptsG at acc
  split at acc
  · contradiction
  · exact (checkEntryG_spec acc).1

/-- Weak pinned acceptance under oracle `G` from `checkKey`, `acceptsG`, and the single
per-shard PCS bridge at `qlog = fun _ => 0`. -/
theorem pinnedWeak_of_acceptsG {G : ByteOracleFn} {kb cb pb : ByteArray}
    (key : checkKey kb = true) (acc : acceptsG G kb cb pb = true)
    (hpcs : ∀ k, decodeKey kb = some k → FixedChildPcsBridge (fun _ => 0) G kb pb k) :
    verifyBatchBytesPinnedWeakOf G kb cb pb = true := by
  obtain ⟨tbl, k, ht, hk, checks⟩ := checkKey_spec.mp key
  simp only [acceptsG, ht] at acc
  obtain ⟨r, rows, widths, count⟩ := checkEntryG_spec acc
  have hcheck' := checks
  simp only [keyChecks, Bool.and_eq_true] at hcheck'
  obtain ⟨⟨⟨⟨⟨hkey, -⟩, -⟩, -⟩, hbounds⟩, -⟩ := hcheck'
  exact r.pinned hk checks ⟨rows, widths, count⟩ (r.weakRest hk hkey hbounds) (hpcs k hk)

/-- Variant of `pinnedWeak_of_acceptsG` taking `FixedChildPcsRunBridge` (`AcceptG.PcsRunOf G`). -/
theorem pinnedWeak_of_acceptsG_of_pcsRun {G : ByteOracleFn} {kb cb pb : ByteArray}
    (key : checkKey kb = true) (acc : acceptsG G kb cb pb = true)
    (hrun : ∀ k, decodeKey kb = some k → FixedChildPcsRunBridge (fun _ => 0) G kb pb k) :
    verifyBatchBytesPinnedWeakOf G kb cb pb = true := by
  obtain ⟨tbl, k, ht, hk, checks⟩ := checkKey_spec.mp key
  simp only [acceptsG, ht] at acc
  obtain ⟨r, rows, widths, count⟩ := checkEntryG_spec acc
  have hcheck' := checks
  simp only [keyChecks, Bool.and_eq_true] at hcheck'
  obtain ⟨⟨⟨⟨⟨hkey, -⟩, -⟩, -⟩, hbounds⟩, -⟩ := hcheck'
  exact r.pinned_of_pcsRun hk checks ⟨rows, widths, count⟩ (r.weakRest hk hkey hbounds) (hrun k hk)

/-- Strong pinned acceptance under oracle `G` from `checkKey`, `acceptsG`,
`batchQuotientDomainOk`, and the single weak per-shard PCS bridge. -/
theorem pinned_of_domainG {G : ByteOracleFn} {kb cb pb : ByteArray} {k : Key}
    (key : checkKey kb = true) (acc : acceptsG G kb cb pb = true)
    (hk : decodeKey kb = some k) (dom : batchQuotientDomainOk k pb = true)
    (hpcs : FixedChildPcsBridge (fun _ => 0) G kb pb k) :
    verifyBatchBytesPinnedOf G kb cb pb = true :=
  verifyBatchBytesPinnedOf_of_weak_domain hk
    (pinnedWeak_of_acceptsG key acc fun k' hk' => by
      cases Option.some.inj (hk'.symm.trans hk); exact hpcs) dom

/-- Strong pinned acceptance under oracle `G` from `checkKey`, `acceptsG`, `batchLogDegLeB 23`,
and the single weak per-shard PCS bridge. -/
theorem pinned_of_log23G {G : ByteOracleFn} {kb cb pb : ByteArray}
    (key : checkKey kb = true) (acc : acceptsG G kb cb pb = true)
    (deg : batchLogDegLeB 23 pb = true)
    (hpcs : ∀ k, decodeKey kb = some k → FixedChildPcsBridge (fun _ => 0) G kb pb k) :
    verifyBatchBytesPinnedOf G kb cb pb = true := by
  obtain ⟨-, k, -, hk, -⟩ := checkKey_spec.mp key
  exact verifyBatchBytesPinnedOf_of_weak_log23 hk (pinnedWeak_of_acceptsG key acc hpcs) deg

/-! ## Section 8: Axiom locks -/

/-- info: 'WireBridgeG.FixedChild.verifyBatchBytesPinnedOf_of_weak_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinnedOf_of_weak_domain

/-- info: 'WireBridgeG.FixedChild.recursiveChildGatesG_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursiveChildGatesG_of_weak

/-- info: 'WireBridgeG.FixedChild.RunG.weakRest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RunG.weakRest

/-- info: 'WireBridgeG.FixedChild.pinned_of_domainG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_of_domainG

end WireBridgeG.FixedChild
