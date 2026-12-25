import IxCCAiur.Compression.WireBridge.ComposePolicy
import IxCCAiur.Compression.WireBridge.FixedActive
import IxCCAiur.Compression.WireBridge.ClaimsBound
import Ix.Cert.MultiStark.PinnedWeak

/-! # The pinned byte-level verifier from the root verifier (`WireBridge.Accept`)

`verifyBatchBytesPinned_of_root`: when the mirror's root verifier `verifyRootBytesWithFloor 1`
accepts the bytes of a key, claims and proof, and CertiFRI's `decodeKey` accepts the key as a key
`k` that passes `Pinned.keyOk`, the pinned byte-level verifier `Pinned.verifyBatchBytesPinned`
accepts the same bytes, given

* `preambleClaimsOk`, CertiFRI's bound on the claims of a shard, which the mirror does not check
  (`WireBridge.ClaimsBound`), and
* the acceptance of CertiFRI's STARK verifier on the decoded batch,
  `(aiurProfile k).verifyBatchPinned (v6BatchInit k) S a` (`WireBridge.AcceptCore` derives it
  from the mirror's acceptance and the remaining per-shard equalities).

Every other conjunct of `verifyBatchBytesPinnedWith_of` follows from the mirror's acceptance:

* the claims: the mirror compares the claims of its headers with the claims bytes
  (`assertSameClaims`), and the claims of CertiFRI's decoded headers are those claims
  (`batchClaims_eq`);
* the batch policy (`messagesOk`, `batchRowsOk`, `powWitnessesOk`) and the expected messages
  (`verifyRootBytesWithFloor_pinned_policy`);
* the preamble checks of the profile: the row budgets
  (`verifyRootBytesWithFloor_pinned_decode_rowBudget`), every circuit with a fixed trace active
  in every header (`fixedActiveOk_of_verifyShards`) and canonical grinding witnesses (from
  `powWitnessesOk`);
* the statement checks, which the Aiur profile does not ask for.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## The mirror's acceptance, step by step -/

/-- An accepting root verifier compared the claims of its batch with the claims bytes. -/
theorem verifyRootBytesWithFloor_assertClaims
    {ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteList}
    (hacc : verifyRootBytesWithFloor ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      kb cb pb = 1) :
    (readSystem kb).ok = 1 ∧ (readBatchProof (readSystem kb).val.params.pinning pb).ok = 1 ∧
    (verifyBatchWithFloor ef (readSystem kb).val
        (readBatchProof (readSystem kb).val.params.pinning pb).val).ok ≠ 0 ∧
      assertSameClaims (verifyBatchWithFloor ef (readSystem kb).val
        (readBatchProof (readSystem kb).val.params.pinning pb).val).claims
        (readClaims cb).val = 1 := by
  unfold verifyRootBytesWithFloor at hacc
  dsimp only at hacc
  split_ifs at hacc
  rename_i _ _ hs _ hb hv
  exact ⟨(readSystem_ok01 _).resolve_left (by simpa using hs),
    (readBatchProof_ok01 _ _).resolve_left (by simpa using hb), by simpa using hv, hacc⟩

/-- An accepted mirror batch returns the claims of its headers. -/
theorem verifyBatchWithFloor_claims {sys : SysKey} {batch : StarkWire.BatchProof}
    (h : (verifyBatchWithFloor 1 sys batch).ok ≠ 0) :
    (verifyBatchWithFloor 1 sys batch).claims = CompressWrapPure.batchClaims batch.headers :=
  CompressWrapSpec.verifyBatch_claims_eq
    ((CompressWrapSpec.verifyBatchWithFloor_ok_zero_or_one 1 sys batch).resolve_left h)

private theorem ite_batch_ne_zero {c : Prop} [Decidable c] {a : VerifyBatchOut}
    (h : (if c then ({ ok := 0, claims := .nil } : VerifyBatchOut) else a).ok ≠ 0) :
    ¬ c ∧ a.ok ≠ 0 := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

/-- **An accepted mirror batch**: between `1` and `65536` shards, one proof per header, its
challenges drawn, its messages' lookup sum defined, and every shard accepted from them. -/
theorem verifyBatchWithFloor_parts {ef : Nat} {sys : SysKey} {batch : StarkWire.BatchProof}
    (h : (verifyBatchWithFloor ef sys batch).ok ≠ 0) :
    shardHeaderListLen batch.headers ≠ 0 ∧ shardHeaderListLen batch.headers ≤ 65536 ∧
      shardProofListLen batch.proofs = shardHeaderListLen batch.headers ∧
      (batchChallenges sys batch.headers batch.messages batch.pinned).ok = 1 ∧
      (messagesAcc extZero batch.messages
        (batchChallenges sys batch.headers batch.messages batch.pinned).lch
        (batchChallenges sys batch.headers batch.messages batch.pinned).fch).ok = 1 ∧
      (verifyShardsWithFloor ef sys batch.headers batch.proofs batch.pinned 0
        (batchChallenges sys batch.headers batch.messages batch.pinned).input
        (batchChallenges sys batch.headers batch.messages batch.pinned).lch
        (batchChallenges sys batch.headers batch.messages batch.pinned).fch
        (batchChallenges sys batch.headers batch.messages batch.pinned).z0
        (messagesAcc extZero batch.messages
          (batchChallenges sys batch.headers batch.messages batch.pinned).lch
          (batchChallenges sys batch.headers batch.messages batch.pinned).fch).lastAcc).ok = 1 := by
  unfold verifyBatchWithFloor at h
  dsimp +zetaHave only at h
  obtain ⟨hn, h⟩ := ite_batch_ne_zero h
  obtain ⟨hp, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨_, h⟩ := ite_batch_ne_zero h
  obtain ⟨hb, h⟩ := ite_batch_ne_zero h
  obtain ⟨hm, h⟩ := ite_batch_ne_zero h
  obtain ⟨ht, _⟩ := ite_batch_ne_zero h
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not,
    decide_eq_true_eq, Nat.not_lt] at hn hp hb hm ht
  exact ⟨hn.1, hn.2, hp,
    (CompressWrapSpec.batchChallenges_ok_zero_or_one _ _ _ _).resolve_left hb,
    (CompressWrapSpec.messagesAcc_ok_zero_or_one _ _ _ _).resolve_left hm,
    (CompressWrapSpec.verifyShardsWithFloor_ok_zero_or_one _ _ _ _ _ _ _ _ _ _ _).resolve_left
      ht.1⟩

/-- An accepted mirror batch accepted every shard from the challenges of its preamble. -/
theorem verifyBatchWithFloor_shards {ef : Nat} {sys : SysKey} {batch : StarkWire.BatchProof}
    (h : (verifyBatchWithFloor ef sys batch).ok ≠ 0) :
    ∃ (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloor ef sys batch.headers batch.proofs batch.pinned 0 input lch fch z0
        acc).ok = 1 :=
  ⟨_, _, _, _, _, (verifyBatchWithFloor_parts h).2.2.2.2.2⟩

/-! ## The claims -/

theorem u64ListRel_of_lrel : ∀ (x : U64List) (a : List Goldilocks),
    LRel U64Rel (u64ListToList x) a → U64ListRel x a
  | .nil, [], _ => trivial
  | .nil, _ :: _, h => absurd h id
  | .cons _ _, [], h => absurd h id
  | .cons _ xs, _ :: as, h => ⟨h.1, u64ListRel_of_lrel xs as h.2⟩

theorem claimsRel_of_words2 : ∀ (l : U64ListList) (A : List (Array Goldilocks)),
    LRel WordsRel (u64ListListToList l) A → ClaimsRel l A
  | .nil, [], _ => trivial
  | .nil, _ :: _, h => absurd h id
  | .cons _ _, [], h => absurd h id
  | .cons x xs, a :: as, h => ⟨u64ListRel_of_lrel x a.toList h.1, claimsRel_of_words2 xs as h.2⟩

theorem claimsRel_append : ∀ {x : U64ListList} {l1 : List (Array Goldilocks)} {y : U64ListList}
    {l2 : List (Array Goldilocks)}, ClaimsRel x l1 → ClaimsRel y l2 →
      ClaimsRel (u64ListListAppend x y) (l1 ++ l2)
  | .nil, [], _, _, _, h2 => by simpa [u64ListListAppend] using h2
  | .nil, _ :: _, _, _, h, _ => absurd h id
  | .cons _ _, [], _, _, h, _ => absurd h id
  | .cons _ _, _ :: _, _, _, h, h2 => by
    simp only [u64ListListAppend, List.cons_append]
    exact ⟨h.1, claimsRel_append h.2 h2⟩

theorem u64ListRel_unique : ∀ {x : U64List} {a b : List Goldilocks},
    U64ListRel x a → U64ListRel x b → a = b
  | .nil, [], [], _, _ => rfl
  | .nil, _ :: _, _, h, _ => absurd h id
  | .nil, [], _ :: _, _, h => absurd h id
  | .cons _ _, [], _, h, _ => absurd h id
  | .cons _ _, _ :: _, [], _, h => absurd h id
  | .cons _ _, _ :: _, _ :: _, ha, hb => by
    rw [Goldilocks.toNat_injective (ha.1.symm.trans hb.1), u64ListRel_unique ha.2 hb.2]

theorem claimsRel_unique : ∀ {x : U64ListList} {a b : List (Array Goldilocks)},
    ClaimsRel x a → ClaimsRel x b → a = b
  | .nil, [], [], _, _ => rfl
  | .nil, _ :: _, _, h, _ => absurd h id
  | .nil, [], _ :: _, _, h => absurd h id
  | .cons _ _, [], _, h, _ => absurd h id
  | .cons _ _, _ :: _, [], _, h => absurd h id
  | .cons _ _, a :: _, b :: _, ha, hb => by
    rw [Array.ext' (u64ListRel_unique ha.1 hb.1), claimsRel_unique ha.2 hb.2]

/-- The mirror's claims of its headers and CertiFRI's claims of related headers. -/
theorem claimsRel_batchClaims : ∀ (hs : ShardHeaderList) (H : List (Stark.ShardHeader Goldilocks Digest)),
    LRel HeaderRel (shardHeaderListToList hs) H →
      ClaimsRel (CompressWrapPure.batchClaims hs) (H.flatMap fun h => h.claims.toList)
  | .nil, [], _ => by simp [CompressWrapPure.batchClaims, ClaimsRel]
  | .nil, _ :: _, h => absurd h id
  | .cons _ _, [], h => absurd h id
  | .cons h0 hs, a :: H, hr => by
    simp only [CompressWrapPure.batchClaims, List.flatMap_cons]
    exact claimsRel_append (claimsRel_of_words2 _ _ hr.1.2.2.2) (claimsRel_batchClaims hs H hr.2)

theorem foldl_claims_toList : ∀ (L : List (Stark.ShardHeader Goldilocks Digest))
    (init : Array (Array Goldilocks)),
    (L.foldl (fun acc h => acc ++ h.claims) init).toList =
      init.toList ++ L.flatMap fun h => h.claims.toList
  | [], init => by simp
  | h :: L, init => by
    rw [List.foldl_cons, foldl_claims_toList L, Array.toList_append, List.flatMap_cons,
      List.append_assoc]

/-- **The claims of the batch**: when the mirror's headers are CertiFRI's and the mirror's
claims of its headers are the decoded claims bytes, CertiFRI's `batchClaims` is the decoded
claims. -/
theorem batchClaims_eq {hs : ShardHeaderList} {b : Batch}
    (hh : LRel HeaderRel (shardHeaderListToList hs) b.preamble.headers.toList)
    {mc : U64ListList} {cs : Array (Array Goldilocks)} (hc : ClaimsRel mc cs.toList)
    (heq : CompressWrapPure.batchClaims hs = mc) :
    Cryptix.CertiFRI.P3.batchClaims b = cs := by
  have h1 := claimsRel_batchClaims hs _ hh
  rw [heq] at h1
  apply Array.ext'
  unfold Cryptix.CertiFRI.P3.batchClaims
  rw [← Array.foldl_toList, foldl_claims_toList, List.nil_append]
  exact claimsRel_unique h1 hc

/-! ## The byte-level verifier -/

/-- **The pinned byte-level verifier from the root verifier.** If the mirror's root verifier
accepts the bytes `kb`, `cb`, `pb`, CertiFRI decodes `kb` to a key `k` that passes
`Pinned.keyOk`, the decoded preamble passes CertiFRI's claims bound `preambleClaimsOk`, and
CertiFRI's pinned STARK verifier accepts the decoded batch under `k`'s profile, then
`Pinned.verifyBatchBytesPinned` accepts `kb`, `cb`, `pb`. -/
theorem verifyBatchBytesPinned_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hcore : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      (Ix.Cert.MultiStark.Pinned.aiurProfile k).verifyBatchPinned (v6BatchInit k) S a = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true := by
  obtain ⟨a, ha, hmsg, hrows, hpow, hdm, -⟩ :=
    verifyRootBytesWithFloor_pinned_policy hacc hk hkey hunseg hwt
  obtain ⟨⟨cs, hcs, hcrel⟩, a', S, ha', hS, hrelB, hbud⟩ :=
    verifyRootBytesWithFloor_pinned_decode_rowBudget hacc hk hkey
  rw [ha] at ha'
  cases ha'
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, -, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  obtain ⟨-, -, hvb, hsame⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb hsame
  have hcl : Cryptix.CertiFRI.P3.batchClaims a.batch = cs := by
    refine batchClaims_eq hrelB.1.1 hcrel ?_
    rw [← verifyBatchWithFloor_claims hvb]
    exact (CompressWrapSpec.assertSameClaims_eq_one_iff _ _).mp hsame
  obtain ⟨input, lch, fch, z0, acc, hsh⟩ := verifyBatchWithFloor_shards hvb
  have hfix : Stark.Admissible.fixedActiveOk S a.batch.preamble = true :=
    fixedActiveOk_of_verifyShards hrel hS hrelB.1.1 hsh
  have hpre : (Ix.Cert.MultiStark.Pinned.aiurProfile k).pinnedPreambleChecks S a.batch = true := by
    simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true]
    refine ⟨⟨hcov a ha, ?_, ?_⟩, hbud⟩
    · show (!true || _) = true
      simpa using hfix
    · exact hpow
  exact Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWith_of hk hkey hS hcs hdm ha
    (by simp [hmsg, hrows, hpow]) hpre (hcore a S ha hS) hcl rfl
    (by simp [Profile.statementAdmitted, Ix.Cert.MultiStark.Pinned.aiurProfile])


/-- `verifyBatchBytesPinned_of_root` for `Pinned.verifyBatchBytesPinnedQ qlog`, from CertiFRI's
pinned STARK verifier with the shape check `shapeOkWith qlog`. -/
theorem verifyBatchBytesPinnedQ_of_root {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hcore : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      (Ix.Cert.MultiStark.Pinned.aiurProfile k).verifyBatchPinnedWith qlog (v6BatchInit k) S a =
        true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ qlog kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  obtain ⟨a, ha, hmsg, hrows, hpow, hdm, -⟩ :=
    verifyRootBytesWithFloor_pinned_policy hacc hk hkey hunseg hwt
  obtain ⟨⟨cs, hcs, hcrel⟩, a', S, ha', hS, hrelB, hbud⟩ :=
    verifyRootBytesWithFloor_pinned_decode_rowBudget hacc hk hkey
  rw [ha] at ha'
  cases ha'
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, -, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  obtain ⟨-, -, hvb, hsame⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb hsame
  have hcl : Cryptix.CertiFRI.P3.batchClaims a.batch = cs := by
    refine batchClaims_eq hrelB.1.1 hcrel ?_
    rw [← verifyBatchWithFloor_claims hvb]
    exact (CompressWrapSpec.assertSameClaims_eq_one_iff _ _).mp hsame
  obtain ⟨input, lch, fch, z0, acc, hsh⟩ := verifyBatchWithFloor_shards hvb
  have hfix : Stark.Admissible.fixedActiveOk S a.batch.preamble = true :=
    fixedActiveOk_of_verifyShards hrel hS hrelB.1.1 hsh
  have hpre : (Ix.Cert.MultiStark.Pinned.aiurProfile k).pinnedPreambleChecks S a.batch = true := by
    simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true]
    refine ⟨⟨hcov a ha, ?_, ?_⟩, hbud⟩
    · show (!true || _) = true
      simpa using hfix
    · exact hpow
  exact Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ_of hk hkey hS hcs hdm ha
    (by simp [hmsg, hrows, hpow]) hpre (hcore a S ha hS) hcl rfl
    (by simp [Profile.statementAdmitted, Ix.Cert.MultiStark.Pinned.aiurProfile])

end WireBridge
