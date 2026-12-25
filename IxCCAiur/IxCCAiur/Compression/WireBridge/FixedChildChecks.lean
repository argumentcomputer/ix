import IxCCAiur.Compression.WireBridge.StrictDerived

/-! # Runnable checks from the fixed child verifier

The layout and tensor checks depend on a shard's opening proof, its pinned
values and the key bounds. Their derivation uses the same challenges as
the fixed child verifier and does not invoke the generic batch controller.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The remaining Boolean checks suffice once each accepted shard has its
fixed pins and active circuits. The pin implication is applied only at the
index, header, proof and challenge that the verifier actually accepted. -/
theorem mirrorRunnableFullAtQ_of_fixed {qlog : Circuit Goldilocks → Nat}
    {kb pb : ByteArray} {k : Key} {a : PinnedBatch} {S : System Goldilocks Digest}
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (ha : decodeBatchPinned pb = some a) (hS : k.toPinnedSystem = some S)
    (hrelB : PinnedBatchRel (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hsys1 : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (hplen : shardProofListLen (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs =
      shardHeaderListLen (readBatchProof 1 (ofBytes pb.data.toList)).val.headers)
    (hshs :
      let m := (readSystem (ofBytes kb.data.toList)).val
      let b := (readBatchProof 1 (ofBytes pb.data.toList)).val
      let ch := batchChallenges m b.headers b.messages b.pinned
      (verifyShardsWithFloor 1 m b.headers b.proofs b.pinned 0 ch.input ch.lch ch.fch ch.z0
        (messagesAcc extZero b.messages ch.lch ch.fch).lastAcc).ok = 1)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    (hcov : preambleClaimsOk k a.batch.preamble = true)
    (hpinsAt :
      let m := (readSystem (ofBytes kb.data.toList)).val
      let b := (readBatchProof 1 (ofBytes pb.data.toList)).val
      let ch := batchChallenges m b.headers b.messages b.pinned
      ∀ (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
        (shardHeaderListToList b.headers)[i]? = some h →
        (shardProofListToList b.proofs)[i]? = some p →
        a.batch.proofs[i]? = some P →
        (verifyShardWithFloor 1 m h i p ch.input ch.lch ch.fch ch.z0
          (nextPins (restPinsN b.pinned i))).ok = 1 →
        Stark.shardPinsOk S P.active (a.pinned.getD i #[]) = true ∧ FixedActive S P.active)
    (hrest : restDerivedBQ qlog kb pb k = true) :
    MirrorRunnableFullAtQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, hmw⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  obtain ⟨hfixed, hheight, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have hrel := readSystem_decodeKey kb hk hsys1
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hK : ∀ kc ∈ k.circuits.toList, kc.maxConstraintDegree ≤ 33 :=
    fun kc hkc => (keyCircuits_of_keyOk hk hkey kc hkc).2.2
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (readSystem (ofBytes kb.data.toList)).val.prepCommit = .someCommit c →
      rankedCount (readSystem (ofBytes kb.data.toList)).val.prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ hsys1
    rw [hc] at ht
    exact rankedCount_of_trailerOk ht
  dsimp only at hshs hpinsAt
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hcan := verifyShardsWithFloor_canonical htr _ _ _ _ _ _ _ _ _ hne0
  simp only [Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk, hk, hS] at hbounds
  apply MirrorFixture.fullAt_of_b
  rw [fullAtB_eq, hcov, Bool.true_and]
  simp only [restDerivedBQ, ha, hS, restDerivedAtBQ, restAtBQ, Bool.and_eq_true,
    List.all_eq_true, List.mem_range] at hrest ⊢
  obtain ⟨hpre, hall⟩ := hrest
  refine ⟨hpre, fun i hi => ?_⟩
  have hcore := hall i hi
  split at hcore
  · rename_i p P hp hP
    simp only [hp, hP]
    have hchecks := hcore
    simp only [shardCoreBQ, Bool.and_eq_true] at hchecks
    obtain ⟨⟨⟨⟨⟨⟨⟨-, hshape⟩, -⟩, -⟩, hms⟩, -⟩, hbuf⟩, -⟩ := hchecks
    have hih : i < (shardHeaderListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
      rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]
      exact hi
    have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
    rw [Nat.zero_add] at hok
    obtain ⟨hpins, hfa⟩ := hpinsAt i _ p P (List.getElem?_eq_getElem hih) hp hP hok
    obtain ⟨P', hP', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
    rw [Array.getElem?_toList, hP] at hP'
    cases hP'
    have hprep : PrepOk p.preprocessedOpened := (hcan.2 p (List.mem_of_getElem? hp)).2.2
    have hpr := pins_rel hrelB.2 i
    have hcap : tensorCapOk S.fri (claimShape (shardClaims k S a i P)) = true :=
      Ix.Cert.MultiStark.KeyBounds.tensorCapOk_of_keyOk S P hbounds hshape hfixed hheight _ _ _ hpins
    have hlay : proofLayoutOk (claimShape (shardClaims k S a i P)) P.openingProof = true :=
      proofLayoutOk_of_shard hrel (decodeKey_check hk) hS hrank hfixed hp1 hok hPrel
        hpr hshape hpins hfa _ _
    rw [shardB_eq, hcap, shardRestB_eq, hlay, hcore]
    simp only [Bool.true_and, Bool.and_true, Bool.and_eq_true]
    exact ⟨pcsLayoutOk_of_shard hrel (decodeKey_check hk) hS hrank hp1 hmw hok hPrel
      hpr hshape hpins hfa _ _,
      inputLayoutOk_of_shard hrel (decodeKey_check hk) hS hrank hfixed hp1 hK hok hPrel
        hprep hpr hshape hpins hfa hms hlay hbuf⟩
  · contradiction

/-- info: 'WireBridge.mirrorRunnableFullAtQ_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WireBridge.mirrorRunnableFullAtQ_of_fixed

end WireBridge
