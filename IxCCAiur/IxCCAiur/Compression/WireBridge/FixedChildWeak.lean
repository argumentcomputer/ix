import IxCCAiur.Compression.WireBridge.FixedChildCore
import IxCCAiur.Compression.WireBridge.FixedChildShard

/-! # Weak shard checks for the fixed-key child

Derive the executable shard and challenger-buffer checks directly from
the common fixed-key run and the tensor bound of the authenticated key.
The quotient-domain check here uses the weak bound `fun _ => 0`.
-/

set_option autoImplicit false

namespace WireBridge.FixedChild

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open private WireBridge.cw_readBatchProof_bytesOk WireBridge.cw_zetaOk_of_verifyShard
  WireBridge.cw_shapeOkWeak_of_verifyShard WireBridge.cw_shardMirrorShapeOk_of_verifyShard
  WireBridge.cw_pinningPointOk_of_pinnedOpenings from IxCCAiur.Compression.WireBridge.ChildWeak

variable {kb cb pb : ByteArray} {k : Key}

/-- A fixed-key run discharges all weak shard checks, including the PCS
buffer bound. The row weights and the generic verifier are unused. -/
theorem Run.weakRest (r : Run kb cb pb) (hk : decodeKey kb = some k)
    (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    restDerivedBQ (fun _ => 0) kb pb k = true := by
  obtain ⟨hpin, -, S, hS, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hfixed, hheight, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have htb : Ix.Cert.MultiStark.KeyBounds.tensorKeyOk S 3 = true := by
    simpa only [Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk, hk, hS] using hbounds
  have hrel := readSystem_decodeKey kb hk r.keyRead
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hrank := (readSystem_sound _ r.keyRead).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (sys kb).prepCommit = .someCommit c →
      rankedCount (sys kb).prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ r.keyRead
    rw [hc] at ht
    exact rankedCount_of_trailerOk ht
  obtain ⟨a, ha, hrelB, -⟩ := r.decoded
  have hfirst := TranscriptBuffers.firstSize_of_streamsFit hk hS ha r.fit
  have hpinned := TranscriptBuffers.pinnedSize_of_streamsFit hk hS ha r.fit
  have hbch := r.challenges
  unfold challenge sys proof at hbch
  obtain ⟨-, hbeq⟩ := batchChallenges_pinned hp1 hbch
  rw [hbeq] at hbch
  obtain ⟨hz0, -, -, hch⟩ := pinnedFiatShamir_of_bytes kb pb hk hS r.keyRead r.batchRead hrelB
    hfirst hpinned hbch
  rw [← hbeq] at hch hz0
  have hc : ChallengerRel { input := (challenge (sys kb) (proof pb)).input, output := .nil }
      (lcOf (v6BatchInit k) S a).2.2 := hch
  have hz : ExtRel (challenge (sys kb) (proof pb)).z0 (zOf (v6BatchInit k) S a).1 := hz0
  have hlen := hrelB.1.2.2.length_eq
  simp only [Array.length_toList] at hlen
  unfold restDerivedBQ
  rw [ha, hS]
  unfold restDerivedAtBQ
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hfirst, hpinned⟩, hlen⟩, fun i hi => ?_⟩
  have hp := List.getElem?_eq_getElem hi
  set p := (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]'hi
  obtain ⟨P, hP, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList] at hP
  simp only [hp, hP]
  have hih : i < (shardHeaderListToList (proof pb).headers).length := by
    rw [← shardHeaderListLen_eq, ← r.count, shardProofListLen_eq]
    exact hi
  have hsh : i < 2 ^ 32 := by
    have hn := r.cap
    rw [shardHeaderListLen_eq] at hn
    omega
  have hh := List.getElem?_eq_getElem hih
  have hne := ne_of_eq_of_ne r.accepted (by decide : (1 : Nat) ≠ 0)
  have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne i _ _ hh hp
  rw [Nat.zero_add] at hok
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_fixed hrel (decodeKey_check hk) hS hp1 hrelB
    r.challenges hh hp hP hok
  have hshape := WireBridge.cw_shapeOkWeak_of_verifyShard hrel hS (decodeKey_check hk) hkey hrank htr
    hok hPrel hfa
  have hmshape := WireBridge.cw_shardMirrorShapeOk_of_verifyShard hrel hkey hok
  obtain ⟨hwit, hopen⟩ := WireBridge.cw_readBatchProof_bytesOk r.batchRead p (List.mem_of_getElem? hp)
  have hbuf := TranscriptBuffers.shardSize_of_streamsFit i hk hS ha (Array.mem_of_getElem? hP) r.fit
  have hcount : (activeIndices P.active).length ≤ P.logDegrees.size := by
    unfold Stark.shapeOkWith at hshape
    simp only [Bool.and_eq_true, beq_iff_eq] at hshape
    omega
  have hzeta := WireBridge.cw_zetaOk_of_verifyShard hok hPrel hc hsh hbuf hcount
  have hpp : Stark.pinningPointOk S.fri.logBlowup P (zOf (v6BatchInit k) S a).1 = true := by
    have hsa := verifyShard_core_sound (show (verifyShard _ _ _ _ _ _ _ _ _).ok = 1 from hok)
    have hpo := hsa.pinned_openings_ok
    change (sys kb).params.pinning = 1 at hp1
    rw [hp1] at hpo
    have hlb : S.fri.logBlowup = (sys kb).params.logBlowup := by
      unfold sys
      rw [toPinnedSystem_fri hS, hrel.1.1]
      rfl
    rw [hlb]
    exact pinningPointOk_bridge hz (lrel_eq hPrel.2.2.2.2.2.1) hcount
      (WireBridge.cw_pinningPointOk_of_pinnedOpenings hpo)
  have htc : tensorCapOk S.fri (claimShape (shardClaims k S a i P)) = true :=
    Ix.Cert.MultiStark.KeyBounds.tensorCapOk_of_keyOk S P htb hshape hfixed hheight _ _ _ hpins
  have hpcs := TranscriptBuffers.pcsBufferOk_of_streamsFit hk hS ha hP r.fit hshape hfixed hpins htc
  unfold shardCoreBQ
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hbuf, hshape⟩, hzeta⟩, hpp⟩, hmshape⟩, hwit⟩, hpcs⟩, hopen⟩

/-- info: 'WireBridge.FixedChild.Run.weakRest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Run.weakRest

end WireBridge.FixedChild
