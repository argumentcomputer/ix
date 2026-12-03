import IxCCAiur.Compression.WireBridge.PcsBridge

/-! # The transcript of the opening proof (`WireBridge.PcsTranscript`)

After `ζ`, the mirror's `pcsFriVerify` and CertiFRI's `transcriptFromTensor` run the same
transcript on the same challenger: absorb the claimed values, squeeze the column and opening
challenges of the tensor schedule, then per commit-phase round absorb the commitment, check the
grinding witness and squeeze the folding challenge, absorb the final polynomial and the round
log-arities, check the query witness and squeeze the query indices.

`pcsChallenges_bridge` states that, from related states (`ChallengerRel`), with the mirror's
absorbed values the bytes of CertiFRI's claimed values and the same numbers of schedule
challenges and rounds, an accepted mirror run gives CertiFRI's challenges: the schedule
challenges and the folding challenges are the mirror's (`ExtRel`), every proof-of-work check
passes, and the query indices are the values of the mirror's index bits.

The pieces:

* `sampleExtN_bridge`: `sampleExtN` is `sampleExtMany`;
* `commitPhase_eq`, `commitPhaseL`: CertiFRI's `commitPhase`, recursive on the number of rounds
  from the last, as a recursion on the list of rounds from the first, the mirror's order;
* `pcsBetas_bridge`: `pcsBetas` is `commitPhaseL`;
* `obsLogArities_ones`: the absorbed log-arities of a binary schedule are `finalMessage`'s ones;
* `pcsCheckWitness_bridge`: the query witness check is `Challenger.checkWitness`;
* `sampleQueryIndices_bridge`: the index bits are `Challenger.sampleIndices`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open CertiFri CertiFri.Fri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.Encoding

/-! ## Sizes of byte lists -/

theorem byteListLen_append' (xs ys : ByteList) :
    byteListLen (byteListAppend xs ys) = byteListLen xs + byteListLen ys := by
  induction xs with
  | nil => simp [byteListAppend, byteListLen]
  | cons b rest ih => simp only [byteListAppend, byteListLen, ih]; omega

/-! ## The schedule challenges -/

/-- **`sampleExtN` is `sampleExtMany`**: from related states, `k` squeezes give CertiFRI's
elements and related states; after a squeeze the input is a digest. -/
theorem sampleExtN_bridge : ∀ (k : Nat) (st : CompressWrapPure.ChallengerState)
    (s : CertiFri.P3.ChallengerState), ChallengerRel st s →
    (st.output = .nil ∨ byteListLen st.input = 32) → (sampleExtN st k).ok = 1 →
    LRel ExtRel (extGlListToList (sampleExtN st k).vals)
        (sampleExtMany challenger3V6Batch k s).1 ∧
      ChallengerRel (sampleExtN st k).state (sampleExtMany challenger3V6Batch k s).2 ∧
      (k = 0 ∧ (sampleExtN st k).state = st ∨ byteListLen (sampleExtN st k).state.input = 32)
  | 0, st, s, hrel, _, _ => ⟨trivial, hrel, Or.inl ⟨rfl, rfl⟩⟩
  | k + 1, st, s, hrel, hst, hok => by
    unfold sampleExtN at hok ⊢
    dsimp only at hok ⊢
    have o1 : (chSampleExt st).ok = 1 := by
      rcases chSampleExt_ok01 st with h | h
      · simp [h] at hok
      · exact h
    have hne : ¬ (((chSampleExt st).ok == 0) = true) := by simp [o1]
    rw [ite_eq_right hne] at hok ⊢
    obtain ⟨e, s', he, hv, -, hr⟩ := chSampleExt_spec hrel o1
    have hl := chSampleExt_len st hst o1
    obtain ⟨ih1, ih2, ih3⟩ := sampleExtN_bridge k _ s' hr (Or.inr hl) hok
    have hm : sampleExtMany challenger3V6Batch (k + 1) s =
        (e :: (sampleExtMany challenger3V6Batch k s').1,
          (sampleExtMany challenger3V6Batch k s').2) := by
      simp only [sampleExtMany, he]
    rw [hm]
    refine ⟨⟨hv, ih1⟩, ih2, Or.inr ?_⟩
    rcases ih3 with ⟨-, h⟩ | h
    · rw [h]; exact hl
    · exact h

/-! ## The commit phase -/

/-- CertiFRI's commit phase as a recursion on the list of rounds, first round first. -/
def commitPhaseL (bits : Nat) : List Digest → List Goldilocks → CertiFri.P3.ChallengerState →
    List GoldilocksExt3 × Bool × CertiFri.P3.ChallengerState
  | c :: cs, w :: ws, s =>
    let pow := challenger3V6Batch.checkWitness (challenger3V6Batch.observe s (.digest c)) bits w
    let beta := challenger3V6Batch.sampleExt pow.2
    let rest := commitPhaseL bits cs ws beta.2
    (beta.1 :: rest.1, pow.1 && rest.2.1, rest.2.2)
  | _, _, s => ([], true, s)

theorem commitPhaseL_snoc (bits : Nat) (c : Digest) (w : Goldilocks) :
    ∀ (cs : List Digest) (ws : List Goldilocks) (s : CertiFri.P3.ChallengerState),
      cs.length = ws.length →
      commitPhaseL bits (cs ++ [c]) (ws ++ [w]) s =
        ((commitPhaseL bits cs ws s).1 ++
            [(challenger3V6Batch.sampleExt (challenger3V6Batch.checkWitness
              (challenger3V6Batch.observe (commitPhaseL bits cs ws s).2.2 (.digest c))
              bits w).2).1],
          (commitPhaseL bits cs ws s).2.1 && (challenger3V6Batch.checkWitness
              (challenger3V6Batch.observe (commitPhaseL bits cs ws s).2.2 (.digest c))
              bits w).1,
          (challenger3V6Batch.sampleExt (challenger3V6Batch.checkWitness
              (challenger3V6Batch.observe (commitPhaseL bits cs ws s).2.2 (.digest c))
              bits w).2).2)
  | [], [], s, _ => by simp [commitPhaseL]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | c' :: cs, w' :: ws, s, h => by
    simp only [List.cons_append, commitPhaseL]
    rw [commitPhaseL_snoc bits c w cs ws _ (by simpa using h)]
    simp [Bool.and_assoc]

/-- **`commitPhase` on lists.** The first `n` rounds of CertiFRI's commit phase are
`commitPhaseL` on the first `n` commitments and witnesses. -/
theorem commitPhase_eq (bits : Nat) (commits : Array Digest) (witnesses : Array Goldilocks) :
    ∀ (n : Nat) (s : CertiFri.P3.ChallengerState), n ≤ commits.size → n ≤ witnesses.size →
      commitPhase challenger3V6Batch bits commits witnesses n s =
        ((commitPhaseL bits (commits.toList.take n) (witnesses.toList.take n) s).1.toArray,
          (commitPhaseL bits (commits.toList.take n) (witnesses.toList.take n) s).2.1,
          (commitPhaseL bits (commits.toList.take n) (witnesses.toList.take n) s).2.2)
  | 0, s, _, _ => by simp [commitPhase, commitPhaseL]
  | n + 1, s, hc, hw => by
    rw [commitPhase, commitPhase_eq bits commits witnesses n s (by omega) (by omega)]
    have hc' : commits.toList[n]? = some commits[n] := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
    have hw' : witnesses.toList[n]? = some witnesses[n] := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
    rw [List.take_add_one, List.take_add_one, hc', hw']
    simp only [Option.toList_some]
    rw [commitPhaseL_snoc bits _ _ _ _ s (by simp; omega)]
    have hgc : commits.getD n default = commits[n] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
    have hgw : witnesses.getD n 0 = witnesses[n] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
    simp only [hgc, hgw, List.push_toArray]

/-- `pcsCheckWitness` from related states with no pending output is `checkWitness`. -/
theorem pcsCheckWitness_bridge {input : ByteList} {s : CertiFri.P3.ChallengerState}
    (hrel : ChallengerRel { input := input, output := .nil } s) {bits : Nat} (hbits : bits ≤ 32)
    {w : U64Bytes} {g : Goldilocks} (hw : U64Rel w g) (hv : ValidU64Bytes w)
    (hsz : s.input.size + 8 ≤ 1024 * 2 ^ 64)
    (hok : (pcsCheckWitness input w bits).ok = 1) :
    (challenger3V6Batch.checkWitness s bits g).1 = true ∧
      ChallengerRel (pcsCheckWitness input w bits).state (challenger3V6Batch.checkWitness s bits g).2 ∧
      ((pcsCheckWitness input w bits).state.output = .nil ∨
        byteListLen (pcsCheckWitness input w bits).state.input = 32) ∧
      byteListLen (pcsCheckWitness input w bits).state.input ≤ byteListLen input + 32 := by
  have hex : s.exhausted = false := hrel.notExhausted
  have hlt : glLtPBytes w = 1 := (pcsCheckWitness_sound hok).1
  have hlt0 : (glLtPBytes w == 0) = false := by rw [hlt]; rfl
  by_cases hb0 : bits = 0
  · subst hb0
    have hst : (pcsCheckWitness input w 0).state = { input := input, output := .nil } :=
      ((pcsCheckWitness_sound hok).2.1 rfl).2
    have hk : challenger3V6Batch.ok s = true := by
      show (!s.exhausted) = true
      rw [hex]; rfl
    have hck : challenger3V6Batch.checkWitness s 0 g = (true, s) := by
      unfold Challenger.checkWitness
      rw [hk]
      rfl
    rw [hck, hst]
    exact ⟨rfl, hrel, Or.inl rfl, by simp⟩
  · have hbf : (bits == 0) = false := beq_false_of_ne hb0
    have hY : u64BytesOnto w .nil = ofUInt8List (obs3Bytes (.base g :
        Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
      rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_w8 hv, w8_of_valid hv,
        obs3Bytes_base, List.append_nil]
      congr 2
    have hrel1 := challengerRel_absorb hrel (obs3Bytes (.base g :
      Observation Goldilocks GoldilocksExt3 Digest)) (by
        rw [observeBytes_size, obs3Bytes_size]; simpa [obs3Width] using hsz)
    rw [← hY] at hrel1
    obtain ⟨-, -, hnum, hrel2⟩ := chSampleBits_eq_sampleBits hrel1 hbits
    have hmir : pcsCheckWitness input w bits =
        { ok := if bitsToNum (chSampleBits { input := snocU64 input w, output := .nil } bits).bits
              == 0 then 1 else 0
          state := (chSampleBits { input := snocU64 input w, output := .nil } bits).state } := by
      unfold pcsCheckWitness
      simp only [hlt0, hbf, Bool.false_eq_true, ↓reduceIte]
    have hok' := hok
    rw [hmir] at hok'
    have hz : bitsToNum (chSampleBits { input := snocU64 input w, output := .nil } bits).bits = 0 := by
      by_contra hne
      simp [hne] at hok'
    have hck : challenger3V6Batch.checkWitness s bits g =
        (!(CertiFri.P3.ChallengerState.sampleBits (blake3Transcript .v6Batch)
            (s.observeBytes (obs3Bytes (.base g))) bits).2.exhausted &&
          ((CertiFri.P3.ChallengerState.sampleBits (blake3Transcript .v6Batch)
            (s.observeBytes (obs3Bytes (.base g))) bits).1 == 0),
          (CertiFri.P3.ChallengerState.sampleBits (blake3Transcript .v6Batch)
            (s.observeBytes (obs3Bytes (.base g))) bits).2) := by
      have hk : challenger3V6Batch.ok s = true := by
        show (!s.exhausted) = true
        rw [hex]; rfl
      unfold Challenger.checkWitness
      rw [hk]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb0]
      rfl
    rw [hck, hmir]
    dsimp only
    unfold snocU64
    refine ⟨?_, hrel2, Or.inr ?_, ?_⟩
    · rw [hrel2.notExhausted, ← hnum]
      unfold snocU64 at hz
      simp [hz]
    · have := chSample8_len { input := byteListAppend input (u64BytesOnto w .nil), output := .nil }
        (Or.inl rfl)
      simpa [chSampleBits] using this
    · have := chSample8_len { input := byteListAppend input (u64BytesOnto w .nil), output := .nil }
        (Or.inl rfl)
      simp only [chSampleBits] at this ⊢
      omega

/-- **`pcsBetas` is CertiFRI's commit phase**: from related states, with the mirror's
commitments, witnesses and challenges related to CertiFRI's, an accepted `pcsBetas` passes every
grinding check of `commitPhaseL`, squeezes CertiFRI's folding challenges and ends in a related
state. -/
theorem pcsBetas_bridge (bits : Nat) (hbits : bits ≤ 32) :
    ∀ (comms : MerkleCapList) (ws : U64List) (cs : List Digest) (gs : List Goldilocks)
      (input o : ByteList) (s : CertiFri.P3.ChallengerState),
      ChallengerRel { input := input, output := o } s →
      LRel CapRel (merkleCapListToList comms) cs → LRel U64Rel (u64ListToList ws) gs →
      AllValid (u64ListToList ws) →
      byteListLen input + 40 ≤ 1024 * 2 ^ 64 →
      (pcsBetas input comms ws bits).ok = 1 →
      (commitPhaseL bits cs gs s).2.1 = true ∧
        LRel ExtRel (extGlListToList (pcsBetas input comms ws bits).vals)
          (commitPhaseL bits cs gs s).1 ∧
        (∃ o', ChallengerRel { input := (pcsBetas input comms ws bits).state.input, output := o' }
          (commitPhaseL bits cs gs s).2.2) ∧
        byteListLen (pcsBetas input comms ws bits).state.input ≤ max (byteListLen input) 32
  | .nil, .nil, [], [], input, o, s, hrel, _, _, _, _, _ =>
    ⟨rfl, trivial, ⟨o, hrel⟩, Nat.le_max_left _ _⟩
  | .nil, .cons _ _, _, _, _, _, _, _, _, _, _, _, hok => by simp [pcsBetas] at hok
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, _, hok => by simp [pcsBetas] at hok
  | .nil, .nil, _ :: _, _, _, _, _, _, hc, _, _, _, _ => by
    simp [merkleCapListToList, LRel] at hc
  | .nil, .nil, [], _ :: _, _, _, _, _, _, hw, _, _, _ => by
    simp [u64ListToList, LRel] at hw
  | .cons _ _, .cons _ _, [], _, _, _, _, _, hc, _, _, _, _ => by
    simp [merkleCapListToList, LRel] at hc
  | .cons _ _, .cons _ _, _ :: _, [], _, _, _, _, _, hw, _, _, _ => by
    simp [u64ListToList, LRel] at hw
  | .cons c crest, .cons w wrest, d :: ds, g :: gs, input, o, s, hrel, hc, hw, hv, hsz, hok => by
    simp only [merkleCapListToList, LRel] at hc
    simp only [u64ListToList, LRel] at hw
    obtain ⟨hcd, hc⟩ := hc
    obtain ⟨hwg, hw⟩ := hw
    have hvw : ValidU64Bytes w := hv w (by simp [u64ListToList])
    have hvr : AllValid (u64ListToList wrest) := fun y hy => hv y (by simp [u64ListToList, hy])
    have hcap : capOnto c .nil = ofUInt8List (obs3Bytes (.digest d :
        Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
      rw [hcd, show (ByteList.nil) = ofUInt8List [] from rfl,
        show capOnto (.cons (digestBytesOf d) .nil) (ofUInt8List []) =
          digestBytesOnto (digestBytesOf d) (ofUInt8List []) from rfl,
        onto_digest, obs3Bytes_digest, List.append_nil]
    have hsize := rel_size hrel
    dsimp only at hsize
    have hrel1 := challengerRel_absorb hrel (obs3Bytes (.digest d :
      Observation Goldilocks GoldilocksExt3 Digest)) (by
        rw [observeBytes_size, obs3Bytes_size]; simp only [obs3Width] at *; omega)
    rw [← hcap] at hrel1
    have hobs : challenger3V6Batch.observe s (.digest d) =
        s.observeBytes (obs3Bytes (.digest d)) := observe_v6 s _
    unfold pcsBetas at hok ⊢
    dsimp only at hok ⊢
    unfold snocCap at hok ⊢
    have hpw01 : (pcsCheckWitness (byteListAppend input (capOnto c .nil)) w bits).ok = 0 ∨
        (pcsCheckWitness (byteListAppend input (capOnto c .nil)) w bits).ok = 1 := by
      unfold pcsCheckWitness; split
      · exact Or.inl rfl
      · split
        · split
          · exact Or.inl rfl
          · exact Or.inr rfl
        · dsimp only; split <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hpw1 : (pcsCheckWitness (byteListAppend input (capOnto c .nil)) w bits).ok = 1 := by
      rcases hpw01 with h | h
      · simp [h] at hok
      · exact h
    rw [ite_eq_right (by simp [hpw1])] at hok ⊢
    obtain ⟨hpwT, hrelP, hout, -⟩ := pcsCheckWitness_bridge hrel1 hbits hwg hvw (by
      rw [observeBytes_size, obs3Bytes_size]; simp only [obs3Width]; omega) hpw1
    rw [← hobs] at hpwT hrelP
    generalize hPW : pcsCheckWitness (byteListAppend input (capOnto c .nil)) w bits = pw
      at hok ⊢ hrelP hout
    have o1 : (chSampleExt pw.state).ok = 1 := by
      rcases chSampleExt_ok01 pw.state with h | h
      · simp [h] at hok
      · exact h
    rw [ite_eq_right (by simp [o1])] at hok ⊢
    obtain ⟨e, s', he, hval, -, hrel2⟩ := chSampleExt_spec hrelP o1
    have hl2 := chSampleExt_len pw.state hout o1
    obtain ⟨t1, t2, ⟨o', t3⟩, t4⟩ := pcsBetas_bridge bits hbits crest wrest ds gs (chSampleExt pw.state).state.input
      (chSampleExt pw.state).state.output s' hrel2 hc hw hvr
      (by rw [hl2]; norm_num) hok
    have hstep : commitPhaseL bits (d :: ds) (g :: gs) s =
        (e :: (commitPhaseL bits ds gs s').1,
          (challenger3V6Batch.checkWitness (challenger3V6Batch.observe s (.digest d)) bits g).1 &&
            (commitPhaseL bits ds gs s').2.1,
          (commitPhaseL bits ds gs s').2.2) := by
      simp only [commitPhaseL]
      rw [show challenger3V6Batch.sampleExt
          (challenger3V6Batch.checkWitness (challenger3V6Batch.observe s (.digest d)) bits g).2 =
          (e, s') from he]
    rw [hstep]
    refine ⟨by rw [hpwT, t1]; rfl, ⟨hval, t2⟩, ⟨o', t3⟩, ?_⟩
    dsimp only
    rw [hl2] at t4
    exact le_trans t4 (by simp)

end WireBridge
