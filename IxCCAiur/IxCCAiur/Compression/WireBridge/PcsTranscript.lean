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
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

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
    (s : Cryptix.CertiFRI.P3.ChallengerState), ChallengerRel st s →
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
def commitPhaseL (bits : Nat) : List Digest → List Goldilocks → Cryptix.CertiFRI.P3.ChallengerState →
    List GoldilocksExt3 × Bool × Cryptix.CertiFRI.P3.ChallengerState
  | c :: cs, w :: ws, s =>
    let pow := challenger3V6Batch.checkWitness (challenger3V6Batch.observe s (.digest c)) bits w
    let beta := challenger3V6Batch.sampleExt pow.2
    let rest := commitPhaseL bits cs ws beta.2
    (beta.1 :: rest.1, pow.1 && rest.2.1, rest.2.2)
  | _, _, s => ([], true, s)

theorem commitPhaseL_snoc (bits : Nat) (c : Digest) (w : Goldilocks) :
    ∀ (cs : List Digest) (ws : List Goldilocks) (s : Cryptix.CertiFRI.P3.ChallengerState),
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
    ∀ (n : Nat) (s : Cryptix.CertiFRI.P3.ChallengerState), n ≤ commits.size → n ≤ witnesses.size →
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
theorem pcsCheckWitness_bridge {input : ByteList} {s : Cryptix.CertiFRI.P3.ChallengerState}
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
        (!(Cryptix.CertiFRI.P3.ChallengerState.sampleBits (blake3Transcript .v6Batch)
            (s.observeBytes (obs3Bytes (.base g))) bits).2.exhausted &&
          ((Cryptix.CertiFRI.P3.ChallengerState.sampleBits (blake3Transcript .v6Batch)
            (s.observeBytes (obs3Bytes (.base g))) bits).1 == 0),
          (Cryptix.CertiFRI.P3.ChallengerState.sampleBits (blake3Transcript .v6Batch)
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
      (input o : ByteList) (s : Cryptix.CertiFRI.P3.ChallengerState),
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
    exact le_trans t4 (by simp)/-! ## The number of tensor challenges -/

/-- `n` fits in `2 ^ r` and in no smaller power of two. -/
def LeastPow (n r : Nat) : Prop := n ≤ 2 ^ r ∧ ∀ i < r, 2 ^ i < n

theorem leastPow_unique {n r r' : Nat} (h : LeastPow n r) (h' : LeastPow n r') : r = r' := by
  rcases Nat.lt_trichotomy r r' with hlt | heq | hgt
  · exact absurd h.1 (Nat.not_le.mpr (h'.2 r hlt))
  · exact heq
  · exact absurd h'.1 (Nat.not_le.mpr (h.2 r' hgt))

theorem leastPow_fri (n : Nat) : LeastPow n (Fri.tensorNumChallenges n) := by
  unfold Fri.tensorNumChallenges
  split
  · exact ⟨by simpa using ‹n ≤ 1›, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · rename_i hn
    have h1 := Nat.lt_log2_self (n := n - 1)
    have h2 : n - 1 ≠ 0 := by omega
    have h3 := Nat.log2_self_le h2
    refine ⟨by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
    have : 2 ^ i ≤ 2 ^ Nat.log2 (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem leastPow_fuel (n : Nat) : ∀ (f j : Nat), (∀ i < j, 2 ^ i < n) → n ≤ 2 ^ (j + f) →
    LeastPow n (tensorNumChallengesFuel f n (2 ^ j) j)
  | 0, j, hlt, hle => by
    show LeastPow n j
    simp only [Nat.add_zero] at hle
    exact ⟨hle, hlt⟩
  | f + 1, j, hlt, hle => by
    unfold tensorNumChallengesFuel
    split
    · rename_i hj
      rw [show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ]; omega]
      refine leastPow_fuel n f (j + 1) (fun i hi => ?_) (by rw [show j + 1 + f = j + (f + 1) by omega]; exact hle)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hlt i hi
      · exact hj
    · exact ⟨by omega, hlt⟩

/-- The mirror's count of tensor challenges is CertiFRI's below `2 ^ 32` entries. -/
theorem tensorNumChallenges_eq {n : Nat} (hn : n ≤ 2 ^ 32) :
    CompressWrapPure.tensorNumChallenges n = Fri.tensorNumChallenges n :=
  leastPow_unique (leastPow_fuel n 32 0 (fun i hi => absurd hi (Nat.not_lt_zero _))
    (by simpa using hn)) (leastPow_fri n)

theorem le_of_tensorNumChallenges_le {n : Nat} (h : Fri.tensorNumChallenges n ≤ 32) :
    n ≤ 2 ^ 32 :=
  le_trans (leastPow_fri n).1 (Nat.pow_le_pow_right (by norm_num) h)

/-! ## The final message and the query indices -/

theorem obsLogArities_ones : ∀ (steps : CommitPhaseMultiStepList) (input : ByteList),
    (∀ st ∈ commitStepListToList steps, st.logArity = 1) →
    obsLogArities input steps =
      byteListAppend input
        (ofUInt8List (List.replicate (commitStepListLen steps) (encU64 1)).flatten)
  | .nil, input, _ => by
    simp [obsLogArities, ofUInt8List, commitStepListLen, byteListAppend_nil_right]
  | .cons st rest, input, h => by
    have h1 : st.logArity = 1 := h st (by simp [commitStepListToList])
    rw [obsLogArities, obsLogArities_ones rest _
      (fun x hx => h x (by simp [commitStepListToList, hx])), h1]
    unfold snocU64
    rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_w8 (validBytes_u64BytesOfU32 1),
      w8_u64BytesOfU32 (by norm_num), List.append_nil, byteListAppend_assoc,
      ← ofUInt8List_append]
    simp only [commitStepListLen, Nat.add_comm 1, List.replicate_succ, List.flatten_cons]

theorem one_toNat_gl : (1 : Goldilocks).toNat = 1 := rfl

theorem finalMessage_bytes (rounds : Nat) (fp : Array GoldilocksExt3) :
    (obs3ListBytes (finalMessage rounds fp :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList =
      fp.toList.flatMap extBytes ++ (List.replicate rounds (encU64 1)).flatten := by
  unfold finalMessage
  rw [obs3ListBytes_append, obs3ListBytes_ext, obs3ListBytes_toList]
  congr 1
  induction rounds with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, List.replicate_succ, List.flatten_cons,
      obs3Bytes_base, one_toNat_gl]

/-- **The query indices**: from related states, the mirror's index bits of `L ≤ 32` bits are
CertiFRI's indices, `L` valid bits each. -/
theorem sampleQueryIndices_bridge (L : Nat) (hL : L ≤ 32) : ∀ (n : Nat)
    (st : CompressWrapPure.ChallengerState) (s : Cryptix.CertiFRI.P3.ChallengerState),
    ChallengerRel st s →
    LRel (fun bits i => bitsToNum bits = i) (bitListListToList (sampleQueryIndices st n L))
        (challenger3V6Batch.sampleIndices L n s) ∧
      ValidQueryIndices L (sampleQueryIndices st n L)
  | 0, _, _, _ => ⟨trivial, trivial⟩
  | n + 1, st, s, hrel => by
    obtain ⟨hlen, hv, hnum, hrel'⟩ := chSampleBits_eq_sampleBits hrel hL
    obtain ⟨ih1, ih2⟩ := sampleQueryIndices_bridge L hL n _ _ hrel'
    exact ⟨⟨hnum, ih1⟩, ⟨hv, hlen, ih2⟩⟩/-! ## The mirror's PCS check, step by step -/

/-- The arguments of the mirror's PCS check `pcsFriVerify`. -/
structure PcsArgs where
  postZetaInput : ByteList
  stage1 : OpenedRound
  stage2 : OpenedRound
  qOpened : OpenedRound
  prepOpt : PreprocessedOpt
  opening : StarkWire.FriProof
  s1c : DigestBytesList
  s2c : DigestBytesList
  qc : DigestBytesList
  prepCommit : DigestBytesList
  prepIndices : OptIdxList
  logDegrees : NatList
  zeta : ExtGl
  logBlowup : Nat
  logFinalPolyLen : Nat
  maxLogArity : Nat
  numQueries : Nat
  commitPowBits : Nat
  queryPowBits : Nat
  pinning : Nat
  z0 : ExtGl

theorem sampleExtN_ok01 : ∀ (st : CompressWrapPure.ChallengerState) (k : Nat),
    (sampleExtN st k).ok = 0 ∨ (sampleExtN st k).ok = 1
  | _, 0 => Or.inr rfl
  | st, k + 1 => by
    unfold sampleExtN
    dsimp only
    split
    · exact Or.inl rfl
    · exact sampleExtN_ok01 _ k

theorem pcsCheckWitness_ok01 (input : ByteList) (w : U64Bytes) (bits : Nat) :
    (pcsCheckWitness input w bits).ok = 0 ∨ (pcsCheckWitness input w bits).ok = 1 := by
  unfold pcsCheckWitness; split
  · exact Or.inl rfl
  · split
    · split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · dsimp only; split <;> [exact Or.inr rfl; exact Or.inl rfl]

theorem pcsBetas_ok01 : ∀ (input : ByteList) (comms : MerkleCapList) (ws : U64List) (bits : Nat),
    (pcsBetas input comms ws bits).ok = 0 ∨ (pcsBetas input comms ws bits).ok = 1
  | _, .nil, .nil, _ => Or.inr rfl
  | _, .nil, .cons _ _, _ => Or.inl rfl
  | _, .cons _ _, .nil, _ => Or.inl rfl
  | input, .cons c rest, .cons w wrest, bits => by
    unfold pcsBetas
    dsimp only
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact pcsBetas_ok01 _ rest wrest bits

namespace PcsArgs

/-- The mirror's PCS check accepts. -/
def Accepts (a : PcsArgs) : Prop :=
  pcsFriVerify a.postZetaInput a.stage1 a.stage2 a.qOpened a.prepOpt a.opening a.s1c a.s2c a.qc
    a.prepCommit a.prepIndices a.logDegrees a.zeta a.logBlowup a.logFinalPolyLen a.maxLogArity
    a.numQueries a.commitPowBits a.queryPowBits a.pinning a.z0 = 1

/-- The opened values the mirror absorbs after `ζ`. -/
def obs (a : PcsArgs) : ByteList :=
  roundOnto a.stage1 (roundOnto a.stage2 (roundOnto a.qOpened (prepOnto a.prepOpt .nil)))

/-- The widest opened matrix. -/
def maxW (a : PcsArgs) : Nat :=
  match a.prepOpt with
  | .noPreprocessed => roundMaxWidth a.qOpened (roundMaxWidth a.stage2 (roundMaxWidth a.stage1 0))
  | .somePreprocessed pr =>
    roundMaxWidth pr (roundMaxWidth a.qOpened (roundMaxWidth a.stage2 (roundMaxWidth a.stage1 0)))

/-- The largest number of (matrix, point) openings at one height. -/
def maxOpen (a : PcsArgs) : Nat :=
  maxOpeningsAcrossHeights (collectHeightsDesc a.logDegrees a.logBlowup .nil) a.logBlowup
    a.logDegrees a.prepOpt a.prepIndices a.pinning 0

/-- The column challenges. -/
def colRes (a : PcsArgs) : SampleExtNOut :=
  sampleExtN { input := byteListAppend a.postZetaInput a.obs, output := .nil }
    (CompressWrapPure.tensorNumChallenges a.maxW)

/-- The opening challenges. -/
def openRes (a : PcsArgs) : SampleExtNOut :=
  sampleExtN a.colRes.state (CompressWrapPure.tensorNumChallenges a.maxOpen)

/-- The folding challenges. -/
def betaRes (a : PcsArgs) : SampleExtNOut :=
  pcsBetas a.openRes.state.input a.opening.commitPhaseCommits a.opening.commitPowWitnesses
    a.commitPowBits

/-- The input of the query witness check: the final polynomial and the log-arities absorbed. -/
def inp2 (a : PcsArgs) : ByteList :=
  obsLogArities (byteListAppend a.betaRes.state.input (extRowOnto a.opening.finalPoly .nil))
    a.opening.commitPhaseOpenings

/-- The query witness check. -/
def qpwRes (a : PcsArgs) : PowCheckOut :=
  pcsCheckWitness a.inp2 a.opening.queryPowWitness a.queryPowBits

/-- The log-size of the first domain. -/
def logGmax (a : PcsArgs) : Nat :=
  sumNatList (extractStepArities a.opening.commitPhaseOpenings) + (a.logBlowup + a.logFinalPolyLen)

/-- The query index bits. -/
def indices (a : PcsArgs) : BitListList :=
  sampleQueryIndices a.qpwRes.state a.numQueries a.logGmax

/-- The squeezes and checks of an accepted mirror PCS check pass. -/
theorem accepts_spec {a : PcsArgs} (h : a.Accepts) :
    a.colRes.ok = 1 ∧ a.openRes.ok = 1 ∧ a.betaRes.ok = 1 ∧ a.qpwRes.ok = 1 ∧ a.logGmax < 33 ∧
      extGlListLen a.opening.finalPoly = pow2NatExact a.logFinalPolyLen ∧
      commitStepListLen a.opening.commitPhaseOpenings = merkleCapListLen a.opening.commitPhaseCommits := by
  unfold Accepts pcsFriVerify at h
  dsimp only at h
  have hstep : ∀ {c : Prop} [Decidable c] {t : Nat}, (if c then 0 else t) = 1 → t = 1 := by
    intro c _ t h
    by_cases hc : c
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; exact h
  have hfp : extGlListLen a.opening.finalPoly = pow2NatExact a.logFinalPolyLen := by
    have h' := hstep (hstep (hstep h))
    by_contra hne
    rw [← pow2NatSmall_eq_pow2NatExact] at hne
    rw [ite_eq_left (by simpa using hne)] at h'
    cases h'
  have hcs : commitStepListLen a.opening.commitPhaseOpenings =
      merkleCapListLen a.opening.commitPhaseCommits := by
    have h' := hstep (hstep h)
    by_contra hne
    rw [ite_eq_left (by simpa using hne)] at h'
    cases h'
  have h := hstep (hstep (hstep (hstep (hstep h))))
  generalize hcolEq : sampleExtN _ _ = colRes at h
  have e1 : a.colRes = colRes := hcolEq
  by_cases hcol0 : colRes.ok = 0
  · simp [hcol0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hcol0)] at h
  generalize hopenEq : sampleExtN colRes.state _ = openRes at h
  have e2 : a.openRes = openRes := by rw [← hopenEq, ← e1]; rfl
  by_cases hopen0 : openRes.ok = 0
  · simp [hopen0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hopen0)] at h
  generalize hbetaEq : pcsBetas openRes.state.input a.opening.commitPhaseCommits
    a.opening.commitPowWitnesses a.commitPowBits = betaRes at h
  have e3 : a.betaRes = betaRes := by rw [← hbetaEq, ← e2]; rfl
  by_cases hbeta0 : betaRes.ok = 0
  · simp [hbeta0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hbeta0)] at h
  generalize hqpwEq : pcsCheckWitness _ a.opening.queryPowWitness a.queryPowBits = qpwRes at h
  have e4 : a.qpwRes = qpwRes := by rw [← hqpwEq, ← e3]; rfl
  by_cases hqpw0 : qpwRes.ok = 0
  · simp [hqpw0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hqpw0)] at h
  have hgm : ¬ (sumNatList (extractStepArities a.opening.commitPhaseOpenings) +
      (a.logBlowup + a.logFinalPolyLen) ≥ 33) := by
    intro hge
    rw [ite_eq_left hge] at h
    cases h
  refine ⟨?_, ?_, ?_, ?_, by unfold logGmax; omega, hfp, hcs⟩
  · have := (sampleExtN_ok01 _ _).resolve_left (show ¬ a.colRes.ok = 0 by rw [e1]; exact hcol0)
    exact this
  · have := (sampleExtN_ok01 _ _).resolve_left (show ¬ a.openRes.ok = 0 by rw [e2]; exact hopen0)
    exact this
  · have := (pcsBetas_ok01 _ _ _ _).resolve_left (show ¬ a.betaRes.ok = 0 by rw [e3]; exact hbeta0)
    exact this
  · have := (pcsCheckWitness_ok01 _ _ _).resolve_left
      (show ¬ a.qpwRes.ok = 0 by rw [e4]; exact hqpw0)
    exact this

end PcsArgs/-! ## The transcript -/

theorem encU64_length (n : Nat) : (encU64 n).length = 8 := by
  simp [encU64, encLE]

theorem extBytes_length (e : GoldilocksExt3) : (extBytes e).length = 24 := by
  simp [extBytes, encU64_length]

theorem flatMap_extBytes_length : ∀ l : List GoldilocksExt3, (l.flatMap extBytes).length = 24 * l.length
  | [] => rfl
  | e :: l => by
    simp only [List.flatMap_cons, List.length_append, extBytes_length, flatMap_extBytes_length l,
      List.length_cons]
    omega

theorem replicate_ones_length (r : Nat) : ((List.replicate r (encU64 1)).flatten).length = 8 * r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, encU64_length]; omega

theorem pow2NatExact_pos (k : Nat) : 1 ≤ pow2NatExact k := by
  rw [pow2NatExact_eq]; exact Nat.one_le_two_pow

/-- **The opening proof's transcript, mirror against CertiFRI.** From related states after `ζ`,
with the mirror's absorbed opened values the bytes of CertiFRI's claimed values, the same counts
of tensor challenges, rounds, first-domain bits, grinding bits and queries, a binary schedule,
words of bytes for the witnesses and a bound on the challenger's buffer, an accepted mirror PCS
check gives CertiFRI's challenges `pcsChallenges`: every proof-of-work check passes, the column,
opening and folding challenges are the mirror's, and the query indices are the values of the
mirror's index bits. -/
theorem pcsChallenges_bridge {a : PcsArgs} (hacc : a.Accepts)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hobs : a.obs = ofUInt8List
      (obs3ListBytes ((claimValues claims).toList.map Observation.ext)).data.toList)
    (hne : (claimValues claims).size ≠ 0)
    (hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    (hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (hR : numRounds params (claimShape claims) = merkleCapListLen a.opening.commitPhaseCommits)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hnq : params.numQueries = a.numQueries)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hla : ∀ st ∈ commitStepListToList a.opening.commitPhaseOpenings, st.logArity = 1)
    (hvw : AllValid (u64ListToList a.opening.commitPowWitnesses))
    (hvq : ValidU64Bytes a.opening.queryPowWitness)
    (hsz : (challenger3V6Batch.observeAll s
        ((claimValues claims).toList.map Observation.ext)).input.size
      + 24 * proof.finalPoly.size + 8 * numRounds params (claimShape claims) + 80
        ≤ 1024 * 2 ^ 64) :
    (pcsChallenges s params claims proof).powOk = true ∧
      LRel ExtRel (extGlListToList a.colRes.vals)
        (pcsChallenges s params claims proof).schedule.colChallenges.toList ∧
      LRel ExtRel (extGlListToList a.openRes.vals)
        (pcsChallenges s params claims proof).schedule.openChallenges.toList ∧
      LRel ExtRel (extGlListToList a.betaRes.vals)
        (pcsChallenges s params claims proof).betas.toList ∧
      LRel (fun bits i => bitsToNum bits = i) (bitListListToList a.indices)
        (pcsChallenges s params claims proof).indices.toList ∧
      ValidQueryIndices a.logGmax a.indices := by
  obtain ⟨hc1, ho1, hb1, hq1, hg33, hfpl, hcs⟩ := PcsArgs.accepts_spec hacc
  obtain ⟨hFc, hFw, -, -, hFfp, hFq⟩ := hF
  -- the claimed values
  have hvne : (claimValues claims).toList.map Observation.ext ≠
      ([] : List (Observation Goldilocks GoldilocksExt3 Digest)) := by
    intro h
    apply hne
    have := congrArg List.length h
    simpa using this
  set s1 := challenger3V6Batch.observeAll s ((claimValues claims).toList.map Observation.ext)
    with hs1
  have hs1' : s1 = s.observeBytes (obs3ListBytes ((claimValues claims).toList.map
      Observation.ext)) := observeAll_ne_nil s _ hvne
  have hrel1 : ChallengerRel { input := byteListAppend a.postZetaInput a.obs, output := .nil } s1 := by
    have := challengerRel_absorb hrel (obs3ListBytes ((claimValues claims).toList.map
      Observation.ext)) (by rw [← hs1']; omega)
    rw [← hs1', ← hobs] at this
    exact this
  have hsz1 := rel_size hrel1
  dsimp only at hsz1
  -- the schedule
  obtain ⟨hcolV, hrelC, hcolL⟩ := sampleExtN_bridge (CompressWrapPure.tensorNumChallenges a.maxW)
    { input := byteListAppend a.postZetaInput a.obs, output := .nil } s1 hrel1 (Or.inl rfl) hc1
  rw [show sampleExtMany challenger3V6Batch (CompressWrapPure.tensorNumChallenges a.maxW) s1 =
    sampleExtMany challenger3V6Batch (Fri.tensorNumChallenges (maxWidth (claimShape claims))) s1
    by rw [hkc]] at hcolV hrelC
  set s1c := (sampleExtMany challenger3V6Batch (Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    s1).2 with hs1c
  have hcolO : a.colRes.state.output = .nil ∨ byteListLen a.colRes.state.input = 32 := by
    rcases hcolL with ⟨-, h⟩ | h
    · left; exact (congrArg CompressWrapPure.ChallengerState.output h).trans rfl
    · right; exact h
  have hcolLen : byteListLen a.colRes.state.input ≤ s1.input.size + 32 := by
    rcases hcolL with ⟨-, h⟩ | h
    · have : a.colRes.state.input = byteListAppend a.postZetaInput a.obs :=
        congrArg CompressWrapPure.ChallengerState.input h
      rw [this, ← hsz1]; omega
    · have : byteListLen a.colRes.state.input = 32 := h
      omega
  obtain ⟨hopV, hrelO, hopL⟩ := sampleExtN_bridge (CompressWrapPure.tensorNumChallenges a.maxOpen)
    a.colRes.state s1c hrelC hcolO ho1
  rw [show sampleExtMany challenger3V6Batch (CompressWrapPure.tensorNumChallenges a.maxOpen) s1c =
    sampleExtMany challenger3V6Batch
      (Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims))) s1c
    by rw [hko]] at hopV hrelO
  set s2 := (sampleExtMany challenger3V6Batch
    (Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims))) s1c).2
    with hs2
  have hopLen : byteListLen a.openRes.state.input ≤ s1.input.size + 32 := by
    rcases hopL with ⟨-, h⟩ | h
    · have : a.openRes.state.input = a.colRes.state.input :=
        congrArg CompressWrapPure.ChallengerState.input h
      rw [this]; exact hcolLen
    · have : byteListLen a.openRes.state.input = 32 := h
      omega
  -- the commit phase
  obtain ⟨hbT, hbV, ⟨o2, hrelB⟩, hbL⟩ := pcsBetas_bridge a.commitPowBits hcb32
    a.opening.commitPhaseCommits a.opening.commitPowWitnesses proof.commitPhaseCommits.toList
    proof.commitPowWitnesses.toList a.openRes.state.input a.openRes.state.output s2 hrelO hFc hFw
    hvw (by omega) hb1
  have hcsz : proof.commitPhaseCommits.size = merkleCapListLen a.opening.commitPhaseCommits := by
    rw [← Array.length_toList, ← hFc.length_eq, len_merkleCapListToList]
  have hwsz : proof.commitPowWitnesses.size = merkleCapListLen a.opening.commitPhaseCommits := by
    rw [← Array.length_toList, ← hFw.length_eq, ← u64ListLen_eq,
      (pcsBetas_sound _ _ _ _ hb1).1]
  have hcp := commitPhase_eq a.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
    (numRounds params (claimShape claims)) s2 (by omega) (by omega)
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at hcp
  set cpL := commitPhaseL a.commitPowBits proof.commitPhaseCommits.toList
    proof.commitPowWitnesses.toList s2 with hcpL
  -- the final message
  have hfpne : proof.finalPoly.size ≠ 0 := by
    have := hFfp.length_eq
    rw [len_extGlListToList, hfpl, Array.length_toList] at this
    have := pow2NatExact_pos a.logFinalPolyLen
    omega
  have hfmne : finalMessage (numRounds params (claimShape claims)) proof.finalPoly ≠
      ([] : List (Observation Goldilocks GoldilocksExt3 Digest)) := by
    unfold finalMessage
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_map, List.length_replicate, Array.length_toList,
      List.length_nil] at this
    omega
  set s3 := challenger3V6Batch.observeAll cpL.2.2
    (finalMessage (numRounds params (claimShape claims)) proof.finalPoly) with hs3
  have hs3' : s3 = cpL.2.2.observeBytes (obs3ListBytes
      (finalMessage (numRounds params (claimShape claims)) proof.finalPoly)) :=
    observeAll_ne_nil _ _ hfmne
  have hfmLen : (obs3ListBytes (finalMessage (numRounds params (claimShape claims))
      proof.finalPoly : List (Observation Goldilocks GoldilocksExt3 Digest))).size =
      24 * proof.finalPoly.size + 8 * numRounds params (claimShape claims) := by
    rw [ByteArray.size, ← Array.length_toList, finalMessage_bytes, List.length_append,
      flatMap_extBytes_length, replicate_ones_length, Array.length_toList]
  have hBsz := rel_size hrelB
  dsimp only at hBsz
  have hrel3 : ChallengerRel { input := a.inp2, output := .nil } s3 := by
    have := challengerRel_absorb hrelB (obs3ListBytes
      (finalMessage (numRounds params (claimShape claims)) proof.finalPoly)) (by
        rw [observeBytes_size, hfmLen, hBsz]
        have : max (byteListLen a.openRes.state.input) 32 ≤ s1.input.size + 32 := by omega
        omega)
    rw [← hs3'] at this
    have hinp : a.inp2 = byteListAppend a.betaRes.state.input (ofUInt8List (obs3ListBytes
        (finalMessage (numRounds params (claimShape claims)) proof.finalPoly)).data.toList) := by
      unfold PcsArgs.inp2
      rw [obsLogArities_ones _ _ hla, show (ByteList.nil) = ofUInt8List [] from rfl,
        onto_extRow _ _ _ hFfp, byteListAppend_assoc, ← ofUInt8List_append, finalMessage_bytes,
        List.append_nil, hcs, hR]
    rw [hinp]
    exact this
  have h3sz := rel_size hrel3
  obtain ⟨hpowT, hrelQ, -, -⟩ := pcsCheckWitness_bridge hrel3 hqb32 hFq hvq (by
    rw [hs3', observeBytes_size, hfmLen, hBsz]
    have : max (byteListLen a.openRes.state.input) 32 ≤ s1.input.size + 32 := by omega
    omega) hq1
  set pow := challenger3V6Batch.checkWitness s3 a.queryPowBits proof.queryPowWitness with hpow
  -- the query indices
  obtain ⟨hidx, hvalid⟩ := sampleQueryIndices_bridge a.logGmax (by omega) a.numQueries
    a.qpwRes.state pow.2 hrelQ
  -- CertiFRI's challenges
  have hch : pcsChallenges s params claims proof =
      { schedule := (TensorSchedule.sample challenger3V6Batch s1 (maxWidth (claimShape claims))
          (maxOpeningsPerHeight params.logBlowup (claimShape claims))).1
        betas := (commitPhase challenger3V6Batch params.commitPowBits proof.commitPhaseCommits
          proof.commitPowWitnesses (numRounds params (claimShape claims))
          (TensorSchedule.sample challenger3V6Batch s1 (maxWidth (claimShape claims))
            (maxOpeningsPerHeight params.logBlowup (claimShape claims))).2).1
        powOk := (commitPhase challenger3V6Batch params.commitPowBits proof.commitPhaseCommits
          proof.commitPowWitnesses (numRounds params (claimShape claims))
          (TensorSchedule.sample challenger3V6Batch s1 (maxWidth (claimShape claims))
            (maxOpeningsPerHeight params.logBlowup (claimShape claims))).2).2.1 &&
          (challenger3V6Batch.checkWitness (challenger3V6Batch.observeAll
            (commitPhase challenger3V6Batch params.commitPowBits proof.commitPhaseCommits
              proof.commitPowWitnesses (numRounds params (claimShape claims))
              (TensorSchedule.sample challenger3V6Batch s1 (maxWidth (claimShape claims))
                (maxOpeningsPerHeight params.logBlowup (claimShape claims))).2).2.2
            (finalMessage (numRounds params (claimShape claims)) proof.finalPoly))
            params.queryPowBits proof.queryPowWitness).1
        indices := (challenger3V6Batch.sampleIndices
          (logMaxHeight params.logBlowup (claimShape claims)) params.numQueries
          (challenger3V6Batch.checkWitness (challenger3V6Batch.observeAll
            (commitPhase challenger3V6Batch params.commitPowBits proof.commitPhaseCommits
              proof.commitPowWitnesses (numRounds params (claimShape claims))
              (TensorSchedule.sample challenger3V6Batch s1 (maxWidth (claimShape claims))
                (maxOpeningsPerHeight params.logBlowup (claimShape claims))).2).2.2
            (finalMessage (numRounds params (claimShape claims)) proof.finalPoly))
            params.queryPowBits proof.queryPowWitness).2).toArray } := rfl
  have hsch2 : (TensorSchedule.sample challenger3V6Batch s1 (maxWidth (claimShape claims))
      (maxOpeningsPerHeight params.logBlowup (claimShape claims))).2 = s2 := rfl
  rw [hch, hsch2, hcb, hqb, hnq, hn, hcp]
  refine ⟨?_, hcolV, hopV, hbV, ?_, hvalid⟩
  · show (cpL.2.1 && (challenger3V6Batch.checkWitness s3 a.queryPowBits
      proof.queryPowWitness).1) = true
    rw [hbT, hpowT]; rfl
  · show LRel _ (bitListListToList a.indices)
      (challenger3V6Batch.sampleIndices a.logGmax a.numQueries pow.2).toArray.toList
    rw [List.toList_toArray]
    exact hidx

end WireBridge
