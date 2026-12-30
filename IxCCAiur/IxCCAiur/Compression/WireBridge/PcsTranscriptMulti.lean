import IxCCAiur.Compression.WireBridge.TranscriptBuffers

/-! # The multi-arity opening-proof transcript (`WireBridge.PcsTranscriptMulti`)

Generalizes `WireBridge.PcsTranscript` (and the `numRounds`-indexed buffer bounds of
`WireBridge.PcsRun` and `WireBridge.TranscriptBuffers`) from binary folding
(`List.replicate (numRounds params shape) 1`) to an arbitrary per-round log-arity schedule
`arities : List Nat` (in particular `1 ≤ a ≤ 3`), matching CertiFRI's `transcriptFromTensorMulti`
and `finalMessageMulti`.

Arity-generic pieces from `WireBridge.PcsTranscript`, `WireBridge.PcsBridge`, `WireBridge.PcsRun`,
and `WireBridge.TranscriptBuffers` (`sampleExtN_bridge`, `commitPhaseL`, `commitPhase_eq`,
`pcsCheckWitness_bridge`, `pcsBetas_bridge`, `tensorNumChallenges_eq`, `sampleQueryIndices_bridge`,
`PcsArgs.accepts_spec`, `sampleIndices_v6`, `pcsLayoutOk`, `witnessBytesOk`, `ChalAgree`, and the
`TranscriptBuffers` stream bounds) are reused directly without duplication.

Main exports:

* `obsLogArities_eq`, `obsLogArities_arities`, `finalMessageMulti_bytes`: `obsLogArities` encodes
  `extractStepArities steps` as little-endian 64-bit words, matching `finalMessageMulti` for any
  schedule whose log-arities fit in 32 bits (covering `1 ≤ a ≤ 3`).
* `pcsBufferOkMulti` and `WireBridge.TranscriptBuffers.{pcsSizeMulti,pcsBufferOkMulti,rangeSizesMulti}_of_streamsFit`
  (plus unguarded `scheduleOfShape` specializations): replace `numRounds` with `arities.length`,
  derived from `pcsBufferOk` via `scheduleOfShape_length_le_numRounds` and
  `scheduleValid_length_le_numRounds`.
* `pcsChallengesMulti`, `pcsChallengesMulti_indices`, `pcsChallengesMulti_replicate_one`: the
  challenges drawn by `transcriptFromTensorMulti` under `challenger3V6Batch`.
* `commitPhase_bridge_arities`, `finalMessageMulti_bridge`, `pcsChallengesMulti_bridge`,
  `pcsChallengesMulti_agree`, `pcsChallengesMulti_agree_of_schedule`: an accepted mirror PCS run
  whose step log-arities equal `arities` passes every proof-of-work check and produces
  `pcsChallengesMulti`'s schedule challenges, folding challenges, and query indices.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Step log-arities and `finalMessageMulti` -/

/-- `extractStepArities` reads the `logArity` field of each commit-phase step in order. -/
theorem extractStepArities_toList : ∀ steps : CommitPhaseMultiStepList,
    natListToList (extractStepArities steps) = (commitStepListToList steps).map (·.logArity)
  | .nil => rfl
  | .cons st rest => by
    simp only [extractStepArities, natListToList, commitStepListToList, List.map_cons,
      extractStepArities_toList rest]

/-- The extracted log-arity list has one entry per commit-phase step. -/
theorem extractStepArities_length (steps : CommitPhaseMultiStepList) :
    (natListToList (extractStepArities steps)).length = commitStepListLen steps := by
  rw [extractStepArities_toList, List.length_map, len_commitStepListToList]

private theorem stepRel_map_logArity : ∀ {ms : List CommitPhaseMultiStep}
    {ps : List (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))},
    LRel StepRel ms ps → ms.map (·.logArity) = ps.map (·.logArity)
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id
  | _ :: _, _ :: _, ⟨hst, hrest⟩ => by
    simp only [List.map_cons, hst.1, stepRel_map_logArity hrest]

/-- Related mirror and CertiFRI opening proofs carry the same per-round log-arities. -/
theorem extractStepArities_eq_proof {f : StarkWire.FriProof} {proof : PcsProof}
    (hF : FriRel f proof) :
    natListToList (extractStepArities f.commitPhaseOpenings) =
      proof.commitPhaseOpenings.toList.map (·.logArity) := by
  rw [extractStepArities_toList]
  exact stepRel_map_logArity hF.2.2.2.1

/-- `obsLogArities` appends the 8-byte little-endian encodings of `extractStepArities steps`,
provided every step's log-arity fits in 32 bits. -/
theorem obsLogArities_eq : ∀ (steps : CommitPhaseMultiStepList) (input : ByteList),
    (∀ st ∈ commitStepListToList steps, st.logArity < 2 ^ 32) →
    obsLogArities input steps =
      byteListAppend input
        (ofUInt8List ((natListToList (extractStepArities steps)).flatMap encU64))
  | .nil, input, _ => by
    simp [obsLogArities, extractStepArities, natListToList, ofUInt8List, byteListAppend_nil_right]
  | .cons st rest, input, h => by
    have hlt : st.logArity < 2 ^ 32 := h st (by simp [commitStepListToList])
    rw [obsLogArities, obsLogArities_eq rest _
      (fun x hx => h x (by simp [commitStepListToList, hx]))]
    unfold snocU64
    rw [show (ByteList.nil) = ofUInt8List [] from rfl,
      onto_w8 (validBytes_u64BytesOfU32 st.logArity), w8_u64BytesOfU32 hlt, List.append_nil,
      byteListAppend_assoc, ← ofUInt8List_append]
    simp only [extractStepArities, natListToList, List.flatMap_cons]

/-- `obsLogArities` for an explicit schedule `arities` matching `extractStepArities steps`
(covering in particular `∀ a ∈ arities, 1 ≤ a ∧ a ≤ 3`). -/
theorem obsLogArities_arities {steps : CommitPhaseMultiStepList} {arities : List Nat}
    (input : ByteList)
    (har : natListToList (extractStepArities steps) = arities)
    (hb : ∀ a ∈ arities, a < 2 ^ 32) :
    obsLogArities input steps =
      byteListAppend input (ofUInt8List (arities.flatMap encU64)) := by
  rw [obsLogArities_eq steps input, har]
  intro st hst
  apply hb st.logArity
  rw [← har, extractStepArities_toList]
  exact List.mem_map_of_mem hst

theorem flatMap_encU64_length : ∀ arities : List Nat,
    (arities.flatMap encU64).length = 8 * arities.length
  | [] => rfl
  | a :: rest => by
    simp only [List.flatMap_cons, List.length_append, encU64_length, flatMap_encU64_length rest,
      List.length_cons]
    omega

/-- CertiFRI's `finalMessageMulti` serializes as the final polynomial's extension-element bytes
followed by the 8-byte little-endian encodings of `arities`. -/
theorem finalMessageMulti_bytes {arities : List Nat} (hb : ∀ a ∈ arities, a < 2 ^ 32)
    (fp : Array GoldilocksExt3) :
    (obs3ListBytes (finalMessageMulti arities fp :
        List (Observation Goldilocks GoldilocksExt3 Digest))).data.toList =
      fp.toList.flatMap extBytes ++ arities.flatMap encU64 := by
  have hord : Goldilocks.order = 18446744069414584321 := rfl
  unfold finalMessageMulti
  rw [obs3ListBytes_append, obs3ListBytes_ext, obs3ListBytes_toList, List.flatMap_map]
  congr 1
  refine flatMap_congr_mem fun a ha => ?_
  have hlt := hb a ha
  rw [obs3Bytes_base, fieldOfNat_toNat (by omega)]

/-- Byte length of `finalMessageMulti arities fp`. -/
theorem finalMessageMulti_size {arities : List Nat} (hb : ∀ a ∈ arities, a < 2 ^ 32)
    (fp : Array GoldilocksExt3) :
    (obs3ListBytes (finalMessageMulti arities fp :
        List (Observation Goldilocks GoldilocksExt3 Digest))).size =
      24 * fp.size + 8 * arities.length := by
  rw [ByteArray.size, ← Array.length_toList, finalMessageMulti_bytes hb fp, List.length_append,
    flatMap_extBytes_length, flatMap_encU64_length, Array.length_toList]

/-- On an all-ones schedule, `finalMessageMulti` reduces to `finalMessage`. -/
theorem finalMessageMulti_replicate_one (rounds : Nat) (fp : Array GoldilocksExt3) :
    (finalMessageMulti (List.replicate rounds 1) fp :
        List (Observation Goldilocks GoldilocksExt3 Digest)) =
      finalMessage rounds fp := by
  unfold finalMessageMulti finalMessage
  rw [List.map_replicate]
  congr 3

/-- `finalMessageMulti` is nonempty whenever the final polynomial is nonempty. -/
theorem finalMessageMulti_ne_nil (arities : List Nat) {fp : Array GoldilocksExt3}
    (hfp : fp.size ≠ 0) :
    (finalMessageMulti arities fp :
        List (Observation Goldilocks GoldilocksExt3 Digest)) ≠ [] := by
  unfold finalMessageMulti
  intro h
  have := congrArg List.length h
  simp only [List.length_append, List.length_map, Array.length_toList, List.length_nil] at this
  omega

private theorem mem_le_sum : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := mem_le_sum h; omega

/-! ## Schedule length and multi-arity buffer checks -/

/-- A schedule of positive log-arities has at most as many rounds as its sum of log-arities. -/
theorem length_le_sum_of_pos : ∀ {arities : List Nat}, (∀ a ∈ arities, 1 ≤ a) →
    arities.length ≤ arities.sum
  | [], _ => Nat.zero_le _
  | a :: rest, h => by
    have ha := h a List.mem_cons_self
    have hr := length_le_sum_of_pos (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem foldScheduleFrom_length_le (logFinalHeight maxLogArity : Nat) :
    ∀ (fuel logHeight : Nat) (pending : List Nat),
      (foldScheduleFrom logFinalHeight maxLogArity fuel logHeight pending).length ≤ fuel
  | 0, _, _ => Nat.zero_le _
  | fuel + 1, logHeight, pending => by
    unfold foldScheduleFrom
    split
    · exact Nat.zero_le _
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (foldScheduleFrom_length_le logFinalHeight maxLogArity fuel _ _)

/-- The canonical schedule `scheduleOfShape` never has more rounds than binary `numRounds`. -/
theorem scheduleOfShape_length_le_numRounds (params : FriParams) (shape : ClaimShape) :
    (scheduleOfShape params shape).length ≤ numRounds params shape := by
  unfold scheduleOfShape numRounds
  cases hdh : distinctLogHeights params.logBlowup shape with
  | nil => exact Nat.zero_le _
  | cons tallest rest =>
    rw [foldSchedule, ← distinctLogHeights_head_eq hdh]
    exact foldScheduleFrom_length_le _ _ _ _ _

/-- Any valid multi-arity schedule has at most `numRounds` rounds. -/
theorem scheduleValid_length_le_numRounds {params : FriParams} {shape : ClaimShape}
    {arities : List Nat} (hv : scheduleValid params shape arities = true) :
    arities.length ≤ numRounds params shape := by
  simp only [scheduleValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hv
  have hle := length_le_sum_of_pos (fun a ha => (hv.1.1 a ha).1)
  unfold numRounds
  omega

/-- CertiFRI's challenger buffer stays within BLAKE3's counter range through the multi-arity opening
proof's transcript along schedule `arities`. -/
def pcsBufferOkMulti (s : Cryptix.CertiFRI.P3.ChallengerState) (claims : PcsClaims) (arities : List Nat)
    (proof : PcsProof) : Bool :=
  decide ((challenger3V6Batch.observeAll s
      ((claimValues claims).toList.map Observation.ext)).input.size
    + 24 * proof.finalPoly.size + 8 * arities.length + 80
      ≤ 1024 * 2 ^ 64)

theorem pcsBufferOkMulti_iff (s : Cryptix.CertiFRI.P3.ChallengerState) (claims : PcsClaims)
    (arities : List Nat) (proof : PcsProof) :
    pcsBufferOkMulti s claims arities proof = true ↔
      (challenger3V6Batch.observeAll s
          ((claimValues claims).toList.map Observation.ext)).input.size
        + 24 * proof.finalPoly.size + 8 * arities.length + 80
          ≤ 1024 * 2 ^ 64 :=
  decide_eq_true_iff

theorem pcsBufferOkMulti_mono {s : Cryptix.CertiFRI.P3.ChallengerState} {claims : PcsClaims}
    {arities₁ arities₂ : List Nat} {proof : PcsProof}
    (hbuf : pcsBufferOkMulti s claims arities₂ proof = true)
    (hle : arities₁.length ≤ arities₂.length) :
    pcsBufferOkMulti s claims arities₁ proof = true := by
  rw [pcsBufferOkMulti_iff] at hbuf ⊢
  omega

/-- On `List.replicate (numRounds params (claimShape claims)) 1`, `pcsBufferOkMulti` agrees with
`pcsBufferOk`. -/
theorem pcsBufferOkMulti_replicate_one (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    pcsBufferOkMulti s claims (List.replicate (numRounds params (claimShape claims)) 1) proof =
      pcsBufferOk s params claims proof := by
  simp only [pcsBufferOkMulti, pcsBufferOk, List.length_replicate]

/-- Any schedule no longer than `numRounds` inherits `pcsBufferOkMulti` from `pcsBufferOk`. -/
theorem pcsBufferOkMulti_of_le_numRounds {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams}
    {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hbuf : pcsBufferOk s params claims proof = true)
    (hle : arities.length ≤ numRounds params (claimShape claims)) :
    pcsBufferOkMulti s claims arities proof = true := by
  rw [pcsBufferOkMulti_iff]
  have h := of_decide_eq_true hbuf
  omega

/-- `pcsBufferOk` implies `pcsBufferOkMulti` for `scheduleOfShape`. -/
theorem pcsBufferOkMulti_of_scheduleOfShape {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof}
    (hbuf : pcsBufferOk s params claims proof = true) :
    pcsBufferOkMulti s claims (scheduleOfShape params (claimShape claims)) proof = true :=
  pcsBufferOkMulti_of_le_numRounds hbuf (scheduleOfShape_length_le_numRounds params _)

/-- `pcsBufferOk` implies `pcsBufferOkMulti` for any `scheduleValid` schedule. -/
theorem pcsBufferOkMulti_of_scheduleValid {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams}
    {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hbuf : pcsBufferOk s params claims proof = true)
    (hv : scheduleValid params (claimShape claims) arities = true) :
    pcsBufferOkMulti s claims arities proof = true :=
  pcsBufferOkMulti_of_le_numRounds hbuf (scheduleValid_length_le_numRounds hv)

/-- `pcsBufferOk` implies `pcsBufferOkMulti` for any positive schedule whose sum fits within
`logMaxHeight - logFinalHeight`. -/
theorem pcsBufferOkMulti_of_pos {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams}
    {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hbuf : pcsBufferOk s params claims proof = true)
    (hpos : ∀ a ∈ arities, 1 ≤ a)
    (hsum : arities.sum + params.logFinalHeight ≤
      logMaxHeight params.logBlowup (claimShape claims)) :
    pcsBufferOkMulti s claims arities proof = true :=
  pcsBufferOkMulti_of_le_numRounds hbuf (by
    have := length_le_sum_of_pos hpos
    unfold numRounds
    omega)

/-- Non-vacuity witness: `pcsBufferOkMulti` holds on a compact `[3, 3, 2]` schedule from the
default challenger state with no claims and an empty final polynomial. -/
theorem pcsBufferOkMulti_ex (proof : PcsProof) (h : proof.finalPoly = #[]) :
    pcsBufferOkMulti default #[] [3, 3, 2] proof = true := by
  simp only [pcsBufferOkMulti, h]
  decide

/-! ## Multi-arity challenges and transcript bridge -/

/-- The challenges of CertiFRI's multi-arity PCS run from `s` along schedule `arities`. -/
def pcsChallengesMulti (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams) (claims : PcsClaims)
    (arities : List Nat) (proof : PcsProof) : TensorChallenges GoldilocksExt3 :=
  transcriptFromTensorMulti challenger3V6Batch s params (claimShape claims) arities
    (claimValues claims) proof

/-- **The query indices of `pcsChallengesMulti`**: one per query, each in the first domain. -/
theorem pcsChallengesMulti_indices (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) :
    (pcsChallengesMulti s params claims arities proof).indices.size = params.numQueries ∧
      ∀ t, t < params.numQueries →
        (pcsChallengesMulti s params claims arities proof).indices.getD t 0 <
          2 ^ logMaxHeight params.logBlowup (claimShape claims) := by
  obtain ⟨st, hst⟩ : ∃ st, (pcsChallengesMulti s params claims arities proof).indices =
      (challenger3V6Batch.sampleIndices (logMaxHeight params.logBlowup (claimShape claims))
        params.numQueries st).toArray := ⟨_, rfl⟩
  obtain ⟨hl, hlt⟩ := sampleIndices_v6 (logMaxHeight params.logBlowup (claimShape claims))
    params.numQueries st
  rw [hst]
  refine ⟨by rw [List.size_toArray, hl], fun t ht => ?_⟩
  exact hlt _ (getD_toArray_mem (hl.symm ▸ ht))

/-- On the binary schedule `List.replicate (numRounds params (claimShape claims)) 1`,
`pcsChallengesMulti` equals `pcsChallenges`. -/
theorem pcsChallengesMulti_replicate_one (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    pcsChallengesMulti s params claims (List.replicate (numRounds params (claimShape claims)) 1)
        proof =
      pcsChallenges s params claims proof := by
  simp only [pcsChallengesMulti, pcsChallenges, transcriptFromTensorMulti, transcriptFromTensor,
    transcriptTailTensorMulti, transcriptTailTensor, List.length_replicate,
    finalMessageMulti_replicate_one]

/-- **Commit phase at `arities.length` rounds**: connects `pcsBetas` directly to CertiFRI's
`commitPhase ... arities.length`, reusing `pcsBetas_bridge` and `commitPhase_eq`. -/
theorem commitPhase_bridge_arities {bits : Nat} (hbits : bits ≤ 32)
    {comms : MerkleCapList} {ws : U64List}
    {commits : Array Digest} {witnesses : Array Goldilocks} {arities : List Nat}
    {input o : ByteList} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel { input := input, output := o } s)
    (hc : LRel CapRel (merkleCapListToList comms) commits.toList)
    (hw : WordsRel ws witnesses)
    (hv : AllValid (u64ListToList ws))
    (hR : arities.length = merkleCapListLen comms)
    (hsz : byteListLen input + 40 ≤ 1024 * 2 ^ 64)
    (hok : (pcsBetas input comms ws bits).ok = 1) :
    let cp := commitPhase challenger3V6Batch bits commits witnesses arities.length s
    cp.2.1 = true ∧
      LRel ExtRel (extGlListToList (pcsBetas input comms ws bits).vals) cp.1.toList ∧
      (∃ o', ChallengerRel { input := (pcsBetas input comms ws bits).state.input, output := o' }
        cp.2.2) ∧
      byteListLen (pcsBetas input comms ws bits).state.input ≤ max (byteListLen input) 32 := by
  obtain ⟨hbT, hbV, ⟨o', hrelB⟩, hbL⟩ := pcsBetas_bridge bits hbits comms ws commits.toList
    witnesses.toList input o s hrel hc hw hv hsz hok
  have hcsz : commits.size = merkleCapListLen comms := by
    rw [← Array.length_toList, ← hc.length_eq, len_merkleCapListToList]
  have hwsz : witnesses.size = merkleCapListLen comms := by
    rw [← Array.length_toList, ← hw.length_eq, ← u64ListLen_eq, (pcsBetas_sound _ _ _ _ hok).1]
  have hcp := commitPhase_eq bits commits witnesses arities.length s (by omega) (by omega)
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at hcp
  dsimp only
  rw [hcp]
  exact ⟨hbT, by simpa using hbV, ⟨o', hrelB⟩, hbL⟩

/-- **Final message and log-arities**: from related post-commit states, absorbing the mirror's
`finalPoly` and `commitPhaseOpenings` log-arities yields `ChallengerRel` with CertiFRI's
`observeAll` of `finalMessageMulti arities fp`. -/
theorem finalMessageMulti_bridge {input o : ByteList} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel { input := input, output := o } s)
    {mfp : ExtGlList} {fp : Array GoldilocksExt3} (hfp : ExtListRel mfp fp)
    (hfpne : fp.size ≠ 0)
    {steps : CommitPhaseMultiStepList} {arities : List Nat}
    (har : natListToList (extractStepArities steps) = arities)
    (hb : ∀ a ∈ arities, a < 2 ^ 32)
    (hsz : byteListLen input + 24 * fp.size + 8 * arities.length ≤ 1024 * 2 ^ 64) :
    ChallengerRel
      { input := obsLogArities (byteListAppend input (extRowOnto mfp .nil)) steps
        output := .nil }
      (challenger3V6Batch.observeAll s (finalMessageMulti arities fp)) := by
  have hs' := observeAll_ne_nil s _ (finalMessageMulti_ne_nil arities hfpne)
  have hBsz := rel_size hrel
  dsimp only at hBsz
  have habs := challengerRel_absorb hrel (obs3ListBytes
    (finalMessageMulti arities fp : List (Observation Goldilocks GoldilocksExt3 Digest))) (by
      rw [observeBytes_size, finalMessageMulti_size hb fp, hBsz]
      omega)
  rw [← hs'] at habs
  have hinp : obsLogArities (byteListAppend input (extRowOnto mfp .nil)) steps =
      byteListAppend input (ofUInt8List (obs3ListBytes
        (finalMessageMulti arities fp)).data.toList) := by
    rw [obsLogArities_arities _ har hb, show (ByteList.nil) = ofUInt8List [] from rfl,
      onto_extRow _ _ _ hfp, byteListAppend_assoc, ← ofUInt8List_append,
      finalMessageMulti_bytes hb fp, List.append_nil]
  rw [hinp]
  exact habs

/-- The mirror's `logGmax` in terms of an explicit schedule `arities`. -/
theorem PcsArgs.logGmax_eq_of_arities {a : PcsArgs} {arities : List Nat}
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities) :
    a.logGmax = arities.sum + (a.logBlowup + a.logFinalPolyLen) := by
  rw [PcsArgs.logGmax, sumNatList_eq_sum, har]

/-- Under `scheduleValid`, CertiFRI's `logMaxHeight` equals the mirror's `logGmax`. -/
theorem PcsArgs.logMaxHeight_eq_logGmax_of_scheduleValid {a : PcsArgs} {params : FriParams}
    {shape : ClaimShape} {arities : List Nat}
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hv : scheduleValid params shape arities = true) :
    logMaxHeight params.logBlowup shape = a.logGmax := by
  simp only [scheduleValid, Bool.and_eq_true, beq_iff_eq, FriParams.logFinalHeight] at hv
  rw [a.logGmax_eq_of_arities har, ← hv.1.2, hlb, hfp]

/-- **The multi-arity opening proof's transcript, mirror against CertiFRI.** From related states
after `ζ`, with the mirror's absorbed opened values the bytes of CertiFRI's claimed values, the
same counts of tensor challenges, first-domain bits, grinding bits and queries, step log-arities
equal to `arities`, words of bytes for the witnesses and a bound on the challenger's buffer
indexed by `arities.length`, an accepted mirror PCS check gives CertiFRI's challenges
`pcsChallengesMulti`: every proof-of-work check passes, the column, opening and folding challenges
are the mirror's, and the query indices are the values of the mirror's index bits. -/
theorem pcsChallengesMulti_bridge {a : PcsArgs} (hacc : a.Accepts)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hobs : a.obs = ofUInt8List
      (obs3ListBytes ((claimValues claims).toList.map Observation.ext)).data.toList)
    (hne : (claimValues claims).size ≠ 0)
    (hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    (hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hnq : params.numQueries = a.numQueries)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hvw : AllValid (u64ListToList a.opening.commitPowWitnesses))
    (hvq : ValidU64Bytes a.opening.queryPowWitness)
    (hsz : (challenger3V6Batch.observeAll s
        ((claimValues claims).toList.map Observation.ext)).input.size
      + 24 * proof.finalPoly.size + 8 * arities.length + 80
        ≤ 1024 * 2 ^ 64) :
    (pcsChallengesMulti s params claims arities proof).powOk = true ∧
      LRel ExtRel (extGlListToList a.colRes.vals)
        (pcsChallengesMulti s params claims arities proof).schedule.colChallenges.toList ∧
      LRel ExtRel (extGlListToList a.openRes.vals)
        (pcsChallengesMulti s params claims arities proof).schedule.openChallenges.toList ∧
      LRel ExtRel (extGlListToList a.betaRes.vals)
        (pcsChallengesMulti s params claims arities proof).betas.toList ∧
      LRel (fun bits i => bitsToNum bits = i) (bitListListToList a.indices)
        (pcsChallengesMulti s params claims arities proof).indices.toList ∧
      ValidQueryIndices a.logGmax a.indices := by
  obtain ⟨hc1, ho1, hb1, hq1, hg33, hfpl, hcs⟩ := PcsArgs.accepts_spec hacc
  obtain ⟨hFc, hFw, -, -, hFfp, hFq⟩ := hF
  have hR : arities.length = merkleCapListLen a.opening.commitPhaseCommits := by
    rw [← har, extractStepArities_length, hcs]
  have hlt32 : ∀ x ∈ arities, x < 2 ^ 32 := by
    intro x hx
    have hgm := a.logGmax_eq_of_arities har
    have := mem_le_sum hx
    omega
  -- claimed values
  have hvne : (claimValues claims).toList.map Observation.ext ≠
      ([] : List (Observation Goldilocks GoldilocksExt3 Digest)) := by
    intro h
    apply hne
    have := congrArg List.length h
    simpa using this
  set s1 := challenger3V6Batch.observeAll s ((claimValues claims).toList.map Observation.ext)
  have hs1' : s1 = s.observeBytes (obs3ListBytes ((claimValues claims).toList.map
      Observation.ext)) := observeAll_ne_nil s _ hvne
  have hrel1 : ChallengerRel { input := byteListAppend a.postZetaInput a.obs, output := .nil } s1 := by
    have := challengerRel_absorb hrel (obs3ListBytes ((claimValues claims).toList.map
      Observation.ext)) (by rw [← hs1']; omega)
    rw [← hs1', ← hobs] at this
    exact this
  have hsz1 := rel_size hrel1
  dsimp only at hsz1
  -- tensor schedule challenges
  obtain ⟨hcolV, hrelC, hcolL⟩ := sampleExtN_bridge (CompressWrapPure.tensorNumChallenges a.maxW)
    { input := byteListAppend a.postZetaInput a.obs, output := .nil } s1 hrel1 (Or.inl rfl) hc1
  rw [show sampleExtMany challenger3V6Batch (CompressWrapPure.tensorNumChallenges a.maxW) s1 =
    sampleExtMany challenger3V6Batch (Fri.tensorNumChallenges (maxWidth (claimShape claims))) s1
    by rw [hkc]] at hcolV hrelC
  set s1c := (sampleExtMany challenger3V6Batch
    (Fri.tensorNumChallenges (maxWidth (claimShape claims))) s1).2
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
  have hopLen : byteListLen a.openRes.state.input ≤ s1.input.size + 32 := by
    rcases hopL with ⟨-, h⟩ | h
    · have : a.openRes.state.input = a.colRes.state.input :=
        congrArg CompressWrapPure.ChallengerState.input h
      rw [this]; exact hcolLen
    · have : byteListLen a.openRes.state.input = 32 := h
      omega
  have hopLen' : byteListLen a.openRes.state.input + 40 ≤ 1024 * 2 ^ 64 := by omega
  -- commit phase (`arities.length` rounds)
  obtain ⟨hbT, hbV, ⟨o2, hrelB⟩, hbL⟩ := commitPhase_bridge_arities hcb32 hrelO hFc hFw hvw hR
    hopLen' hb1
  change byteListLen a.betaRes.state.input ≤ max (byteListLen a.openRes.state.input) 32 at hbL
  set cp := commitPhase challenger3V6Batch a.commitPowBits proof.commitPhaseCommits
    proof.commitPowWitnesses arities.length s2
  -- final polynomial and log-arities
  have hfpne : proof.finalPoly.size ≠ 0 := by
    have := hFfp.length_eq
    rw [len_extGlListToList, hfpl, Array.length_toList] at this
    have := pow2NatExact_pos a.logFinalPolyLen
    omega
  have hBsz : byteListLen a.betaRes.state.input ≤ s1.input.size + 32 := by omega
  set s3 := challenger3V6Batch.observeAll cp.2.2 (finalMessageMulti arities proof.finalPoly)
    with hs3
  have hrel3 : ChallengerRel { input := a.inp2, output := .nil } s3 :=
    finalMessageMulti_bridge (s := cp.2.2) hrelB hFfp hfpne har hlt32
      (show byteListLen a.betaRes.state.input + 24 * proof.finalPoly.size + 8 * arities.length
        ≤ 1024 * 2 ^ 64 by omega)
  have hCsz : cp.2.2.input.size = byteListLen a.betaRes.state.input := by
    have := rel_size hrelB; exact this
  have hs3sz : s3.input.size = cp.2.2.input.size + 24 * proof.finalPoly.size + 8 * arities.length := by
    have hs3' := observeAll_ne_nil cp.2.2 _ (finalMessageMulti_ne_nil arities hfpne)
    rw [hs3, hs3', observeBytes_size, finalMessageMulti_size hlt32]
    omega
  -- query PoW and query indices
  obtain ⟨hpowT, hrelQ, -, -⟩ := pcsCheckWitness_bridge hrel3 hqb32 hFq hvq (by omega) hq1
  obtain ⟨hidx, hvalid⟩ := sampleQueryIndices_bridge a.logGmax (by omega) a.numQueries
    a.qpwRes.state (challenger3V6Batch.checkWitness s3 a.queryPowBits proof.queryPowWitness).2 hrelQ
  have hch : pcsChallengesMulti s params claims arities proof =
      { schedule := (TensorSchedule.sample challenger3V6Batch s1 (maxWidth (claimShape claims))
          (maxOpeningsPerHeight params.logBlowup (claimShape claims))).1
        betas := (commitPhase challenger3V6Batch params.commitPowBits proof.commitPhaseCommits
          proof.commitPowWitnesses arities.length s2).1
        powOk := (commitPhase challenger3V6Batch params.commitPowBits proof.commitPhaseCommits
          proof.commitPowWitnesses arities.length s2).2.1 &&
          (challenger3V6Batch.checkWitness (challenger3V6Batch.observeAll
            (commitPhase challenger3V6Batch params.commitPowBits proof.commitPhaseCommits
              proof.commitPowWitnesses arities.length s2).2.2
            (finalMessageMulti arities proof.finalPoly))
            params.queryPowBits proof.queryPowWitness).1
        indices := (challenger3V6Batch.sampleIndices
          (logMaxHeight params.logBlowup (claimShape claims)) params.numQueries
          (challenger3V6Batch.checkWitness (challenger3V6Batch.observeAll
            (commitPhase challenger3V6Batch params.commitPowBits proof.commitPhaseCommits
              proof.commitPowWitnesses arities.length s2).2.2
            (finalMessageMulti arities proof.finalPoly))
            params.queryPowBits proof.queryPowWitness).2).toArray } := rfl
  rw [hch, hcb, hqb, hnq, hn]
  refine ⟨?_, hcolV, hopV, hbV, ?_, hvalid⟩
  · change (cp.2.1 && (challenger3V6Batch.checkWitness s3 a.queryPowBits
      proof.queryPowWitness).1) = true
    rw [hbT, hpowT]; rfl
  · show LRel _ (bitListListToList a.indices)
      (challenger3V6Batch.sampleIndices a.logGmax a.numQueries
        (challenger3V6Batch.checkWitness s3 a.queryPowBits proof.queryPowWitness).2).toArray.toList
    rw [List.toList_toArray]
    exact hidx

/-- **The challenges of an accepted mirror PCS check agree with `pcsChallengesMulti`**, discharging
the tensor-challenge counts, observation bytes, witness bytes, and buffer size from the runnable
checks `tensorCapOk`, `pcsLayoutOk`, `witnessBytesOk`, and `pcsBufferOkMulti`. -/
theorem pcsChallengesMulti_agree {a : PcsArgs} (hacc : a.Accepts)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOkMulti s claims arities proof = true) :
    (pcsChallengesMulti s params claims arities proof).powOk = true ∧
      ChalAgree a (pcsChallengesMulti s params claims arities proof) := by
  simp only [pcsLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hlay
  obtain ⟨⟨⟨hobs, hvne⟩, hW⟩, hO⟩ := hlay
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc
  have hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)) := by
    rw [hW]
    exact tensorNumChallenges_eq (le_of_tensorNumChallenges_le (le_trans (Nat.le_add_right _ _)
      (of_decide_eq_true htc.2)))
  have hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)) := by
    rw [hO]
    exact tensorNumChallenges_eq (le_of_tensorNumChallenges_le (le_trans (Nat.le_add_left _ _)
      (of_decide_eq_true htc.2)))
  obtain ⟨hwv, hqv⟩ := witnessBytesOk_spec hwb
  obtain ⟨hpow, hcol, hopen, hbet, hidx, hval⟩ := pcsChallengesMulti_bridge hacc hrel hF hobs hvne
    hkc hko har hn hcb hqb hnq hcb32 hqb32 hwv hqv (of_decide_eq_true hbuf)
  exact ⟨hpow, ⟨hcol, hopen, hbet, hidx, hval⟩⟩

/-- Convenience specialization of `pcsChallengesMulti_agree` when `scheduleValid` and the binary
buffer check `pcsBufferOk` are in hand. -/
theorem pcsChallengesMulti_agree_of_schedule {a : PcsArgs} (hacc : a.Accepts)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hv : scheduleValid params (claimShape claims) arities = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOk s params claims proof = true) :
    (pcsChallengesMulti s params claims arities proof).powOk = true ∧
      ChalAgree a (pcsChallengesMulti s params claims arities proof) :=
  pcsChallengesMulti_agree hacc hrel hF har
    (a.logMaxHeight_eq_logGmax_of_scheduleValid har hlb hfp hv)
    hnq hcb hqb hcb32 hqb32 htc hlay hwb (pcsBufferOkMulti_of_scheduleValid hbuf hv)

/-! ## Multi-arity `TranscriptBuffers` bounds -/

namespace TranscriptBuffers

/-- Multi-arity counterpart of `pcsSize_of_streamsFit` for any schedule of length at most
`numRounds`. -/
theorem pcsSizeMulti_of_streamsFit {kb b : ByteArray} {publicClaims : StarkWire.ByteList}
    {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a) (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) publicClaims
      (ofBytes b.data.toList) = true)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest)) (hw : widthsUniform claims = true)
    (ht : tensorCapOk S.fri (claimShape claims) = true)
    {arities : List Nat} (hle : arities.length ≤ numRounds S.fri (claimShape claims)) :
    (challenger3V6Batch.observeAll
        (mainChallenges challenger3V6Batch (shardInput k S a i) p).state
        ((claimValues claims).toList.map Observation.ext)).input.size
      + 24 * p.openingProof.finalPoly.size + 8 * arities.length + 80 ≤ 1024 * 2 ^ 64 := by
  have h := pcsSize_of_streamsFit i hk hs ha hp hf claims hw ht
  omega

/-- Multi-arity counterpart of `pcsBufferOk_of_streamsFit` for any schedule of length at most
`numRounds`. -/
theorem pcsBufferOkMulti_of_streamsFit {qlog : Circuit Goldilocks → Nat}
    {kb b : ByteArray} {publicClaims : StarkWire.ByteList} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} {i : Nat}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a) (hp : a.batch.proofs[i]? = some p)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) publicClaims
      (ofBytes b.data.toList) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (shardClaims k S a i p)) = true)
    {arities : List Nat}
    (hle : arities.length ≤ numRounds S.fri (claimShape (shardClaims k S a i p))) :
    pcsBufferOkMulti (mainChallenges challenger3V6Batch (shardState k S a i) p).state
      (shardClaims k S a i p) arities p.openingProof = true :=
  pcsBufferOkMulti_of_le_numRounds
    (pcsBufferOk_of_streamsFit hk hs ha hp hf hshape hfixed hpins ht) hle

/-- `pcsBufferOkMulti` for the canonical schedule `scheduleOfShape` from `streamsFit`. -/
theorem pcsBufferOkMulti_scheduleOfShape_of_streamsFit {qlog : Circuit Goldilocks → Nat}
    {kb b : ByteArray} {publicClaims : StarkWire.ByteList} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} {i : Nat}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a) (hp : a.batch.proofs[i]? = some p)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) publicClaims
      (ofBytes b.data.toList) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (shardClaims k S a i p)) = true) :
    pcsBufferOkMulti (mainChallenges challenger3V6Batch (shardState k S a i) p).state
      (shardClaims k S a i p)
      (scheduleOfShape S.fri (claimShape (shardClaims k S a i p))) p.openingProof = true :=
  pcsBufferOkMulti_of_scheduleOfShape
    (pcsBufferOk_of_streamsFit hk hs ha hp hf hshape hfixed hpins ht)

/-- Multi-arity counterpart of `rangeSizes_of_streamsFit` for any schedule of length at most
`numRounds`. -/
theorem rangeSizesMulti_of_streamsFit {qlog : Circuit Goldilocks → Nat}
    {kb : ByteArray} {preBytes shardBytes : List UInt8} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hr : RangeWire preBytes shardBytes a) (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes preBytes)
      (ofBytes shardBytes) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (shardClaims k S a i p)) = true)
    {arities : List Nat}
    (hle : arities.length ≤ numRounds S.fri (claimShape (shardClaims k S a i p))) :
    (challenger3V6Batch.observeAll (v6BatchInit k)
        (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64 ∧
      (afterPins k S a).input.size ≤ 1024 * 2 ^ 64 ∧
      (challenger3V6Batch.observeAll (shardInput k S a i) (secondMessage p)).input.size
        ≤ 1024 * 2 ^ 64 ∧
      pcsBufferOkMulti (mainChallenges challenger3V6Batch (shardState k S a i) p).state
        (shardClaims k S a i p) arities p.openingProof = true := by
  obtain ⟨h1, h2, h3, h4⟩ := rangeSizes_of_streamsFit i hk hs hr hp hf hshape hfixed hpins ht
  exact ⟨h1, h2, h3, pcsBufferOkMulti_of_le_numRounds h4 hle⟩

/-- `rangeSizesMulti_of_streamsFit` instantiated at the canonical schedule `scheduleOfShape`. -/
theorem rangeSizesMulti_scheduleOfShape_of_streamsFit {qlog : Circuit Goldilocks → Nat}
    {kb : ByteArray} {preBytes shardBytes : List UInt8} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hr : RangeWire preBytes shardBytes a) (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes preBytes)
      (ofBytes shardBytes) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (shardClaims k S a i p)) = true) :
    (challenger3V6Batch.observeAll (v6BatchInit k)
        (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64 ∧
      (afterPins k S a).input.size ≤ 1024 * 2 ^ 64 ∧
      (challenger3V6Batch.observeAll (shardInput k S a i) (secondMessage p)).input.size
        ≤ 1024 * 2 ^ 64 ∧
      pcsBufferOkMulti (mainChallenges challenger3V6Batch (shardState k S a i) p).state
        (shardClaims k S a i p)
        (scheduleOfShape S.fri (claimShape (shardClaims k S a i p))) p.openingProof = true :=
  rangeSizesMulti_of_streamsFit i hk hs hr hp hf hshape hfixed hpins ht
    (scheduleOfShape_length_le_numRounds S.fri _)

end TranscriptBuffers

end WireBridge
