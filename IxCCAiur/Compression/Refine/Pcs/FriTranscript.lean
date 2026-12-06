import IxCCAiur.Compression.Refine.Pcs.FriLists
import IxCCAiur.Compression.Refine.Transcript.Bits
import IxCCAiur.Compression.Refine.Transcript.Absorb2
import IxCCAiur.Compression.Refine.Rep.Wire
import IxCCAiur.Compression.Refine.Pcs.VerifyLeaves

/-! # The FRI transcript steps of `Pcs` against the mirror (`Refine.Pcs`)

* `sample_query_indices_obs`: `Pcs::sample_query_indices(input, output, n, log_gmax)` samples
  `n` query indices of `log_gmax` bits each with `Transcript::ch_sample_bits`, threading the
  challenger state, as the mirror's `sampleQueryIndices` does. The deployed counter is a field
  element; for a canonical `n` its `n` steps are the mirror's.
* `obs_log_arities_obs`: `Pcs::obs_log_arities(input, comms)` absorbs the word `1` per
  commit-phase commitment (`obsOnes`). The mirror's `obsLogArities` absorbs each step's
  `log_arity`; it is `obsOnes` when there are as many steps as commitments and every step has
  arity `1` (`obsLogArities_eq_obsOnes`), which the deployed verifier asserts of every step
  (`verify_commit_multi`).

The statements are packaged as the corresponding fields of `PcsLeaves` (`Pcs/VerifyLeaves.lean`). -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine.Transcript (ChRep)

/-! ## Bit lists of the transcript -/

theorem bits_toL : ∀ bs : BitList, bs.toL = bitsL bs
  | .nil => rfl
  | .cons b bs => by simp [BitList.toL, bitsL, bits_toL bs]

theorem repBits_of_transcript {h : Heap F} {bs : BitList} {v : SourceValue F}
    (r : Refine.Transcript.RepBitList h bs v) : RepBitList h bs v := by
  unfold Refine.Transcript.RepBitList at r
  rw [bits_toL, fieldNodeEnum_eq] at r
  exact r

/-! ## `Pcs::sample_query_indices` -/

theorem sampleQueryIndices_succ (st : ChallengerState) (n lg : Nat) :
    sampleQueryIndices st (n + 1) lg =
      .cons (chSampleBits st lg).bits (sampleQueryIndices (chSampleBits st lg).state n lg) := by
  simp [sampleQueryIndices]

/-- **`Pcs::sample_query_indices`** is the mirror's `sampleQueryIndices`, for canonical counts. -/
theorem sample_query_indices_obs (lg : Nat) (hlg : Canon lg) : ∀ (n : Nat) {st : ChallengerState}
    {ip op r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}, Canon n → ChRep h st ip op →
    ObsFn W "Pcs::sample_query_indices" [ip, op, natV n, natV lg] h r h' cs →
    Heap.Extends h h' ∧ RepBitListList h' (sampleQueryIndices st n lg) r
  | 0, st, ip, op, r, h, h', cs, _, _, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::sample_query_indices».obs ev with
      ⟨-, hr, hh, -⟩ | ⟨m1, cs1, xb, i2, o2, v, m2, cs2, vn, hne, -, -, -, -, -, -⟩
    · subst hr hh
      exact ⟨Heap.Extends.snoc _ _, list_nil_snoc _ _ h⟩
    · exact absurd (by simp) hne
  | n + 1, st, ip, op, r, h, h', cs, hn, hs, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::sample_query_indices».obs ev with
      ⟨h0, -, -, -⟩ | ⟨m1, cs1, xb, i2, o2, v, m2, cs2, vn, -, eb, hr, hh, hsub, ev1, -⟩
    · exact absurd ((cast_eq_zero_iff hn).1 (Value.field.inj h0)) (by omega)
    · obtain ⟨ext1, bp, i', o', he, hbits, hst⟩ :=
        Refine.Transcript.ch_sample_bits_refines hs hlg eb
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hvn : vn = natV n := by
        rw [(Except.ok.inj hsub).symm]
        simp
      subst hvn
      obtain ⟨ext2, hrec⟩ := sample_query_indices_obs lg hlg n
        ((canon_iff _).2 (lt_of_le_of_lt (Nat.le_succ n) ((canon_iff _).1 hn))) hst ev1
      subst hr hh
      rw [sampleQueryIndices_succ]
      exact ⟨ext1.trans (ext2.trans (Heap.Extends.snoc _ _)),
        list_cons_snoc repBitList_mono (repBitList_mono ext2 (repBits_of_transcript hbits)) hrec⟩

/-! ## `Pcs::obs_log_arities` -/

theorem word_one : (Value.tuple [.field 1, .field 0, .field 0, .field 0, .field 0, .field 0,
    .field 0, .field 0] : SourceValue F) = u64V (u64BytesOfU32 1) := by
  simp [u64V, u64BytesOfU32]

/-- **`Pcs::obs_log_arities(input, comms)`** absorbs the word `1` per commitment (`obsOnes`). -/
theorem obs_log_arities_obs : ∀ (comms : MerkleCapList) {inp : ByteList}
    {ip cp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepMerkleCapList h comms cp → RepBytes h inp ip →
    ObsFn W "Pcs::obs_log_arities" [ip, cp] h r h' cs →
    Heap.Extends h h' ∧ RepBytes h' (obsOnes inp comms) r
  | comms, inp, ip, cp, r, h, h', cs, hc, hi, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::obs_log_arities».obs ev with
      ⟨ld, hr, hh, -⟩ | ⟨xc, xrest, cs1, v, m, cs2, ld, eb, ev1, -⟩
    · rcases repList_load hc ld with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
      · cases comms with
        | nil =>
          subst hr hh
          exact ⟨Heap.Extends.refl _, hi⟩
        | cons _ _ => simp [MerkleCapList.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rcases repList_load hc ld with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, -, hrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      have ha' := construct_args he
      simp only [List.cons.injEq, and_true] at ha'
      obtain ⟨rfl, rfl⟩ := ha'
      cases comms with
      | nil => simp [MerkleCapList.toL] at hx
      | cons c crest =>
      simp only [MerkleCapList.toL, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      rw [word_one] at eb
      obtain ⟨ext1, hb⟩ := Refine.StarkVerifier.snoc_b8_refines
        (Refine.Wire.u64Ok_ofU32 1) hi eb
      obtain ⟨ext2, hrec⟩ := obs_log_arities_obs crest (repMerkleCapList_mono ext1 hrest) hb ev1
      exact ⟨ext1.trans ext2, hrec⟩

/-- The mirror's `obsLogArities` on steps of arity `1`, one per commitment, is `obsOnes`. -/
theorem obsLogArities_eq_obsOnes : ∀ (inp : ByteList) (steps : CommitPhaseMultiStepList)
    (comms : MerkleCapList), (∀ st ∈ steps.toL, st.logArity = 1) →
    steps.toL.length = comms.toL.length → obsLogArities inp steps = obsOnes inp comms
  | inp, .nil, .nil, _, _ => by simp [obsLogArities, obsOnes]
  | _, .nil, .cons _ _, _, hl => by simp [CommitPhaseMultiStepList.toL, MerkleCapList.toL] at hl
  | _, .cons _ _, .nil, _, hl => by simp [CommitPhaseMultiStepList.toL, MerkleCapList.toL] at hl
  | inp, .cons st srest, .cons _ crest, ha, hl => by
    have h1 : st.logArity = 1 := ha st (by simp [CommitPhaseMultiStepList.toL])
    rw [obsLogArities, obsOnes, h1]
    exact obsLogArities_eq_obsOnes _ srest crest
      (fun s hs => ha s (by simp [CommitPhaseMultiStepList.toL, hs]))
      (by simpa [CommitPhaseMultiStepList.toL, MerkleCapList.toL] using hl)

/-! ## The leaves of the PCS entry -/

theorem obsLogArities_leaf : ObsLogAritiesLeaf :=
  fun hi hc ev _ => obs_log_arities_obs _ hc hi ev

theorem sampleQueryIndices_leaf : SampleQueryIndicesLeaf :=
  fun hi ho hl hn hg ev _ =>
    sample_query_indices_obs _ ((canon_iff _).2 (by rw [glPrime_val]; omega)) _ hn ⟨hi, ho, hl⟩ ev

theorem dropIndexBits_leaf : DropIndexBitsLeaf :=
  fun hs hn ev _ => drop_index_bits_obs _ hn hs ev

theorem extractStepSibs_leaf : ExtractStepSibsLeaf :=
  fun hs ev _ => extract_step_sibs_obs _ hs ev

end Refine.Pcs
