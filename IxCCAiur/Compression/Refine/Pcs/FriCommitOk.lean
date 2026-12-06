import IxCCAiur.Compression.Refine.Pcs.FriCommit
import IxCCAiur.Compression.Refine.Pcs.MmcsBridge

/-! # The commit phase's Merkle checks with the MMCS verifier's refinement (`Refine.Pcs`)

`verify_commit_multi_ok`: `Pcs::verify_commit_multi` returning `1` makes the mirror's
`verifyCommitMulti` (at arity bound `1`) accept, with the MMCS verifier discharged by
`mmcs_verify_multi_pcs`. Its side conditions at every step are those of the MMCS verifier:
the query indices have at most `32` bits (`IndicesShape 32`, kept by dropping low bits), every
opened row has fewer than `2^61` words (`RowsNarrow`, kept by peeling the first row of each
query), and the numbers of queries and of each step's proof digests are canonical. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-! ## Peeling the rows of a round -/

theorem peel_len : ∀ rows : U64List3, (peelRoundRows rows).ok = 1 →
    u64List3Len (peelRoundRows rows).roundRows = u64List3Len rows ∧
      u64List3Len (peelRoundRows rows).remRows = u64List3Len rows
  | .nil, _ => by simp [peelRoundRows]
  | .cons q rest, h => by
    cases q with
    | nil => simp [peelRoundRows] at h
    | cons row qr =>
      simp only [peelRoundRows] at h ⊢
      obtain ⟨a, b⟩ := peel_len rest h
      simp [u64List3Len, a, b]

theorem peel_narrow : ∀ rows : U64List3, RowsNarrow rows →
    (∀ q ∈ (peelRoundRows rows).roundRows.toL, Refine.Mmcs.LeafNative q) ∧
      RowsNarrow (peelRoundRows rows).remRows
  | .nil, _ => by
    refine ⟨?_, ?_⟩
    · intro q hq; simp [peelRoundRows, U64List3.toL] at hq
    · intro q hq; simp [peelRoundRows, U64List3.toL] at hq
  | .cons q rest, hn => by
    cases q with
    | nil =>
      refine ⟨?_, ?_⟩
      · intro q hq; simp [peelRoundRows, U64List3.toL] at hq
      · intro q hq; simp [peelRoundRows, U64List3.toL] at hq
    | cons row qr =>
      have hrest : RowsNarrow rest := fun q hq => hn q (by simp [U64List3.toL, hq])
      obtain ⟨a, b⟩ := peel_narrow rest hrest
      have hrow := hn (.cons row qr) (by simp [U64List3.toL]) row (by simp [U64ListList.toL])
      refine ⟨?_, ?_⟩
      · intro q' hq'
        simp only [peelRoundRows, U64List3.toL, List.mem_cons] at hq'
        rcases hq' with rfl | hq'
        · exact leafNative_single hrow
        · exact a q' hq'
      · intro q' hq' row' hr'
        simp only [peelRoundRows, U64List3.toL, List.mem_cons] at hq'
        rcases hq' with rfl | hq'
        · exact hn (.cons row q') (by simp [U64List3.toL]) row' (by simp [U64ListList.toL, hr'])
        · exact b q' hq' row' hr'

theorem indicesShape_mono {g g' : Nat} (hg : g ≤ g') {idx : BitListList} (hs : IndicesShape g idx) :
    IndicesShape g' idx :=
  fun bs hb => ⟨(hs bs hb).1, le_trans (hs bs hb).2 hg⟩

/-! ## `Pcs::verify_commit_multi` -/

theorem verify_commit_multi_ok :
    ∀ (steps : CommitPhaseMultiStepList) {comms : MerkleCapList} {allRows : U64List3}
    {indices : BitListList} {logCur : Nat} {v1 v2 v3 v4 r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepCommitStepList h steps v1 → RepMerkleCapList h comms v2 → RepU64List3 h allRows v3 →
    RepBitListList h indices v4 → Canon logCur → comms.toL.length = steps.toL.length →
    steps.toL.length ≤ logCur → (∀ st ∈ steps.toL, extGlListListLen st.siblingValues < p) →
    bitListListLen indices < p → IndicesShape 32 indices → RowsNarrow allRows →
    u64List3Len allRows < p → (∀ st ∈ steps.toL, Canon (digestBytesListLen st.openingProof)) →
    ObsFn W "Pcs::verify_commit_multi" [v1, v2, v3, v4, natV logCur] h r h' cs →
    FieldArgsBounded cs callBound →
    r = .field 1 → verifyCommitMulti steps comms allRows indices logCur 1 = 1 ∧
      ∀ st ∈ steps.toL, st.logArity = 1
  | steps, comms, allRows, indices, logCur, v1, v2, v3, v4, r, h, h', cs, hs, hc, hr3, hi, hlc,
      hcl, hsl, hsibs, hil, hsh, hrn, hrc, hdg, ev, hb, hr1 => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::verify_commit_multi».obs ev with
      ⟨cs1, vlen, m1, cs2, ldS, -, -, -⟩ |
      ⟨xsr, xc, xcr, xla, xsibs, xproof, vla, m1, cs1, vl1, vl2, m2, cs2, m3, cs3, vnext, m4, cs4,
        vlh, m5, cs5, xrr, xrem, vok, m6, cs6, mly, mml, cs7, ldS, ldC, etf, hv1, el1, el2, heq,
        ed, hsub, ep, hly, hml, em, hm1, erec, hcalls⟩
    · rcases repList_load hs ldS with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
      · cases steps with
        | nil =>
          cases comms with
          | nil => exact ⟨by simp [verifyCommitMulti], by simp [CommitPhaseMultiStepList.toL]⟩
          | cons _ _ => simp [CommitPhaseMultiStepList.toL, MerkleCapList.toL] at hcl
        | cons _ _ => simp [CommitPhaseMultiStepList.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rcases repList_load hs ldS with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hst, hrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases steps with
      | nil => simp [CommitPhaseMultiStepList.toL] at hx
      | cons st srest =>
      simp only [CommitPhaseMultiStepList.toL, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have ha := construct_args he
      simp only [List.cons.injEq, and_true] at ha
      obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨a, pp, hv', hla, hsib, hprf⟩ := hst
      have hargs := construct_args hv'
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      rcases repList_load hc ldC with ⟨-, he⟩ | ⟨y, ys', hw, q', hy, he', hcap, hcrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases comms with
      | nil => simp [MerkleCapList.toL] at hy
      | cons c crest =>
      simp only [MerkleCapList.toL, List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      have ha' := construct_args he'
      simp only [List.cons.injEq, and_true] at ha'
      obtain ⟨rfl, rfl⟩ := ha'
      obtain ⟨rfl, rfl⟩ := u8_to_field etf.erase
      have hla1 : st.logArity = 1 :=
        natCast_inj hla ((canon_iff 1).2 (by decide)) (by simpa using Value.field.inj hv1)
      rw [lenExtsName] at el1
      obtain ⟨rfl, rfl⟩ := length_spec (R := RepExtList) el1 (by rw [← extListNode']; exact hsib)
      rw [lenBitsName] at el2
      obtain ⟨rfl, rfl⟩ := length_spec (R := RepBitList) el2 (by rw [← bitsListNode]; exact hi)
      have hsibl : extGlListListLen st.siblingValues = bitListListLen indices := by
        rw [← extssL_length, ← bitssL_length]
        apply cast_len_inj _ _ (Value.field.inj heq)
        · rw [extssL_length]; exact hsibs st (by simp [CommitPhaseMultiStepList.toL])
        · rw [bitssL_length]; exact hil
      rw [field_one_eq] at ed
      obtain ⟨ext3, hnext⟩ := drop_index_bits_obs indices ((canon_iff 1).2 (by decide)) hi ed
      have hc1 : 1 ≤ logCur := by simp [CommitPhaseMultiStepList.toL] at hsl; omega
      have hvlh : vlh = natV (logCur - 1) := by
        rw [(Except.ok.inj hsub).symm]
        simp [Nat.cast_sub hc1]
      subst hvlh
      have hcan : Canon (logCur - 1) :=
        (canon_iff _).2 (lt_of_le_of_lt (Nat.sub_le _ _) ((canon_iff _).1 hlc))
      obtain ⟨okp, ext4, rr, rm, hrr, hround, hremr⟩ :=
        peel_round_rows_obs allRows (repU64List3_mono ext3 hr3) ep
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      subst hml hly
      have hlhs0 := list_cons_snoc (e := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»)
        repNat_mono (x := logCur - 1) (hv := natV (logCur - 1)) ⟨rfl, hcan⟩
        (list_nil_snoc _ RepNat m5)
      have e5 := (Heap.Extends.snoc m5 (.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" [] : SourceValue F)).trans
        (Heap.Extends.snoc _ (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»
          "Cons" [natV (logCur - 1), .ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»)
            m5.length] : SourceValue F))
      -- the MMCS side conditions of this step
      have hshN := dropIndexBits_shape 1 32 indices hsh
      obtain ⟨hpl1, hpl2⟩ := peel_len allRows okp
      obtain ⟨hpn1, hpn2⟩ := peel_narrow allRows hrn
      have hilN : bitListListLen (dropIndexBits indices 1) < p := by
        rw [dropIndexBits_len]; exact hil
      obtain ⟨ext6, hmv⟩ := mmcs_verify_multi_pcs
        (repMerkleCap_mono (ext3.trans (ext4.trans e5)) hcap)
        (repU64List3_mono e5 hround)
        (show RepNatList _ (.cons (logCur - 1) .nil) _ by
          unfold RepNatList; rw [fieldNodeEnum_eq]; exact hlhs0) (repBitListList_mono (ext4.trans e5) hnext)
        (repMerkleCap_mono (ext3.trans (ext4.trans e5)) hprf) hcan
        (leavesOk_of (le_refl 32) hshN hpn1)
        ⟨by rw [hpl1]; exact hrc, hilN, hdg st (by simp [CommitPhaseMultiStepList.toL])⟩ em
      have hmok := hmv hm1
      have hsubr : cs7 ⊆ cs := by
        intro x hx
        subst hcalls
        simp [hx]
      obtain ⟨hrec, harity⟩ := verify_commit_multi_ok srest
        (repCommitStepList_mono (ext3.trans (ext4.trans (e5.trans ext6))) hrest)
        (repMerkleCapList_mono (ext3.trans (ext4.trans (e5.trans ext6))) hcrest)
        (repU64List3_mono (e5.trans ext6) hremr)
        (repBitListList_mono (ext4.trans (e5.trans ext6)) hnext) hcan
        (by simpa [CommitPhaseMultiStepList.toL, MerkleCapList.toL] using hcl)
        (by simp [CommitPhaseMultiStepList.toL] at hsl; omega)
        (fun s hs => hsibs s (by simp [CommitPhaseMultiStepList.toL, hs]))
        hilN hshN hpn2 (by rw [hpl2]; exact hrc)
        (fun s hs => hdg s (by simp [CommitPhaseMultiStepList.toL, hs])) erec (hb.mono hsubr) hr1
      refine ⟨?_, ?_⟩
      · have hp : (peelRoundRows allRows).ok = 1 := okp
        simp [verifyCommitMulti, hla1, hsibl, hp, hmok, hrec, Nat.not_lt.2 hc1]
      · intro s hs
        simp only [CommitPhaseMultiStepList.toL, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact hla1
        · exact harity s hs

end Refine.Pcs
