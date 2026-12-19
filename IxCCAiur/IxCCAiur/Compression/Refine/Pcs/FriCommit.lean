import IxCCAiur.Compression.Refine.Pcs.FriTranscript

/-! # The commit phase's Merkle checks against the mirror (`Refine.Pcs`)

`Pcs::verify_commit_multi(steps, comms, all_rows, indices, log_cur)` walks the commit-phase
steps with their commitments: each step must have arity `1` and one sibling row per query; the
queries' indices lose their low bit, the first opened row of every query is peeled off, and the
rows are checked against the step's commitment at height `log_cur - 1` by
`Mmcs::mmcs_verify_multi`. It returns `1` when the steps and commitments run out together.

`verify_commit_multi_obs`: a derivation returning `1` makes the mirror's `verifyCommitMulti` (at
arity bound `1`) accept, and every step has arity `1`. It takes the MMCS verifier's refinement
(`MmcsVerifyMultiLeaf`) as an argument and the bookkeeping the entry knows: as many commitments as
steps, at most `log_cur` steps, and list lengths below the field order (the deployed checks
compare lengths as field elements). -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-! ## Instance names -/

theorem lenCapName : MultiStarkSource.Aggregate.Obs.Names.«Lists::length<&Lists::Node<&[[Field; 8]; 4]>>» =
    (Instance.mk "Lists::length" [listTy digestPTy]).symbol := by decide +kernel

theorem lenExtsName : MultiStarkSource.Aggregate.Obs.Names.«Lists::length<&Lists::Node<[Field; 3]>>» =
    (Instance.mk "Lists::length" [listTy extTy]).symbol := by decide +kernel

theorem lenBitsName : MultiStarkSource.Aggregate.Obs.Names.«Lists::length<&Lists::Node<Field>>» =
    (Instance.mk "Lists::length" [listTy .field]).symbol := by decide +kernel

theorem bitsListNode :
    MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<Field>>» =
      (Instance.mk "Lists::Node" [listTy .field]).symbol := by decide +kernel

theorem extListNode' : extListNodeEnum = (Instance.mk "Lists::Node" [listTy extTy]).symbol :=
  rfl

theorem field_one_eq : (Value.field 1 : SourceValue F) = natV 1 := by simp

/-! ## Lengths -/

theorem bitssL_length : ∀ xs : BitListList, (bitssL xs).length = bitListListLen xs
  | .nil => rfl
  | .cons _ rest => by simp [bitssL, bitListListLen, bitssL_length rest]; omega

theorem extssL_length : ∀ xs : ExtGlListList, xs.toL.length = extGlListListLen xs
  | .nil => rfl
  | .cons _ rest => by simp [ExtGlListList.toL, extGlListListLen, extssL_length rest]; omega

theorem dropIndexBits_len (n : Nat) : ∀ xs : BitListList,
    bitListListLen (dropIndexBits xs n) = bitListListLen xs
  | .nil => by simp [dropIndexBits]
  | .cons _ rest => by simp [dropIndexBits, bitListListLen, dropIndexBits_len n rest]

theorem cast_len_inj {a b : Nat} (ha : a < p) (hb : b < p) (h : (a : F) = (b : F)) : a = b :=
  natCast_inj ha hb h

/-! ## `Pcs::verify_commit_multi` -/

theorem verify_commit_multi_obs (hmm : MmcsVerifyMultiLeaf) :
    ∀ (steps : CommitPhaseMultiStepList) {comms : MerkleCapList} {allRows : U64List3}
    {indices : BitListList} {logCur : Nat} {v1 v2 v3 v4 r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepCommitStepList h steps v1 → RepMerkleCapList h comms v2 → RepU64List3 h allRows v3 →
    RepBitListList h indices v4 → Canon logCur → comms.toL.length = steps.toL.length →
    steps.toL.length ≤ logCur → (∀ st ∈ steps.toL, extGlListListLen st.siblingValues < p) →
    bitListListLen indices < p →
    ObsFn W "Pcs::verify_commit_multi" [v1, v2, v3, v4, natV logCur] h r h' cs →
    FieldArgsBounded cs callBound →
    r = .field 1 → verifyCommitMulti steps comms allRows indices logCur 1 = 1 ∧
      ∀ st ∈ steps.toL, st.logArity = 1
  | steps, comms, allRows, indices, logCur, v1, v2, v3, v4, r, h, h', cs, hs, hc, hr3, hi, hlc,
      hcl, hsl, hsibs, hil, ev, hb, hr1 => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::verify_commit_multi».obs ev with
      ⟨cs1, vlen, m1, cs2, ldS, -, -, -⟩ |
      ⟨xsr, xc, xcr, xla, xsibs, xproof, vla, m1, cs1, vl1, vl2, m2, cs2, m3, cs3, vnext, m4, cs4,
        vlh, m5, cs5, xrr, xrem, vok, m6, cs6, mly, mml, cs7, ldS, ldC, etf, hv1, el1, el2, heq,
        ed, hsub, ep, hly, hml, em, hm1, erec, hcalls⟩
    · -- no step left: no commitment left either
      rcases repList_load hs ldS with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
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
      -- the commitment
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
      -- the arity
      obtain ⟨rfl, rfl⟩ := u8_to_field etf.erase
      have hla1 : st.logArity = 1 :=
        natCast_inj hla ((canon_iff 1).2 (by decide)) (by simpa using Value.field.inj hv1)
      -- the sibling and index counts
      rw [lenExtsName] at el1
      obtain ⟨rfl, rfl⟩ := length_spec (R := RepExtList) el1 (by rw [← extListNode']; exact hsib)
      rw [lenBitsName] at el2
      obtain ⟨rfl, rfl⟩ := length_spec (R := RepBitList) el2 (by rw [← bitsListNode]; exact hi)
      have hsibl : extGlListListLen st.siblingValues = bitListListLen indices := by
        rw [← extssL_length, ← bitssL_length]
        apply cast_len_inj _ _ (Value.field.inj heq)
        · rw [extssL_length]; exact hsibs st (by simp [CommitPhaseMultiStepList.toL])
        · rw [bitssL_length]; exact hil
      -- the next indices and height
      rw [field_one_eq] at ed
      obtain ⟨ext3, hnext⟩ := drop_index_bits_obs indices ((canon_iff 1).2 (by decide)) hi ed
      have hc1 : 1 ≤ logCur := by simp [CommitPhaseMultiStepList.toL] at hsl; omega
      have hvlh : vlh = natV (logCur - 1) := by
        rw [(Except.ok.inj hsub).symm]
        simp [Nat.cast_sub hc1]
      subst hvlh
      have hcan : Canon (logCur - 1) :=
        (canon_iff _).2 (lt_of_le_of_lt (Nat.sub_le _ _) ((canon_iff _).1 hlc))
      -- the rows of the round
      obtain ⟨okp, ext4, rr, rm, hrr, hround, hremr⟩ :=
        peel_round_rows_obs allRows (repU64List3_mono ext3 hr3) ep
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      -- the Merkle check
      subst hml hly
      have hlhs0 := list_cons_snoc (e := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»)
        repNat_mono (x := logCur - 1) (hv := natV (logCur - 1)) ⟨rfl, hcan⟩
        (list_nil_snoc _ RepNat m5)
      have e5 := (Heap.Extends.snoc m5 (.construct
        MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" [] : SourceValue F)).trans
        (Heap.Extends.snoc _ (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»
          "Cons" [natV (logCur - 1), .ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»)
            m5.length] : SourceValue F))
      have hsubm : cs6 ⊆ cs := by
        intro x hx
        subst hcalls
        simp [hx]
      obtain ⟨ext6, hmv⟩ := hmm (repMerkleCap_mono (ext3.trans (ext4.trans e5)) hcap)
        (repU64List3_mono e5 hround)
        (show RepNatList _ (.cons (logCur - 1) .nil) _ by
          unfold RepNatList; rw [fieldNodeEnum_eq]; exact hlhs0) (repBitListList_mono (ext4.trans e5) hnext)
        (repMerkleCap_mono (ext3.trans (ext4.trans e5)) hprf) hcan em (hb.mono hsubm)
      have hmok := hmv hm1
      -- the remaining steps
      have hsubr : cs7 ⊆ cs := by
        intro x hx
        subst hcalls
        simp [hx]
      obtain ⟨hrec, harity⟩ := verify_commit_multi_obs hmm srest
        (repCommitStepList_mono (ext3.trans (ext4.trans (e5.trans ext6))) hrest)
        (repMerkleCapList_mono (ext3.trans (ext4.trans (e5.trans ext6))) hcrest)
        (repU64List3_mono (e5.trans ext6) hremr)
        (repBitListList_mono (ext4.trans (e5.trans ext6)) hnext) hcan
        (by simpa [CommitPhaseMultiStepList.toL, MerkleCapList.toL] using hcl)
        (by simp [CommitPhaseMultiStepList.toL] at hsl; omega)
        (fun s hs => hsibs s (by simp [CommitPhaseMultiStepList.toL, hs]))
        (by rw [dropIndexBits_len]; exact hil) erec (hb.mono hsubr) hr1
      refine ⟨?_, ?_⟩
      · have hp : (peelRoundRows allRows).ok = 1 := okp
        simp [verifyCommitMulti, hla1, hsibl, hp, hmok, hrec, Nat.not_lt.2 hc1]
      · intro s hs
        simp only [CommitPhaseMultiStepList.toL, List.mem_cons] at hs
        rcases hs with rfl | hs
        · exact hla1
        · exact harity s hs

/-- **The commit phase's Merkle checks** as the entry's leaf, given the MMCS verifier's. -/
theorem verifyCommitMulti_leaf' (hmm : MmcsVerifyMultiLeaf)
    {steps : CommitPhaseMultiStepList} {comms : MerkleCapList} {allRows : U64List3}
    {indices : BitListList} {logCur : Nat} {v1 v2 v3 v4 r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hs : RepCommitStepList h steps v1) (hc : RepMerkleCapList h comms v2)
    (hr3 : RepU64List3 h allRows v3) (hi : RepBitListList h indices v4) (hlc : Canon logCur)
    (hcl : comms.toL.length = steps.toL.length) (hsl : steps.toL.length ≤ logCur)
    (hsibs : ∀ st ∈ steps.toL, extGlListListLen st.siblingValues < p)
    (hil : bitListListLen indices < p)
    (ev : ObsFn W "Pcs::verify_commit_multi" [v1, v2, v3, v4, natV logCur] h r h' cs)
    (hb : FieldArgsBounded cs callBound) (hr1 : r = .field 1) :
    verifyCommitMulti steps comms allRows indices logCur 1 = 1 ∧
      ∀ st ∈ steps.toL, st.logArity = 1 :=
  verify_commit_multi_obs hmm steps hs hc hr3 hi hlc hcl hsl hsibs hil ev hb hr1

end Refine.Pcs
