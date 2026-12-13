import IxCCAiur.Compression.Refine.Pcs.VerifyOpen
import IxCCAiur.Compression.Refine.Lenient.SampleBound

/-! # Lenient, self-contained PCS entry refinement (`Refine.Pcs.VerifyLenient`)

`pcs_fri_verify_refinesF`: fuel-parameterized refinement of `Pcs::pcs_fri_verify` against
`Refine.Lenient.pcsFriVerifyF fuel` under `Refine.Lenient.SampleBound fuel cs`.

Compared to `Verify.pcs_fri_verify_refines`, this eliminates BOTH external side conditions:
* `PcsSamplesOk` is replaced by `SampleBound fuel cs` plus `byteListLen inp0 < 2 ^ 60` (which
  automatically bounds every intermediate transcript hash buffer below `2 ^ 64`, since
  `opening.commitPhaseCommits.toL.length < 33` and `opening.finalPoly` has length `1`).
* `PcsRowsNative` is discharged internally by evaluating `queryLoop_leaf` before the MMCS checks:
  acceptance of `queryLoop` equates every base row's width with the corresponding opened row's
  width (`≤ pcsMaxW < 2 ^ 32`), and there are at most `numCircuits < 2 ^ 28` matrices per query,
  so every query's flattened leaf has fewer than `2 ^ 28 * 2 ^ 32 = 2 ^ 60 < 2 ^ 61` words. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine.Lenient (SampleBound chSampleExtF chSampleExtF_len chSampleExtF_len_of
  chSampleExtF_vals sampleExtNF pcsBetasF pcsFriTail pcsFriVerifyF)

/-! ## Lenient `sample_ext_n` and `pcs_betas` -/

private theorem chSampleExtF_val {fuel : Nat} {st : ChallengerState}
    (hok : (chSampleExtF fuel st).ok = 1) :
    (chSampleExtF fuel st).val = ExtGl.mk (glValBytes (chSampleExtF fuel st).r0)
      (glValBytes (chSampleExtF fuel st).r1) (glValBytes (chSampleExtF fuel st).r2) :=
  (chSampleExtF_vals hok).2.2.2

theorem sample_ext_n_obsF {fuel : Nat} : ∀ (n : Nat) {st : ChallengerState}
    {vi vo r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBytes h st.input vi → RepBytes h st.output vo → byteListLen st.input < 2 ^ 60 →
    (st.output = .nil ∨ byteListLen st.input = 32) → Canon n → SampleBound fuel cs →
    ObsFn W "Pcs::sample_ext_n" [vi, vo, natV n] h r h' cs →
    Heap.Extends h h' ∧ (sampleExtNF fuel st n).ok = 1 ∧
      byteListLen (sampleExtNF fuel st n).state.input < 2 ^ 60 ∧
      ((sampleExtNF fuel st n).state.output = .nil ∨
        byteListLen (sampleExtNF fuel st n).state.input = 32) ∧
      ∃ vl vi' vo', r = .tuple [vl, vi', vo'] ∧
        RepExtList h' (sampleExtNF fuel st n).vals vl ∧
        RepBytes h' (sampleExtNF fuel st n).state.input vi' ∧
        RepBytes h' (sampleExtNF fuel st n).state.output vo'
  | n, st, vi, vo, r, h, h', cs, hi, ho, hl60, hout, hc, hsamp, ev => by
    have ext := ev.heap_extends
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::sample_ext_n».obs ev with
      ⟨m, hn, hr, hm, hh, -⟩ |
      ⟨m1, cs1, c0, c1, c2, i1, o1, m2, cs2, vsub, xrest, i2, o2, m3, g0v, g1v, g2v, m4, cs4, m5,
        cs5, m6, cs6, hne, ese, hsub, erec, hr, hm3, eg0, eg1, eg2, hh, hcalls⟩
    · have hn0 : n = 0 := natCast_inj hc ((canon_iff 0).2 (by decide)) (by simpa [natV] using hn)
      subst hn0 hr hm hh
      refine ⟨ext, rfl, hl60, hout, _, _, _, rfl, ?_,
        by simpa [sampleExtNF] using hi.mono (Heap.Extends.snoc _ _),
        by simpa [sampleExtNF] using ho.mono (Heap.Extends.snoc _ _)⟩
      simp only [sampleExtNF]
      unfold RepExtList
      rw [extNodeEnum_eq]
      exact list_nil_snoc _ _ h
    · cases n with
      | zero => exact (hne (by simp [natV])).elim
      | succ k =>
      have hl64 : byteListLen st.input < 2 ^ 64 := lt_trans hl60 (by decide)
      obtain ⟨okb, x1, hs0, hs1, hs2, i', o', hse, hch⟩ :=
        hsamp (fun c hcm => by rw [hcalls]; simp [hcm]) ⟨hi, ho, hl64⟩ ese
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hse
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hse
      have hv : vsub = natV k := by
        obtain rfl := sub_eval hsub
        simp [natV]
      subst hv
      have hck : Canon k := by unfold Canon at hc ⊢; omega
      have hlen32 : byteListLen (chSampleExtF fuel st).state.input = 32 :=
        chSampleExtF_len_of hout okb
      have hlen60 : byteListLen (chSampleExtF fuel st).state.input < 2 ^ 60 := by omega
      obtain ⟨x2, okr, hl60', hout', vl, vi', vo', heq, hvals, hin, houtR⟩ :=
        sample_ext_n_obsF k hch.1 hch.2.1 hlen60 (.inr hlen32) hck
          (hsamp.mono fun c hcm => by rw [hcalls]; simp [hcm]) erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg0
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg2
      subst hr hm3 hh
      have hbeta := chSampleExtF_val okb
      have hstep : sampleExtNF fuel st (k + 1) =
          { ok := (sampleExtNF fuel (chSampleExtF fuel st).state k).ok
            vals := .cons (chSampleExtF fuel st).val
              (sampleExtNF fuel (chSampleExtF fuel st).state k).vals
            state := (sampleExtNF fuel (chSampleExtF fuel st).state k).state } := by
        simp [sampleExtNF, okb]
      rw [hstep]
      refine ⟨ext, okr, hl60', hout', _, _, _, rfl, ?_, hin.mono (Heap.Extends.snoc _ _),
        houtR.mono (Heap.Extends.snoc _ _)⟩
      unfold RepExtList at hvals ⊢
      rw [extNodeEnum_eq] at hvals ⊢
      refine list_cons_snoc repExt_mono ⟨?_, ?_⟩ hvals
      · rw [hbeta]
        simp only [extV, natV, castF_glValBytes']
      · rw [hbeta]
        exact ⟨glValBytes_canon _, glValBytes_canon _, glValBytes_canon _⟩

private theorem len_snocCap_le' (a : ByteList) (cap : DigestBytesList) :
    byteListLen (snocCap a cap) ≤ byteListLen a + 32 :=
  Refine.Transcript.len_snocCap_le a cap

theorem pcsBetasF_len {fuel : Nat} : ∀ (input : ByteList) (comms : MerkleCapList) (ws : U64List)
    (bits : Nat), (pcsBetasF fuel input comms ws bits).ok = 1 →
    extGlListLen (pcsBetasF fuel input comms ws bits).vals = merkleCapListLen comms
  | input, .nil, .nil, bits, _ => by simp [pcsBetasF, extGlListLen, merkleCapListLen]
  | input, .nil, .cons _ _, bits, h => by simp [pcsBetasF] at h
  | input, .cons c rest, .nil, bits, h => by simp [pcsBetasF] at h
  | input, .cons c rest, .cons w wrest, bits, h => by
    unfold pcsBetasF at h ⊢
    by_cases h1 : (pcsCheckWitness (snocCap input c) w bits).ok = 0
    · simp [h1] at h
    · by_cases h2 : (chSampleExtF fuel (pcsCheckWitness (snocCap input c) w bits).state).ok = 0
      · simp [h1, h2] at h
      · have h' : (pcsBetasF fuel (chSampleExtF fuel (pcsCheckWitness (snocCap input c) w
            bits).state).state.input rest wrest bits).ok = 1 := by simpa [h1, h2] using h
        simp [h1, h2, extGlListLen, merkleCapListLen, pcsBetasF_len _ rest wrest bits h']

theorem pcs_betas_obsF {fuel : Nat} : ∀ (comms : MerkleCapList) {input : ByteList} {ws : U64List}
    {bits : Nat} {vi vc vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBytes h input vi → RepMerkleCapList h comms vc → RepU64List h ws vw → bits ≤ 32 →
    u64ListLen ws = merkleCapListLen comms → byteListLen input < 2 ^ 60 → SampleBound fuel cs →
    ObsFn W "Pcs::pcs_betas" [vi, vc, vw, natV bits] h r h' cs →
    Heap.Extends h h' ∧ (pcsBetasF fuel input comms ws bits).ok = 1 ∧
      byteListLen (pcsBetasF fuel input comms ws bits).state.input < 2 ^ 60 ∧
      ∃ vb vi', r = .tuple [vb, vi'] ∧ RepExtList h' (pcsBetasF fuel input comms ws bits).vals vb ∧
        RepBytes h' (pcsBetasF fuel input comms ws bits).state.input vi'
  | comms, input, ws, bits, vi, vc, vw, r, h, h', cs, hi, hc, hw, hb, hlen, hl60, hsamp, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::pcs_betas».obs ev with
      ⟨m1, ld, hr, hm1, hh, -⟩ |
      ⟨xc, xrest, xw, xwrest, m2, cs2, vsc, m1, cs1, xi1, xo1, m3, cs3, xb0, xb1, xb2, xi2, xo2,
        m4, cs4, xbs, xi3, m5, w0, w1, w2, m6, cs6, m7, cs7, m8, cs8, ldc, ldw, esc, ecw, ese,
        erec, hr, hm5, eg0, eg1, eg2, hh, hcalls⟩
    · rcases repList_load hc ld with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
      · cases comms with
        | nil =>
          cases ws with
          | nil =>
            subst hr hm1 hh
            refine ⟨Heap.Extends.snoc _ _, rfl, hl60, _, _, rfl, ?_, hi.mono (Heap.Extends.snoc _ _)⟩
            unfold RepExtList
            rw [extNodeEnum_eq]
            exact list_nil_snoc _ _ h
          | cons _ _ => simp [u64ListLen, merkleCapListLen] at hlen
        | cons _ _ => simp [MerkleCapList.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rcases repList_load hc ldc with ⟨-, he⟩ | ⟨x, xs', hv, q, hx, he, hcap, hcrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases comms with
      | nil => simp [MerkleCapList.toL] at hx
      | cons c crest =>
      simp only [MerkleCapList.toL, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have ha := construct_args he
      simp only [List.cons.injEq, and_true] at ha
      obtain ⟨rfl, rfl⟩ := ha
      rcases repList_load hw ldw with ⟨-, he⟩ | ⟨y, ys', hv', q', hy, he', hword, hwrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases ws with
      | nil => simp [U64List.toL] at hy
      | cons w wrest =>
      simp only [U64List.toL, List.cons.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      have ha' := construct_args he'
      simp only [List.cons.injEq, and_true] at ha'
      obtain ⟨rfl, rfl⟩ := ha'
      obtain ⟨rfl, hwok⟩ := hword
      have hl1 : byteListLen (snocCap input c) + 8 < 2 ^ 64 := by
        have := len_snocCap_le' input c
        omega
      obtain ⟨ext1, hsc⟩ := Refine.StarkVerifier.snoc_cap_refines (cap_conv hcap) hi esc
      obtain ⟨ext2, okw, vi1, vo1, hio, hsi, hso, hsl⟩ :=
        pcs_check_witness_obs hsc hwok hb hl1 ecw
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hio
      obtain ⟨rfl, rfl⟩ := hio
      obtain ⟨okb, ext3, hs0, hs1, hs2, i', o', hse, hch⟩ :=
        hsamp (fun cm hcm => by rw [hcalls]; simp [hcm]) ⟨hsi, hso, hsl⟩ ese
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hse
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hse
      have hpwLen : (pcsCheckWitness (snocCap input c) w bits).state.output = .nil ∨
          byteListLen (pcsCheckWitness (snocCap input c) w bits).state.input = 32 := by
        unfold pcsCheckWitness
        split
        · exact .inl rfl
        · split
          · split <;> exact .inl rfl
          · dsimp only [chSampleBits]
            exact .inr (Refine.Transcript.chSample8_len (.inl rfl))
      have hnext32 : byteListLen (chSampleExtF fuel
          (pcsCheckWitness (snocCap input c) w bits).state).state.input = 32 :=
        chSampleExtF_len_of hpwLen okb
      obtain ⟨ext4, okr, hl60', vb, vi', hbr, hvals, hinp⟩ := pcs_betas_obsF crest hch.1
        (repMerkleCapList_mono (ext1.trans (ext2.trans ext3)) hcrest)
        (repU64List_mono (ext1.trans (ext2.trans ext3)) hwrest) hb
        (by simpa [u64ListLen, merkleCapListLen] using hlen) (by omega)
        (hsamp.mono fun cm hcm => by rw [hcalls]; simp [hcm]) erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbr
      obtain ⟨rfl, rfl⟩ := hbr
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg0
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg2
      subst hr hm5 hh
      have hbeta := chSampleExtF_val okb
      have hm : pcsBetasF fuel input (.cons c crest) (.cons w wrest) bits =
          { ok := (pcsBetasF fuel (chSampleExtF fuel (pcsCheckWitness (snocCap input c) w
              bits).state).state.input crest wrest bits).ok
            vals := .cons (chSampleExtF fuel (pcsCheckWitness (snocCap input c) w bits).state).val
              (pcsBetasF fuel (chSampleExtF fuel (pcsCheckWitness (snocCap input c) w
                bits).state).state.input crest wrest bits).vals
            state := (pcsBetasF fuel (chSampleExtF fuel (pcsCheckWitness (snocCap input c) w
              bits).state).state.input crest wrest bits).state } := by
        simp [pcsBetasF, okw, okb]
      rw [hm]
      refine ⟨ext1.trans (ext2.trans (ext3.trans (ext4.trans (Heap.Extends.snoc _ _)))), okr, hl60',
        _, _, rfl, ?_, hinp.mono (Heap.Extends.snoc _ _)⟩
      unfold RepExtList at hvals ⊢
      rw [extNodeEnum_eq] at hvals ⊢
      refine list_cons_snoc repExt_mono ⟨?_, ?_⟩ hvals
      · rw [hbeta]
        simp only [extV, natV, castF_glValBytes']
      · rw [hbeta]
        exact ⟨glValBytes_canon _, glValBytes_canon _, glValBytes_canon _⟩

/-! ## Automatic `LeafNative` bounds from `queryLoop` acceptance -/

private theorem roundMaxWidth_ge_acc : ∀ (r : OpenedRound) (acc : Nat),
    acc ≤ roundMaxWidth r acc := by
  intro r
  induction r with
  | nil => intro acc; simp [roundMaxWidth]
  | cons mat rest ih =>
    intro acc
    cases mat with
    | nil => exact ih acc
    | cons row0 _ =>
      simp only [roundMaxWidth]
      have hmax : acc ≤ max2Nat acc (extGlListLen row0) := by unfold max2Nat; split <;> omega
      exact le_trans hmax (ih _)

private theorem roundMaxWidth_head : ∀ (r : OpenedRound) (acc : Nat) {row0 : ExtGlList}
    {tail : ExtGlListList}, (.cons row0 tail) ∈ r.toL → extGlListLen row0 ≤ roundMaxWidth r acc
  | .nil, _, _, _, hm => by simp [OpenedRound.toL] at hm
  | .cons m rest, acc, row0, tail, hm => by
    simp only [OpenedRound.toL, List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp only [roundMaxWidth]
      exact le_trans (by unfold max2Nat; split <;> omega) (roundMaxWidth_ge_acc rest _)
    · cases m with
      | nil => exact roundMaxWidth_head rest acc hm
      | cons r0 _ => exact roundMaxWidth_head rest _ hm

private theorem bucketUpdate1pt_len : ∀ {bs : BucketList} {lh : Nat} {px : U64List}
    {pz ws : ExtGlList}, (bucketUpdate1pt bs lh px pz ws).ok = 1 →
    u64ListLen px = extGlListLen pz
  | .nil, _, _, _, _, h => by simp [bucketUpdate1pt] at h
  | .cons b rest, lh, px, pz, ws, h => by
    unfold bucketUpdate1pt at h
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        simp only [how] at h
        by_cases hne : (u64ListLen px != extGlListLen pz) = true
        · simp [hne] at h
        · simpa using hne
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact bucketUpdate1pt_len h

private theorem bucketUpdate2pt_len : ∀ {bs : BucketList} {lh : Nat} {px : U64List}
    {pz0 pz1 ws : ExtGlList}, (bucketUpdate2pt bs lh px pz0 pz1 ws).ok = 1 →
    u64ListLen px = extGlListLen pz0
  | .nil, _, _, _, _, _, h => by simp [bucketUpdate2pt] at h
  | .cons b rest, lh, px, pz0, pz1, ws, h => by
    unfold bucketUpdate2pt at h
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [how] at h
        | cons w1 ow2 =>
          simp only [how] at h
          by_cases hne : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1) = true
          · simp [hne] at h
          · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hne
            exact hne.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact bucketUpdate2pt_len h

private theorem bucketUpdate3pt_len : ∀ {bs : BucketList} {lh : Nat} {px : U64List}
    {pz0 pz1 pz2 ws : ExtGlList}, (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).ok = 1 →
    u64ListLen px = extGlListLen pz0
  | .nil, _, _, _, _, _, _, h => by simp [bucketUpdate3pt] at h
  | .cons b rest, lh, px, pz0, pz1, pz2, ws, h => by
    unfold bucketUpdate3pt at h
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [how] at h
        | cons w1 ow2 =>
          cases ow2 with
          | nil => simp [how] at h
          | cons w2 ow3 =>
            simp only [how] at h
            by_cases hne : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1 ||
                u64ListLen px != extGlListLen pz2) = true
            · simp [hne] at h
            · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hne
              exact hne.1.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact bucketUpdate3pt_len h

private theorem openBatch2pt_rows_bound : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList} {W : Nat},
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ W) →
    (openBatch2pt bs lb lds rows opened ws).ok = 1 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ row ∈ rows.toL, row.toL.length ≤ W
  | .nil, _, _, rows, opened, _, _, _, h => by
    cases rows <;> cases opened <;> simp [openBatch2pt, U64ListList.toL, NatList.toL] at h ⊢
  | .cons ld rest, bs, lb, rows, opened, ws, W, hW, h => by
    cases rows with
    | nil => simp [openBatch2pt] at h
    | cons px br =>
      cases opened with
      | nil => simp [openBatch2pt] at h
      | cons mat op =>
        cases mat with
        | nil => simp [openBatch2pt] at h
        | cons pz0 m1 =>
          cases m1 with
          | nil => simp [openBatch2pt] at h
          | cons pz1 m2 =>
            cases m2 with
            | cons _ _ => simp [openBatch2pt] at h
            | nil =>
              simp only [openBatch2pt] at h
              by_cases h0 : (bucketUpdate2pt bs (ld + lb) px pz0 pz1 ws).ok = 0
              · simp [h0] at h
              · have h1 : (bucketUpdate2pt bs (ld + lb) px pz0 pz1 ws).ok = 1 := by
                  have hok : (bucketUpdate2pt bs (ld + lb) px pz0 pz1 ws).ok = 0 ∨
                      (bucketUpdate2pt bs (ld + lb) px pz0 pz1 ws).ok = 1 := by
                    clear h h0; induction bs with
                    | nil => exact .inl rfl
                    | cons b bs' ih =>
                      unfold bucketUpdate2pt; split
                      · cases b.openWs with
                        | nil => exact .inl rfl
                        | cons _ ow1 =>
                          cases ow1 with
                          | nil => exact .inl rfl
                          | cons _ _ => dsimp only; split <;> [exact .inl rfl; exact .inr rfl]
                      · exact ih
                  exact hok.resolve_left h0
                simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h
                obtain ⟨hl, hall⟩ := openBatch2pt_rows_bound rest
                  (fun r0 tl hm => hW r0 tl (by simp [OpenedRound.toL, hm])) h
                have hpx : px.toL.length ≤ W := by
                  rw [← u64ListLen_toL, bucketUpdate2pt_len h1]
                  exact hW pz0 (.cons pz1 .nil) (by simp [OpenedRound.toL])
                refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
                simp only [U64ListList.toL, List.mem_cons] at hr
                rcases hr with rfl | hr
                · exact hpx
                · exact hall r hr

private theorem openBatch3pt_rows_bound : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList} {W : Nat},
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ W) →
    (openBatch3pt bs lb lds rows opened ws).ok = 1 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ row ∈ rows.toL, row.toL.length ≤ W
  | .nil, _, _, rows, opened, _, _, _, h => by
    cases rows <;> cases opened <;> simp [openBatch3pt, U64ListList.toL, NatList.toL] at h ⊢
  | .cons ld rest, bs, lb, rows, opened, ws, W, hW, h => by
    cases rows with
    | nil => simp [openBatch3pt] at h
    | cons px br =>
      cases opened with
      | nil => simp [openBatch3pt] at h
      | cons mat op =>
        cases mat with
        | nil => simp [openBatch3pt] at h
        | cons pz0 m1 =>
          cases m1 with
          | nil => simp [openBatch3pt] at h
          | cons pz1 m2 =>
            cases m2 with
            | nil => simp [openBatch3pt] at h
            | cons pz2 m3 =>
              cases m3 with
              | cons _ _ => simp [openBatch3pt] at h
              | nil =>
                simp only [openBatch3pt] at h
                by_cases h0 : (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 ws).ok = 0
                · simp [h0] at h
                · have h1 : (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 ws).ok = 1 := by
                    have hok : (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 ws).ok = 0 ∨
                        (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 ws).ok = 1 := by
                      clear h h0; induction bs with
                      | nil => exact .inl rfl
                      | cons b bs' ih =>
                        unfold bucketUpdate3pt; split
                        · cases b.openWs with
                          | nil => exact .inl rfl
                          | cons _ ow1 =>
                            cases ow1 with
                            | nil => exact .inl rfl
                            | cons _ ow2 =>
                              cases ow2 with
                              | nil => exact .inl rfl
                              | cons _ _ => dsimp only; split <;> [exact .inl rfl; exact .inr rfl]
                        · exact ih
                    exact hok.resolve_left h0
                  simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h
                  obtain ⟨hl, hall⟩ := openBatch3pt_rows_bound rest
                    (fun r0 tl hm => hW r0 tl (by simp [OpenedRound.toL, hm])) h
                  have hpx : px.toL.length ≤ W := by
                    rw [← u64ListLen_toL, bucketUpdate3pt_len h1]
                    exact hW pz0 (.cons pz1 (.cons pz2 .nil)) (by simp [OpenedRound.toL])
                  refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
                  simp only [U64ListList.toL, List.mem_cons] at hr
                  rcases hr with rfl | hr
                  · exact hpx
                  · exact hall r hr

private theorem openQuotient_rows_bound : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList} {W : Nat},
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ W) →
    (openQuotient bs lb lds rows opened ws).ok = 1 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ row ∈ rows.toL, row.toL.length ≤ W
  | .nil, _, _, rows, opened, _, _, _, h => by
    cases rows <;> cases opened <;> simp [openQuotient, U64ListList.toL, NatList.toL] at h ⊢
  | .cons ld rest, bs, lb, rows, opened, ws, W, hW, h => by
    cases rows with
    | nil => simp [openQuotient] at h
    | cons px br =>
      cases opened with
      | nil => simp [openQuotient] at h
      | cons mat op =>
        cases mat with
        | nil => simp [openQuotient] at h
        | cons pz0 m1 =>
          cases m1 with
          | cons _ _ => simp [openQuotient] at h
          | nil =>
            simp only [openQuotient] at h
            by_cases h0 : (bucketUpdate1pt bs (ld + lb) px pz0 ws).ok = 0
            · simp [h0] at h
            · have h1 : (bucketUpdate1pt bs (ld + lb) px pz0 ws).ok = 1 := by
                have hok : (bucketUpdate1pt bs (ld + lb) px pz0 ws).ok = 0 ∨
                    (bucketUpdate1pt bs (ld + lb) px pz0 ws).ok = 1 := by
                  clear h h0; induction bs with
                  | nil => exact .inl rfl
                  | cons b bs' ih =>
                    unfold bucketUpdate1pt; split
                    · cases b.openWs with
                      | nil => exact .inl rfl
                      | cons _ _ => dsimp only; split <;> [exact .inl rfl; exact .inr rfl]
                    · exact ih
                exact hok.resolve_left h0
              simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h
              obtain ⟨hl, hall⟩ := openQuotient_rows_bound rest
                (fun r0 tl hm => hW r0 tl (by simp [OpenedRound.toL, hm])) h
              have hpx : px.toL.length ≤ W := by
                rw [← u64ListLen_toL, bucketUpdate1pt_len h1]
                exact hW pz0 .nil (by simp [OpenedRound.toL])
              refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
              simp only [U64ListList.toL, List.mem_cons] at hr
              rcases hr with rfl | hr
              · exact hpx
              · exact hall r hr

private theorem openPrep_rows_bound : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {pis : OptIdxList} {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList} {W : Nat},
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ W) →
    (openPrep bs lb lds pis rows opened ws).ok = 1 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ row ∈ rows.toL, row.toL.length ≤ W
  | .nil, _, _, pis, rows, opened, _, _, _, h => by
    cases pis <;> cases rows <;> cases opened <;>
      simp [openPrep, U64ListList.toL, NatList.toL] at h ⊢
  | .cons ld rest, bs, lb, pis, rows, opened, ws, W, hW, h => by
    cases pis with
    | nil => simp [openPrep] at h
    | cons pi pirest =>
      cases pi with
      | noIdx =>
        simp only [openPrep] at h
        obtain ⟨hl, hall⟩ := openPrep_rows_bound rest hW h
        exact ⟨by simp [NatList.toL]; omega, hall⟩
      | someIdx _ =>
        cases rows with
        | nil => simp [openPrep] at h
        | cons px br =>
          cases opened with
          | nil => simp [openPrep] at h
          | cons mat op =>
            cases mat with
            | nil => simp [openPrep] at h
            | cons pz0 m1 =>
              cases m1 with
              | nil => simp [openPrep] at h
              | cons pz1 m2 =>
                cases m2 with
                | cons _ _ => simp [openPrep] at h
                | nil =>
                  simp only [openPrep] at h
                  by_cases h0 : (bucketUpdate2pt bs (ld + lb) px pz0 pz1 ws).ok = 0
                  · simp [h0] at h
                  · have h1 : (bucketUpdate2pt bs (ld + lb) px pz0 pz1 ws).ok = 1 := by
                      have hok : (bucketUpdate2pt bs (ld + lb) px pz0 pz1 ws).ok = 0 ∨
                          (bucketUpdate2pt bs (ld + lb) px pz0 pz1 ws).ok = 1 := by
                        clear h h0; induction bs with
                        | nil => exact .inl rfl
                        | cons b bs' ih =>
                          unfold bucketUpdate2pt; split
                          · cases b.openWs with
                            | nil => exact .inl rfl
                            | cons _ ow1 =>
                              cases ow1 with
                              | nil => exact .inl rfl
                              | cons _ _ => dsimp only; split <;> [exact .inl rfl; exact .inr rfl]
                          · exact ih
                      exact hok.resolve_left h0
                    simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h
                    obtain ⟨hl, hall⟩ := openPrep_rows_bound rest
                      (fun r0 tl hm => hW r0 tl (by simp [OpenedRound.toL, hm])) h
                    have hpx : px.toL.length ≤ W := by
                      rw [← u64ListLen_toL, bucketUpdate2pt_len h1]
                      exact hW pz0 (.cons pz1 .nil) (by simp [OpenedRound.toL])
                    refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
                    simp only [U64ListList.toL, List.mem_cons] at hr
                    rcases hr with rfl | hr
                    · exact hpx
                    · exact hall r hr

private theorem openPrep3pt_rows_bound : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {pis : OptIdxList} {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList} {W : Nat},
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ W) →
    (openPrep3pt bs lb lds pis rows opened ws).ok = 1 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ row ∈ rows.toL, row.toL.length ≤ W
  | .nil, _, _, pis, rows, opened, _, _, _, h => by
    cases pis <;> cases rows <;> cases opened <;>
      simp [openPrep3pt, U64ListList.toL, NatList.toL] at h ⊢
  | .cons ld rest, bs, lb, pis, rows, opened, ws, W, hW, h => by
    cases pis with
    | nil => simp [openPrep3pt] at h
    | cons pi pirest =>
      cases pi with
      | noIdx =>
        simp only [openPrep3pt] at h
        obtain ⟨hl, hall⟩ := openPrep3pt_rows_bound rest hW h
        exact ⟨by simp [NatList.toL]; omega, hall⟩
      | someIdx _ =>
        cases rows with
        | nil => simp [openPrep3pt] at h
        | cons px br =>
          cases opened with
          | nil => simp [openPrep3pt] at h
          | cons mat op =>
            cases mat with
            | nil => simp [openPrep3pt] at h
            | cons pz0 m1 =>
              cases m1 with
              | nil => simp [openPrep3pt] at h
              | cons pz1 m2 =>
                cases m2 with
                | nil => simp [openPrep3pt] at h
                | cons pz2 m3 =>
                  cases m3 with
                  | cons _ _ => simp [openPrep3pt] at h
                  | nil =>
                    simp only [openPrep3pt] at h
                    by_cases h0 : (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 ws).ok = 0
                    · simp [h0] at h
                    · have h1 : (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 ws).ok = 1 := by
                        have hok : (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 ws).ok = 0 ∨
                            (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 ws).ok = 1 := by
                          clear h h0; induction bs with
                          | nil => exact .inl rfl
                          | cons b bs' ih =>
                            unfold bucketUpdate3pt; split
                            · cases b.openWs with
                              | nil => exact .inl rfl
                              | cons _ ow1 =>
                                cases ow1 with
                                | nil => exact .inl rfl
                                | cons _ ow2 =>
                                  cases ow2 with
                                  | nil => exact .inl rfl
                                  | cons _ _ => dsimp only; split <;> [exact .inl rfl; exact .inr rfl]
                            · exact ih
                        exact hok.resolve_left h0
                      simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h
                      obtain ⟨hl, hall⟩ := openPrep3pt_rows_bound rest
                        (fun r0 tl hm => hW r0 tl (by simp [OpenedRound.toL, hm])) h
                      have hpx : px.toL.length ≤ W := by
                        rw [← u64ListLen_toL, bucketUpdate3pt_len h1]
                        exact hW pz0 (.cons pz1 (.cons pz2 .nil)) (by simp [OpenedRound.toL])
                      refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
                      simp only [U64ListList.toL, List.mem_cons] at hr
                      rcases hr with rfl | hr
                      · exact hpx
                      · exact hall r hr

private theorem openBatch2pt_ok01 : ∀ (lds : NatList) (bs : BucketList) (lb : Nat)
    (rows : U64ListList) (opened : OpenedRound) (ws : ExtGlList),
    (openBatch2pt bs lb lds rows opened ws).ok = 0 ∨
      (openBatch2pt bs lb lds rows opened ws).ok = 1
  | .nil, _, _, rows, opened, _ => by cases rows <;> cases opened <;> simp [openBatch2pt]
  | .cons ld rest, bs, lb, rows, opened, ws => by
    cases rows with
    | nil => exact .inl rfl
    | cons px br =>
      cases opened with
      | nil => exact .inl rfl
      | cons mat op =>
        cases mat with
        | nil => exact .inl rfl
        | cons pz0 m1 =>
          cases m1 with
          | nil => exact .inl rfl
          | cons pz1 m2 =>
            cases m2 with
            | cons _ _ => exact .inl rfl
            | nil =>
              unfold openBatch2pt; dsimp only; split
              · exact .inl rfl
              · exact openBatch2pt_ok01 rest _ lb br op ws

private theorem openBatch3pt_ok01 : ∀ (lds : NatList) (bs : BucketList) (lb : Nat)
    (rows : U64ListList) (opened : OpenedRound) (ws : ExtGlList),
    (openBatch3pt bs lb lds rows opened ws).ok = 0 ∨
      (openBatch3pt bs lb lds rows opened ws).ok = 1
  | .nil, _, _, rows, opened, _ => by cases rows <;> cases opened <;> simp [openBatch3pt]
  | .cons ld rest, bs, lb, rows, opened, ws => by
    cases rows with
    | nil => exact .inl rfl
    | cons px br =>
      cases opened with
      | nil => exact .inl rfl
      | cons mat op =>
        cases mat with
        | nil => exact .inl rfl
        | cons pz0 m1 =>
          cases m1 with
          | nil => exact .inl rfl
          | cons pz1 m2 =>
            cases m2 with
            | nil => exact .inl rfl
            | cons pz2 m3 =>
              cases m3 with
              | cons _ _ => exact .inl rfl
              | nil =>
                unfold openBatch3pt; dsimp only; split
                · exact .inl rfl
                · exact openBatch3pt_ok01 rest _ lb br op ws

private theorem openQuotient_ok01 : ∀ (lds : NatList) (bs : BucketList) (lb : Nat)
    (rows : U64ListList) (opened : OpenedRound) (ws : ExtGlList),
    (openQuotient bs lb lds rows opened ws).ok = 0 ∨
      (openQuotient bs lb lds rows opened ws).ok = 1
  | .nil, _, _, rows, opened, _ => by cases rows <;> cases opened <;> simp [openQuotient]
  | .cons ld rest, bs, lb, rows, opened, ws => by
    cases rows with
    | nil => exact .inl rfl
    | cons px br =>
      cases opened with
      | nil => exact .inl rfl
      | cons mat op =>
        cases mat with
        | nil => exact .inl rfl
        | cons pz0 m1 =>
          cases m1 with
          | cons _ _ => exact .inl rfl
          | nil =>
            unfold openQuotient; dsimp only; split
            · exact .inl rfl
            · exact openQuotient_ok01 rest _ lb br op ws

private theorem openPrep_ok01 : ∀ (lds : NatList) (bs : BucketList) (lb : Nat)
    (pis : OptIdxList) (rows : U64ListList) (opened : OpenedRound) (ws : ExtGlList),
    (openPrep bs lb lds pis rows opened ws).ok = 0 ∨
      (openPrep bs lb lds pis rows opened ws).ok = 1
  | .nil, _, _, pis, rows, opened, _ => by
    cases pis <;> cases rows <;> cases opened <;> simp [openPrep]
  | .cons ld rest, bs, lb, pis, rows, opened, ws => by
    cases pis with
    | nil => exact .inl rfl
    | cons pi pirest =>
      cases pi with
      | noIdx => exact openPrep_ok01 rest bs lb pirest rows opened ws
      | someIdx _ =>
        cases rows with
        | nil => exact .inl rfl
        | cons px br =>
          cases opened with
          | nil => exact .inl rfl
          | cons mat op =>
            cases mat with
            | nil => exact .inl rfl
            | cons pz0 m1 =>
              cases m1 with
              | nil => exact .inl rfl
              | cons pz1 m2 =>
                cases m2 with
                | cons _ _ => exact .inl rfl
                | nil =>
                  unfold openPrep; dsimp only; split
                  · exact .inl rfl
                  · exact openPrep_ok01 rest _ lb pirest br op ws

private theorem openPrep3pt_ok01 : ∀ (lds : NatList) (bs : BucketList) (lb : Nat)
    (pis : OptIdxList) (rows : U64ListList) (opened : OpenedRound) (ws : ExtGlList),
    (openPrep3pt bs lb lds pis rows opened ws).ok = 0 ∨
      (openPrep3pt bs lb lds pis rows opened ws).ok = 1
  | .nil, _, _, pis, rows, opened, _ => by
    cases pis <;> cases rows <;> cases opened <;> simp [openPrep3pt]
  | .cons ld rest, bs, lb, pis, rows, opened, ws => by
    cases pis with
    | nil => exact .inl rfl
    | cons pi pirest =>
      cases pi with
      | noIdx => exact openPrep3pt_ok01 rest bs lb pirest rows opened ws
      | someIdx _ =>
        cases rows with
        | nil => exact .inl rfl
        | cons px br =>
          cases opened with
          | nil => exact .inl rfl
          | cons mat op =>
            cases mat with
            | nil => exact .inl rfl
            | cons pz0 m1 =>
              cases m1 with
              | nil => exact .inl rfl
              | cons pz1 m2 =>
                cases m2 with
                | nil => exact .inl rfl
                | cons pz2 m3 =>
                  cases m3 with
                  | cons _ _ => exact .inl rfl
                  | nil =>
                    unfold openPrep3pt; dsimp only; split
                    · exact .inl rfl
                    · exact openPrep3pt_ok01 rest _ lb pirest br op ws

private theorem openPrepBatch_ok01 (bs : BucketList) (rows : U64ListList) (po : PreprocessedOpt)
    (pis : OptIdxList) (lds : NatList) (lb : Nat) (ws : ExtGlList) (pin : Nat) :
    (openPrepBatch bs rows po pis lds lb ws pin).ok = 0 ∨
      (openPrepBatch bs rows po pis lds lb ws pin).ok = 1 := by
  cases po with
  | noPreprocessed => exact .inr rfl
  | somePreprocessed rd =>
    unfold openPrepBatch; dsimp only; split
    · exact openPrep3pt_ok01 lds bs lb pis rows rd ws
    · exact openPrep_ok01 lds bs lb pis rows rd ws

private theorem leafNative_of_bound {q : U64ListList} {N W : Nat}
    (hl : q.toL.length ≤ N) (hw : ∀ r ∈ q.toL, r.toL.length ≤ W)
    (hprod : N * W < 2 ^ 61) : Refine.Mmcs.LeafNative q := by
  unfold Refine.Mmcs.LeafNative
  rw [rowsU_flatten_len]
  have hsum : ∀ (xs : List U64List), (∀ r ∈ xs, r.toL.length ≤ W) →
      (xs.map fun r => r.toL.length).sum ≤ xs.length * W := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := hall x (by simp)
      have hxs := ih (fun r hr => hall r (by simp [hr]))
      omega
  have h1 := hsum q.toL hw
  have h2 : q.toL.length * W ≤ N * W := Nat.mul_le_mul_right W hl
  omega

private theorem verifyOneQuery_rows_native {idxBits : BitList} {r1 r2 rq rp : U64ListList}
    {qSibs : ExtGlListList} {arities : NatList} {initBuckets : BucketList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {s1 s2 qO : OpenedRound} {po : PreprocessedOpt} {pis : OptIdxList} {lds : NatList}
    {zeta z0 : ExtGl} {lb lg lf mla pin : Nat} {betas fp : ExtGlList}
    (hN : lds.toL.length < 2 ^ 28) (hW : pcsMaxW s1 s2 qO po < 2 ^ 32)
    (hok : (verifyOneQuery idxBits r1 r2 rq rp qSibs arities initBuckets heightInfos colWs s1 s2 qO
      po pis lds zeta lb lg lf mla betas fp pin z0).ok = 1) :
    Refine.Mmcs.LeafNative r1 ∧ Refine.Mmcs.LeafNative r2 ∧ Refine.Mmcs.LeafNative rq ∧
      (∀ rd, po = .somePreprocessed rd → Refine.Mmcs.LeafNative rp) := by
  unfold verifyOneQuery at hok
  simp only [beq_iff_eq] at hok
  set b1 := if pin = 1 then openBatch3pt initBuckets lb lds r1 s1 colWs
    else openBatch2pt initBuckets lb lds r1 s1 colWs
  have hb1 : b1.ok = 1 := by
    by_cases h0 : b1.ok = 0
    · simp [h0] at hok
    · have h01 : b1.ok = 0 ∨ b1.ok = 1 := by
        dsimp only [b1]; split
        · exact openBatch3pt_ok01 lds _ lb r1 s1 colWs
        · exact openBatch2pt_ok01 lds _ lb r1 s1 colWs
      exact h01.resolve_left h0
  simp only [hb1, Nat.one_ne_zero, ↓reduceIte] at hok
  set b2 := openBatch2pt b1.buckets lb lds r2 s2 colWs
  have hb2 : b2.ok = 1 := by
    by_cases h0 : b2.ok = 0
    · simp [h0] at hok
    · exact (openBatch2pt_ok01 lds _ lb r2 s2 colWs).resolve_left h0
  simp only [hb2, Nat.one_ne_zero, ↓reduceIte] at hok
  set b3 := openQuotient b2.buckets lb lds rq qO colWs
  have hb3 : b3.ok = 1 := by
    by_cases h0 : b3.ok = 0
    · simp [h0] at hok
    · exact (openQuotient_ok01 lds _ lb rq qO colWs).resolve_left h0
  simp only [hb3, Nat.one_ne_zero, ↓reduceIte] at hok
  set b4 := openPrepBatch b3.buckets rp po pis lds lb colWs pin
  have hb4 : b4.ok = 1 := by
    by_cases h0 : b4.ok = 0
    · simp [h0] at hok
    · exact (openPrepBatch_ok01 _ rp po pis lds lb colWs pin).resolve_left h0
  have hW_s1 : ∀ row0 tail, (.cons row0 tail) ∈ s1.toL → extGlListLen row0 ≤ pcsMaxW s1 s2 qO po := by
    intro row0 tail hm
    have h1 := roundMaxWidth_head s1 0 hm
    have h2 := roundMaxWidth_ge_acc s2 (roundMaxWidth s1 0)
    have h3 := roundMaxWidth_ge_acc qO (roundMaxWidth s2 (roundMaxWidth s1 0))
    have h4 : roundMaxWidth qO (roundMaxWidth s2 (roundMaxWidth s1 0)) ≤ pcsMaxW s1 s2 qO po := by
      cases po <;> simp [pcsMaxW, roundMaxWidth_ge_acc]
    omega
  have hW_s2 : ∀ row0 tail, (.cons row0 tail) ∈ s2.toL → extGlListLen row0 ≤ pcsMaxW s1 s2 qO po := by
    intro row0 tail hm
    have h2 := roundMaxWidth_head s2 (roundMaxWidth s1 0) hm
    have h3 := roundMaxWidth_ge_acc qO (roundMaxWidth s2 (roundMaxWidth s1 0))
    have h4 : roundMaxWidth qO (roundMaxWidth s2 (roundMaxWidth s1 0)) ≤ pcsMaxW s1 s2 qO po := by
      cases po <;> simp [pcsMaxW, roundMaxWidth_ge_acc]
    omega
  have hW_qO : ∀ row0 tail, (.cons row0 tail) ∈ qO.toL → extGlListLen row0 ≤ pcsMaxW s1 s2 qO po := by
    intro row0 tail hm
    have h3 := roundMaxWidth_head qO (roundMaxWidth s2 (roundMaxWidth s1 0)) hm
    have h4 : roundMaxWidth qO (roundMaxWidth s2 (roundMaxWidth s1 0)) ≤ pcsMaxW s1 s2 qO po := by
      cases po <;> simp [pcsMaxW, roundMaxWidth_ge_acc]
    omega
  have hprod : lds.toL.length * pcsMaxW s1 s2 qO po < 2 ^ 61 := by
    have h1 : lds.toL.length * pcsMaxW s1 s2 qO po ≤ (2 ^ 28 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hr1 : Refine.Mmcs.LeafNative r1 := by
    dsimp only [b1] at hb1
    by_cases hp : pin = 1
    · simp only [hp, ↓reduceIte] at hb1
      obtain ⟨hl, hw⟩ := openBatch3pt_rows_bound lds hW_s1 hb1
      exact leafNative_of_bound hl hw hprod
    · simp only [hp, ↓reduceIte] at hb1
      obtain ⟨hl, hw⟩ := openBatch2pt_rows_bound lds hW_s1 hb1
      exact leafNative_of_bound hl hw hprod
  have hr2 : Refine.Mmcs.LeafNative r2 := by
    obtain ⟨hl, hw⟩ := openBatch2pt_rows_bound lds hW_s2 hb2
    exact leafNative_of_bound hl hw hprod
  have hrq : Refine.Mmcs.LeafNative rq := by
    obtain ⟨hl, hw⟩ := openQuotient_rows_bound lds hW_qO hb3
    exact leafNative_of_bound hl hw hprod
  refine ⟨hr1, hr2, hrq, fun rd hrd => ?_⟩
  subst hrd
  have hW_rd : ∀ row0 tail, (.cons row0 tail) ∈ rd.toL →
      extGlListLen row0 ≤ pcsMaxW s1 s2 qO (.somePreprocessed rd) :=
    fun _ _ hm => roundMaxWidth_head rd _ hm
  dsimp only [b4, openPrepBatch] at hb4
  by_cases hp : (pin == 1) = true
  · simp only [hp, ↓reduceIte] at hb4
    obtain ⟨hl, hw⟩ := openPrep3pt_rows_bound lds hW_rd hb4
    exact leafNative_of_bound hl hw hprod
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hb4
    obtain ⟨hl, hw⟩ := openPrep_rows_bound lds hW_rd hb4
    exact leafNative_of_bound hl hw hprod

private theorem verifyQueryMulti_ok01 (f : ExtGl) (bs : ExtGlList) (ops : ExtGlListList)
    (ars : NatList) (di : BitList) (lc : Nat) (rr : RollBucketList) (lf mla : Nat) :
    (verifyQueryMulti f bs ops ars di lc rr lf mla).ok = 0 ∨
    (verifyQueryMulti f bs ops ars di lc rr lf mla).ok = 1 := by
  induction ops generalizing f bs ars di lc rr with
  | nil =>
    unfold verifyQueryMulti
    cases bs <;> cases ars <;> cases rr <;> (try exact .inl rfl)
    dsimp only; split <;> [exact .inr rfl; exact .inl rfl]
  | cons o orest ih =>
    unfold verifyQueryMulti
    cases bs with
    | nil => exact .inl rfl
    | cons b brest =>
      cases ars with
      | nil => exact .inl rfl
      | cons la larest =>
        dsimp only
        split
        · exact .inl rfl
        · split
          · cases di with
            | nil => exact .inl rfl
            | cons b0 idRest =>
              dsimp only; split
              · exact .inl rfl
              · exact ih _ brest larest idRest (lc - 1) _
          · split
            · cases di with
              | nil => exact .inl rfl
              | cons b0 t1 =>
                cases t1 with
                | nil => exact .inl rfl
                | cons b1 idRest =>
                  dsimp only; split
                  · exact .inl rfl
                  · exact ih _ brest larest idRest (lc - 2) _
            · split
              · cases di with
                | nil => exact .inl rfl
                | cons b0 t1 =>
                  cases t1 with
                  | nil => exact .inl rfl
                  | cons b1 t2 =>
                    cases t2 with
                    | nil => exact .inl rfl
                    | cons b2 idRest =>
                      dsimp only; split
                      · exact .inl rfl
                      · exact ih _ brest larest idRest (lc - 3) _
              · exact .inl rfl

private theorem verifyOneQuery_ok01 (idxBits : BitList) (r1 r2 rq rp : U64ListList)
    (qSibs : ExtGlListList) (arities : NatList) (initBuckets : BucketList)
    (heightInfos : HeightInfoList) (colWs : ExtGlList)
    (s1 s2 qO : OpenedRound) (po : PreprocessedOpt) (pis : OptIdxList) (lds : NatList)
    (zeta : ExtGl) (lb lg lf mla : Nat) (betas fp : ExtGlList) (pin : Nat) (z0 : ExtGl) :
    (verifyOneQuery idxBits r1 r2 rq rp qSibs arities initBuckets heightInfos colWs s1 s2 qO
      po pis lds zeta lb lg lf mla betas fp pin z0).ok = 0 ∨
    (verifyOneQuery idxBits r1 r2 rq rp qSibs arities initBuckets heightInfos colWs s1 s2 qO
      po pis lds zeta lb lg lf mla betas fp pin z0).ok = 1 := by
  unfold verifyOneQuery
  dsimp only
  generalize (if (pin == 1) = true then openBatch3pt initBuckets lb lds r1 s1 colWs
    else openBatch2pt initBuckets lb lds r1 s1 colWs) = b1
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · split
          · exact .inl rfl
          · cases (finalizeBuckets _ _ _ _ _ _ _ _).rollBuckets with
            | nil => exact .inl rfl
            | cons b0 roRest =>
              dsimp only
              split
              · exact .inl rfl
              · split
                · exact .inl rfl
                · split
                  · exact verifyQueryMulti_ok01 b0.ro betas qSibs arities idxBits lg roRest lf mla
                  · exact .inl rfl

private theorem queryLoop_rows_native : ∀ (indices : BitListList) {s1r s2r qr pr : U64List3}
    {stepSibs : OpenedRound} {arities : NatList} {initBuckets : BucketList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {s1 s2 qO : OpenedRound} {po : PreprocessedOpt} {pis : OptIdxList} {lds : NatList}
    {zeta z0 : ExtGl} {lb lg lf mla pin : Nat} {betas fp : ExtGlList},
    lds.toL.length < 2 ^ 28 → pcsMaxW s1 s2 qO po < 2 ^ 32 →
    (queryLoop indices s1r s2r qr pr stepSibs arities initBuckets heightInfos colWs s1 s2 qO
      po pis lds zeta lb lg lf mla betas fp pin z0).ok = 1 →
    (∀ q ∈ s1r.toL, Refine.Mmcs.LeafNative q) ∧
      (∀ q ∈ s2r.toL, Refine.Mmcs.LeafNative q) ∧
      (∀ q ∈ qr.toL, Refine.Mmcs.LeafNative q) ∧
      (∀ rd, po = .somePreprocessed rd → ∀ q ∈ pr.toL, Refine.Mmcs.LeafNative q)
  | .nil, s1r, s2r, qr, pr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    cases s1r <;> cases s2r <;> cases qr <;> cases pr <;>
      simp [queryLoop, U64List3.toL] at h ⊢
  | .cons idxb irest, s1r, s2r, qr, pr, stepSibs, arities, initBuckets, heightInfos, colWs,
      s1, s2, qO, po, pis, lds, zeta, z0, lb, lg, lf, mla, pin, betas, fp, hN, hW, h => by
    cases s1r with
    | nil => simp [queryLoop] at h
    | cons r1 s1rest =>
      cases s2r with
      | nil => simp [queryLoop] at h
      | cons r2 s2rest =>
        cases qr with
        | nil => simp [queryLoop] at h
        | cons rq qrest =>
          cases po with
          | noPreprocessed =>
            simp only [queryLoop, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h
            by_cases hp : (peelStepSibs stepSibs).ok = 0
            · simp [hp] at h
            · simp only [hp, ↓reduceIte] at h
              by_cases hq : (verifyOneQuery idxb r1 r2 rq .nil (peelStepSibs stepSibs).qSibs
                  arities initBuckets heightInfos colWs s1 s2 qO .noPreprocessed pis lds zeta
                  lb lg lf mla betas fp pin z0).ok = 0
              · simp [hq] at h
              · have hq1 := (verifyOneQuery_ok01 idxb r1 r2 rq .nil (peelStepSibs stepSibs).qSibs
                  arities initBuckets heightInfos colWs s1 s2 qO .noPreprocessed pis lds zeta
                  lb lg lf mla betas fp pin z0).resolve_left hq
                simp only [hq1, Nat.one_ne_zero, ↓reduceIte] at h
                obtain ⟨n1, n2, nq, -⟩ := verifyOneQuery_rows_native hN hW hq1
                obtain ⟨t1, t2, tq, -⟩ := queryLoop_rows_native irest hN hW h
                refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun _ hc => by cases hc⟩
                · rcases List.mem_cons.mp hq with rfl | hq; exact n1; exact t1 q hq
                · rcases List.mem_cons.mp hq with rfl | hq; exact n2; exact t2 q hq
                · rcases List.mem_cons.mp hq with rfl | hq; exact nq; exact tq q hq
          | somePreprocessed rd =>
            cases pr with
            | nil => simp [queryLoop] at h
            | cons rp rprest =>
              simp only [queryLoop, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h
              by_cases hp : (peelStepSibs stepSibs).ok = 0
              · simp [hp] at h
              · simp only [hp, ↓reduceIte] at h
                by_cases hq : (verifyOneQuery idxb r1 r2 rq rp (peelStepSibs stepSibs).qSibs
                    arities initBuckets heightInfos colWs s1 s2 qO (.somePreprocessed rd) pis lds
                    zeta lb lg lf mla betas fp pin z0).ok = 0
                · simp [hq] at h
                · have hq1 := (verifyOneQuery_ok01 idxb r1 r2 rq rp (peelStepSibs stepSibs).qSibs
                    arities initBuckets heightInfos colWs s1 s2 qO (.somePreprocessed rd) pis lds
                    zeta lb lg lf mla betas fp pin z0).resolve_left hq
                  simp only [hq1, Nat.one_ne_zero, ↓reduceIte] at h
                  obtain ⟨n1, n2, nq, np⟩ := verifyOneQuery_rows_native hN hW hq1
                  obtain ⟨t1, t2, tq, tp⟩ := queryLoop_rows_native irest hN hW h
                  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun rd' hEq q hq => ?_⟩
                  · rcases List.mem_cons.mp hq with rfl | hq; exact n1; exact t1 q hq
                  · rcases List.mem_cons.mp hq with rfl | hq; exact n2; exact t2 q hq
                  · rcases List.mem_cons.mp hq with rfl | hq; exact nq; exact tq q hq
                  · rcases List.mem_cons.mp hq with rfl | hq
                    · exact np rd rfl
                    · exact tp rd rfl q hq

/-! ## `pcsFriVerifyF` mirror acceptance -/

theorem pcsFriVerifyF_one {fuel : Nat} {pzi : ByteList} {s1 s2 q : OpenedRound}
    {po : PreprocessedOpt} {opening : FriProof} {s1c s2c qc pc : DigestBytesList}
    {pis : OptIdxList} {lds : NatList} {zeta z0 : ExtGl} {lb nq cpb qpb pin : Nat}
    {colRes openRes betaRes : SampleExtNOut} {qpwRes : PowCheckOut} {indices : BitListList}
    {boS1 boS2 boQ : BatchMultiOpening} {io3 : BatchMultiOpeningList} {prows : U64List3}
    {qLoop : QueryLoopOut}
    (hcolD : colRes = sampleExtNF fuel ⟨byteListAppend pzi (pcsObs s1 s2 q po), .nil⟩
      (tensorNumChallenges (pcsMaxW s1 s2 q po)))
    (hopenD : openRes = sampleExtNF fuel colRes.state
      (tensorNumChallenges (pcsMaxOpen lds lb po pis pin)))
    (hbetaD : betaRes = pcsBetasF fuel openRes.state.input opening.commitPhaseCommits
      opening.commitPowWitnesses cpb)
    (hqpwD : qpwRes = pcsCheckWitness (obsLogArities (byteListAppend betaRes.state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseOpenings) opening.queryPowWitness qpb)
    (hidxD : indices = sampleQueryIndices qpwRes.state nq
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)))
    (h1 : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits)
    (h2 : batchOpeningListLen opening.inputOpenings = 3 + prepCnt po)
    (h3 : commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits)
    (h4 : extGlListLen opening.finalPoly = 1)
    (hk : tensorNumChallenges (pcsMaxW s1 s2 q po) + tensorNumChallenges (pcsMaxOpen lds lb po pis pin) < 33)
    (hcol : colRes.ok = 1) (hopen : openRes.ok = 1) (hbeta : betaRes.ok = 1) (hqpw : qpwRes.ok = 1)
    (hg : sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) < 33)
    (hfit : heightsFit lds lb (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hio : opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)))
    (hm1 : mmcsVerifyMulti s1c boS1.openedValues (heightsAll lds lb) indices boS1.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hm2 : mmcsVerifyMulti s2c boS2.openedValues (heightsAll lds lb) indices boS2.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hm3 : mmcsVerifyMulti qc boQ.openedValues (heightsAll lds lb) indices boQ.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hprep : PrepRows po io3 prows fun boP =>
          mmcsVerifyMulti pc boP.openedValues (heightsPrep lds lb pis)
            (dropIndexBits indices
              (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) -
                heightsMax (heightsPrep lds lb pis)))
            boP.openingProof (heightsMax (heightsPrep lds lb pis)) = 1)
    (hqlD : qLoop = queryLoop indices boS1.openedValues boS2.openedValues boQ.openedValues prows
      (extractStepSibs opening.commitPhaseOpenings) (extractStepArities opening.commitPhaseOpenings)
      (buildInitBuckets (collectHeightsDesc lds lb .nil)
        (tensorWeights openRes.vals (pcsMaxOpen lds lb po pis pin)))
      (buildHeightInfos (collectHeightsDesc lds lb .nil) lb zeta)
      (tensorWeights colRes.vals (pcsMaxW s1 s2 q po)) s1 s2 q po pis lds zeta lb
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) (lb + 0) 1
      betaRes.vals opening.finalPoly pin z0)
    (hql : qLoop.ok = 1)
    (hvc : verifyCommitMulti opening.commitPhaseOpenings opening.commitPhaseCommits qLoop.allRows
      indices (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) 1 = 1) :
    pcsFriVerifyF fuel pzi s1 s2 q po opening s1c s2c qc pc pis lds zeta lb 0 1 nq cpb qpb pin z0 = 1 := by
  subst hcolD hopenD hbetaD hqpwD hidxD hqlD
  have hg' : ¬ (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) ≥ 33) := by
    omega
  have hk' : ¬ (tensorNumChallenges (pcsMaxW s1 s2 q po) + tensorNumChallenges (pcsMaxOpen lds lb po pis pin) ≥ 33) := by
    omega
  have hcpo : commitStepListLen opening.commitPhaseOpenings =
      merkleCapListLen opening.commitPhaseCommits := h3
  unfold pcsFriVerifyF pcsFriTail
  simp only [pcsObs, pcsMaxW, pcsMaxOpen] at hk' hcol hopen hbeta hqpw hm1 hm2 hm3 hprep hql hvc
  cases po with
  | noPreprocessed =>
    obtain ⟨rfl, rfl⟩ : io3 = .nil ∧ prows = .nil := hprep
    rw [hio] at h2
    simp only [h1, h2, hcpo, h4, pow2NatExact, prepCnt, hk', hcol, hopen, hbeta, hqpw, hg', hfit, hio,
      hm1, hm2, hm3, hql, hvc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Nat.one_ne_zero, beq_iff_eq]
  | somePreprocessed rd =>
    simp only [PrepRows] at hprep
    obtain ⟨boP, rfl, rfl, hmp⟩ := hprep
    rw [hio] at h2
    simp only [h1, h2, hcpo, h4, pow2NatExact, prepCnt, hk', hcol, hopen, hbeta, hqpw, hg', hfit, hio,
      hm1, hm2, hm3, hmp, hql, hvc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Nat.one_ne_zero, beq_iff_eq]

private theorem len_obsOnes : ∀ (inp : ByteList) (cs : MerkleCapList),
    byteListLen (obsOnes inp cs) = byteListLen inp + 8 * cs.toL.length
  | inp, .nil => by simp [obsOnes, MerkleCapList.toL]
  | inp, .cons _ rest => by
    simp only [obsOnes, MerkleCapList.toL, List.length_cons, len_obsOnes, snocU64,
      CompressWrapSpec.byteListLen_append, CompressWrapSpec.byteListLen_u64BytesOnto, byteListLen]
    omega

private theorem len_extRowOnto_singleton (e : ExtGl) :
    byteListLen (extRowOnto (.cons e .nil) .nil) = 24 := by
  simp [extRowOnto, byteListLen]

/-! ## Lenient `Pcs::pcs_fri_verify` -/

local macro "sub%" hcl:ident : term =>
  `(fun c hc => by rw [$hcl:ident]; simp [hc])

set_option maxRecDepth 4000 in
/-- **Lenient, self-contained refinement of `Pcs::pcs_fri_verify`**: no `PcsSamplesOk` and no
`PcsRowsNative` hypotheses; only `SampleBound fuel cs`, `numCircuits < 2 ^ 28`, and
`byteListLen inp0 < 2 ^ 60`. -/
theorem pcs_fri_verify_refinesF {fuel : Nat}
    {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta z0 : ExtGl}
    {numCircuits logBlowup numQueries commitPowBits queryPowBits pinning : Nat}
    {mainPins fixedPins : ExtGlListList}
    {vin vs1 vs2 vq vpo vop vs1c vs2c vqc vpc vpi vld vmp vfp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hin : RepBytes h postZetaInput vin) (hs1 : RepRound h stage1 vs1)
    (hs2 : RepRound h stage2 vs2) (hq : RepRound h qOpened vq) (hpo : RepPrep h prepOpt vpo)
    (hop : RepFriProof h opening vop) (hs1c : RepMerkleCap h s1c vs1c)
    (hs2c : RepMerkleCap h s2c vs2c) (hqc : RepMerkleCap h qc vqc)
    (hpc : RepMerkleCap h prepCommit vpc) (hpi : RepOptIdxList h prepIndices vpi)
    (hld : RepU8List h logDegrees vld) (hzeta : ExtOk zeta) (hz0 : ExtOk z0)
    (hmp : RepExtListList h mainPins vmp) (hfp : RepExtListList h fixedPins vfp)
    (hnc : numCircuits = natListLen logDegrees) (hnc28 : numCircuits < 2 ^ 28)
    (hlb : logBlowup < 2 ^ 32) (hnq : Canon numQueries)
    (hcb : commitPowBits ≤ 32) (hqb : queryPowBits ≤ 32) (hpin : Canon pinning)
    (wf : PcsWf (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening logDegrees)
    (hobs : byteListLen (byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins)
      stage2 qOpened (pinPrep pinning prepOpt fixedPins))) < 2 ^ 60)
    (hb : FieldArgsBounded cs callBound) (hsamp : SampleBound fuel cs)
    (ob : ObsFn W "Pcs::pcs_fri_verify"
      [vin, vs1, vs2, vq, vpo, vop, vs1c, vs2c, vqc, vpc, vpi, vld, extV zeta, natV numCircuits,
        natV logBlowup, natV numQueries, natV commitPowBits, natV queryPowBits, natV pinning,
        extV z0, vmp, vfp] h r h' cs) :
    Heap.Extends h h' ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      (r = .field 1 →
        pcsFriVerifyF fuel postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
          zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1) := by
  have extAll := ob.heap_extends
  let L := pcsEntryLeaves
  obtain ⟨x_cpc, x_pw, x_io, x_cpo, x_fp, x_qpw, m1, cs1, s1v, pov, vlc, m2, cs2, vz1, m3, cs3,
    vsub1, vlpw, m4, cs4, vlio, v3pc, m5, cs5, m6, vpc', cs6, vz2, m7, cs7, vsub2, vlcpo, m8, cs8,
    vfe, vfpn, vobs, m9, cs9, vro2, m10, cs10, vro1, m11, cs11, vpro, m12, cs12, m13, vin0, m14,
    cs14, vhs, m15, cs15, m16, vw0, m17, cs17, vw1, m18, cs18, vw2, m19, cs19, vw, m20, cs20, vmo,
    m21, cs21, vk1, m22, cs22, vk2, m23, cs23, vklt, m23b, cs23b, vksum, m24, cs24, m25, vcol, vin1, vout1, m26, cs26,
    vopen, vin2, vout2, vcw, m27, cs27, vow, m28, cs28, m29, cs29, vbetas, vin3, vin4, m30, cs30,
    verow, m31, cs31, m32, vola, m33, cs33, m34, cs34, vin5, vout5, vgmax, vlt, m35, cs35, vhf,
    m36, cs36, vidx, m37, cs37, io1, io2, io3, s1rows, s1proof, s2rows, s2proof, qrows, qproof,
    vhall, m38, cs38, vm1, m39, cs39, vm2, m40, cs40, vm3, m41, cs41, vprows, m42, cs42, vib, m43,
    cs43, vhi, m44, cs44, vss, m45, cs45, vfri, m46, cs46, cs47,
    hopeq, seg1, evLenC, evLenPw, opS1, evZ1, hz1, evLenIo, evPC, opA3, hio3, evLenCpo, opS2, evZ2,
    hz2, ldfp, ldfpn, rfl, evPO, evRO1, evRO2, evRO3, evCat, rfl, evCH, evW0, evW1, evW2, seg2,
    evMO, evK1, evK2, opK, evKLt, hkLt1, rfl, evS1, evS2, evTW1, evTW2, evB, rfl, evER, evCat2, evOLA, evPW, opG,
    evLt, hlt1, evHF, hhf1, evSQ, ldio, ldio1, ldio2, evHA, evM1, hm1, evM2, hm2, evM3, hm3, seg3,
    evIB, evHI, evES, evQL, evVC, hcl⟩ := MultiStarkSource.Aggregate.Obs.«Pcs::pcs_fri_verify».obs ob
  have bnd : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → FieldArgsBounded l callBound :=
    fun s => hb.mono s
  obtain ⟨a1, a2, a3, a4, a5, hopv, hcpcR, hpwR, hioR, hcpoR, hfpR, hqpwOk⟩ := hop
  rw [hopv] at hopeq
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hopeq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hopeq
  obtain ⟨wfS1, wfS2, wfQ, wfP, wfF, wfL⟩ := wf
  obtain ⟨wfC, wfW, wfIO, wfSt, wfFP, -⟩ := wfF
  have key : Heap.Extends h m1 ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      RepRound m1 (pinStage1 pinning stage1 mainPins) s1v ∧
      RepPrep m1 (pinPrep pinning prepOpt fixedPins) pov := by
    rcases seg1 with ⟨hp0, hres, rfl, rfl⟩ |
      ⟨v, m, cs', hp0, hp1, hpov, lfp, hres, evap, rfl, rfl⟩ |
      ⟨rd, v1, m1', cs1', v2, m2', cs2', hp0, hp1, hne, hpov, evap1, hres, evap2, rfl, rfl⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have : pinning = 0 := natCast_inj hpin (by simp [Canon, p]) (by simpa using Value.field.inj hp0)
      subst this
      exact ⟨Heap.Extends.refl _, .inl rfl, by simp, by simpa [pinStage1] using hs1,
        by simpa [pinPrep] using hpo⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have : pinning = 1 := natCast_inj hpin (by simp [Canon, p]) (by simpa using Value.field.inj hp1)
      subst this
      cases prepOpt with
      | somePreprocessed rd =>
        obtain ⟨q', hq', -⟩ := hpo
        rw [hq'] at hpov; simp at hpov
      | noPreprocessed =>
        rcases extListList_inv hfp lfp with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        swap; · simp at he
        obtain ⟨ext1, hok, hrep⟩ := L.appendPinRows hs1 hmp evap (bnd (sub% hcl))
        refine ⟨ext1, .inr rfl, fun _ => ⟨hok, rfl⟩, by simpa [pinStage1] using hrep, ?_⟩
        simpa [pinPrep, RepPrepOpt] using hpov
    · have : pinning = 1 := natCast_inj hpin (by simp [Canon, p]) (by simpa using Value.field.inj hp1)
      subst this
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      cases prepOpt with
      | noPreprocessed => exact absurd hpo (hne [] rfl)
      | somePreprocessed rr =>
        obtain ⟨q', hq', hrr⟩ := hpo
        rw [hq'] at hpov
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpov
        subst hpov
        obtain ⟨ext1, hok1, hrep1⟩ := L.appendPinRows hrr hfp evap1 (bnd (sub% hcl))
        obtain ⟨ext2, hok2, hrep2⟩ := L.appendPinRows (repRound_mono ext1 hs1)
          (repExtListList_mono ext1 hmp) evap2 (bnd (sub% hcl))
        refine ⟨ext1.trans ext2, .inr rfl, fun _ => ⟨hok2, hok1⟩,
          by simpa [pinStage1] using hrep2, ?_⟩
        simp only [pinPrep, ↓reduceIte]
        exact ⟨_, rfl, repRound_mono ext2 hrep1⟩
  obtain ⟨ext1, hpin01, hfit, hS1, hPO⟩ := key
  refine ⟨extAll, hpin01, hfit, ?_⟩
  intro hr1
  have hcpLt := wfC.1; rw [capsL_eq] at hcpLt
  have hpwLt := wfW.1
  have hioLt := wfIO.1; rw [openingsL_eq] at hioLt
  have hstLt := wfSt.1; rw [stepsL_eq] at hstLt
  have hldLt := wfL.1
  have hldR : RepU8List h logDegrees vld := hld
  obtain ⟨rfl, rfl⟩ := length_at (listTy digestPTy) (by decide +kernel) evLenC
    (repMerkleCapList_mono ext1 hcpcR)
  obtain ⟨rfl, rfl⟩ := length_at (.array .field 8) (by decide +kernel) evLenPw
    (repU64List_mono ext1 hpwR)
  obtain rfl := sub_eval opS1
  subst hz1
  obtain ⟨hz1', rfl⟩ := isZero_one evZ1
  have hpwEq := len_eq hpwLt hcpLt hz1'
  obtain ⟨rfl, rfl⟩ := length_at (.named "ProofDeserialize::BatchMultiOpening" [])
    (by decide +kernel) evLenIo (repBatchOpeningList_mono ext1 hioR)
  obtain ⟨rfl, rfl⟩ := prep_count_refines hPO evPC
  obtain rfl := add_eval opA3
  have hioEq : opening.inputOpenings.toL.length = 3 + prepCnt (pinPrep pinning prepOpt fixedPins) := by
    have hcl3 : prepCnt (pinPrep pinning prepOpt fixedPins) ≤ 1 := by unfold prepCnt; split <;> omega
    have hc : Canon (3 + prepCnt (pinPrep pinning prepOpt fixedPins)) := by
      unfold Canon p; show _ < 18446744069414584321; omega
    apply natCast_inj (lt_trans hioLt countBound_lt_p) hc
    have := Value.field.inj hio3; rw [this]; push_cast; rfl
  obtain ⟨rfl, rfl⟩ := length_at (.named "ProofDeserialize::CommitPhaseMultiStep" [])
    (by decide +kernel) evLenCpo (repCommitStepList_mono ext1 hcpoR)
  obtain rfl := sub_eval opS2
  subst hz2
  obtain ⟨hz2', rfl⟩ := isZero_one evZ2
  have hcpoEq := len_eq hstLt hcpLt hz2'
  rcases extList_inv (repExtList_mono ext1 hfpR) ldfp with ⟨-, he⟩ |
    ⟨fe, fs, q1, hfpEq, he, hfe, hfs⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hfs ldfpn with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
  swap; · simp at he
  -- Opened values onto transcript
  have e13 : Heap.Extends h (m7 ++ [.construct
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []]) :=
    ext1.trans (Heap.Extends.snoc _ _)
  obtain ⟨x12, hpro⟩ := L.prepOnto (repPrep_mono (Heap.Extends.snoc _ _) hPO) (bytes_nil m7) evPO
    (bnd (sub% hcl))
  obtain ⟨x11, hro1⟩ := L.roundOnto (repRound_mono (e13.trans x12) hq) hpro evRO1 (bnd (sub% hcl))
  obtain ⟨x10, hro2⟩ := L.roundOnto (repRound_mono ((e13.trans x12).trans x11) hs2) hro1 evRO2
    (bnd (sub% hcl))
  obtain ⟨x9, hro3⟩ := L.roundOnto
    (repRound_mono (((Heap.Extends.snoc _ _).trans x12).trans (x11.trans x10)) hS1) hro2 evRO3
    (bnd (sub% hcl))
  have e9 : Heap.Extends h m9 := (((e13.trans x12).trans x11).trans x10).trans x9
  obtain ⟨x14, hin0⟩ := concat_bytes evCat (RepBytes.mono e9 hin) hro3
  have e14 := e9.trans x14
  obtain ⟨x15, hhs⟩ := collect_heights_desc_obs logBlowup hlb logDegrees
    (repU8List_mono (e14.trans (Heap.Extends.snoc _ _)) hldR) (natList_store_nil m14) evCH
  have e15 := (e14.trans (Heap.Extends.snoc _ _)).trans x15
  have e0 : (.field 0 : SourceValue F) = natV 0 := by simp [natV]
  rw [e0] at evW0 evMO
  have rows (r' : OpenedRound) (hw : ProofDes.OpenedRoundWf ProofDes.countBound r') :
      ∀ mat ∈ r'.toL, ∀ row ∈ mat.toL, extGlListLen row < p :=
    fun mat hm row hr => lt_trans (rows_lt hw mat hm row hr) countBound_lt_p
  have y7 : Heap.Extends m7 m9 := (((Heap.Extends.snoc _ _).trans x12).trans x11).trans x10 |>.trans x9
  have y9 : Heap.Extends m9 m15 := x14.trans ((Heap.Extends.snoc _ _).trans x15)
  obtain ⟨rfl, rfl, hw0⟩ := L.roundMaxWidth (repRound_mono (y7.trans y9) hS1)
    (by norm_num) (rows _ wfS1) evW0 (bnd (sub% hcl))
  obtain ⟨rfl, rfl, hw1⟩ := L.roundMaxWidth (repRound_mono e15 hs2) hw0 (rows _ wfS2) evW1
    (bnd (sub% hcl))
  obtain ⟨rfl, rfl, hw2⟩ := L.roundMaxWidth (repRound_mono e15 hq) hw1 (rows _ wfQ) evW2
    (bnd (sub% hcl))
  have hW : vw = natV (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) ∧
      pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins) < 2 ^ 32 ∧ m20 = m19 := by
    rcases prep_shape (repPrep_mono (y7.trans y9) hPO) with ⟨hP, hv⟩ | ⟨rd, a, hP, hv, hrd⟩
    · rw [hP]
      rcases seg2 with ⟨-, rfl, rfl, -⟩ | ⟨pr, cs', hne, hpo2, -, -⟩
      · exact ⟨rfl, hw2, rfl⟩
      · rw [hv] at hpo2; simp at hpo2
    · rw [hP] at wfP; rw [hP]
      rcases seg2 with ⟨hpo2, -, -, -⟩ | ⟨pr, cs', hne, hpo2, evw, hcs2⟩
      · rw [hv] at hpo2; simp at hpo2
      · rw [hv] at hpo2
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpo2
        subst hpo2
        obtain ⟨rfl, rfl, hw3⟩ := L.roundMaxWidth hrd hw2 (rows _ wfP) evw
          (bnd (fun c hc => by rw [hcl]; simp [hcs2, hc]))
        exact ⟨rfl, hw3, rfl⟩
  obtain ⟨rfl, hWlt, rfl⟩ := hW
  have hldLen : natListLen logDegrees < 2 ^ 56 := by rw [natListLen_toL]; exact hldLt
  obtain ⟨rfl, rfl, hmoLt⟩ := L.maxOpenings hhs hlb (repU8List_mono e15 hldR)
    (repPrep_mono (y7.trans y9) hPO) (repOptIdxList_mono e15 hpi)
    hpin01 (by norm_num) hldLen evMO (bnd (sub% hcl))
  obtain ⟨rfl, rfl⟩ := tensor_num_challenges_refines (canon_of_lt32 hWlt) evK1
  obtain ⟨rfl, rfl⟩ := tensor_num_challenges_refines (canon_of_lt32 hmoLt) evK2
  obtain rfl := add_eval opK
  subst hkLt1
  have hk33C : Canon (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) +
      tensorNumChallenges (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
        logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0)) := by
    have h1 := tncFuel_le 32 (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) 1 0
    have h2 := tncFuel_le 32 (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
      logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0) 1 0
    unfold Canon p tensorNumChallenges; show _ < 18446744069414584321; omega
  have hkSumN : (.field (((tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) : Nat) : F) +
      ((tensorNumChallenges (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
        logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0) : Nat) : F)) :
      SourceValue F) = natV (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) +
      tensorNumChallenges (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
        logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0)) := by simp [natV]
  rw [hkSumN, show (.field 33 : SourceValue F) = natV 33 by simp [natV]] at evKLt
  obtain ⟨hk33, -, -, hm23b⟩ := lt_one hk33C
    (by unfold Canon p; show 33 < 18446744069414584321; omega) evKLt
  subst m23b
  -- Extract folding height bound < 33 BEFORE pcsCheckWitness (independent of evPW)
  obtain rfl := add_eval opG
  subst hlt1
  have h33 : (.field 33 : SourceValue F) = natV 33 := by simp [natV]
  have hgN : (.field (((opening.commitPhaseCommits.toL.length : Nat) : F) + (logBlowup : F)) :
      SourceValue F) = natV (opening.commitPhaseCommits.toL.length + logBlowup) := by simp [natV]
  rw [h33, hgN] at evLt
  rw [hgN] at evHF evSQ evM1 evM2 evM3 seg3 evQL evVC
  have hgC : Canon (opening.commitPhaseCommits.toL.length + logBlowup) := by
    unfold Canon p; show _ < 18446744069414584321
    have := lt_trans hcpLt (show ProofDes.countBound < 2 ^ 57 by decide)
    omega
  obtain ⟨hg33, -, -, hm35⟩ := lt_one hgC
    (by unfold Canon p; show 33 < 18446744069414584321; omega) evLt
  -- Lenient challenges via SampleBound
  obtain ⟨x24, hcolOk, hl60_1, hout1, vl, vi', vo', heq1, hcolR, hin1R, hout1R⟩ :=
    sample_ext_n_obsF (st := ⟨byteListAppend postZetaInput
        (pcsObs (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins)), .nil⟩) _
      (RepBytes.mono (((Heap.Extends.snoc _ _).trans x15).trans (Heap.Extends.snoc _ _)) hin0)
      (bytes_nil m23) hobs (.inl rfl) (tnc_canon _) (hsamp.mono (sub% hcl)) evS1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq1
  obtain ⟨rfl, rfl, rfl⟩ := heq1
  obtain ⟨x26, hopenOk, hl60_2, -, vl, vi', vo', heq2, hopenR, hin2R, hout2R⟩ :=
    sample_ext_n_obsF _ hin1R hout1R hl60_1 hout1 (tnc_canon _) (hsamp.mono (sub% hcl)) evS2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq2
  obtain ⟨rfl, rfl, rfl⟩ := heq2
  obtain ⟨x27, hcwR⟩ := L.tensorWeights (repExtList_mono x26 hcolR) hWlt evTW1 (bnd (sub% hcl))
  obtain ⟨x28, hlowR⟩ := L.tensorWeights (repExtList_mono x27 hopenR) hmoLt evTW2 (bnd (sub% hcl))
  have e28 : Heap.Extends h m28 :=
    (((e14.trans ((Heap.Extends.snoc _ _).trans x15)).trans (Heap.Extends.snoc _ _)).trans
      (x24.trans x26)).trans (x27.trans x28)
  have hlenW : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits := by
    rw [u64ListLen_toL, merkleCapListLen_toL, hpwEq]
  obtain ⟨x29, hbOk, hl60_3, vb, vi3, heq3, hbetR, hin3R⟩ := pcs_betas_obsF _
    (RepBytes.mono (x27.trans x28) hin2R) (repMerkleCapList_mono e28 hcpcR)
    (repU64List_mono e28 hpwR) hcb hlenW hl60_2 (hsamp.mono (sub% hcl)) evB
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq3
  obtain ⟨rfl, rfl⟩ := heq3
  have e29 := e28.trans x29
  obtain ⟨x31, hrowR⟩ := L.extRowOnto
    (repExtList_mono (e29.trans (Heap.Extends.snoc _ _)) hfpR) (bytes_nil m29) evER (bnd (sub% hcl))
  obtain ⟨x30, hin4R⟩ := concat_bytes evCat2
    (RepBytes.mono ((Heap.Extends.snoc _ _).trans x31) hin3R) hrowR
  have e30 := ((e29.trans (Heap.Extends.snoc _ _)).trans x31).trans x30
  obtain ⟨x33, holaR⟩ := L.obsLogArities hin4R (repMerkleCapList_mono e30 hcpcR) evOLA
    (bnd (sub% hcl))
  obtain ⟨x34, hqOk, vi5, vo5, heq4, hin5R, hout5R, hlen5⟩ := L.pcsCheckWitness holaR hqpwOk hqb
    (by rw [len_obsOnes, CompressWrapSpec.byteListLen_append, hfpEq, len_extRowOnto_singleton]; omega)
    evPW (bnd (sub% hcl))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq4
  obtain ⟨rfl, rfl⟩ := heq4
  have e34 := (e30.trans x33).trans x34
  subst hm35
  rw [hnc] at evHF
  obtain ⟨rfl, rfl⟩ := heights_fit_obs logBlowup _ hlb (by omega) logDegrees
    (repU8List_mono e34 hldR) (lt_trans (by rw [natListLen_toL]; exact hldLt) countBound_lt_p) evHF
  have hfit1 : heightsFit logDegrees logBlowup
      (opening.commitPhaseCommits.toL.length + logBlowup) = 1 := by
    have hle := heightsFit_le logDegrees logBlowup (opening.commitPhaseCommits.toL.length + logBlowup)
    exact natCast_inj (by unfold Canon p; show _ < 18446744069414584321; omega)
      (by unfold Canon p; show 1 < 18446744069414584321; omega)
      (by simpa using Value.field.inj hhf1)
  obtain ⟨x37, hidxR⟩ := L.sampleQueryIndices hin5R hout5R hlen5 hnq (by omega) evSQ
    (bnd (sub% hcl))
  have e37 := e34.trans x37
  obtain ⟨bo1, io1', hioE, hbo1, hio1R⟩ := batchOpenings_cons (repBatchOpeningList_mono e37 hioR) ldio
  obtain ⟨bo2, io2', rfl, hbo2, hio2R⟩ := batchOpenings_cons hio1R ldio1
  obtain ⟨bo3, io3', rfl, hbo3, hio3R⟩ := batchOpenings_cons hio2R ldio2
  obtain ⟨hr1R, hp1R⟩ := batchOpening_mk hbo1
  obtain ⟨hr2R, hp2R⟩ := batchOpening_mk hbo2
  obtain ⟨hr3R, hp3R⟩ := batchOpening_mk hbo3
  have hg32 : opening.commitPhaseCommits.toL.length + logBlowup ≤ 32 := by omega
  have hioWf : ∀ bo ∈ opening.inputOpenings.toL, ProofDes.BatchOpeningWf ProofDes.countBound bo :=
    fun bo hbo => wfIO.2 bo (by rw [openingsL_eq]; exact hbo)
  have hmem1 : bo1 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  have hmem2 : bo2 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  have hmem3 : bo3 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  obtain ⟨x38, hallR⟩ := heights_all_obs logBlowup hlb logDegrees (repU8List_mono e37 hldR) evHA
  have x39 : Heap.Extends m38 m39 := evM1.heap_extends
  have x40 : Heap.Extends m39 m40 := evM2.heap_extends
  have x41 : Heap.Extends m40 m41 := evM3.heap_extends
  have e41 : Heap.Extends h m41 := (((e37.trans x38).trans x39).trans x40).trans x41
  have x3741 : Heap.Extends m37 m41 := ((x38.trans x39).trans x40).trans x41
  have hfitAll := heightsFit_one logDegrees logBlowup _ hfit1
  -- Extract prowsV from seg3 BEFORE calling mmcs_verify_multi_pcs
  let indices := sampleQueryIndices
    (pcsCheckWitness (obsOnes (byteListAppend (pcsBetasF fuel (sampleExtNF fuel (sampleExtNF fuel
      ⟨byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins)), .nil⟩
      (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins)))).state
      (tensorNumChallenges (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
        logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0))).state.input
      opening.commitPhaseCommits opening.commitPowWitnesses commitPowBits).state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseCommits)
      opening.queryPowWitness queryPowBits).state
    numQueries (opening.commitPhaseCommits.toL.length + logBlowup)
  have hprepPre : ∃ prowsV : U64List3, RepU64List3 m42 prowsV vprows ∧ Heap.Extends m41 m42 ∧
      ((∀ rd, pinPrep pinning prepOpt fixedPins = .somePreprocessed rd →
          ∀ q ∈ prowsV.toL, Refine.Mmcs.LeafNative q) →
        PrepRows (pinPrep pinning prepOpt fixedPins) io3' prowsV (fun boP =>
          mmcsVerifyMulti prepCommit boP.openedValues (heightsPrep logDegrees logBlowup prepIndices)
            (dropIndexBits indices
              (opening.commitPhaseCommits.toL.length + logBlowup -
                heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
            boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices)) = 1)) := by
    rcases seg3 with ⟨hpo3, ld3, rfl, rfl, -⟩ |
      ⟨rd, io4, pr, pproof, vhp, ma, csa, vhm, mb, csb, vpidx, mc, csc, vsub, vmm, md, csd, hne,
        hpo3, ld3, ld4, evhp, evhm, opP, evdrop, evmm, hmm, rfl, rfl, hcs3⟩
    · refine ⟨.nil, u64List3_store_nil m41, Heap.Extends.snoc _ _, fun _ => ?_⟩
      rcases prep_shape hPO with ⟨hP, -⟩ | ⟨rd, a, -, hv, -⟩
      · rw [hP]
        exact ⟨batchOpenings_nil (repBatchOpeningList_mono x3741 hio3R) ld3, rfl⟩
      · rw [hv] at hpo3; simp at hpo3
    · rcases prep_shape hPO with ⟨-, hv⟩ | ⟨rd', a, hP, -, -⟩
      · exact absurd hv (hne [] rfl)
      · obtain ⟨boP, io4', rfl, hboP, hio4R⟩ := batchOpenings_cons (repBatchOpeningList_mono x3741 hio3R) ld3
        have := batchOpenings_nil hio4R ld4
        subst this
        obtain ⟨hrPR, hpPR⟩ := batchOpening_mk hboP
        obtain ⟨xa, hphR⟩ := heights_prep_obs logBlowup hlb logDegrees (repU8List_mono e41 hldR)
          (repOptIdxList_mono e41 hpi) evhp
        obtain ⟨rfl, hmC, rfl⟩ := heights_max_obs _ hphR evhm
        have hmle : heightsMax (heightsPrep logDegrees logBlowup prepIndices) ≤
            opening.commitPhaseCommits.toL.length + logBlowup := by
          apply heightsMax_le; intro x hx
          obtain ⟨ld, hld', rfl⟩ := mem_heightsPrep _ _ _ x hx
          exact hfitAll ld hld'
        obtain rfl := sub_eval opP
        have hsubN : (.field (((opening.commitPhaseCommits.toL.length + logBlowup : Nat) : F) -
            ((heightsMax (heightsPrep logDegrees logBlowup prepIndices) : Nat) : F)) : SourceValue F) =
            natV (opening.commitPhaseCommits.toL.length + logBlowup -
              heightsMax (heightsPrep logDegrees logBlowup prepIndices)) := by
          simp only [natV, Nat.cast_sub hmle]
        rw [hsubN] at evdrop
        obtain ⟨xc, hdropR⟩ := L.dropIndexBits (repBitListList_mono (x3741.trans xa) hidxR)
          (by unfold Canon p at hgC ⊢; omega) evdrop (bnd (fun c hc => by rw [hcl]; simp [hcs3, hc]))
        have xd : Heap.Extends mc m42 := evmm.heap_extends
        refine ⟨boP.openedValues, repU64List3_mono ((xa.trans xc).trans xd) hrPR,
          (xa.trans xc).trans xd, fun hnatP => ?_⟩
        have hmemP : boP ∈ opening.inputOpenings.toL := by
          rw [hioE]; simp [BatchMultiOpeningList.toL]
        obtain ⟨-, hmmP⟩ := mmcs_verify_multi_pcs (repMerkleCap_mono ((e41.trans xa).trans xc) hpc)
          (repU64List3_mono (xa.trans xc) hrPR) (repNatList_mono xc hphR) hdropR
          (repMerkleCap_mono (xa.trans xc) hpPR) hmC
          (leavesOk_of hg32 (dropIndexBits_shape _ _ _ (sampleQueryIndices_shape numQueries _ _))
            (hnatP rd' hP))
          ⟨(batchOpening_lens (hioWf boP hmemP)).1,
            by rw [dropIndexBits_len, sampleQueryIndices_len]; exact hnq,
            (batchOpening_lens (hioWf boP hmemP)).2⟩ evmm
        rw [hP]
        exact ⟨boP, rfl, rfl, hmmP hmm⟩
  obtain ⟨prowsV, hprowsR, x42, hprepFn⟩ := hprepPre
  have e42 := e41.trans x42
  have y29 : Heap.Extends m29 m42 := (Heap.Extends.snoc m29 _).trans x31 |>.trans x30
    |>.trans x33 |>.trans x34 |>.trans x37 |>.trans x3741 |>.trans x42
  have y28 : Heap.Extends m28 m42 := x29.trans y29
  have y15 : Heap.Extends m23 m42 := (Heap.Extends.snoc m23 _).trans x24 |>.trans x26 |>.trans x27
    |>.trans x28 |>.trans y28
  obtain ⟨x43, hibR⟩ := build_init_buckets_obs _ (repNatList_mono y15 hhs) (repExtList_mono y28 hlowR)
    evIB
  have hhsB : ∀ x ∈ (collectHeightsDesc logDegrees logBlowup .nil).toL, logBlowup ≤ x ∧ x ≤ 32 := by
    intro x hx
    rcases mem_collectHeightsDesc _ _ _ x hx with h0 | ⟨ld, hld', rfl⟩
    · simp [NatList.toL] at h0
    · have := hfitAll ld hld'; omega
  obtain ⟨x44, hhiR⟩ := L.buildHeightInfos (repNatList_mono (y15.trans x43) hhs) hlb hzeta hhsB evHI
    (bnd (sub% hcl))
  obtain ⟨x45, hssR⟩ := L.extractStepSibs (repCommitStepList_mono ((e42.trans x43).trans x44) hcpoR)
    evES (bnd (sub% hcl))
  have y42 : Heap.Extends m42 m45 := (x43.trans x44).trans x45
  have y27 : Heap.Extends m27 m45 := (x28.trans y28).trans y42
  -- Evaluate queryLoop FIRST to derive LeafNative for all opened batches!
  have hbLen := pcsBetasF_len _ _ _ _ hbOk
  have hnR : commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits := by
    rw [commitStepListLen_toL, merkleCapListLen_toL, hcpoEq]
  obtain ⟨x46, hqlOk, hfriR⟩ := L.queryLoop (arities := onesList (commitStepListLen opening.commitPhaseOpenings))
    (repBitListList_mono (x3741.trans (x42.trans y42)) hidxR)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr1R)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr2R)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr3R)
    (repU64List3_mono y42 hprowsR) hssR (repBucketList_mono (x44.trans x45) hibR)
    (repHeightInfoList_mono x45 hhiR) (repExtList_mono y27 hcwR)
    (repRound_mono ((y7.trans y9).trans (y15.trans y42)) hS1)
    (repRound_mono (e42.trans y42) hs2) (repRound_mono (e42.trans y42) hq)
    (repPrep_mono ((y7.trans y9).trans (y15.trans y42)) hPO)
    (repOptIdxList_mono (e42.trans y42) hpi) (repU8List_mono (e42.trans y42) hldR) hzeta hlb hgC
    (repExtList_mono (y29.trans y42) hbetR) hfe hpin01 hz0
    (onesList_one _) (by rw [onesList_len, hbLen, hnR])
    (by rw [sibs_len, hbLen, hnR]) hg32 (by rw [hbLen, merkleCapListLen_toL]; omega)
    (bucketsDesc_buildInitBuckets _ _ _ (heightsDesc_collectHeightsDesc _ _ _ _ trivial hfitAll))
    evQL (bnd (sub% hcl))
  -- Derive LeafNative for bo1, bo2, bo3, prowsV from hqlOk!
  have hlds28 : logDegrees.toL.length < 2 ^ 28 := by
    rw [← natListLen_toL, ← hnc]; exact hnc28
  obtain ⟨hnat1, hnat2, hnat3, hnatP⟩ := queryLoop_rows_native _ hlds28 hWlt hqlOk
  -- Now run MMCS checks with the discharged LeafNative bounds!
  obtain ⟨-, hmm1⟩ := mmcs_verify_multi_pcs (repMerkleCap_mono (e37.trans x38) hs1c)
    (repU64List3_mono x38 hr1R) hallR (repBitListList_mono x38 hidxR) (repMerkleCap_mono x38 hp1R)
    hgC (leavesOk_of hg32 (sampleQueryIndices_shape numQueries _ _) hnat1)
    ⟨(batchOpening_lens (hioWf bo1 hmem1)).1, by rw [sampleQueryIndices_len]; exact hnq,
      (batchOpening_lens (hioWf bo1 hmem1)).2⟩ evM1
  obtain ⟨-, hmm2⟩ := mmcs_verify_multi_pcs (repMerkleCap_mono ((e37.trans x38).trans x39) hs2c)
    (repU64List3_mono (x38.trans x39) hr2R) (repNatList_mono x39 hallR)
    (repBitListList_mono (x38.trans x39) hidxR) (repMerkleCap_mono (x38.trans x39) hp2R)
    hgC (leavesOk_of hg32 (sampleQueryIndices_shape numQueries _ _) hnat2)
    ⟨(batchOpening_lens (hioWf bo2 hmem2)).1, by rw [sampleQueryIndices_len]; exact hnq,
      (batchOpening_lens (hioWf bo2 hmem2)).2⟩ evM2
  obtain ⟨-, hmm3⟩ := mmcs_verify_multi_pcs
    (repMerkleCap_mono (((e37.trans x38).trans x39).trans x40) hqc)
    (repU64List3_mono ((x38.trans x39).trans x40) hr3R) (repNatList_mono (x39.trans x40) hallR)
    (repBitListList_mono ((x38.trans x39).trans x40) hidxR)
    (repMerkleCap_mono ((x38.trans x39).trans x40) hp3R) hgC
    (leavesOk_of hg32 (sampleQueryIndices_shape numQueries _ _) hnat3)
    ⟨(batchOpening_lens (hioWf bo3 hmem3)).1, by rw [sampleQueryIndices_len]; exact hnq,
      (batchOpening_lens (hioWf bo3 hmem3)).2⟩ evM3
  have hprepM := hprepFn hnatP
  -- Commit phase openings
  have hstWf : ∀ st ∈ opening.commitPhaseOpenings.toL,
      ProofDes.CommitStepWf ProofDes.countBound st :=
    fun st hst => wfSt.2 st (by rw [stepsL_eq]; exact hst)
  obtain ⟨hvc, hAr⟩ := verify_commit_multi_ok _ (repCommitStepList_mono
      (((e42.trans x43).trans x44).trans (x45.trans x46)) hcpoR)
    (repMerkleCapList_mono (((e42.trans x43).trans x44).trans (x45.trans x46)) hcpcR) hfriR
    (repBitListList_mono ((x3741.trans (x42.trans y42)).trans x46) hidxR) hgC hcpoEq.symm
    (by omega) (fun st hst => (commitStep_lens (hstWf st hst)).1)
    (by rw [sampleQueryIndices_len]; exact hnq)
    (indicesShape_mono hg32 (sampleQueryIndices_shape numQueries _ _))
    (queryLoop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1
    (lt_of_le_of_lt (queryLoop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2
      (by rw [sampleQueryIndices_len]; exact hnq))
    (fun st hst => (commitStep_lens (hstWf st hst)).2) evVC
    (bnd (sub% hcl)) hr1
  have hOO : ∀ X, obsLogArities X opening.commitPhaseOpenings = obsOnes X opening.commitPhaseCommits :=
    fun X => obsLogArities_eq _ X _ hAr hnR
  have hG : sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + 0) =
      opening.commitPhaseCommits.toL.length + logBlowup := by
    simp only [sum_arities _ hAr, hnR, merkleCapListLen_toL, Nat.add_zero]
  have hArE := arities_eq_ones _ hAr
  rw [hioE] at hioEq
  refine pcsFriVerifyF_one (boS1 := bo1) (boS2 := bo2) (boQ := bo3) (io3 := io3') (prows := prowsV)
    rfl rfl rfl rfl rfl hlenW ?_ hnR ?_ hk33 hcolOk hopenOk hbOk ?_ ?_ ?_ hioE ?_ ?_ ?_ ?_ rfl ?_ ?_
  · rw [hioE, batchOpeningListLen_toL]
    simpa [BatchMultiOpeningList.toL] using hioEq
  · rw [hfpEq]; rfl
  · rw [hOO]; exact hqOk
  · rw [hG]; exact hg33
  · rw [hG]; exact hfit1
  · rw [hG, hOO]; exact hmm1 hm1
  · rw [hG, hOO]; exact hmm2 hm2
  · rw [hG, hOO]; exact hmm3 hm3
  · rw [hG, hOO]; exact hprepM
  · rw [hG, hOO, hArE]; simpa [hfpEq, pcsMaxOpen, pcsMaxW, pcsObs] using hqlOk
  · rw [hG, hOO, hArE]; simpa [hfpEq, pcsMaxOpen, pcsMaxW, pcsObs] using hvc

/-- info: 'Refine.Pcs.pcs_fri_verify_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcs_fri_verify_refinesF

end Refine.Pcs
