import IxCCAiur.Compression.Refine.Pcs.FriPow

/-! # The commit-phase challenges of `Pcs` against the mirror (`Refine.Pcs`)

`Pcs::pcs_betas(input, comms, witnesses, bits)` absorbs each commit-phase commitment, checks its
proof-of-work witness (`pcs_check_witness`) and samples the folding challenge `β` of the round
(`ch_sample_ext`, its three words read as field elements by `gl_val`), as the mirror's
`pcsBetas` does. The mirror's extension sampler gives up after a bounded number of rejected
words; `BetasSampleOk` (`Pcs/OpenSide.lean`) states that it does not, round by round. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open CompressWrapSpec (u64BytesToNat)
open Refine.Transcript (ChRep)

/-! ## Caps as the transcript's digest lists -/

theorem digestsL_toL : ∀ ds : DigestBytesList, ds.toL = Refine.ProofDes.digestsL ds
  | .nil => rfl
  | .cons d ds => by simp [DigestBytesList.toL, Refine.ProofDes.digestsL, digestsL_toL ds]

theorem digEnum_eq : digestPNodeEnum = Refine.StarkVerifier.digNodeEnum := by decide +kernel

theorem digList_conv {h : Heap F} :
    ∀ {xs : List DigestBytes} {v : SourceValue F},
      Aiur.Library.List.RepList digestPNodeEnum RepDigestP h xs v →
      Aiur.Library.List.RepList digestPNodeEnum Refine.StarkVerifier.RepDigestP h xs v
  | _, _, .nil cell => .nil cell
  | _, _, .cons cell ⟨a, hv, ha, hd⟩ rest => .cons cell ⟨hd, _, a, hv, ha⟩ (digList_conv rest)

theorem cap_conv {h : Heap F} {c : DigestBytesList} {v : SourceValue F} (r : RepMerkleCap h c v) :
    Refine.StarkVerifier.RepDigestList h c v := by
  unfold RepMerkleCap at r
  unfold Refine.StarkVerifier.RepDigestList
  rw [← digEnum_eq, ← digestsL_toL]
  exact digList_conv r

/-! ## Sampled words as field elements -/

theorem castF_glValBytes' (x : U64Bytes) : ((glValBytes x : Nat) : F) = (u64BytesToNat x : F) := by
  rw [CompressWrapSpec.glValBytes_eq_mod, glPrime_val, ZMod.natCast_mod]

theorem glValBytes_canon (x : U64Bytes) : Canon (glValBytes x) := by
  rw [canon_iff, CompressWrapSpec.glValBytes_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- An accepted extension sample's value has the coefficients `gl_val` reads off its words. -/
theorem chSampleExt_val {st : ChallengerState} (hok : (chSampleExt st).ok = 1) :
    (chSampleExt st).val = ExtGl.mk (glValBytes (chSampleExt st).r0)
      (glValBytes (chSampleExt st).r1) (glValBytes (chSampleExt st).r2) := by
  obtain ⟨k0, k1, k2, he⟩ := Refine.Transcript.chSampleExt_ok hok
  rw [he]
  simp only [chSampleGl] at k0 k1 k2 ⊢
  have v0 : ∀ fuel st', (chSampleGlFuel fuel st').ok = 1 →
      (chSampleGlFuel fuel st').val = glValBytes (chSampleGlFuel fuel st').raw := by
    intro fuel
    induction fuel with
    | zero => intro st' h; simp [chSampleGlFuel] at h
    | succ n ih =>
      intro st' h
      simp only [chSampleGlFuel] at h ⊢
      split
      · rfl
      · rename_i hne
        simp only [hne] at h
        exact ih _ h
  simp only [v0 _ _ k0, v0 _ _ k1, v0 _ _ k2]

/-! ## `Pcs::pcs_betas` -/

theorem pcs_betas_obs : ∀ (comms : MerkleCapList) {input : ByteList} {ws : U64List} {bits : Nat}
    {vi vc vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBytes h input vi → RepMerkleCapList h comms vc → RepU64List h ws vw → bits ≤ 32 →
    u64ListLen ws = merkleCapListLen comms → BetasSampleOk input comms ws bits →
    ObsFn W "Pcs::pcs_betas" [vi, vc, vw, natV bits] h r h' cs →
    Heap.Extends h h' ∧ (pcsBetas input comms ws bits).ok = 1 ∧
      ∃ vb vi', r = .tuple [vb, vi'] ∧ RepExtList h' (pcsBetas input comms ws bits).vals vb ∧
        RepBytes h' (pcsBetas input comms ws bits).state.input vi'
  | comms, input, ws, bits, vi, vc, vw, r, h, h', cs, hi, hc, hw, hb, hlen, hok, ev => by
    rcases MultiStarkSource.Aggregate.Obs.«Pcs::pcs_betas».obs ev with
      ⟨m1, ld, hr, hm1, hh, -⟩ |
      ⟨xc, xrest, xw, xwrest, m2, cs2, vsc, m1, cs1, xi1, xo1, m3, cs3, xb0, xb1, xb2, xi2, xo2,
        m4, cs4, xbs, xi3, m5, w0, w1, w2, m6, cs6, m7, cs7, m8, cs8, ldc, ldw, esc, ecw, ese,
        erec, hr, hm5, eg0, eg1, eg2, hh, -⟩
    · -- no commitment: no witness either
      rcases repList_load hc ld with ⟨hx, -⟩ | ⟨x, xs', hv, q, -, he, -, -⟩
      · cases comms with
        | nil =>
          cases ws with
          | nil =>
            subst hr hm1 hh
            refine ⟨Heap.Extends.snoc _ _, rfl, _, _, rfl, ?_, hi.mono (Heap.Extends.snoc _ _)⟩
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
      obtain ⟨hl1, hnext⟩ := hok
      -- absorb the commitment and check the witness
      obtain ⟨ext1, hsc⟩ := Refine.StarkVerifier.snoc_cap_refines (cap_conv hcap) hi esc
      obtain ⟨ext2, okw, vi1, vo1, hio, hsi, hso, hsl⟩ :=
        pcs_check_witness_obs hsc hwok hb hl1 ecw
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hio
      obtain ⟨rfl, rfl⟩ := hio
      obtain ⟨okb, hnext'⟩ := hnext okw
      -- sample β
      obtain ⟨ext3, hs0, hs1, hs2, i', o', hse, hch⟩ :=
        Refine.Transcript.ch_sample_ext_refines ⟨hsi, hso, hsl⟩ okb ese.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hse
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hse
      -- the remaining rounds
      obtain ⟨ext4, okr, vb, vi', hbr, hvals, hinp⟩ := pcs_betas_obs crest hch.1
        (repMerkleCapList_mono (ext1.trans (ext2.trans ext3)) hcrest)
        (repU64List_mono (ext1.trans (ext2.trans ext3)) hwrest) hb
        (by simpa [u64ListLen, merkleCapListLen] using hlen) hnext' erec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hbr
      obtain ⟨rfl, rfl⟩ := hbr
      -- the coefficients of β
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg0
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg1
      obtain ⟨rfl, rfl⟩ := Refine.ProofDes.gl_val_spec eg2
      subst hr hm5 hh
      have hbeta := chSampleExt_val okb
      have hm : pcsBetas input (.cons c crest) (.cons w wrest) bits =
          { ok := (pcsBetas (chSampleExt (pcsCheckWitness (snocCap input c) w bits).state).state.input
              crest wrest bits).ok
            vals := .cons (chSampleExt (pcsCheckWitness (snocCap input c) w bits).state).val
              (pcsBetas (chSampleExt (pcsCheckWitness (snocCap input c) w bits).state).state.input
                crest wrest bits).vals
            state := (pcsBetas (chSampleExt (pcsCheckWitness (snocCap input c) w bits).state).state.input
              crest wrest bits).state } := by
        simp [pcsBetas, okw, okb]
      rw [hm]
      refine ⟨ext1.trans (ext2.trans (ext3.trans (ext4.trans (Heap.Extends.snoc _ _)))), okr, _, _,
        rfl, ?_, hinp.mono (Heap.Extends.snoc _ _)⟩
      unfold RepExtList at hvals ⊢
      rw [extNodeEnum_eq] at hvals ⊢
      refine list_cons_snoc repExt_mono ⟨?_, ?_⟩ hvals
      · rw [hbeta]
        simp only [extV, natV, castF_glValBytes']
      · rw [hbeta]
        exact ⟨glValBytes_canon _, glValBytes_canon _, glValBytes_canon _⟩

theorem pcsBetas_leaf : PcsBetasLeaf :=
  fun hi hc hw hb hlen hok ev _ => pcs_betas_obs _ hi hc hw hb hlen hok ev

end Refine.Pcs
