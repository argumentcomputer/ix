import IxCCAiur.Compression.Refine.StarkVerifier.BatchShardCallees
import IxCCAiur.Compression.Refine.StarkVerifier.VsKey
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsSmall
import IxCCAiur.Compression.Refine.StarkVerifier.OodLoop
import IxCCAiur.Compression.Refine.Transcript.PinnedFs
import IxCCAiur.Compression.Refine.Pcs.VerifyLenient

/-! # Lenient refinement of `StarkVerifier::verify_shard` (`Refine.StarkVerifier.VerifyShard`)

Assembles `StarkVerifier::verify_shard` against the lenient mirror `verifyShardWithFloorF fuel 1`
under `SampleBound fuel cs` (with ZERO `ShardSide`, `PcsSamplesOk`, or `PcsRowsNative` hypotheses):

* `oodLoop_round_bounds`: an accepting `oodLoop` on circuits with bounded widths (`mainWidth,
  prepWidth < 2 ^ 16`, `stage2Width < 2 ^ 18`) forces exact matrix counts (`≤ 2 ^ 16`), exact
  rows-per-matrix (`2`, `2`, `1`, `2`), and bounded row widths across `stage1`, `stage2`,
  `quotient`, and `prepOpt` — discharging BOTH `byteListLen (byteListAppend postZetaInput
  (pcsObs ...)) < 2 ^ 60` for `pcs_fri_verify_refinesF` AND `PcsWf` under pinning;
* `verify_shard_refinesF`: full lenient refinement of `StarkVerifier::verify_shard` against
  `verifyShardWithFloorF fuel 1`;
* `verify_shard_refines_64`: specialization at `fuel = 64` matching `verifyShardWithFloor 1`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`; strictly
`[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.Lenient
open Refine.Pcs (pinStage1 pinPrep PinsFit pcsObs pcs_fri_verify_refinesF PcsWf RepU8List)
open Refine.ProofDes (countBound)
open MultiStarkSource.Aggregate.Obs.Names

/-! ## `selectActiveCircuits`, `oodLoop`, `splitPins`, and `appendPinRows` bounds -/

theorem selectActiveCircuits_mem : ∀ (C : SysCircuitList) (A : NatList),
    (selectActiveCircuits C A).ok = 1 →
    (selectActiveCircuits C A).circuits.toL.length ≤ C.toL.length ∧
      ∀ c ∈ (selectActiveCircuits C A).circuits.toL, c ∈ C.toL
  | .nil, .nil, _ => by simp [selectActiveCircuits, SysCircuitList.toL]
  | .nil, .cons _ _, h => by simp [selectActiveCircuits] at h
  | .cons _ _, .nil, h => by simp [selectActiveCircuits] at h
  | .cons c0 crest, .cons b arest, h => by
    simp only [selectActiveCircuits] at h ⊢
    by_cases hb : (b == 0) = true
    · simp only [hb, ↓reduceIte] at h ⊢
      by_cases hph : (c0.prepHeight != 0) = true
      · simp [hph] at h
      · simp only [hph, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨hl, hm⟩ := selectActiveCircuits_mem crest arest h
        exact ⟨by simp [SysCircuitList.toL]; omega, fun c hc => by simp [SysCircuitList.toL, hm c hc]⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hl, hm⟩ := selectActiveCircuits_mem crest arest h
      refine ⟨by simp [SysCircuitList.toL]; omega, fun c hc => ?_⟩
      simp only [SysCircuitList.toL, List.mem_cons] at hc ⊢
      rcases hc with rfl | hc
      · exact .inl rfl
      · exact .inr (hm c hc)

private theorem quotientDegreeOf_le (md : Nat) : quotientDegreeOf md ≤ 32 := by
  unfold quotientDegreeOf; split_ifs <;> omega

/-- Structural shape and row-width bounds of an opened round. -/
def RoundBounded (maxMats maxRows maxWidth : Nat) (r : OpenedRound) : Prop :=
  r.toL.length ≤ maxMats ∧
    ∀ m ∈ r.toL, m.toL.length ≤ maxRows ∧ ∀ row ∈ m.toL, extGlListLen row ≤ maxWidth

private theorem roundBounded_mono {a₁ a₂ b₁ b₂ c₁ c₂ : Nat} {r : OpenedRound}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (h : RoundBounded a₁ b₁ c₁ r) :
    RoundBounded a₂ b₂ c₂ r :=
  ⟨le_trans h.1 ha, fun m hm =>
    ⟨le_trans (h.2 m hm).1 hb, fun row hr => le_trans ((h.2 m hm).2 row hr) hc⟩⟩

/-- Every accepting `oodLoop` constrains all matrices and rows of `stage1`, `stage2`, `qOpened`,
and `prepOpt` directly by the active circuits' widths. -/
theorem oodLoop_round_bounds : ∀ (circs : SysCircuitList) (pis : OptIdxList) (lds : NatList)
    (accs : ExtGlList) (s1 s2 : OpenedRound) (po : PreprocessedOpt) (q : OpenedRound)
    (accp lch fch alpha zeta : ExtGl),
    (∀ c ∈ circs.toL, c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧ c.stage2Width < 2 ^ 18) →
    oodLoop circs pis lds accs s1 s2 po q accp lch fch alpha zeta = 1 →
    RoundBounded circs.toL.length 2 (2 ^ 16) s1 ∧
      RoundBounded circs.toL.length 2 (2 ^ 18) s2 ∧
      RoundBounded circs.toL.length 1 96 q ∧
      (∀ rd, po = .somePreprocessed rd → RoundBounded circs.toL.length 2 (2 ^ 16) rd)
  | .nil, pis, lds, accs, s1, s2, po, q, _, _, _, _, _, _, h => by
    cases pis <;> cases lds <;> cases accs <;> cases s1 <;> cases s2 <;> cases q <;>
      try (simp [oodLoop] at h; done)
    cases po with
    | noPreprocessed =>
      refine ⟨⟨by simp [OpenedRound.toL], fun _ hm => by simp [OpenedRound.toL] at hm⟩,
        ⟨by simp [OpenedRound.toL], fun _ hm => by simp [OpenedRound.toL] at hm⟩,
        ⟨by simp [OpenedRound.toL], fun _ hm => by simp [OpenedRound.toL] at hm⟩,
        fun _ hc => by cases hc⟩
    | somePreprocessed rd =>
      cases rd with
      | cons _ _ => simp [oodLoop] at h
      | nil =>
        refine ⟨⟨by simp [OpenedRound.toL], fun _ hm => by simp [OpenedRound.toL] at hm⟩,
          ⟨by simp [OpenedRound.toL], fun _ hm => by simp [OpenedRound.toL] at hm⟩,
          ⟨by simp [OpenedRound.toL], fun _ hm => by simp [OpenedRound.toL] at hm⟩,
          fun _ hc => by cases hc; exact ⟨by simp [OpenedRound.toL], fun _ hm => by simp [OpenedRound.toL] at hm⟩⟩
  | .cons circ rest, pis, lds, accs, s1, s2, po, q, accp, lch, fch, alpha, zeta, hw, h => by
    cases pis with | nil => simp [oodLoop] at h | cons pi piRest =>
    cases lds with | nil => simp [oodLoop] at h | cons ld ldRest =>
    cases accs with | nil => simp [oodLoop] at h | cons naccp accRest =>
    cases s1 with | nil => simp [oodLoop] at h | cons m1 s1Rest =>
    cases m1 with | nil => simp [oodLoop] at h | cons main m1a =>
    cases m1a with | nil => simp [oodLoop] at h | cons mainNext m1b =>
    cases m1b with | cons _ _ => simp [oodLoop] at h | nil =>
    cases s2 with | nil => simp [oodLoop] at h | cons m2 s2Rest =>
    cases m2 with | nil => simp [oodLoop] at h | cons s2row m2a =>
    cases m2a with | nil => simp [oodLoop] at h | cons s2next m2b =>
    cases m2b with | cons _ _ => simp [oodLoop] at h | nil =>
    cases q with | nil => simp [oodLoop] at h | cons mq qRest =>
    cases mq with | nil => simp [oodLoop] at h | cons qrow mqa =>
    cases mqa with | cons _ _ => simp [oodLoop] at h | nil =>
    unfold oodLoop at h
    dsimp only at h
    split_ifs at h
    rename_i hld hpr hmw hs2w hpw hzh hph hqw heq
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hmw hs2w hpw hqw
    have hcW := hw circ (by simp [SysCircuitList.toL])
    have hrW : ∀ c ∈ rest.toL, c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧ c.stage2Width < 2 ^ 18 :=
      fun c hc => hw c (by simp [SysCircuitList.toL, hc])
    obtain ⟨b1, b2, bq, bp⟩ := oodLoop_round_bounds rest piRest ldRest accRest s1Rest s2Rest
      (oodPrepRows po pi).nextOpt qRest naccp lch fch alpha zeta hrW h
    have hqd := quotientDegreeOf_le circ.maxDegree
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨by simp [OpenedRound.toL, SysCircuitList.toL]; exact b1.1, fun m hm => ?_⟩
      simp only [OpenedRound.toL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · refine ⟨by simp [ExtGlListList.toL], fun row hr => ?_⟩
        simp only [ExtGlListList.toL, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega
      · exact b1.2 m hm
    · refine ⟨by simp [OpenedRound.toL, SysCircuitList.toL]; exact b2.1, fun m hm => ?_⟩
      simp only [OpenedRound.toL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · refine ⟨by simp [ExtGlListList.toL], fun row hr => ?_⟩
        simp only [ExtGlListList.toL, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega
      · exact b2.2 m hm
    · refine ⟨by simp [OpenedRound.toL, SysCircuitList.toL]; exact bq.1, fun m hm => ?_⟩
      simp only [OpenedRound.toL, List.mem_cons] at hm
      rcases hm with rfl | hm
      · refine ⟨by simp [ExtGlListList.toL], fun row hr => ?_⟩
        simp only [ExtGlListList.toL, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl
        omega
      · exact bq.2 m hm
    · intro rd hpo
      subst hpo
      cases pi with
      | noIdx =>
        have hbp := bp rd rfl
        exact roundBounded_mono (by simp [SysCircuitList.toL]) (le_refl _) (le_refl _) hbp
      | someIdx _ =>
        cases rd with
        | nil => simp [oodPrepRows] at hpr
        | cons mp rdRest =>
          cases mp with
          | nil => simp [oodPrepRows] at hpr
          | cons p0 mpa =>
            cases mpa with
            | nil => simp [oodPrepRows] at hpr
            | cons p1 mpb =>
              cases mpb with
              | cons _ _ => simp [oodPrepRows] at hpr
              | nil =>
                simp only [oodPrepRows] at hpw bp
                have hbp := bp rdRest rfl
                refine ⟨by simp [OpenedRound.toL, SysCircuitList.toL]; exact hbp.1, fun m hm => ?_⟩
                simp only [OpenedRound.toL, List.mem_cons] at hm
                rcases hm with rfl | hm
                · refine ⟨by simp [ExtGlListList.toL], fun row hr => ?_⟩
                  simp only [ExtGlListList.toL, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl <;> omega
                · exact hbp.2 m hm

private theorem extGlListDrop_wf : ∀ (n : Nat) {row : ExtGlList} {L : Nat},
    ProofDes.ExtListWf L row → ProofDes.ExtListWf L (extGlListDrop n row) ∧
      extGlListLen (extGlListDrop n row) ≤ extGlListLen row
  | 0, row, _, h => ⟨h, le_refl _⟩
  | n + 1, .nil, _, h => ⟨h, le_refl _⟩
  | n + 1, .cons e rest, L, ⟨hl, he⟩ => by
    have hr : ProofDes.ExtListWf L rest :=
      ⟨by simp [ProofDes.extsL] at hl; omega, fun x hx => he x (by simp [ProofDes.extsL, hx])⟩
    obtain ⟨hwf, hlen⟩ := extGlListDrop_wf n hr
    exact ⟨hwf, by simp [extGlListDrop, extGlListLen]; omega⟩

private theorem takeExtList_wf : ∀ (n : Nat) {row : ExtGlList} {L : Nat},
    ProofDes.ExtListWf L row → ProofDes.ExtListWf L (takeExtList row n) ∧
      extGlListLen (takeExtList row n) ≤ extGlListLen row
  | 0, row, L, ⟨hl, _⟩ => by
    refine ⟨⟨by simp only [takeExtList, ProofDes.extsL, List.length_nil]; omega,
      fun x hx => by simp [takeExtList, ProofDes.extsL] at hx⟩,
      by simp [takeExtList, extGlListLen]⟩
  | n + 1, .nil, L, h => ⟨by simpa [takeExtList] using h, by simp [takeExtList]⟩
  | n + 1, .cons e rest, L, ⟨hl, he⟩ => by
    have hr : ProofDes.ExtListWf L rest :=
      ⟨by simp [ProofDes.extsL] at hl; omega, fun x hx => he x (by simp [ProofDes.extsL, hx])⟩
    obtain ⟨⟨hl', he'⟩, hlen⟩ := takeExtList_wf n hr
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [takeExtList, ProofDes.extsL, List.length_cons] at hl ⊢
      rw [← extGlListLen_toL'] at hl ⊢
      omega
    · intro x hx
      simp only [takeExtList, ProofDes.extsL, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact he x (by simp [ProofDes.extsL])
      · exact he' x hx
    · simp only [takeExtList, extGlListLen]; omega

/-- `splitPins` preserves `ExtListListWf countBound` and row-count/width bounds. -/
theorem splitPins_wf_and_bounds : ∀ (C : SysCircuitList) (I : OptIdxList) (P : ExtGlListList),
    ProofDes.ExtListListWf countBound P →
    (P.toL.length < 2 ^ 16 ∧ ∀ r ∈ P.toL, extGlListLen r < 2 ^ 17) →
    (splitPins C I P).ok = 1 →
    ProofDes.ExtListListWf countBound (splitPins C I P).mains ∧
      ProofDes.ExtListListWf countBound (splitPins C I P).fixeds ∧
      (∀ r ∈ (splitPins C I P).mains.toL, extGlListLen r < 2 ^ 17) ∧
      (∀ r ∈ (splitPins C I P).fixeds.toL, extGlListLen r < 2 ^ 17)
  | .nil, _, _, _, _, _ => by
    refine ⟨⟨by simp [splitPins, ProofDes.extssL, countBound], fun _ h => by simp [splitPins, ProofDes.extssL] at h⟩,
      ⟨by simp [splitPins, ProofDes.extssL, countBound], fun _ h => by simp [splitPins, ProofDes.extssL] at h⟩,
      fun _ h => by simp [splitPins, ExtGlListList.toL] at h,
      fun _ h => by simp [splitPins, ExtGlListList.toL] at h⟩
  | .cons c crest, .nil, _, _, _, h => by simp [splitPins] at h
  | .cons c crest, .cons _ _, .nil, _, _, h => by simp [splitPins] at h
  | .cons c crest, .cons pi prest, .cons row rows, ⟨hpl, hpe⟩, ⟨h16, h17⟩, h => by
    have hrowWf : ProofDes.ExtListWf countBound row := hpe row (by simp [ProofDes.extssL])
    have hrowsWf : ProofDes.ExtListListWf countBound rows :=
      ⟨by simp [ProofDes.extssL] at hpl; omega, fun r hr => hpe r (by simp [ProofDes.extssL, hr])⟩
    have hrowsB : rows.toL.length < 2 ^ 16 ∧ ∀ r ∈ rows.toL, extGlListLen r < 2 ^ 17 :=
      ⟨by simp [ExtGlListList.toL] at h16; omega, fun r hr => h17 r (by simp [ExtGlListList.toL, hr])⟩
    have hrow17 : extGlListLen row < 2 ^ 17 := h17 row (by simp [ExtGlListList.toL])
    cases pi with
    | noIdx =>
      simp only [splitPins] at h ⊢
      obtain ⟨⟨hml, hme⟩, hfwf, hm17, hf17⟩ := splitPins_wf_and_bounds crest prest rows hrowsWf hrowsB h
      have hmLen : (ProofDes.extssL (splitPins crest prest rows).mains).length ≤ rows.toL.length := by
        clear h hml hme hfwf hm17 hf17 hrowWf hrowsWf hrowsB hrow17 hpl hpe h16 h17
        have hle : ∀ (C : SysCircuitList) (I : OptIdxList) (P : ExtGlListList),
            (ProofDes.extssL (splitPins C I P).mains).length ≤ P.toL.length ∧
            (ProofDes.extssL (splitPins C I P).fixeds).length ≤ P.toL.length := by
          intro C; induction C with
          | nil => intro _ _; simp [splitPins, ProofDes.extssL]
          | cons _ cs ih =>
            intro I P; cases I with | nil => simp [splitPins, ProofDes.extssL] | cons o os =>
            cases P with | nil => simp [splitPins, ProofDes.extssL] | cons _ ps =>
            obtain ⟨l1, l2⟩ := ih os ps
            cases o <;> simp [splitPins, ProofDes.extssL, ExtGlListList.toL] <;> omega
        exact (hle crest prest rows).1
      refine ⟨⟨by simp [ProofDes.extssL, countBound] at h16 ⊢; omega, fun r hr => ?_⟩, hfwf,
        fun r hr => ?_, hf17⟩
      · simp only [ProofDes.extssL, List.mem_cons] at hr
        rcases hr with rfl | hr; exact hrowWf; exact hme r hr
      · simp only [ExtGlListList.toL, List.mem_cons] at hr
        rcases hr with rfl | hr; exact hrow17; exact hm17 r hr
    | someIdx _ =>
      simp only [splitPins] at h ⊢
      obtain ⟨⟨hml, hme⟩, ⟨hfl, hfe⟩, hm17, hf17⟩ :=
        splitPins_wf_and_bounds crest prest rows hrowsWf hrowsB h
      obtain ⟨hdWf, hdLen⟩ := extGlListDrop_wf c.prepWidth hrowWf
      obtain ⟨htWf, htLen⟩ := takeExtList_wf c.prepWidth hrowWf
      have hle : (ProofDes.extssL (splitPins crest prest rows).mains).length ≤ rows.toL.length ∧
          (ProofDes.extssL (splitPins crest prest rows).fixeds).length ≤ rows.toL.length := by
        clear h hml hme hfl hfe hm17 hf17 hdWf hdLen htWf htLen hrowWf hrowsWf hrowsB hrow17 hpl hpe h16 h17
        have aux : ∀ (C : SysCircuitList) (I : OptIdxList) (P : ExtGlListList),
            (ProofDes.extssL (splitPins C I P).mains).length ≤ P.toL.length ∧
            (ProofDes.extssL (splitPins C I P).fixeds).length ≤ P.toL.length := by
          intro C; induction C with
          | nil => intro _ _; simp [splitPins, ProofDes.extssL]
          | cons _ cs ih =>
            intro I P; cases I with | nil => simp [splitPins, ProofDes.extssL] | cons o os =>
            cases P with | nil => simp [splitPins, ProofDes.extssL] | cons _ ps =>
            obtain ⟨l1, l2⟩ := ih os ps
            cases o <;> simp [splitPins, ProofDes.extssL, ExtGlListList.toL] <;> omega
        exact aux crest prest rows
      refine ⟨⟨by simp [ProofDes.extssL, countBound] at h16 ⊢; omega, fun r hr => ?_⟩,
        ⟨by simp [ProofDes.extssL, countBound] at h16 ⊢; omega, fun r hr => ?_⟩,
        fun r hr => ?_, fun r hr => ?_⟩
      · simp only [ProofDes.extssL, List.mem_cons] at hr
        rcases hr with rfl | hr; exact hdWf; exact hme r hr
      · simp only [ProofDes.extssL, List.mem_cons] at hr
        rcases hr with rfl | hr; exact htWf; exact hfe r hr
      · simp only [ExtGlListList.toL, List.mem_cons] at hr
        rcases hr with rfl | hr; omega; exact hm17 r hr
      · simp only [ExtGlListList.toL, List.mem_cons] at hr
        rcases hr with rfl | hr; omega; exact hf17 r hr

/-- `appendPinRows` unconditionally preserves `OpenedRoundWf countBound` and yields
`RoundBounded maxM 3 (2 ^ 17)` (on both accepting and failing branches). -/
theorem appendPinRows_wf_and_bounds : ∀ (r : OpenedRound) (pins : ExtGlListList) (maxM : Nat),
    ProofDes.OpenedRoundWf countBound r →
    RoundBounded maxM 2 (2 ^ 16) r →
    ProofDes.ExtListListWf countBound pins →
    (∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17) →
    ProofDes.OpenedRoundWf countBound (appendPinRows r pins).round ∧
      RoundBounded maxM 3 (2 ^ 17) (appendPinRows r pins).round
  | .nil, pins, _, _, _, _, _ => by
    cases pins <;>
      exact ⟨⟨by simp [appendPinRows, ProofDes.roundL, countBound],
          fun _ h => by simp [appendPinRows, ProofDes.roundL] at h⟩,
        ⟨by simp [appendPinRows, OpenedRound.toL],
          fun _ h => by simp [appendPinRows, OpenedRound.toL] at h⟩⟩
  | .cons mat rest, pins, maxM, ⟨hrl, hre⟩, ⟨hrm, hrb⟩, ⟨hpl, hpe⟩, hp17 => by
    cases pins with
    | nil =>
      exact ⟨⟨by simp [appendPinRows, ProofDes.roundL, countBound],
          fun _ h => by simp [appendPinRows, ProofDes.roundL] at h⟩,
        ⟨by simp [appendPinRows, OpenedRound.toL],
          fun _ h => by simp [appendPinRows, OpenedRound.toL] at h⟩⟩
    | cons pin pinsRest =>
      cases mat with
      | nil =>
        exact ⟨⟨by simp [appendPinRows, ProofDes.roundL, countBound],
            fun _ h => by simp [appendPinRows, ProofDes.roundL] at h⟩,
          ⟨by simp [appendPinRows, OpenedRound.toL],
            fun _ h => by simp [appendPinRows, OpenedRound.toL] at h⟩⟩
      | cons r0 m1 =>
        cases m1 with
        | nil =>
          exact ⟨⟨by simp [appendPinRows, ProofDes.roundL, countBound],
              fun _ h => by simp [appendPinRows, ProofDes.roundL] at h⟩,
            ⟨by simp [appendPinRows, OpenedRound.toL],
              fun _ h => by simp [appendPinRows, OpenedRound.toL] at h⟩⟩
        | cons r1 m2 =>
          cases m2 with
          | cons _ _ =>
            exact ⟨⟨by simp [appendPinRows, ProofDes.roundL, countBound],
                fun _ h => by simp [appendPinRows, ProofDes.roundL] at h⟩,
              ⟨by simp [appendPinRows, OpenedRound.toL],
                fun _ h => by simp [appendPinRows, OpenedRound.toL] at h⟩⟩
          | nil =>
            cases maxM with
            | zero => simp [OpenedRound.toL] at hrm
            | succ maxM' =>
              have hmatWf : ProofDes.ExtListListWf countBound (.cons r0 (.cons r1 .nil)) :=
                hre _ (by simp [ProofDes.roundL])
              have hr0Wf : ProofDes.ExtListWf countBound r0 :=
                hmatWf.2 r0 (by simp [ProofDes.extssL])
              have hr1Wf : ProofDes.ExtListWf countBound r1 :=
                hmatWf.2 r1 (by simp [ProofDes.extssL])
              have hrestWf : ProofDes.OpenedRoundWf countBound rest :=
                ⟨by simp [ProofDes.roundL] at hrl; omega,
                  fun m hm => hre m (by simp [ProofDes.roundL, hm])⟩
              have hmatB := hrb (.cons r0 (.cons r1 .nil)) (by simp [OpenedRound.toL])
              have hr0W : extGlListLen r0 ≤ 2 ^ 16 := hmatB.2 r0 (by simp [ExtGlListList.toL])
              have hr1W : extGlListLen r1 ≤ 2 ^ 16 := hmatB.2 r1 (by simp [ExtGlListList.toL])
              have hrestB : RoundBounded maxM' 2 (2 ^ 16) rest :=
                ⟨by simp [OpenedRound.toL] at hrm; omega,
                  fun m hm => hrb m (by simp [OpenedRound.toL, hm])⟩
              have hpinWf : ProofDes.ExtListWf countBound pin := hpe pin (by simp [ProofDes.extssL])
              have hpinsWf : ProofDes.ExtListListWf countBound pinsRest :=
                ⟨by simp [ProofDes.extssL] at hpl; omega,
                  fun x hx => hpe x (by simp [ProofDes.extssL, hx])⟩
              have hpin17 := hp17 pin (by simp [ExtGlListList.toL])
              have hpins17 : ∀ x ∈ pinsRest.toL, extGlListLen x < 2 ^ 17 :=
                fun x hx => hp17 x (by simp [ExtGlListList.toL, hx])
              obtain ⟨⟨hrl', hre'⟩, ⟨hrm', hrb'⟩⟩ :=
                appendPinRows_wf_and_bounds rest pinsRest maxM' hrestWf hrestB hpinsWf hpins17
              have hlenLe : (ProofDes.roundL (appendPinRows rest pinsRest).round).length ≤
                  (ProofDes.roundL rest).length := by
                clear hrl hre hrm hrb hpl hpe hp17 hrl' hre' hrm' hrb' hmatWf hr0Wf hr1Wf hrestWf
                  hmatB hr0W hr1W hrestB hpinWf hpinsWf hpin17 hpins17
                induction rest generalizing pinsRest with
                | nil => cases pinsRest <;> simp [appendPinRows, ProofDes.roundL]
                | cons m rs ih =>
                  cases pinsRest with
                  | nil => simp [appendPinRows, ProofDes.roundL]
                  | cons p ps =>
                    cases m with
                    | nil => simp [appendPinRows, ProofDes.roundL]
                    | cons a m1 =>
                      cases m1 with
                      | nil => simp [appendPinRows, ProofDes.roundL]
                      | cons b m2 =>
                        cases m2 with
                        | cons _ _ => simp [appendPinRows, ProofDes.roundL]
                        | nil =>
                          simp only [appendPinRows, ProofDes.roundL, List.length_cons]
                          have := ih ps; omega
              simp only [appendPinRows]
              refine ⟨⟨by simp only [ProofDes.roundL, List.length_cons] at hrl ⊢; omega, fun m hm => ?_⟩,
                ⟨by simp only [OpenedRound.toL, List.length_cons]; omega, fun m hm => ?_⟩⟩
              · simp only [ProofDes.roundL, List.mem_cons] at hm
                rcases hm with rfl | hm
                · refine ⟨by simp [ProofDes.extssL, countBound], fun x hx => ?_⟩
                  simp only [ProofDes.extssL, List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl
                  · exact hr0Wf
                  · exact hr1Wf
                  · exact hpinWf
                · exact hre' m hm
              · simp only [OpenedRound.toL, List.mem_cons] at hm
                rcases hm with rfl | hm
                · refine ⟨by simp [ExtGlListList.toL], fun x hx => ?_⟩
                  simp only [ExtGlListList.toL, List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl <;> omega
                · exact hrb' m hm

private theorem byteListLen_extRowOnto : ∀ (row : ExtGlList) (tail : ByteList),
    byteListLen (extRowOnto row tail) = 24 * extGlListLen row + byteListLen tail
  | .nil, tail => by simp [extRowOnto, extGlListLen]
  | .cons e rest, tail => by
    simp only [extRowOnto, extGlListLen, byteListLen_extRowOnto rest,
      CompressWrapSpec.byteListLen_u64BytesOnto]
    omega

private theorem byteListLen_pointsOnto_le : ∀ (m : ExtGlListList) (tail : ByteList) {W : Nat},
    (∀ row ∈ m.toL, extGlListLen row ≤ W) →
    byteListLen (pointsOnto m tail) ≤ 24 * m.toL.length * W + byteListLen tail
  | .nil, tail, _, _ => by simp [pointsOnto, ExtGlListList.toL]
  | .cons r rest, tail, W, hw => by
    simp only [pointsOnto, ExtGlListList.toL, List.length_cons, byteListLen_extRowOnto]
    have h1 := hw r (by simp [ExtGlListList.toL])
    have h2 := byteListLen_pointsOnto_le rest tail (fun x hx => hw x (by simp [ExtGlListList.toL, hx]))
    have h3 : 24 * extGlListLen r ≤ 24 * W := Nat.mul_le_mul_left 24 h1
    have h4 : 24 * (rest.toL.length + 1) * W = 24 * W + 24 * rest.toL.length * W := by ring
    omega

private theorem byteListLen_roundOnto_le : ∀ (r : OpenedRound) (tail : ByteList) {M R W : Nat},
    RoundBounded M R W r →
    byteListLen (roundOnto r tail) ≤ 24 * M * R * W + byteListLen tail
  | .nil, tail, _, _, _, _ => by simp [roundOnto]
  | .cons m rest, tail, M, R, W, ⟨hM, hB⟩ => by
    cases M with
    | zero => simp [OpenedRound.toL] at hM
    | succ M' =>
      simp only [roundOnto]
      have hmB := hB m (by simp [OpenedRound.toL])
      have hrestB : RoundBounded M' R W rest :=
        ⟨by simp [OpenedRound.toL] at hM; omega, fun x hx => hB x (by simp [OpenedRound.toL, hx])⟩
      have h1 := byteListLen_pointsOnto_le m (roundOnto rest tail) hmB.2
      have h2 := byteListLen_roundOnto_le rest tail hrestB
      have h3 : 24 * m.toL.length * W ≤ 24 * R * W :=
        Nat.mul_le_mul_right W (Nat.mul_le_mul_left 24 hmB.1)
      have h4 : 24 * (M' + 1) * R * W = 24 * R * W + 24 * M' * R * W := by ring
      omega

private theorem byteListLen_accsOnto : ∀ (accs : ExtGlList) (tail : ByteList),
    byteListLen (accsOnto accs tail) = 24 * accs.toL.length + byteListLen tail
  | .nil, tail => by simp [accsOnto, ExtGlList.toL]
  | .cons e rest, tail => by
    simp only [accsOnto, ExtGlList.toL, List.length_cons, byteListLen_accsOnto rest,
      CompressWrapSpec.byteListLen_u64BytesOnto]
    omega

/-! ## Small segment helpers for `StarkVerifier::verify_shard` -/

private theorem len_at {α : Type} {t : Generic.Ty} {fname : String}
    (hf : fname = (Instance.mk "Lists::length" [t]).symbol)
    {R : Heap F → α → SourceValue F → Prop} {xs : List α} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hl : Aiur.Library.List.RepList (Aiur.Library.List.nodeEnumName t) R h xs v)
    (ob : ObsFn W fname [v] h r h' cs) :
    h' = h ∧ r = .field (xs.length : F) := by
  rw [hf] at ob
  obtain ⟨hr, hh⟩ := Refine.Pcs.length_spec (t := t) (R := R) ob hl
  exact ⟨hh, hr⟩

private theorem isZero_eq_zero {x : F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Fields::is_zero" [.field x] h (.field 0) h' cs) : x ≠ 0 ∧ h' = h := by
  obtain ⟨hr, hh⟩ := fields_is_zero ob.erase
  refine ⟨?_, hh⟩
  intro h0
  rw [h0] at hr
  simp at hr

private theorem isZero_eq_one {x : F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Fields::is_zero" [.field x] h (.field 1) h' cs) : x = 0 ∧ h' = h := by
  obtain ⟨hr, hh⟩ := fields_is_zero ob.erase
  refine ⟨?_, hh⟩
  by_contra hne
  rw [ite_eq_right hne] at hr
  exact absurd (Value.field.inj hr).symm zero_ne_one_F

private theorem repRound_of_rep_ext {h : Heap F} {r : OpenedRound} {v : SourceValue F}
    (hr : Refine.RepOpenedRound h r v) :
    Aiur.Library.List.RepList
      (Aiur.Library.List.nodeEnumName (Refine.listTy (Refine.listTy Refine.extTy)))
      Refine.RepExtListList h r.toL v :=
  hr

/-! ## `StarkVerifier::verify_shard` -/

local macro "sub%" hcl:ident : term =>
  `(fun c hc => by rw [$hcl:ident]; simp [hc])

/-- **Lenient, self-contained refinement of `StarkVerifier::verify_shard`**: no `ShardSide`,
`PcsSamplesOk`, or `PcsRowsNative` hypotheses — only `SampleBound fuel cs`, `SysOk S`, `OodKeyOk`,
stage-2 width `< 2^18`, bounded shard input `< 2^58`, and pinning row bounds when `pinning = 1`. -/
theorem verify_shard_refinesF {fuel : Nat}
    {S : SysKey} {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    {sv hv qv iv lv fv zv nv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hHd : Refine.RepShardHeader h hd hv) (wfHd : ProofDes.ShardHeaderWf countBound hd)
    (hShard : shard < 2 ^ 32)
    (hQ : Refine.RepProof h q qv) (wfQ : ProofDes.ShardProofWf countBound q)
    (hInp : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hLch : Refine.RepExt h lch lv) (hFch : Refine.RepExt h fch fv)
    (hZ0 : Refine.RepExt h z0 zv)
    (hPins : Refine.RepExtListList h pins nv) (wfPins : ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (ob : ObsFn W "StarkVerifier::verify_shard"
      [sv, hv, natV shard, qv, iv, lv, fv, zv, nv] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧
      (verifyShardWithFloorF fuel 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h' (verifyShardWithFloorF fuel 1 S hd shard q inp lch fch z0 pins).lastAcc r := by
  have extAll := ob.heap_extends
  obtain ⟨xTl, xCirc, xCom, xIdx, xLb, xCh, xLf, xMla, xNq, xCpb, xQpb, xPin,
    v1, m1, cs1, v2, m2, cs2, v3, m3, cs3, v4, m4, cs4, v5, m5, cs5, v6, m6, cs6,
    vpkn, xtn, ved, m7, cs7, vt7, m8, cs8, vcres, xmfn, yfdn, vfix, xcgi, vqdc, m9, cs9,
    vxha, xnbb, ydau, vblo, m10, cs10,
    xHact, xHcap, xHlds, xHcl, xAct, xAccs, xLds, xQop, xPop, xS1, xS2,
    xFc, xCpw, xFio, xFcpo, xFfp, xQpw, vrxb, m11, cs11, vszk, m12, cs12,
    vNc, m13, cs13, vNc0, m14, cs14, vLs1, m15, cs15, vLs2, m16, cs16, vLq, m17, cs17,
    vAb, m18, cs18, vZact, m19, cs19, vSub1, m20, xLa, yLc, m21, csLa, csLc,
    vAc, m22, cs22, vAp, m23, cs23, vZac, m24, cs24, vSub2, m25, xLac, yLacc, m26, csLac, csLacc,
    xS1c, xS2c, xQc, vSb, m27, cs27, vSc, m28, cs28, vSu, m29, cs29, vLdok, m30, cs30,
    vCo, vLld, m31, cs31, m32, cs32, vPcap, m33, cs33, vPm, m34, cs34, m35, cs35,
    xAlpha, xZeta, xPzi, vZ0, m36, cs36, vAcc0, m37, cs37,
    vQd, mQd, csQd, vPow2, mPow2, csPow2,
    vOod, m38, cs38, m39, cs39,
    xMp, xFp, vPcs, m40, cs40, cs41,
    hsysEq, hch0, hlf0, hmla1, l1, e1, l2, e2, l3, e3, l4, e4, l5, e5,
    m1op, m2op, l6, e6, segUd, m3op, m4op, m5op, l7, e7, m6op, m7op, m8op, m9op, m10op, l8, e8,
    hlb2, l9, e9, hqpb20, hhdEq, hprEq, segCpw, segQpw,
    evLacc, evNc0, hNc0, evLs1, hLs1, evLs2, hLs2, evLq, hLq, evAb, hAb,
    evLa, evLc, opSub1, evZ1, hZ1, evAc, evAp, evLac, evLacc2, opSub2, evZ2, hZ2,
    evSb, hSb, evSc, hSc, evSu, hSu, evLdok, hLdok, evCo, evLld, hCoEq,
    evPcap, segPm, evSfs, evZeta0, hZeta0, evClAcc,
    evPow2, evQdOk, hQdOk,
    evOod, segPin, evPcs, hPcs1, evLast, hcl⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shard».obs ob
  -- Unpack system, header, proof representations
  obtain ⟨tlV, cV, comV, idxV, hSv, hPcan, hTlR, hCR, hComR, hIdxR⟩ := hS
  rw [hSv] at hsysEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true,
    Refine.sysParamsV] at hsysEq
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := hsysEq
  obtain ⟨haH, hcH, hlH, hclH, hHdv, hHactR, hHcapR, hHldsR, hHclR⟩ := hHd
  rw [hHdv] at hhdEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hhdEq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hhdEq
  obtain ⟨aP, cP, iP, lP, fP, qoP, poP, s1P, s2P, hQv, hPactR, hPcomR, hPaccR, hPldsR,
    hPfriR, hPqR, hPpoR, hPs1R, hPs2R⟩ := hQ
  rw [hQv] at hprEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hprEq
  obtain ⟨rfl, hcPeq, rfl, rfl, hfPeq, rfl, rfl, rfl, rfl⟩ := hprEq
  obtain ⟨s1cV, s2cV, qcV, hComPv, hS1cR, hS2cR, hQcR⟩ := hPcomR
  rw [hComPv] at hcPeq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hcPeq
  obtain ⟨rfl, rfl, rfl⟩ := hcPeq
  -- Unpack key checks
  have clb : Canon S.params.logBlowup := canon_of_lt (by have := hSok.1; omega)
  have cch : Canon S.params.capHeight := canon_of_lt (by have := hSok.2.1; omega)
  have clf : Canon S.params.logFinalPolyLen := canon_of_lt (by have := hSok.2.2.1; omega)
  have cmla : Canon S.params.maxLogArity := canon_of_lt (by have := hSok.2.2.2.1; omega)
  have cnq : Canon S.params.numQueries := canon_of_lt (by have := hSok.2.2.2.2.1; omega)
  have ccp : Canon S.params.commitPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.1; omega)
  have cqp : Canon S.params.queryPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.2.1; omega)
  have cpin : Canon S.params.pinning := canon_of_lt (by have := hSok.pinning_lt; omega)
  have hChEq : S.params.capHeight = 0 :=
    natCast_inj cch (by simp [Canon, p]) (by simpa using Value.field.inj hch0)
  have hLfEq : S.params.logFinalPolyLen = 0 :=
    natCast_inj clf (by simp [Canon, p]) (by simpa using Value.field.inj hlf0)
  have hMlaEq : S.params.maxLogArity = 1 :=
    natCast_inj cmla (by simp [Canon, p]) (by simpa using Value.field.inj hmla1)
  obtain ⟨-, hUdEq, hm7, -⟩ := vsk_seg_ud clb segUd
  subst m7
  obtain ⟨hm9, hKf⟩ := vs_key_checks clb cnq ccp cqp l1 e1 l2 e2 l3 e3 l4 e4 l5 e5
    m1op m2op l6 e6 hUdEq m3op m4op m5op l7 e7 m6op m7op m8op m9op m10op l8 e8
  subst m9
  have hLb2 : S.params.logBlowup = 2 :=
    natCast_inj clb (canon_of_lt (by omega)) (by simpa using Value.field.inj hlb2)
  have hQp20 : S.params.queryPowBits = 20 :=
    natCast_inj cqp (canon_of_lt (by omega)) (by simpa using Value.field.inj hqpb20)
  rw [vsk_natV_lit 127] at l9
  obtain ⟨hNq127, -, hm10⟩ := vsk_lt cnq (by rw [p_eq]; omega) l9 e9
  subst m10
  have hInnerPreset : isInnerProvedPreset S.params = true := by
    have hnq128 : 128 ≤ S.params.numQueries := by omega
    have hcp32 : S.params.commitPowBits ≤ 32 := by have := hKf.cp_le; omega
    simp [isInnerProvedPreset, hChEq, hLb2, hLfEq, hMlaEq, hQp20, hnq128, hcp32]
  have hFloor : checkSecurityFloor S.params = 1 :=
    checkSecurityFloor_of hKf.lb_pos hKf.lb_lt hKf.nq_pos hKf.cp_le hKf.qp_le
      hKf.floor hKf.ud hKf.johnson (by split_ifs <;> simp [hInnerPreset])
  have x11 : Heap.Extends h m11 := by
    cases segCpw with
    | n0 _ _ _ _ ob' _ _ hh _ => rw [hh]; exact ob'.heap_extends
    | other _ _ hh _ => rw [hh]
  have x12 : Heap.Extends m11 m12 := by
    cases segQpw with
    | n0 _ _ _ _ ob' _ _ hh _ => rw [hh]; exact ob'.heap_extends
    | other _ _ hh _ => rw [hh]
  have e12 : Heap.Extends h m12 := x11.trans x12
  -- Unpack Wf components
  obtain ⟨wfPact, _, wfPacc, wfPlds, wfPfri, wfPq, wfPpo, wfPs1, wfPs2⟩ := wfQ
  obtain ⟨wfHact, _, wfHlds, wfHcl, wfHclP⟩ := wfHd
  -- Lengths: accs, stage1, stage2, qOpened
  have hAccR12 : Refine.RepExtList m12 q.intermediateAccs iP := Refine.repExtList_mono e12 hPaccR
  obtain ⟨hm13, hVnc⟩ := len_at (t := Refine.extTy) (by decide +kernel) hAccR12 evLacc
  subst m13
  rw [hVnc] at evNc0 hLs1 hLs2 hLq evPcs
  rw [hNc0] at evNc0
  obtain ⟨hNcNe0, hm14⟩ := isZero_eq_zero evNc0
  subst m14
  have hAccLenLt : q.intermediateAccs.toL.length < countBound := by
    rw [← extsL_toL]; exact wfPacc.1
  have hNcPos : extGlListLen q.intermediateAccs ≠ 0 := by
    rw [extGlListLen_toL', extsL_toL]
    intro h0; exact hNcNe0 (by simp [h0])
  obtain ⟨hm15, hLs1Eq⟩ := len_at (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPs1R)) evLs1
  subst m15
  obtain ⟨hm16, hLs2Eq⟩ := len_at (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPs2R)) evLs2
  subst m16
  obtain ⟨hm17, hLqEq⟩ := len_at (t := Refine.listTy (Refine.listTy Refine.extTy))
    (by decide +kernel) (repRound_of_rep_ext (Refine.repOpenedRound_mono e12 hPqR)) evLq
  subst m17
  have hpB : countBound < p := by decide
  have hS1Len : openedRoundLen q.stage1Opened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPs1.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLs1Eq.symm.trans hLs1))
  have hS2Len : openedRoundLen q.stage2Opened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPs2.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLs2Eq.symm.trans hLs2))
  have hQLen : openedRoundLen q.quotientOpened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPq.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLqEq.symm.trans hLq))
  -- assert_bits, active.length = circuits.length
  obtain ⟨hm18, -, hBits1⟩ := assert_bits_refines q.active (Refine.repNatList_mono e12 hPactR) evAb
  subst m18
  obtain ⟨hm21, hLaEq⟩ := len_at (t := .field) (by decide +kernel)
    (Refine.repNatList_mono e12 hPactR) evLa
  subst m21; subst hLaEq
  obtain ⟨hm20, hLcEq⟩ := len_at (t := .named "SystemDeserialize::SysCircuit" []) (by decide +kernel)
    (Refine.repSysCircuitList_mono e12 hCR) evLc
  subst m20; subst hLcEq
  rw [sub_field] at opSub1; cases opSub1
  rw [hZ1] at evZ1
  obtain ⟨hSub1z, hm19⟩ := isZero_eq_one evZ1
  subst m19
  have hCircLenLt : S.circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hSok.2.2.2.2.2.2.2.2.1
  have hActLenEq : q.active.toL.length = S.circuits.toL.length :=
    natCast_inj (lt_trans wfPact.1 hpB) (canon_of_lt (by omega)) (sub_eq_zero.mp hSub1z)
  have hActLenEq' : natListLen q.active = sysCircuitListLen S.circuits := by
    rw [natListLen_toL', hActLenEq]
    clear hActLenEq
    induction S.circuits with
    | nil => rfl
    | cons _ rest ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega
  -- select_active_circuits and select_active_prep
  have hCR12 : RepSysCircuits m12 S.circuits cV :=
    (repSysCircuits_iff_rep).2 (Refine.repSysCircuitList_mono e12 hCR)
  have hIdxR12 : RepOptIdxs m12 S.prepIndices idxV :=
    (repOptIdxs_iff_rep).2 (Refine.repOptIdxList_mono e12 hIdxR)
  obtain ⟨x22, hAcOk, hAcR⟩ := select_active_circuits_refines S.circuits hCR12
    (Refine.repNatList_mono e12 hPactR) (by rw [circuitsL_toL]; exact hActLenEq) evAc
  have e22 := e12.trans x22
  obtain ⟨x23, hApOk, hApR⟩ := select_active_prep_refines S.prepIndices (repOptIdxs_mono x22 hIdxR12)
    (Refine.repNatList_mono e22 hPactR)
    (by rw [hActLenEq, ← circuitsL_toL, ← hSok.2.2.2.2.2.2.2.2.2.1]) evAp
  have e23 := e22.trans x23
  have hAcR23 : Refine.RepSysCircuitList m23 (selectActiveCircuits S.circuits q.active).circuits vAc :=
    (repSysCircuits_iff_rep).1 (repSysCircuits_mono x23 hAcR)
  have hApR23 : Refine.RepOptIdxList m23 (selectActivePrep S.prepIndices q.active).prepIndices vAp :=
    (repOptIdxs_iff_rep).1 hApR
  -- acirc.length = accs.length
  obtain ⟨hm26, hLacEq⟩ := len_at (t := .named "SystemDeserialize::SysCircuit" []) (by decide +kernel)
    hAcR23 evLac
  subst m26; subst hLacEq
  obtain ⟨hm25, hLaccEq⟩ := len_at (t := Refine.extTy) (by decide +kernel)
    (Refine.repExtList_mono e23 hPaccR) evLacc2
  subst m25; subst hLaccEq
  rw [sub_field] at opSub2; cases opSub2
  rw [hZ2] at evZ2
  obtain ⟨hSub2z, hm24⟩ := isZero_eq_one evZ2
  subst m24
  obtain ⟨hAcLenLe, hAcMem⟩ := selectActiveCircuits_mem S.circuits q.active hAcOk
  have hAcLenEq : (selectActiveCircuits S.circuits q.active).circuits.toL.length =
      q.intermediateAccs.toL.length :=
    natCast_inj (canon_of_lt (by omega)) (lt_trans hAccLenLt hpB) (sub_eq_zero.mp hSub2z)
  have hAcLenEq' : sysCircuitListLen (selectActiveCircuits S.circuits q.active).circuits =
      extGlListLen q.intermediateAccs := by
    rw [selectActiveCircuits_len S.circuits q.active hBits1 hAcOk]
    rw [extGlListLen_toL', extsL_toL, ← hAcLenEq]
    have h1 := selectActiveCircuits_len S.circuits q.active hBits1 hAcOk
    rw [← h1]
    generalize (selectActiveCircuits S.circuits q.active).circuits = ac
    induction ac with
    | nil => rfl
    | cons _ rest ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega
  -- assert_same_bits, assert_same_cap, assert_same_u8s, assert_log_degrees_ok, count_ones
  obtain ⟨hm27, -, hSameAct⟩ := assert_same_bits_refines hd.active
    (Refine.repNatList_mono e23 hHactR) (Refine.repNatList_mono e23 hPactR) evSb
  subst m27
  obtain ⟨hm28, -, hSameCap⟩ := assert_same_cap_refines hd.stage1
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hHcapR))
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hS1cR)) evSc
  subst m28
  obtain ⟨hm29, -, hSameLds⟩ := assert_same_u8s_refines hd.logDegrees
    (Refine.repNatList_mono e23 hHldsR) (Refine.repNatList_mono e23 hPldsR) evSu
  subst m29
  obtain ⟨hm30, -, hLdOk⟩ := assert_log_degrees_ok_refines q.logDegrees
    (Refine.repNatList_mono e23 hPldsR) evLdok
  subst m30
  obtain ⟨hm31, hCoVal⟩ := count_ones_refines q.active (Refine.repNatList_mono e23 hPactR) evCo
  subst m31; subst hCoVal
  obtain ⟨hm32, hLldVal⟩ := len_at (t := .field) (by decide +kernel)
    (Refine.repNatList_mono e23 hPldsR) evLld
  subst m32; subst hLldVal
  have hCoLe : countOnes q.active ≤ q.active.toL.length := by
    rw [← natListLen_toL']; exact countOnes_le q.active hBits1
  have hCoEqLds : countOnes q.active = natListLen q.logDegrees := by
    rw [natListLen_toL']
    exact natCast_inj (canon_of_lt (by omega)) (lt_trans wfPlds.1 hpB) (Value.field.inj hCoEq)
  -- opt_commit_cap and prepMatch
  obtain ⟨x33, hPcapR⟩ := opt_commit_cap_rep (Refine.repOptCommit_mono e23 hComR) evPcap
  have e33 := e23.trans x33
  have hPm : ((S.prepCommit = .noCommit ∧ q.preprocessedOpened = .noPreprocessed) ∨
      (∃ c rd, S.prepCommit = .someCommit c ∧ q.preprocessedOpened = .somePreprocessed rd)) ∧
      m34 = m33 := by
    cases segPm with
    | NoCommit hc hpo _ hh _ =>
      cases hSc : S.prepCommit with
      | someCommit _ =>
        rw [hSc] at hComR; simp only [Refine.RepOptCommit] at hComR
        obtain ⟨_, hv', -⟩ := hComR; rw [hv'] at hc; simp at hc
      | noCommit =>
        cases hPp : q.preprocessedOpened with
        | somePreprocessed _ =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR
          obtain ⟨_, hv', -⟩ := hPpoR; rw [hv'] at hpo; simp at hpo
        | noPreprocessed => exact ⟨.inl ⟨rfl, rfl⟩, hh⟩
    | SomeCommit _ _ _ hc hpo _ hh _ =>
      cases hSc : S.prepCommit with
      | noCommit =>
        rw [hSc] at hComR; simp only [Refine.RepOptCommit] at hComR
        rw [hComR] at hc; simp at hc
      | someCommit c =>
        cases hPp : q.preprocessedOpened with
        | noPreprocessed =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR
          rw [hPpoR] at hpo; simp at hpo
        | somePreprocessed rd => exact ⟨.inr ⟨c, rd, rfl, rfl⟩, hh⟩
  obtain ⟨hPrepMatch, hm34⟩ := hPm
  subst m34
  -- shard_fiat_shamir
  have hShardInpOk : Refine.Transcript.ShardInputOk inp shard q.commitments.stage2 q.intermediateAccs := by
    unfold Refine.Transcript.ShardInputOk
    rw [CompressWrapSpec.byteListLen_append, byteListLen_accsOnto, byteListLen]
    have hcap := Refine.Transcript.len_snocCap_le (snocU64 inp (u64BytesOfU32 shard)) q.commitments.stage2
    have hu64 : byteListLen (snocU64 inp (u64BytesOfU32 shard)) = byteListLen inp + 8 := by
      simp [snocU64, CompressWrapSpec.byteListLen_append, byteListLen]
    omega
  obtain ⟨x35, hSfsOk, hPzi32, vA, vZ, vI, hSfsR, hAlphaR, hZetaR, hPziR⟩ :=
    Refine.Transcript.shard_fiat_shamir_refinesF (RepBytes.mono e33 hInp) hShard
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hS2cR))
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hQcR))
      ((repExtList_iff_rep).2 (Refine.repExtList_mono e33 hPaccR))
      hShardInpOk (hsamp.mono (sub% hcl)) evSfs
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hSfsR
  obtain ⟨hvA, hvZ, hvI⟩ := hSfsR
  subst vA; subst vZ; subst vI
  have e35 := e33.trans x35
  -- ext_is_zero zeta = 0
  obtain ⟨x36, hZ0Eq⟩ := ext_is_zero_refines hZetaR evZeta0
  have hZetaNz : extIsZero (shardFiatShamirF fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta = 0 := by
    rcases WireBridge.extIsZero_zero_or_one _ with e | e
    · exact e
    · rw [e] at hZ0Eq; rw [hZ0Eq] at hZeta0; simp [natV] at hZeta0
  have e36 := e35.trans x36
  -- claims_acc
  obtain ⟨hLv, hLchOk⟩ := (repExt_iff_rep).2 hLch
  obtain ⟨hFv, hFchOk⟩ := (repExt_iff_rep).2 hFch
  subst lv; subst fv
  have hZeroV : Value.tuple [Value.field 0, Value.field 0, Value.field 0] = extV extZero := by
    simp [extV, extZero, natV]
  rw [hZeroV] at evClAcc
  obtain ⟨hm37, hClAccOk, hVacc0, hAcc0Ok⟩ := claims_acc_refines hd.claims extOk_zero hLchOk hFchOk
    (Refine.repU64ListList_mono e36 hHclR) evClAcc
  subst m37; subst vAcc0
  have xQd : Heap.Extends m36 mQd := evPow2.heap_extends.trans evQdOk.heap_extends
  have e36q := e36.trans xQd
  -- ood_loop
  have hOodAc := oodKeyOk_select S.circuits S.prepIndices q.active hOod hAcOk hApOk
  have hShort : RoundShort q.stage1Opened ∧ RoundShort q.stage2Opened ∧
      RoundShort q.quotientOpened ∧ PrepShort q.preprocessedOpened :=
    ⟨roundShort_of_wf wfPs1, roundShort_of_wf wfPs2, roundShort_of_wf wfPq, prepShort_of_wf wfPpo⟩
  obtain ⟨x38', hOodOk, -⟩ := ood_loop_refines
    (Refine.repSysCircuitList_mono (x33.trans (x35.trans (x36.trans xQd))) hAcR23)
    (Refine.repOptIdxList_mono (x33.trans (x35.trans (x36.trans xQd))) hApR23)
    (Refine.repNatList_mono e36q hPldsR)
    (Refine.repExtList_mono e36q hPaccR)
    (Refine.repOpenedRound_mono e36q hPs1R)
    (Refine.repOpenedRound_mono e36q hPs2R)
    (Refine.repPrepOpt_mono e36q hPpoR)
    (Refine.repOpenedRound_mono e36q hPqR)
    ⟨rfl, hAcc0Ok⟩ ⟨rfl, hLchOk⟩ ⟨rfl, hFchOk⟩
    ((repExt_iff_rep).1 (repExt_mono (x36.trans xQd) hAlphaR))
    ((repExt_iff_rep).1 (repExt_mono (x36.trans xQd) hZetaR))
    hOodAc hShort evOod.erase
  have x38 : Heap.Extends m36 m38 := xQd.trans x38'
  have e38 := e36.trans x38
  -- Extract round bounds from oodLoop = 1
  have hAcWidths : ∀ c ∈ (selectActiveCircuits S.circuits q.active).circuits.toL,
      c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧ c.stage2Width < 2 ^ 18 := by
    intro c hc
    have hcm := hAcMem c hc
    have hw := hSok.widths c (by rw [circuitsL_toL]; exact hcm)
    exact ⟨hw.1, hw.2, hS2w c hcm⟩
  obtain ⟨hB1, hB2, hBq, hBp⟩ := oodLoop_round_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ hAcWidths hOodOk
  -- Seg_rrcpjias (pinning = 0 vs pinning = 1)
  have hLdsU8 : RepU8List m38 q.logDegrees lP :=
    ⟨Refine.repNatList_mono e38 hPldsR, wfPlds.2⟩
  have hPinSeg : ∃ (mp fp : ExtGlListList),
      Heap.Extends m38 m39 ∧
      Refine.RepExtListList m39 mp xMp ∧
      Refine.RepExtListList m39 fp xFp ∧
      (S.params.pinning = 1 → pinningPointOk z0 q.logDegrees S.params.logBlowup = 1 ∧
        (splitPins (selectActiveCircuits S.circuits q.active).circuits
          (selectActivePrep S.prepIndices q.active).prepIndices pins).ok = 1 ∧
        mp = (splitPins (selectActiveCircuits S.circuits q.active).circuits
          (selectActivePrep S.prepIndices q.active).prepIndices pins).mains ∧
        fp = (splitPins (selectActiveCircuits S.circuits q.active).circuits
          (selectActivePrep S.prepIndices q.active).prepIndices pins).fixeds) ∧
      (S.params.pinning = 1 →
        ProofDes.ExtListListWf countBound mp ∧ ProofDes.ExtListListWf countBound fp ∧
        (∀ row ∈ mp.toL, extGlListLen row < 2 ^ 17) ∧
        (∀ row ∈ fp.toL, extGlListLen row < 2 ^ 17)) := by
    cases segPin with
    | n0 ma mb hp0 hres hma hmb hh _ =>
      have hp0' : S.params.pinning = 0 :=
        natCast_inj cpin (by simp [Canon, p]) (by simpa using Value.field.inj hp0)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      subst hh hmb hma
      refine ⟨.nil, .nil, (Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _),
        Refine.repExtListList_mono (Heap.Extends.snoc _ _) (Refine.Pcs.extListList_store_nil m38),
        Refine.Pcs.extListList_store_nil _, fun h1 => by omega, fun h1 => by omega⟩
    | n1 _ mA _ _ _ hp1 ePpt hPpt1 eSp _ =>
      have hp1' : S.params.pinning = 1 :=
        natCast_inj cpin (by simp [Canon, p]) (by simpa using Value.field.inj hp1)
      obtain ⟨xA, -, hPptOk⟩ := pinning_point_ok_refines (Refine.repExt_mono e38 hZ0) hLdsU8
        hSok.1 ePpt
      obtain ⟨xB, hSpOk, mv, fv, hSpR, hMpR, hFpR⟩ := split_pins_refines _
        (Refine.repSysCircuitList_mono ((x33.trans (x35.trans (x36.trans x38))).trans xA) hAcR23)
        (Refine.repOptIdxList_mono ((x33.trans (x35.trans (x36.trans x38))).trans xA) hApR23)
        (Refine.repExtListList_mono (e38.trans xA) hPins) eSp
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hSpR
      obtain ⟨rfl, rfl⟩ := hSpR
      obtain ⟨hMw, hFw, hM17, hF17⟩ :=
        splitPins_wf_and_bounds _ _ _ wfPins (hPinsSmall hp1') hSpOk
      exact ⟨_, _, xA.trans xB, hMpR, hFpR, fun _ => ⟨hPptOk, hSpOk, rfl, rfl⟩,
        fun _ => ⟨hMw, hFw, hM17, hF17⟩⟩
  obtain ⟨mp, fp, x39, hMpR, hFpR, hPinEq, hPinWf⟩ := hPinSeg
  have e39 := e38.trans x39
  -- Build PcsWf and byteListLen < 2^60 for pcs_fri_verify_refinesF!
  have hNumCirc : q.intermediateAccs.toL.length = natListLen q.logDegrees := by
    rw [← hCoEqLds, ← selectActiveCircuits_len S.circuits q.active hBits1 hAcOk, hAcLenEq',
      extGlListLen_toL', extsL_toL]
  have hNumCirc28 : q.intermediateAccs.toL.length < 2 ^ 28 := by omega
  have hS1Pin : ProofDes.OpenedRoundWf countBound (pinStage1 S.params.pinning q.stage1Opened mp) ∧
      RoundBounded (2 ^ 16) 3 (2 ^ 17) (pinStage1 S.params.pinning q.stage1Opened mp) := by
    unfold pinStage1
    by_cases hp1 : S.params.pinning = 1
    · simp only [hp1, ↓reduceIte]
      obtain ⟨hMw, -, hM17, -⟩ := hPinWf hp1
      exact appendPinRows_wf_and_bounds q.stage1Opened mp (2 ^ 16) wfPs1
        (roundBounded_mono (by omega) (le_refl _) (le_refl _) hB1) hMw hM17
    · simp only [hp1, ↓reduceIte]
      exact ⟨wfPs1, roundBounded_mono (by omega) (by omega) (by omega) hB1⟩
  have hPoPin : ProofDes.PrepWf countBound (pinPrep S.params.pinning q.preprocessedOpened fp) ∧
      ∀ rd, pinPrep S.params.pinning q.preprocessedOpened fp = .somePreprocessed rd →
        RoundBounded (2 ^ 16) 3 (2 ^ 17) rd := by
    unfold pinPrep
    by_cases hp1 : S.params.pinning = 1
    · simp only [hp1, ↓reduceIte]
      cases hPpo : q.preprocessedOpened with
      | noPreprocessed => exact ⟨trivial, fun _ hc => by cases hc⟩
      | somePreprocessed rd0 =>
        rw [hPpo] at wfPpo
        obtain ⟨-, hFw, -, hF17⟩ := hPinWf hp1
        obtain ⟨hwf', hb'⟩ := appendPinRows_wf_and_bounds rd0 fp (2 ^ 16) wfPpo
          (roundBounded_mono (by omega) (le_refl _) (le_refl _) (hBp rd0 hPpo)) hFw hF17
        exact ⟨hwf', fun _ hc => by cases hc; exact hb'⟩
    · simp only [hp1, ↓reduceIte]
      exact ⟨wfPpo, fun rd hrd => roundBounded_mono (by omega) (by omega) (by omega) (hBp rd hrd)⟩
  have hPcsWf : PcsWf (pinStage1 S.params.pinning q.stage1Opened mp) q.stage2Opened q.quotientOpened
      (pinPrep S.params.pinning q.preprocessedOpened fp) q.openingProof q.logDegrees :=
    ⟨hS1Pin.1, wfPs2, wfPq, hPoPin.1, wfPfri, wfPlds⟩
  have hObsLt : byteListLen (byteListAppend
      (shardFiatShamirF fuel inp shard q.commitments.stage2 q.commitments.quotient
        q.intermediateAccs).postZetaInput
      (pcsObs (pinStage1 S.params.pinning q.stage1Opened mp) q.stage2Opened q.quotientOpened
        (pinPrep S.params.pinning q.preprocessedOpened fp))) < 2 ^ 60 := by
    rw [CompressWrapSpec.byteListLen_append, hPzi32]
    unfold pcsObs
    have hLpo : byteListLen (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil) ≤
        24 * (2 ^ 16) * 3 * (2 ^ 17) := by
      cases hEq : pinPrep S.params.pinning q.preprocessedOpened fp with
      | noPreprocessed => simp [prepOnto]
      | somePreprocessed rd =>
        have h := byteListLen_roundOnto_le rd .nil (hPoPin.2 rd hEq)
        simp only [prepOnto, byteListLen, Nat.add_zero] at h ⊢
        exact h
    have hLq := byteListLen_roundOnto_le q.quotientOpened
      (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)
      (roundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hBq)
    have hLs2 := byteListLen_roundOnto_le q.stage2Opened
      (roundOnto q.quotientOpened (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil))
      (roundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hB2)
    have hLs1 := byteListLen_roundOnto_le (pinStage1 S.params.pinning q.stage1Opened mp)
      (roundOnto q.stage2Opened
        (roundOnto q.quotientOpened (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)))
      hS1Pin.2
    omega
  -- Invoke pcs_fri_verify_refinesF!
  obtain ⟨hZv, hZ0Ok⟩ := (repExt_iff_rep).2 hZ0
  subst zv
  have hZetaR39 : Refine.RepExt m39 (shardFiatShamirF fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta xZeta :=
    (repExt_iff_rep).1 (repExt_mono (x36.trans (x38.trans x39)) hZetaR)
  obtain ⟨hXzeta, hZetaOk⟩ := hZetaR39
  subst xZeta
  have hNcV : (Value.field (q.intermediateAccs.toL.length : F) : SourceValue F) =
      natV q.intermediateAccs.toL.length := rfl
  rw [hNcV] at evPcs
  have hFri39 : Refine.RepFriProof m39 q.openingProof
      (.construct "ProofDeserialize::FriProof" "Mk" [xFc, xCpw, xFio, xFcpo, xFfp, xQpw]) := by
    rw [← hfPeq]; exact Refine.repFriProof_mono e39 hPfriR
  obtain ⟨x40, hPin01, hPinsFit, hPcsOkFn⟩ := pcs_fri_verify_refinesF
    (RepBytes.mono (x36.trans (x38.trans x39)) hPziR)
    (Refine.repOpenedRound_mono e39 hPs1R)
    (Refine.repOpenedRound_mono e39 hPs2R)
    (Refine.repOpenedRound_mono e39 hPqR)
    (Refine.repPrepOpt_mono e39 hPpoR)
    hFri39
    (Refine.repMerkleCap_mono e39 hS1cR)
    (Refine.repMerkleCap_mono e39 hS2cR)
    (Refine.repMerkleCap_mono e39 hQcR)
    (Refine.repMerkleCap_mono (x35.trans (x36.trans (x38.trans x39))) hPcapR)
    (Refine.repOptIdxList_mono (x33.trans (x35.trans (x36.trans (x38.trans x39)))) hApR23)
    ⟨Refine.repNatList_mono e39 hPldsR, wfPlds.2⟩
    hZetaOk hZ0Ok hMpR hFpR hNumCirc hNumCirc28
    (by have := hSok.1; omega) cnq (by have := hKf.cp_le; omega) (by have := hKf.qp_le; omega)
    cpin hPcsWf hObsLt (hb.mono (sub% hcl)) (hsamp.mono (sub% hcl)) evPcs
  have hPcsOk := hPcsOkFn hPcs1
  -- last_acc
  have e40 := e39.trans x40
  obtain ⟨hm41, -, hLastR⟩ := last_acc_refines q.intermediateAccs
    ((repExtList_iff_rep).2 (Refine.repExtList_mono e40 hPaccR)) evLast
  -- Assemble verifyShardWithFloorF fuel 1 = { ok := 1, lastAcc := lastAcc q.intermediateAccs }
  have hPoEq : pinnedOpenings S.params.pinning z0 q.logDegrees S.params.logBlowup
      (selectActiveCircuits S.circuits q.active).circuits
      (selectActivePrep S.prepIndices q.active).prepIndices pins q.stage1Opened q.preprocessedOpened =
      { ok := 1
        stage1 := pinStage1 S.params.pinning q.stage1Opened mp
        prepOpt := pinPrep S.params.pinning q.preprocessedOpened fp } := by
    rcases hPin01 with hp0 | hp1
    · exact pinnedOpenings_unpinned (by omega) z0 q.logDegrees S.params.logBlowup _ _ pins
        q.stage1Opened q.preprocessedOpened mp fp
    · obtain ⟨hPpt, hSp, rfl, rfl⟩ := hPinEq hp1
      rw [hp1]
      exact pinnedOpenings_pinned hPpt hSp (hPinsFit hp1)
  have hShardEq : verifyShardWithFloorF fuel 1 S hd shard q inp lch fch z0 pins =
      { ok := 1, lastAcc := lastAcc q.intermediateAccs } := by
    unfold verifyShardWithFloorF
    have hLbGe1 : ¬ (S.params.logBlowup < 1) := by have := hKf.lb_pos; omega
    have hNqGe1 : ¬ (S.params.numQueries < 1) := by have := hKf.nq_pos; omega
    have hCpLe32 : ¬ (S.params.commitPowBits > 32) := by have := hKf.cp_le; omega
    have hQpLe32 : ¬ (S.params.queryPowBits > 32) := by have := hKf.qp_le; omega
    simp only [hChEq, hMlaEq, hLfEq, hLbGe1, hNqGe1, hCpLe32, hQpLe32, hFloor, hNcPos, hS1Len,
      hS2Len, hQLen, hBits1, hActLenEq', hAcOk, hApOk, hAcLenEq', hSameAct, hSameCap, hSameLds,
      hLdOk, hCoEqLds, hSfsOk, hZetaNz, hClAccOk, hOodOk, hPoEq, hPcsOk,
      bne_self_eq_false, Nat.one_ne_zero, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    rcases hPrepMatch with ⟨h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> simp [h1, h2]
  rw [hShardEq]
  exact ⟨extAll, rfl, by rw [hm41]; exact (repExt_iff_rep).1 hLastR⟩

/-- Specialization of `verify_shard_refinesF` at `fuel = 64` (strict `verifyShardWithFloor 1`). -/
theorem verify_shard_refines_64
    {S : SysKey} {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    {sv hv qv iv lv fv zv nv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hHd : Refine.RepShardHeader h hd hv) (wfHd : ProofDes.ShardHeaderWf countBound hd)
    (hShard : shard < 2 ^ 32)
    (hQ : Refine.RepProof h q qv) (wfQ : ProofDes.ShardProofWf countBound q)
    (hInp : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hLch : Refine.RepExt h lch lv) (hFch : Refine.RepExt h fch fv)
    (hZ0 : Refine.RepExt h z0 zv)
    (hPins : Refine.RepExtListList h pins nv) (wfPins : ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (ob : ObsFn W "StarkVerifier::verify_shard"
      [sv, hv, natV shard, qv, iv, lv, fv, zv, nv] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound 64 cs) :
    Heap.Extends h h' ∧
      (verifyShardWithFloor 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h' (verifyShardWithFloor 1 S hd shard q inp lch fch z0 pins).lastAcc r := by
  rw [← verifyShardWithFloorF_64]
  exact verify_shard_refinesF hS hSok hOod hS2w hHd wfHd hShard hQ wfQ hInp hInpLen
    hLch hFch hZ0 hPins wfPins hPinsSmall ob hb hsamp

/-- info: 'Refine.StarkVerifier.verify_shard_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_shard_refinesF

/-- info: 'Refine.StarkVerifier.verify_shard_refines_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_shard_refines_64

end Refine.StarkVerifier
