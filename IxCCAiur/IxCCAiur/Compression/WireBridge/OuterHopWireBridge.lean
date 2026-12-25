import IxCCAiur.Compression.WireBridge.OuterHopWeak
import IxCCAiur.Compression.WireBridge.PcsRunMulti
import IxCCAiur.Compression.WireBridge.PcsBridgeMulti
import IxCCAiur.Compression.WireBridge.PcsTranscriptMulti

/-! # Closed multi-arity outer-hop wire bridge (`WireBridge.OuterHopWireBridge`)

Composes the outer-hop pre-PCS infrastructure (`WireBridge.OuterHopWeak`, `OuterShardFacts`,
`outerSegProfile`, `outerTiling2Profile`, and their `Preset.balanced` counterparts) with the
multi-arity PCS tensor bridge (`WireBridge.PcsRunMulti`, `WireBridge.PcsBridgeMulti`,
`WireBridge.PcsTranscriptMulti`) to discharge the `hpcs` callback of every outer-hop entry point
uniformly over `1 ≤ maxLogArity ≤ 3` and arbitrary `logFinalPolyLen`.

Key components:

* **Per-shard input layout and PCS acceptance**:
  - `inputLayoutOk_of_outerShardFacts` derives `inputLayoutOk` directly from `OuterShardFacts`
    (generalizing `inputLayoutOk_of_shard` from `shardMirrorShapeOk` / `logFinalPolyLen = 0` to
    `OuterPcsMirrorShape`, using `verifyShard_floorParams` and `keyCircuits_of_check` for the
    constraint-degree bound and `Stark.shapeOkWith` for non-emptiness of an active fixed round).
  - `verifyClaimsFromTensorMultiArity_of_outerShardFacts` and `outerShardPcsOk_of_facts` discharge
    `pcsBufferOkMulti` via `pcsBufferOkMulti_of_scheduleOfShape`, `inputLayoutOk` via
    `inputLayoutOk_of_outerShardFacts`, and `1 ≤ m.params.maxLogArity ≤ 3` via
    `verifyShard_floorParams`, leaving only `shardCanonicalScheduleOk m p = true` (plus
    `P.multiArity = decide (1 < k.params.maxLogArity)`, discharged from `KeyChecks.pinnedGateOk`
    via `profile_multiArity_eq_of_fri`).
* **Batch-level canonical schedule**: `batchCanonicalScheduleOk` and `rootCanonicalScheduleOk`
  check `shardCanonicalScheduleOk` on every shard decoded by `readBatchProof 1` against
  `readSystem`.
* **Closed outer-hop entry points**: `verifyBytesPinned{With,Weak,}_of_outerRoot_multi`,
  `verifyBytesPinned{With,Weak,}_{seg,segBalanced,tiling2,tiling2Balanced}_of_outerRoot_multi`,
  `verifyBytesPinned{With,Weak,}_of_outerCore_multi`, and
  `verifyBytesPinned{With,Weak,}_of_outerRecursionEntry_multi` (preserving the packed BLAKE3 digest
  equalities for `kb` and `cb`), with zero remaining `hpcs` callback.

## Remaining gap

Beyond the static key/profile checks, preamble coverage, and stream-size bounds
(`kb.size < 2 ^ 40`, `pb.size < 2 ^ 40`), the sole remaining gap between mirror acceptance
(`verifyMultiStarkProofPure = 1`) and `P.verifyBytesPinnedWeak = true` for `maxLogArity ∈ {2, 3}`
is the in-circuit `canonicalScheduleOk` assertion (isolated here as the single boolean predicate
`rootCanonicalScheduleOk kb pb = true`, pending the corresponding circuit check). For strong
`P.verifyBytesPinned = true`, callers additionally supply the per-circuit quotient-domain bound
`ld + Nat.log2 qd ≤ 32 - k.params.logBlowup`, whereas `P.verifyBytesPinnedWeak = true` does not
require that bound.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding
open Ix.Cert.MultiStark

/-! ## Per-shard input layout and PCS acceptance from `OuterShardFacts` -/

open Cryptix.CertiFRI.Exec.Stark in
/-- Derive `inputLayoutOk` directly from `OuterShardFacts qlog`, generalizing
`inputLayoutOk_of_shard` from `shardMirrorShapeOk` (`logFinalPolyLen = 0`, `maxLogArity = 1`) to
arbitrary `logFinalPolyLen` and `maxLogArity` via `OuterPcsMirrorShape`. -/
theorem inputLayoutOk_of_outerShardFacts {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    (f : OuterShardFacts qlog k m S mb a i h p P') :
    inputLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P') P'.openingProof =
      true := by
  let bc := batchChallenges m mb.headers mb.messages mb.pinned
  let pinsM := nextPins (restPinsN mb.pinned i)
  let pins := a.pinned.getD i #[]
  let ζ := (mainChallenges challenger3V6Batch (shardState k S a i) P').zeta
  let z0 := (zOf (v6BatchInit k) S a).1
  have hrel := f.keyRel
  have hchk := f.keyCheck
  have hs := f.toPinned
  have hrank := f.ranked
  have hfixed := f.fixedOk
  have hp1 := f.pinning
  have hok := f.shardOk
  have hP := f.shardRel
  have hpr : ExtListListRel pinsM pins := pins_rel f.batchRel.2 i
  have hshape := f.shapeOk
  have hpins := f.shardPins
  have hfa := f.fixedActive
  have hlay := f.proofLayout
  have hbuf := f.pcsBuffer
  have hK : ∀ kc ∈ k.circuits.toList, kc.maxConstraintDegree ≤ 33 := by
    have hlb4 : k.params.logBlowup ≤ 4 := by
      rw [← hrel.1.1]
      exact (verifyShard_floorParams hok).2.2.2.2.1
    intro kc hkc
    exact (keyCircuits_of_check hchk hlb4 kc hkc).2.2
  have hsa := verifyShard_core_sound
    (show (verifyShard m h i p bc.input bc.lch bc.fch bc.z0 pinsM).ok = 1 from hok)
  obtain ⟨hsc, hsp, -⟩ := verifyShard_select hok
  have hpo := hsa.pinned_openings_ok
  rw [hp1] at hpo
  obtain ⟨-, hnone, hsome⟩ := pinnedOpenings_parts hpo
  have hFix := fixedClaimsRel_of_pinnedWith hrel hchk hs hrank hP hshape hfa hsc hsp
    hsa.prep_presence_match hpr hpins hpo ζ z0
  have hcl := f.claimsShape
  have hsd := shapeDegrees_of_claimsShapeOk hP hcl
  have hshapeEq := claimShape_openingClaimsPinnedWith S P' hshape hfixed ζ z0 pins hpins
  have hdeg : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
  rw [hdeg] at hshapeEq
  have hlb : S.fri.logBlowup = m.params.logBlowup := by
    rw [toPinnedSystem_fri hs, hrel.1.1]
    rfl
  have hLD : natListToList p.logDegrees = P'.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  obtain ⟨hasz, hldsz, -, -⟩ := shapeOk_facts hshape
  have htl := toList_openingClaimsPinned S P' ζ z0 pins
  have hsize3 : (openingClaimsPinned S P' ζ z0 pins).size =
      3 + ((openingClaimsPinned S P' ζ z0 pins).toList.drop 3).length := by
    have := congrArg List.length htl
    simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList] at this
    omega
  have hAprep : (mirrorShardArgs m mb i p).prepOpt =
      (pinnedOpenings 1 bc.z0 p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt := by
    show (pinnedOpenings m.params.pinning _ _ _ _ _ _ _ _).prepOpt = _
    rw [hp1]
  have hmax : (natListToList (heightsAll p.logDegrees m.params.logBlowup)).foldr max 0 =
      (mirrorShardArgs m mb i p).logGmax :=
    f.mirrorShape.logGmaxEq.symm
  have hn : logMaxHeight S.fri.logBlowup (claimShape (openingClaimsPinned S P' ζ z0 pins)) =
      (mirrorShardArgs m mb i p).logGmax := by
    rw [hlb, logMaxHeight_eq hsd, hmax]
  have hall : ∀ x ∈ natListToList p.logDegrees,
      x + m.params.logBlowup ≤ (mirrorShardArgs m mb i p).logGmax := by
    intro x hx
    rw [← hmax, natListToList_heightsAll]
    exact le_foldr_max (List.mem_map_of_mem hx)
  have hprepD : prepDepth (mirrorShardArgs m mb i p) ≤ (mirrorShardArgs m mb i p).logGmax := by
    show heightsMax (heightsPrep p.logDegrees m.params.logBlowup
      (selectActivePrep m.prepIndices p.active).prepIndices) ≤ _
    rw [heightsMax_eq_foldr, natListToList_heightsPrep]
    refine foldr_max_le fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hall y (prepLds_mem _ _ y hy)
  have hcount : (openingClaimsPinned S P' ζ z0 pins).size =
      3 + prepCount (mirrorShardArgs m mb i p).prepOpt := by
    rw [hsize3, hAprep]
    rcases hsa.prep_presence_match with ⟨-, hpp⟩ | ⟨_, r, -, hpp⟩
    · have h3 : (openingClaimsPinned S P' ζ z0 pins).toList.drop 3 = [] := by
        have hfix' := hFix
        rw [hnone hpp] at hfix'
        exact hfix'
      rw [h3, hnone hpp]
      rfl
    · obtain ⟨-, hpo'⟩ := hsome r hpp
      have hfix' := hFix
      rw [hpo'] at hfix'
      obtain ⟨_, _, h3, -⟩ := hfix'
      rw [h3, hpo']
      rfl
  have hio : P'.openingProof.inputOpenings.size = (openingClaimsPinned S P' ζ z0 pins).size := by
    have hl := hlay
    simp only [proofLayoutOk, Bool.and_eq_true, beq_iff_eq] at hl
    rw [hl.1]
    simp [claimShape]
    rfl
  have hne : (activeIndices P'.active).length ≠ 0 := by
    have hcl' := hcl
    simp only [claimsShapeOk, Bool.and_eq_true] at hcl'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcl'
    obtain ⟨x, hx⟩ : ∃ x, x ∈ (claimShape (openingClaimsPinned S P' ζ z0 pins)).flatten := by
      cases hh : (claimShape (openingClaimsPinned S P' ζ z0 pins)).flatten with
      | nil => rw [hh] at hfl; simp at hfl
      | cons x _ => exact ⟨x, List.mem_cons_self⟩
    have h1 := hsd.1 x hx
    rw [hLD] at h1
    have hpos := List.length_pos_of_mem h1
    rw [Array.length_toList] at hpos
    omega
  have hF := hP.2.2.2.2.2.2.1
  have hW := (inputWidthsOk_spec _ _ _ _ _).mp f.mirrorShape.inputWidths
  change inputLayoutOk (mirrorShardArgs m mb i p) S.fri (openingClaimsPinned S P' ζ z0 pins)
    P'.openingProof = true
  simp only [inputLayoutOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨hcount, hn⟩, hprepD⟩, fun b hb => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, (openingClaimsPinned S P' ζ z0 pins)[b]? = some c :=
    ⟨_, Array.getElem?_eq_getElem hb⟩
  obtain ⟨o, ho⟩ : ∃ o, P'.openingProof.inputOpenings[b]? = some o :=
    ⟨_, Array.getElem?_eq_getElem (hio ▸ hb)⟩
  rw [hc, ho]
  show batchLayoutOk _ _ _ b c o = true
  obtain ⟨bo, hbo, hrelo⟩ := LRel.getElem?_some_right hF.2.2.1
    (show P'.openingProof.inputOpenings.toList[b]? = some o by rw [Array.getElem?_toList]; exact ho)
  obtain ⟨w, hwb, hwo⟩ : ∃ w,
      [keyMainWidths (selectActiveCircuits m.circuits p.active).circuits,
        keyStage2Widths (selectActiveCircuits m.circuits p.active).circuits,
        keyQuotientWidths (selectActiveCircuits m.circuits p.active).circuits,
        keyPrepWidths (selectActiveCircuits m.circuits p.active).circuits
          (selectActivePrep m.prepIndices p.active).prepIndices][b]? = some w ∧
        OpeningWidths bo w := by
    rcases hW with hW | hW
    · obtain ⟨w, hw1, hw2⟩ := LRel.getElem?_some hW hbo
      refine ⟨w, ?_, hw2⟩
      have hb3 : b < 3 := by simpa using (List.getElem?_eq_some_iff.mp hw1).1
      obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      all_goals simpa using hw1
    · exact LRel.getElem?_some hW hbo
  have hcomm : ∀ {j : Nat} {c' : CommitmentOpening GoldilocksExt3 Digest},
      (openingClaimsPinned S P' ζ z0 pins)[j]? = some c' → j < 3 →
      c'.commitment = [P'.stage1Commit, P'.stage2Commit, P'.quotientCommit].getD j default := by
    intro j c' hjc hj
    rw [← Array.getElem?_toList, htl] at hjc
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals
      simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hjc
      subst hjc
      rfl
  obtain rfl | rfl | rfl | rfl | h4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ 4 ≤ b := by omega
  · have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.1
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD0, traceShapes_widths, keyMainWidths_eq]
      exact selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.mainWidth) fun _ _ _ hcRel =>
        hcRel.1
  · have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.2.1
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD1, traceShapes_widths, keyStage2Widths_eq]
      exact selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.stage2Width)
        fun _ _ _ hcRel => hcRel.2.2.2.2.2.2.2.2.2
  · have hcom := hcomm hc (by decide)
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · rw [hcom]; exact hP.2.2.2.1
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_size]; exact hne
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_heights _ _ _ _ _ hldsz]
      show _ = natListToList (heightsAll p.logDegrees m.params.logBlowup)
      rw [natListToList_heightsAll, hLD, hlb]
    · exact hmax
    · rw [hshapeEq, starkShapePinned_getD2, traceShapes_widths, keyQuotientWidths_eq]
      refine selected_map_eq hrel hs hP.1 hasz hsc _ (fun C => C.quotientDegree * 3)
        fun x y hy hcRel => ?_
      rw [hcRel.2.2.2.1, quotientDegreeOf_eq (hK y hy)]
      show _ = (max y.maxConstraintDegree 2 - 1).nextPowerOfTwo * 3
      omega
  · rcases hsa.prep_presence_match with ⟨-, hpp⟩ | ⟨cm, r, hmc, hpp⟩
    · exfalso
      rw [hcount, hAprep, hnone hpp] at hb
      simp [prepCount] at hb
    obtain ⟨happ, hpo'⟩ := hsome r hpp
    have hfix' := hFix
    rw [hpo'] at hfix'
    obtain ⟨c4, fl, h3, hmat, hlds, hround⟩ := hfix'
    obtain ⟨dg, hdg, hcm⟩ : ∃ dg, S.preprocessedCommit = some dg ∧
        cm = .cons (digestBytesOf dg) .nil := by
      have hcr := hrel.2.2.1
      rw [hmc] at hcr
      rcases (pinnedSystem_spec hs).2 with ⟨hk0, -⟩ | ⟨_, dg, hk0, hcap, hsys⟩
      · rw [hk0] at hcr; exact hcr.elim
      · rw [hk0] at hcr
        refine ⟨dg, hsys, ?_⟩
        simp only [CommitRel, hcap] at hcr
        cases cm with
        | nil => simp [digestBytesListToList, LRel] at hcr
        | cons x rest =>
          cases rest with
          | cons _ _ => simp [digestBytesListToList, LRel] at hcr
          | nil =>
            simp only [digestBytesListToList, LRel, DigestRel, and_true] at hcr
            rw [hcr]
    have hcc : c = c4 := by
      have h0 : ((openingClaimsPinned S P' ζ z0 pins).toList.drop 3)[0]? = some c := by
        rw [List.getElem?_drop]
        simpa using hc
      rw [h3] at h0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      exact h0.symm
    subst hcc
    have hc4 : c.commitment = dg := by
      have hd := drop3_openingClaimsPinned P' ζ z0 pins hdg
      rw [h3] at hd
      simp only [List.cons.injEq, and_true] at hd
      rw [hd]
    have hfl : fl ≠ [] := by
      intro h0
      rw [h0] at hround
      have hr0 : r ≠ .nil := by
        rintro rfl
        have hsh' := hshape
        unfold Stark.shapeOkWith at hsh'
        simp only [Bool.and_eq_true, beq_iff_eq] at hsh'
        have hcommitEq : S.preprocessedCommit.isNone =
            ((S.preprocessedIndices.toList.filter Option.isSome).length == 0) :=
          hsh'.1.1.1.1.1.1.1.2
        have hPprep : P'.preprocessedOpened.size =
            (S.preprocessedIndices.toList.filter Option.isSome).length :=
          hsh'.1.1.1.1.1.1.2
        have hprel := hP.2.2.2.2.2.2.2.2.1
        rw [hpp] at hprel
        have hsz0 : P'.preprocessedOpened.size = 0 := by
          cases hpl : P'.preprocessedOpened.toList with
          | nil => rw [← Array.length_toList, hpl]; rfl
          | cons _ _ => simp only [PrepRel, RoundRel, openedRoundToList, hpl, LRel] at hprel
        rw [hdg, Option.isNone_some, ← hPprep, hsz0] at hcommitEq
        cases hcommitEq
      have hne' := appendPinRows_round_ne hr0 happ
      cases hh : openedRoundToList (appendPinRows r (splitPins
          (selectActiveCircuits m.circuits p.active).circuits
          (selectActivePrep m.prepIndices p.active).prepIndices pinsM).fixeds).round with
      | nil => exact hne' hh
      | cons _ _ => rw [hh] at hround; exact hround
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hwb
    subst hwb
    refine batchLayoutOk_of hc hbuf ?_ ?_ ?_ ?_ hrelo hwo ?_
    · show optCommitCap m.prepCommit = _
      rw [hmc, hc4]
      exact hcm
    · rw [claimShape_getD hc, batchDims_size, List.length_map, hmat, List.length_map]
      exact fun h0 => hfl (List.eq_nil_of_length_eq_zero h0)
    · rw [claimShape_getD hc, batchDims_heights, List.map_map, hmat, List.map_map]
      show _ = natListToList (heightsPrep p.logDegrees m.params.logBlowup
        (selectActivePrep m.prepIndices p.active).prepIndices)
      rw [natListToList_heightsPrep, hlds, List.map_map, hlb]
      rfl
    · show (natListToList (heightsPrep p.logDegrees m.params.logBlowup
        (selectActivePrep m.prepIndices p.active).prepIndices)).foldr max 0 =
          heightsMax (heightsPrep p.logDegrees m.params.logBlowup
            (selectActivePrep m.prepIndices p.active).prepIndices)
      exact (heightsMax_eq_foldr _).symm
    · rw [hshapeEq, starkShapePinned_getD3 _ _ _ _ hdg, batchDims_widths, fixedShapesPinned_widths,
        certSel_range_eq_active S hasz hfa, keyPrepWidths_eq,
        activeSel_eq hrel hchk hs hP.1 hsc hsp, List.filterMap_map]
      rfl
  · exfalso
    have : prepCount (mirrorShardArgs m mb i p).prepOpt ≤ 1 := by
      cases (mirrorShardArgs m mb i p).prepOpt <;> simp [prepCount]
    omega

/-- Any profile whose FRI parameters equal `S.fri` (for `k.toPinnedSystem = some S`) has
`multiArity = decide (1 < k.params.maxLogArity)`. -/
theorem profile_multiArity_eq_of_fri {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hS : k.toPinnedSystem = some S) (hfri : P.fri = S.fri) :
    P.multiArity = decide (1 < k.params.maxLogArity) := by
  show decide (1 < P.fri.maxLogArity) = decide (1 < k.params.maxLogArity)
  rw [hfri, toPinnedSystem_fri hS]
  rfl

/-- Multi-arity tensor PCS acceptance for one shard directly from `OuterShardFacts` and
`shardCanonicalScheduleOk`, discharging `pcsBufferOkMulti` and `inputLayoutOk` automatically. -/
theorem verifyClaimsFromTensorMultiArity_of_outerShardFacts {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    (f : OuterShardFacts qlog k m S mb a i h p P')
    (hc : shardCanonicalScheduleOk m p = true) :
    verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
      (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
      (shardClaims k S a i P') P'.openingProof = true :=
  verifyClaimsFromTensorMultiArity_of_mirror_pinned f.keyRel f.keyCheck f.toPinned f.ranked
    f.fixedOk f.pinning f.shardOk f.shardRel f.batchChalRel f.shardLt f.shardBufSize f.z0Rel
    (pins_rel f.batchRel.2 i) f.shapeOk f.shardPins f.fixedActive hc f.tensorCap f.claimsShape
    f.pcsLayout f.witnessBytes (pcsBufferOkMulti_of_scheduleOfShape f.pcsBuffer)
    (inputLayoutOk_of_outerShardFacts f) f.openedBytes

/-- **Per-shard PCS obligation (`OuterShardPcsOk P.multiArity`) from `OuterShardFacts` and
`shardCanonicalScheduleOk`** (uniform over `1 ≤ m.params.maxLogArity ≤ 3`), discharging
`pcsBufferOkMulti` via `pcsBufferOkMulti_of_scheduleOfShape`, `inputLayoutOk` via
`inputLayoutOk_of_outerShardFacts`, and the arity bounds from `f.shardOk`. -/
theorem outerShardPcsOk_of_facts {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    {P : Profile}
    (f : OuterShardFacts qlog k m S mb a i h p P')
    (hc : shardCanonicalScheduleOk m p = true)
    (hma : P.multiArity = decide (1 < k.params.maxLogArity)) :
    OuterShardPcsOk P.multiArity S P' (a.pinned.getD i #[])
      (zOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.2 i := by
  have hma' : P.multiArity = (Pinned.aiurProfile k).multiArity := hma
  rw [OuterShardPcsOk, hma']
  exact pcs_of_mirror_pinned_multi f.keyRel f.keyCheck f.toPinned f.ranked f.fixedOk f.pinning
    f.shardOk f.shardRel f.batchChalRel f.shardLt f.shardBufSize f.z0Rel
    (pins_rel f.batchRel.2 i) f.shapeOk f.shardPins f.fixedActive hc f.tensorCap f.claimsShape
    f.pcsLayout f.witnessBytes (pcsBufferOkMulti_of_scheduleOfShape f.pcsBuffer)
    (inputLayoutOk_of_outerShardFacts f) f.openedBytes

/-! ## Batch-level and byte-level canonical-schedule predicates -/

/-- Every shard proof of `mb` satisfies `shardCanonicalScheduleOk` under `m`. -/
def batchCanonicalScheduleOk (m : SysKey) (mb : StarkWire.BatchProof) : Bool :=
  (shardProofListToList mb.proofs).all (shardCanonicalScheduleOk m)

theorem batchCanonicalScheduleOk_iff (m : SysKey) (mb : StarkWire.BatchProof) :
    batchCanonicalScheduleOk m mb = true ↔
      ∀ p ∈ shardProofListToList mb.proofs, shardCanonicalScheduleOk m p = true :=
  List.all_eq_true

theorem shardCanonicalScheduleOk_of_batch {m : SysKey} {mb : StarkWire.BatchProof}
    (h : batchCanonicalScheduleOk m mb = true) {i : Nat} {p : StarkWire.ShardProof}
    (hp : (shardProofListToList mb.proofs)[i]? = some p) :
    shardCanonicalScheduleOk m p = true :=
  List.all_eq_true.mp h p (List.mem_of_getElem? hp)

/-- Every shard proof of `readBatchProof 1` on `pb` satisfies `shardCanonicalScheduleOk` under
`readSystem` on `kb`. -/
def rootCanonicalScheduleOk (kb pb : ByteArray) : Bool :=
  batchCanonicalScheduleOk (readSystem (ofBytes kb.data.toList)).val
    (readBatchProof 1 (ofBytes pb.data.toList)).val

private theorem outerShardPcsOk_of_gate {qlog : Circuit Goldilocks → Nat}
    {kb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hS : k.toPinnedSystem = some S) (hgate : KeyChecks.pinnedGateOk P S = true)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (a : PinnedBatch) (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof)
    (P' : Wire.ShardProof) (_ : decodeBatchPinned pb = some a)
    (f : OuterShardFacts qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P') :
    OuterShardPcsOk P.multiArity S P' (a.pinned.getD i #[])
      (zOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.2 i := by
  have hfri : P.fri = S.fri := by
    simp only [KeyChecks.pinnedGateOk, Bool.and_eq_true, decide_eq_true_eq] at hgate
    exact hgate.2.symm
  exact outerShardPcsOk_of_facts f (shardCanonicalScheduleOk_of_batch hcan f.proofAt)
    (profile_multiArity_eq_of_fri hS hfri)

/-! ## Closed general outer-root bridges (`verifyRootBytesWithFloor 1`) -/

/-- **General `Profile.verifyBytesPinnedWith qlog` from `verifyRootBytesWithFloor 1`**, uniform
over `1 ≤ maxLogArity ≤ 3`, with the PCS callback fully discharged given
`rootCanonicalScheduleOk kb pb = true`. -/
theorem verifyBytesPinnedWith_of_outerRoot_multi {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedWith_of_outerRoot hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows hBlookup
    hcov hqdom (outerShardPcsOk_of_gate hS hgate hcan)

/-- **Weak `Profile.verifyBytesPinnedWeak` from `verifyRootBytesWithFloor 1`**, uniform over
`1 ≤ maxLogArity ≤ 3`, with no quotient-domain bound and the PCS callback discharged from
`rootCanonicalScheduleOk kb pb = true`. -/
theorem verifyBytesPinnedWeak_of_outerRoot_multi
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedWeak kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedWeak_of_outerRoot hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows hBlookup
    hcov (outerShardPcsOk_of_gate hS hgate hcan)

/-- **Strong `Profile.verifyBytesPinned` from `verifyRootBytesWithFloor 1`**, uniform over
`1 ≤ maxLogArity ≤ 3`, assuming `ld + Nat.log2 qd ≤ 32 - k.params.logBlowup` on every active
circuit and `rootCanonicalScheduleOk kb pb = true`. -/
theorem verifyBytesPinned_of_outerRoot_multi
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinned kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinned_of_outerRoot hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows hBlookup
    hcov hqdom (outerShardPcsOk_of_gate hS hgate hcan)

/-! ## Closed `outerSegProfile` and `outerSegProfileBalanced` bridges -/

/-- Segmented outer hop (`outerSegProfile k S`, `Preset.ultraZk`, `L = 10`) from
`verifyRootBytesWithFloor 1`, parametric in `qlog`, with the PCS callback discharged from
`rootCanonicalScheduleOk kb pb = true`. -/
theorem verifyBytesPinnedWith_seg_of_outerRoot_multi {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfile k S).verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedWith_seg_of_outerRoot hacc hk hS hfriS hadm hmw htb hkb hpb hnomem hunsegOk
    hwt hone hqdom fun _ _ _ _ _ _ f =>
      verifyClaimsFromTensorMultiArity_of_outerShardFacts f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt)

/-- Weak `Profile.verifyBytesPinnedWeak` for `outerSegProfile k S` (`Preset.ultraZk`, `L = 10`). -/
theorem verifyBytesPinnedWeak_seg_of_outerRoot_multi
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfile k S).verifyBytesPinnedWeak kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedWith_seg_of_outerRoot_multi (qlog := fun _ => 0) hacc hk hS hfriS hadm hmw htb
    hkb hpb hnomem hunsegOk hwt hone
    (fun _ _ _ ha hP' => outerQuotientDomainOk_weak_of_root hacc hk hS ha hP') hcan

/-- Strong `Profile.verifyBytesPinned` for `outerSegProfile k S` (`Preset.ultraZk`, `L = 10`). -/
theorem verifyBytesPinned_seg_of_outerRoot_multi
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfile k S).verifyBytesPinned kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinned_seg_of_outerRoot hacc hk hS hfriS hadm hmw htb hkb hpb hnomem hunsegOk
    hwt hone hqdom fun _ _ _ _ _ _ f =>
      verifyClaimsFromTensorMultiArity_of_outerShardFacts f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt)

/-- Segmented outer hop (`outerSegProfileBalanced k S`, `Preset.balanced`, `L = 8`) from
`verifyRootBytesWithFloor 1`, parametric in `qlog`. -/
theorem verifyBytesPinnedWith_segBalanced_of_outerRoot_multi {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfileBalanced k S).verifyBytesPinnedWith qlog kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedWith_segBalanced_of_root hacc hk hS hfriS hnomem hunsegOk hwt hone
    (fun a ha => (outerPrePcs_and_facts_of_root hacc hk hS hadm hmw htb hkb hpb ha
      (fun i P' => hqdom a i P' ha)).1)
    (fun a i p P' ha hp hP' => by
      obtain ⟨_, f⟩ := (outerPrePcs_and_facts_of_root hacc hk hS hadm hmw htb hkb hpb ha
        (fun i P' => hqdom a i P' ha)).2 i p P' hp hP'
      exact verifyClaimsFromTensorMultiArity_of_outerShardFacts f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt))

/-- Weak `Profile.verifyBytesPinnedWeak` for `outerSegProfileBalanced k S`
(`Preset.balanced`, `L = 8`). -/
theorem verifyBytesPinnedWeak_segBalanced_of_outerRoot_multi
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfileBalanced k S).verifyBytesPinnedWeak kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedWith_segBalanced_of_outerRoot_multi (qlog := fun _ => 0) hacc hk hS hfriS hadm
    hmw htb hkb hpb hnomem hunsegOk hwt hone
    (fun _ _ _ ha hP' => outerQuotientDomainOk_weak_of_root hacc hk hS ha hP') hcan

/-- Strong `Profile.verifyBytesPinned` for `outerSegProfileBalanced k S`
(`Preset.balanced`, `L = 8`). -/
theorem verifyBytesPinned_segBalanced_of_outerRoot_multi
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerSegProfileBalanced k S).verifyBytesPinned kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true := by
  rw [Profile.verifyBytesPinned_eq_with]
  exact verifyBytesPinnedWith_segBalanced_of_outerRoot_multi (qlog := Stark.quotientLog) hacc hk hS
    hfriS hadm hmw htb hkb hpb hnomem hunsegOk hwt hone
    (fun a i P' ha hP' ci pos hget => by
      rw [pinnedSystem_maxLogDegree hS]; exact hqdom a i P' ha hP' ci pos hget)
    hcan

/-! ## Closed `outerTiling2Profile` and `outerTiling2ProfileBalanced` bridges -/

/-- Pinned tiling2 outer hop (`outerTiling2Profile k S`, `Preset.ultraZk`, `L = 10`) from
`verifyRootBytesWithFloor 1`, parametric in `qlog`, with the PCS callback discharged from
`rootCanonicalScheduleOk kb pb = true`. -/
theorem verifyBytesPinnedWith_tiling2_of_outerRoot_multi {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2Profile k S).verifyBytesPinnedWith qlog kb cb (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2Profile k S).verifyBytesPinnedWith qlog kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedWith_tiling2_of_outerRoot hacc hk hS hfriS hadm hmw htb hkb hpb hmk hrom hempty
    hone hqdom fun _ _ _ _ _ _ f =>
      verifyClaimsFromTensorMultiArity_of_outerShardFacts f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt)

/-- Weak `Profile.verifyBytesPinnedWeak` for `outerTiling2Profile k S`
(`Preset.ultraZk`, `L = 10`). -/
theorem verifyBytesPinnedWeak_tiling2_of_outerRoot_multi
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2Profile k S).verifyBytesPinnedWeak kb cb (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2Profile k S).verifyBytesPinnedWeak kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedWith_tiling2_of_outerRoot_multi (qlog := fun _ => 0) hacc hk hS hfriS hadm hmw
    htb hkb hpb hmk hrom hempty hone
    (fun _ _ _ ha hP' => outerQuotientDomainOk_weak_of_root hacc hk hS ha hP') hcan

/-- Strong `Profile.verifyBytesPinned` for `outerTiling2Profile k S`
(`Preset.ultraZk`, `L = 10`). -/
theorem verifyBytesPinned_tiling2_of_outerRoot_multi
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2Profile k S).verifyBytesPinned kb cb (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2Profile k S).verifyBytesPinned kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinned_tiling2_of_outerRoot hacc hk hS hfriS hadm hmw htb hkb hpb hmk hrom hempty
    hone hqdom fun _ _ _ _ _ _ f =>
      verifyClaimsFromTensorMultiArity_of_outerShardFacts f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt)

/-- Pinned tiling2 outer hop (`outerTiling2ProfileBalanced k S`, `Preset.balanced`, `L = 8`) from
`verifyRootBytesWithFloor 1`, parametric in `qlog`. -/
theorem verifyBytesPinnedWith_tiling2Balanced_of_outerRoot_multi {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2ProfileBalanced k S).verifyBytesPinnedWith qlog kb cb
        (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2ProfileBalanced k S).verifyBytesPinnedWith qlog kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedWith_tiling2Balanced_of_root hacc hk hS hfriS hmk hrom hempty hone
    (fun a ha => (outerPrePcs_and_facts_of_root hacc hk hS hadm hmw htb hkb hpb ha
      (fun i P' => hqdom a i P' ha)).1)
    (fun a i p P' ha hp hP' => by
      obtain ⟨_, f⟩ := (outerPrePcs_and_facts_of_root hacc hk hS hadm hmw htb hkb hpb ha
        (fun i P' => hqdom a i P' ha)).2 i p P' hp hP'
      exact verifyClaimsFromTensorMultiArity_of_outerShardFacts f
        (shardCanonicalScheduleOk_of_batch hcan f.proofAt))

/-- Weak `Profile.verifyBytesPinnedWeak` for `outerTiling2ProfileBalanced k S`
(`Preset.balanced`, `L = 8`). -/
theorem verifyBytesPinnedWeak_tiling2Balanced_of_outerRoot_multi
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2ProfileBalanced k S).verifyBytesPinnedWeak kb cb
        (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2ProfileBalanced k S).verifyBytesPinnedWeak kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedWith_tiling2Balanced_of_outerRoot_multi (qlog := fun _ => 0) hacc hk hS hfriS
    hadm hmw htb hkb hpb hmk hrom hempty hone
    (fun _ _ _ ha hP' => outerQuotientDomainOk_weak_of_root hacc hk hS ha hP') hcan

/-- Strong `Profile.verifyBytesPinned` for `outerTiling2ProfileBalanced k S`
(`Preset.balanced`, `L = 8`). -/
theorem verifyBytesPinned_tiling2Balanced_of_outerRoot_multi
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    (outerTiling2ProfileBalanced k S).verifyBytesPinned kb cb
        (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2ProfileBalanced k S).verifyBytesPinned kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] := by
  rw [Profile.verifyBytesPinned_eq_with]
  exact verifyBytesPinnedWith_tiling2Balanced_of_outerRoot_multi (qlog := Stark.quotientLog) hacc hk
    hS hfriS hadm hmw htb hkb hpb hmk hrom hempty hone
    (fun a i P' ha hP' ci pos hget => by
      rw [pinnedSystem_maxLogDegree hS]; exact hqdom a i P' ha hP' ci pos hget)
    hcan

/-! ## Closed `verifyBatchBytesCore 1` and `verifyMultiStarkProofPure` bridges -/

/-- General `Profile.verifyBytesPinnedWith qlog` from `RecursionEntryPure.verifyBatchBytesCore 1`,
with the PCS callback discharged from `rootCanonicalScheduleOk kb pb = true`. -/
theorem verifyBytesPinnedWith_of_outerCore_multi {qlog : Circuit Goldilocks → Nat}
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyBatchBytesCore 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedWith_of_outerCore hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows hBlookup
    hcov hqdom (outerShardPcsOk_of_gate hS hgate hcan)

/-- Weak `Profile.verifyBytesPinnedWeak` from `RecursionEntryPure.verifyBatchBytesCore 1`, with no
quotient-domain bound and the PCS callback discharged from `rootCanonicalScheduleOk kb pb = true`. -/
theorem verifyBytesPinnedWeak_of_outerCore_multi
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyBatchBytesCore 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedWeak kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedWeak_of_outerRoot_multi (verifyRootBytes_of_core hacc) hk hS hgate hstmt hadm
    hmw htb hkb hpb hBrows hBlookup hcov hcan

/-- Strong `Profile.verifyBytesPinned` from `RecursionEntryPure.verifyBatchBytesCore 1`, assuming
`ld + Nat.log2 qd ≤ 32 - k.params.logBlowup` on every active circuit and
`rootCanonicalScheduleOk kb pb = true`. -/
theorem verifyBytesPinned_of_outerCore_multi
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyBatchBytesCore 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinned kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinned_of_outerCore hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows hBlookup
    hcov hqdom (outerShardPcsOk_of_gate hS hgate hcan)

/-- General `Profile.verifyBytesPinnedWith qlog` from
`RecursionEntryPure.verifyMultiStarkProofPure`, recording the packed BLAKE3 digest equalities for
`kb` and `cb`, with the PCS callback discharged from `rootCanonicalScheduleOk kb pb = true`. -/
theorem verifyBytesPinnedWith_of_outerRecursionEntry_multi {qlog : Circuit Goldilocks → Nat}
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key} {P : Profile}
    {S : System Goldilocks Digest}
    (hacc : verifyMultiStarkProofPure sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd :=
  verifyBytesPinnedWith_of_outerRecursionEntry hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows
    hBlookup hcov hqdom (outerShardPcsOk_of_gate hS hgate hcan)

/-- Weak `Profile.verifyBytesPinnedWeak` from `RecursionEntryPure.verifyMultiStarkProofPure`,
recording the packed BLAKE3 digest equalities for `kb` and `cb`, with no quotient-domain bound and
the PCS callback discharged from `rootCanonicalScheduleOk kb pb = true`. -/
theorem verifyBytesPinnedWeak_of_outerRecursionEntry_multi
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key} {P : Profile}
    {S : System Goldilocks Digest}
    (hacc : verifyMultiStarkProofPure sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinnedWeak kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, hcore⟩ := verifyMultiStarkProofWithFloor_eq_one_iff.mp hacc
  exact ⟨verifyBytesPinnedWeak_of_outerCore_multi hcore hk hS hgate hstmt hadm hmw htb hkb hpb
    hBrows hBlookup hcov hcan, hs, hcl⟩

/-- Strong `Profile.verifyBytesPinned` from `RecursionEntryPure.verifyMultiStarkProofPure`,
recording the packed BLAKE3 digest equalities for `kb` and `cb`, assuming
`ld + Nat.log2 qd ≤ 32 - k.params.logBlowup` on every active circuit and
`rootCanonicalScheduleOk kb pb = true`. -/
theorem verifyBytesPinned_of_outerRecursionEntry_multi
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key} {P : Profile}
    {S : System Goldilocks Digest}
    (hacc : verifyMultiStarkProofPure sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinned kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd :=
  verifyBytesPinned_of_outerRecursionEntry hacc hk hS hgate hstmt hadm hmw htb hkb hpb hBrows
    hBlookup hcov hqdom (outerShardPcsOk_of_gate hS hgate hcan)

end WireBridge
