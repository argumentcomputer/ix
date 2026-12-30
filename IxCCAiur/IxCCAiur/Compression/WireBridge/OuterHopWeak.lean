import IxCCAiur.Compression.WireBridge.OuterHopAccept
import IxCCAiur.Compression.WireBridge.ChildWeak
import IxCCAiur.Compression.WireBridge.FixedChildShard
import Ix.Cert.MultiStark.KeyBounds

/-! # Outer-hop mirror-to-pinned bridge (`WireBridge.OuterHopWeak`)

Bridges mirror-level outer-hop acceptance (`CompressWrapPure.verifyRootBytesWithFloor 1`,
`RecursionEntryPure.verifyBatchBytesCore 1`, `RecursionEntryPure.verifyMultiStarkProofPure`, and
per-shard `CompressWrapPure.verifyShardWithFloor 1`) to CertiFRI's `Profile.verifyBytesPinnedWith
qlog` (general), `Profile.verifyBytesPinnedWeak` (`qlog = fun _ => 0`, zero quotient-domain
hypothesis), and strong `Profile.verifyBytesPinned` (`qlog = Stark.quotientLog`, assuming
`ld + Nat.log2 qd ≤ 32 - k.params.logBlowup`), without requiring `Pinned.keyOk`.

In the outer-hop refinement modules (`StarkShrinkNarrowRefines`), the multi-arity circuit verifier
is refined to fuel-indexed wrappers around `verifyBatchWithFloorF fuel 1`, whose `fuel = 64`
instance is `CompressWrapPure.verifyBatchWithFloor 1` (there is no separate `verifyShardOuterHop`
entry point).

Key components:

* **Quotient-domain shape checks**: `shapeOkWeak_of_verifyShard_outer` derives
  `Stark.shapeOkWith (fun _ => 0)` directly from `verifyShardWithFloor 1` (using
  `verifyShard_floorParams` instead of `Pinned.keyOk`), and `shapeOkWith_of_weak` /
  `shapeOk_of_weak` lift it to arbitrary `qlog` and to strong `Stark.shapeOk`.
* **Multi-arity mirror PCS shape**: `OuterPcsMirrorShape` and `outerPcsMirrorShape_of_verifyShard`
  generalize `shardMirrorShapeOk` from `(logFinalPolyLen = 0, maxLogArity = 1)` to arbitrary
  `logFinalPolyLen` and `maxLogArity` (`verifyCommitMulti_steps_spec`, `inputWidthsOk`,
  `finalPolyLen = 2 ^ logFinalPolyLen`, commit-phase counts, and `logGmax` equality/bound).
* **Per-shard facts bundle**: `OuterShardFacts` collects every derived mirror and CertiFRI
  per-shard invariant (layout, transcript buffers, challenger relations, opening-claim shape,
  `OuterPcsMirrorShape`, witness/opened byte validity, and `FriRel`) so a multi-arity PCS tensor
  bridge plugs directly into `verifyBytesPinnedWith_of_outerRoot`,
  `verifyBytesPinned_of_outerRoot`, and the `outerSegProfile` / `outerTiling2Profile` /
  `verifyBatchBytesCore` / `verifyMultiStarkProofPure` entry points.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark

open private cw_readBatchProof_bytesOk cw_toPinnedSystem_maxLogDegree
  cw_toPinnedSystem_prepCommit_isNone cw_ite_one_nat
  cw_oodLoop_lengths cw_zetaOk_of_verifyShard
  cw_oodLoop_openedWidths cw_rankedCount_eq_filter_isSome
  cw_rowsOk_of_extListListRel_two cw_prepRows_extRel_ranked
  cw_oodLoop_shapeAt cw_natInList_of_mem'
  cw_openedRoundLen_eq' cw_mem_zipIdx_spec
  CwOpened3Widths cw_appendPinRows_opened3Widths
  cw_queryLoop_rowWidths cw_queryLoop_logGmax_mem
  cw_pinningPointOk_of_pinnedOpenings cw_streamsFit_nil_of_sizeLt
  cw_bitListListLen_dropIndexBits'
  from IxCCAiur.Compression.WireBridge.ChildWeak

/-! ## Weak, `qlog`-parametric, and strong `shapeOk` without `Pinned.keyOk` -/

/-- Per-shard quotient-domain bound for `Stark.shapeOkWith qlog`. -/
def OuterQuotientDomainOk (qlog : Circuit Goldilocks → Nat)
    (S : System Goldilocks Digest) (P : Wire.ShardProof) : Prop :=
  ∀ ci pos, (activeIndices P.active)[pos]? = some ci →
    P.logDegrees.getD pos 0 + qlog (S.circuits.getD ci default) ≤ S.maxLogDegree

/-- Every shard accepted by `verifyShardWithFloor 1` satisfies `Stark.shapeOkWith (fun _ => 0)`,
without requiring `Pinned.keyOk`. -/
theorem shapeOkWeak_of_verifyShard_outer {m : SysKey} {k : Key} {S : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S) (hkc : k.check = true)
    (hrank : OptIdxRanked 0 m.prepIndices)
    (htr : ∀ c, m.prepCommit = .someCommit c → rankedCount m.prepIndices ≠ 0)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0 pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) (hfa : FixedActive S P.active) :
    Stark.shapeOkWith (fun _ => 0) S P = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0 pins).ok = 1
    from hok)
  obtain ⟨hsc, hsp, -, -, hood, -⟩ := verifyShard_ood hok
  have hlb4 : k.params.logBlowup ≤ 4 := by
    rw [← hrel.1.1]; exact (verifyShard_floorParams hok).2.2.2.2.1
  have hK := keyCircuits_of_check hkc hlb4
  obtain ⟨hsysc, hsysi⟩ := toPinnedSystem_fields hS
  obtain ⟨hbl, -⟩ := fixedActive_of_select _ _ _ _ _ _ hrel.2.1 hrel.2.2.2 hP.1 hsc hsp
  have hactSize : P.active.size = S.circuits.size := by
    rw [hsysc, Array.size_map, ← Array.length_toList, hbl, Array.length_toList]
  have hsel := select_rel m.circuits p.active k.circuits.toList P.active.toList 0
    (by simpa using hrel.2.1) hP.1 hsc
  rw [← activeIndices_eq] at hsel
  have hactLen : sysCircuitListLen (selectActiveCircuits m.circuits p.active).circuits =
      (activeIndices P.active).length := by
    rw [sysCircuitListLen_eq, hsel.length_eq, List.length_map]
  obtain ⟨hldLen, haccLen, hs1Len, hs2Len, hqLen, hprepLen⟩ :=
    cw_oodLoop_lengths _ _ _ _ _ _ _ _ _ _ _ _ _ hood
  have hPacc : P.intermediateAccumulators.size = (activeIndices P.active).length := by
    rw [← extListRel_len hP.2.2.2.2.1, haccLen, hactLen]
  have hPld : P.logDegrees.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.1.length_eq, ← natListLen_eq, hldLen, hactLen]
  have hPs1 : P.stage1Opened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.2.2.1.length_eq, cw_openedRoundLen_eq', hs1Len, hactLen]
  have hPs2 : P.stage2Opened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.2.2.2.length_eq, cw_openedRoundLen_eq', hs2Len, hactLen]
  have hPq : P.quotientOpened.size = (activeIndices P.active).length := by
    rw [← Array.length_toList, ← hP.2.2.2.2.2.2.2.1.length_eq, cw_openedRoundLen_eq', hqLen, hactLen]
  have hactNE : (activeIndices P.active).isEmpty = false := by
    have hpos : (activeIndices P.active).length ≠ 0 := by
      rw [← hactLen, ← haccLen]; exact hsa.numCircuits_pos
    cases hact : activeIndices P.active with
    | nil => simp [hact] at hpos
    | cons _ _ => rfl
  have hcircNE : S.circuits.size ≠ 0 := by
    intro hz
    have ha0 : P.active.size = 0 := hactSize.trans hz
    have : activeIndices P.active = [] := by simp [activeIndices, ha0]
    simp [this] at hactNE
  have hnumPrep : rankedCount m.prepIndices =
      (S.preprocessedIndices.toList.filter Option.isSome).length := by
    rw [hsysi]; exact cw_rankedCount_eq_filter_isSome m.prepIndices k.preprocessedIndices.toList hrel.2.2.2
  have hselRank : rankedCount (selectActivePrep m.prepIndices p.active).prepIndices =
      rankedCount m.prepIndices :=
    selectActivePrep_rankedCount m.prepIndices p.active (by rw [hsp]; decide)
  have hcommitEq : S.preprocessedCommit.isNone =
      ((S.preprocessedIndices.toList.filter Option.isSome).length == 0) := by
    rw [cw_toPinnedSystem_prepCommit_isNone hS, ← hnumPrep]
    rcases hsa.prep_presence_match with ⟨hmc, hpo⟩ | ⟨c, -, hmc, -⟩
    · have hkn : k.preprocessedCommit = none := by
        have hc := hrel.2.2.1; rw [hmc] at hc
        cases hkp : k.preprocessedCommit with
        | none => rfl
        | some _ => rw [hkp] at hc; exact absurd hc id
      rw [hpo] at hprepLen
      rw [hkn, ← hselRank, hprepLen]; rfl
    · have hks : ∃ cap, k.preprocessedCommit = some cap := by
        have hc := hrel.2.2.1; rw [hmc] at hc
        cases hkp : k.preprocessedCommit with
        | none => rw [hkp] at hc; exact absurd hc id
        | some cap => exact ⟨cap, rfl⟩
      obtain ⟨cap, hkp⟩ := hks
      have hne0 := htr c hmc
      rw [hkp]; simp [hne0]
  have hPprep : P.preprocessedOpened.size =
      (S.preprocessedIndices.toList.filter Option.isSome).length := by
    rw [← hnumPrep, ← hselRank]
    have hprel := hP.2.2.2.2.2.2.2.2.1
    cases hpo : p.preprocessedOpened with
    | noPreprocessed =>
      rw [hpo] at hprepLen hprel; simp [PrepRel] at hprel; rw [hprel, hprepLen]; rfl
    | somePreprocessed r =>
      rw [hpo] at hprepLen hprel; simp only [PrepRel] at hprel
      rw [← Array.length_toList, ← hprel.length_eq, cw_openedRoundLen_eq', hprepLen]
  have hmaxD : S.maxLogDegree = 32 - m.params.logBlowup := by
    rw [cw_toPinnedSystem_maxLogDegree hS, toPinnedSystem_fri hS, hrel.1.1]; rfl
  have hshapeAt := cw_oodLoop_shapeAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ P.stage1Opened P.stage2Opened
    P.quotientOpened P.logDegrees 0 hood hsel
    (by simpa using hP.2.2.2.2.2.1) (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.2.2.1)
    (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.2.2.2) (by simpa [RoundRel] using hP.2.2.2.2.2.2.2.1)
  have hidxRel : LRel IdxRel (optIdxListToList m.prepIndices) S.preprocessedIndices.toList := by
    rw [hsysi]; exact hrel.2.2.2
  have hoOpt : OptAt p.preprocessedOpened (P.preprocessedOpened.toList.drop 0) := by
    have hprel := hP.2.2.2.2.2.2.2.2.1
    cases hpo : p.preprocessedOpened with
    | noPreprocessed => trivial
    | somePreprocessed r => rw [hpo] at hprel; simpa [OptAt, PrepRel, RoundRel] using hprel
  unfold Stark.shapeOkWith
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, decide_eq_true_eq, Nat.add_zero]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcircNE, hactSize⟩, hactNE⟩, hPld⟩, hcommitEq⟩, hPprep⟩, hPs1⟩, hPs2⟩,
    hPq⟩, hPacc⟩, ?_⟩, ?_⟩
  · intro ci hci
    cases hpi : S.preprocessedIndices.getD ci none with
    | none => simp
    | some _ => simp [hfa ci hci (by simp [hpi])]
  · intro pair hmem
    rcases pair with ⟨ci, pos⟩
    obtain ⟨hposLt, hgetEq⟩ := cw_mem_zipIdx_spec hmem
    have hciLtK : ci < k.circuits.size := by
      have := lt_of_mem_activeIndices' (List.mem_of_getElem? hgetEq)
      rw [hactSize, hsysc, Array.size_map] at this; exact this
    have hkcGet : ((activeIndices P.active).map fun i => k.circuits.toList.getD i default).getD pos
        default = k.circuits.getD ci default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hgetEq, Option.map_some, Option.getD_some,
        ← array_getD_eq_toList]
    have hSc : S.circuits.getD ci default = (k.circuits.getD ci default).toCircuit := by
      rw [hsysc, circuits_getD_map hciLtK]
    have hKci : (k.circuits.getD ci default).maxConstraintDegree ≤ 33 := by
      apply (hK (k.circuits.getD ci default) ?_).2.2
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hciLtK, Option.getD_some]
      exact Array.getElem_mem_toList hciLtK
    obtain ⟨hph, hs1ok, hs2ok, hqok, hprok, hpw0, hpw1⟩ := hshapeAt pos (by simpa using hposLt)
    simp only [Nat.zero_add, hkcGet] at hph hs1ok hs2ok hqok hprok hpw0 hpw1
    have hkle : P.logDegrees.getD pos 0 ≤ S.maxLogDegree := by
      have hposP : pos < P.logDegrees.size := hPld ▸ hposLt
      have hkmem : P.logDegrees.getD pos 0 ∈ natListToList p.logDegrees := by
        rw [lrel_eq hP.2.2.2.2.2.1, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hposP, Option.getD_some]
        exact Array.getElem_mem_toList hposP
      have hfit := hsa.pcs_accepted.heights_fit _ (cw_natInList_of_mem' hkmem)
      have hle32 := hsa.pcs_accepted.logGmax_le_32
      omega
    have hdeg3 : ExtensionOps.degree (F := Goldilocks) (EF := GoldilocksExt3) = 3 := rfl
    have hqdEq : (k.circuits.getD ci default).toCircuit.quotientDegree =
        quotientDegreeOf (k.circuits.getD ci default).maxConstraintDegree := by
      simp only [KeyCircuit.toCircuit]; exact (quotientDegreeOf_eq hKci).symm
    refine ⟨⟨⟨⟨⟨⟨hkle, hkle⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hSc]; simp only [KeyCircuit.toCircuit, Bool.or_eq_true, beq_iff_eq]; exact hph
    · rw [hSc]; exact hs1ok
    · rw [hSc]; exact hs2ok
    · cases hpi : S.preprocessedIndices.getD ci none with
      | none => simp
      | some slot =>
        simp only [Option.isNone_some, Bool.false_or]
        have hgetCi : (activeList P.active.toList).getD pos 0 = ci := by
          rw [← activeIndices_eq_activeList, List.getD_eq_getElem?_getD, hgetEq]; rfl
        have hposAL : pos < (activeList P.active.toList).length := by
          rwa [← activeIndices_eq_activeList]
        have hselEq := sel_prepRowsAt m.prepIndices p.active P.active.toList p.preprocessedOpened
          pos hsp hP.1 hposAL
        rw [hgetCi] at hselEq
        have hpiL : S.preprocessedIndices.toList.getD ci none = some slot := by
          rw [← array_getD_eq_toList]; exact hpi
        have hpreRel := cw_prepRows_extRel_ranked P.preprocessedOpened m.prepIndices
          S.preprocessedIndices.toList 0 p.preprocessedOpened ci hrank hidxRel hoOpt
          (hselEq ▸ hprok) slot hpiL
        have hrowsEq : preprocessedRows S P ci = P.preprocessedOpened.getD slot #[] := by
          simp [preprocessedRows, hpi]
        rw [hrowsEq, hSc]
        exact cw_rowsOk_of_extListListRel_two hpreRel (by rw [← hselEq, hpw0]; rfl)
          (by rw [← hselEq, hpw1]; rfl)
    · rw [hSc, hdeg3, hqdEq]; exact hqok

/-- Lift `shapeOkWith (fun _ => 0)` to `shapeOkWith qlog` given `OuterQuotientDomainOk qlog`. -/
theorem shapeOkWith_of_weak {qlog : Circuit Goldilocks → Nat}
    {S : System Goldilocks Digest} {P : Wire.ShardProof}
    (hw : Stark.shapeOkWith (fun _ => 0) S P = true)
    (hq : OuterQuotientDomainOk qlog S P) : Stark.shapeOkWith qlog S P = true := by
  unfold Stark.shapeOkWith at hw ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw ⊢
  refine ⟨hw.1, fun pair hmem => ?_⟩
  rcases pair with ⟨ci, pos⟩
  have hp := hw.2 (ci, pos) hmem
  have hget := (cw_mem_zipIdx_spec hmem).2
  exact ⟨⟨⟨⟨⟨⟨hp.1.1.1.1.1.1, hq ci pos hget⟩, hp.1.1.1.1.2⟩, hp.1.1.1.2⟩, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩

/-- Weakening `shapeOkWith qlog` to `shapeOkWith (fun _ => 0)`. -/
theorem shapeOkWeak_of_with {qlog : Circuit Goldilocks → Nat}
    {S : System Goldilocks Digest} {P : Wire.ShardProof}
    (hw : Stark.shapeOkWith qlog S P = true) : Stark.shapeOkWith (fun _ => 0) S P = true := by
  unfold Stark.shapeOkWith at hw ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Nat.add_zero] at hw ⊢
  refine ⟨hw.1, fun pair hmem => ?_⟩
  have hp := hw.2 pair hmem
  exact ⟨⟨⟨⟨⟨⟨hp.1.1.1.1.1.1, hp.1.1.1.1.1.1⟩, hp.1.1.1.1.2⟩, hp.1.1.1.2⟩, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩

/-- Lift `shapeOkWith (fun _ => 0)` to strong `Stark.shapeOk` assuming
`ld + Nat.log2 qd ≤ 32 - k.params.logBlowup` on every active circuit. -/
theorem shapeOk_of_weak {k : Key} {S : System Goldilocks Digest} {P : Wire.ShardProof}
    (hS : k.toPinnedSystem = some S)
    (hw : Stark.shapeOkWith (fun _ => 0) S P = true)
    (hq : ∀ ci pos, (activeIndices P.active)[pos]? = some ci →
      P.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
        32 - k.params.logBlowup) : Stark.shapeOk S P = true := by
  rw [Stark.shapeOk_eq_shapeOkWith]
  refine shapeOkWith_of_weak hw fun ci pos hget => ?_
  rw [pinnedSystem_maxLogDegree hS]
  exact hq ci pos hget

/-! ## Multi-arity mirror PCS shape (arbitrary `logFinalPolyLen` and `maxLogArity`) -/

/-- Step-arity and sibling-count invariant enforced by `verifyCommitMulti`. -/
theorem verifyCommitMulti_steps_spec :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (logCur maxLogArity : Nat),
      verifyCommitMulti steps comms allRows indices logCur maxLogArity = 1 →
      ∀ st ∈ commitStepListToList steps,
        1 ≤ st.logArity ∧ st.logArity ≤ maxLogArity ∧
          extGlListListLen st.siblingValues = bitListListLen indices
  | .nil, _, _, _, _, _, _, _, h => by simp [commitStepListToList] at h
  | .cons st srest, comms, allRows, indices, logCur, maxLogArity, h, x, hx => by
    cases comms with
    | nil => simp [verifyCommitMulti] at h
    | cons _ crest =>
      unfold verifyCommitMulti at h
      dsimp only at h
      obtain ⟨hla, h⟩ := cw_ite_one_nat h
      obtain ⟨hsib, h⟩ := cw_ite_one_nat h
      obtain ⟨-, h⟩ := cw_ite_one_nat h
      obtain ⟨-, h⟩ := cw_ite_one_nat h
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, gt_iff_lt,
        Nat.not_lt] at hla
      have hsib' : extGlListListLen st.siblingValues = bitListListLen indices := by
        simpa [bne_iff_ne] using hsib
      simp only [commitStepListToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨by omega, hla.1.2, hsib'⟩
      · have ih := verifyCommitMulti_steps_spec srest crest _
          (dropIndexBits indices st.logArity) (logCur - st.logArity) maxLogArity h x hx
        rwa [cw_bitListListLen_dropIndexBits'] at ih

/-- Each commit step has `1 ≤ logArity`, so the step count is at most `sumNatList` of arities. -/
theorem commitStepListLen_le_sum_arities :
    ∀ steps : CommitPhaseMultiStepList,
      (∀ st ∈ commitStepListToList steps, 1 ≤ st.logArity) →
      commitStepListLen steps ≤ sumNatList (extractStepArities steps)
  | .nil, _ => Nat.le_refl 0
  | .cons st rest, h => by
    have h1 := h st (by simp [commitStepListToList])
    have ih := commitStepListLen_le_sum_arities rest (fun x hx =>
      h x (by simp [commitStepListToList, hx]))
    simp only [commitStepListLen, extractStepArities, sumNatList]
    omega

/-- Multi-arity mirror PCS shape facts for a shard proof `p` under `m`, generalizing
`shardMirrorShapeOk` to arbitrary `logFinalPolyLen` and `maxLogArity`. -/
structure OuterPcsMirrorShape (m : SysKey) (p : StarkWire.ShardProof) : Prop where
  inputWidths :
    inputWidthsOk
      (keyMainWidths (selectActiveCircuits m.circuits p.active).circuits)
      (keyStage2Widths (selectActiveCircuits m.circuits p.active).circuits)
      (keyQuotientWidths (selectActiveCircuits m.circuits p.active).circuits)
      (keyPrepWidths (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices)
      p.openingProof.inputOpenings = true
  finalPolyLen : extGlListLen p.openingProof.finalPoly = 2 ^ m.params.logFinalPolyLen
  commitPowCount :
    u64ListLen p.openingProof.commitPowWitnesses = merkleCapListLen p.openingProof.commitPhaseCommits
  commitOpenCount :
    commitStepListLen p.openingProof.commitPhaseOpenings =
      merkleCapListLen p.openingProof.commitPhaseCommits
  stepsArity :
    ∀ st ∈ commitStepListToList p.openingProof.commitPhaseOpenings,
      1 ≤ st.logArity ∧ st.logArity ≤ m.params.maxLogArity ∧
        extGlListListLen st.siblingValues = m.params.numQueries
  logGmaxEq :
    sumNatList (extractStepArities p.openingProof.commitPhaseOpenings) +
      (m.params.logBlowup + m.params.logFinalPolyLen) =
      (natListToList (heightsAll p.logDegrees m.params.logBlowup)).foldr max 0
  logGmaxLe32 :
    sumNatList (extractStepArities p.openingProof.commitPhaseOpenings) +
      (m.params.logBlowup + m.params.logFinalPolyLen) ≤ 32
  commitStepsLe32 : commitStepListLen p.openingProof.commitPhaseOpenings ≤ 32

/-- Every shard accepted by `verifyShardWithFloor 1` under pinning satisfies
`OuterPcsMirrorShape`, for arbitrary `logFinalPolyLen` and `maxLogArity`. -/
theorem outerPcsMirrorShape_of_verifyShard {m : SysKey} (hpin : m.params.pinning = 1)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0 pins).ok = 1) :
    OuterPcsMirrorShape m p := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0 pins).ok = 1
    from hok)
  obtain ⟨-, -, -, -, hood, -⟩ := verifyShard_ood hok
  have hnq : 0 < m.params.numQueries := (verifyShard_floorParams hok).2.2.2.2.2.1
  obtain ⟨hw1, hw2, hwQ, hwP⟩ := cw_oodLoop_openedWidths _ _ _ _ _ _ _ _ _ _ _ _ _ hood
  set ac := selectActiveCircuits m.circuits p.active
  set ap := selectActivePrep m.prepIndices p.active
  set po := pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
    ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened
  have hpo1 : (pinnedOpenings 1 z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).ok = 1 := by
    simpa [po, hpin] using hsa.pinned_openings_ok
  have hpoStage1 : CwOpened3Widths (keyMainWidths ac.circuits) po.stage1 := by
    change CwOpened3Widths _ (pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).stage1
    rw [hpin]
    unfold pinnedOpenings at hpo1 ⊢
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpo1 ⊢
    split at hpo1; · cases hpo1
    · rename_i hpp; rw [ite_eq_right hpp]
      generalize hsp : splitPins ac.circuits ap.prepIndices pins = sp at hpo1 ⊢
      split at hpo1; · cases hpo1
      · rename_i hsp0; rw [ite_eq_right hsp0]
        generalize hs1 : appendPinRows p.stage1Opened sp.mains = s1 at hpo1 ⊢
        split at hpo1; · cases hpo1
        · rename_i hs10; rw [ite_eq_right hs10]
          have h3 := cw_appendPinRows_opened3Widths (keyMainWidths ac.circuits) p.stage1Opened
            sp.mains hw1 (by rw [hs1]; simpa [beq_iff_eq] using hs10)
          rw [hs1] at h3
          cases hpr : p.preprocessedOpened with
          | noPreprocessed =>
            cases hfx : sp.fixeds with
            | nil => exact h3
            | cons _ _ => simp [hpr, hfx] at hpo1
          | somePreprocessed r =>
            simp only [hpr] at hpo1 ⊢
            split at hpo1
            · cases hpo1
            · rename_i hpr0; rw [ite_eq_right hpr0]; exact h3
  have hpoPrep : ∀ r, po.prepOpt = .somePreprocessed r →
      CwOpened3Widths (keyPrepWidths ac.circuits ap.prepIndices) r := by
    intro r hr
    change (pinnedOpenings m.params.pinning z0 p.logDegrees m.params.logBlowup
      ac.circuits ap.prepIndices pins p.stage1Opened p.preprocessedOpened).prepOpt =
      .somePreprocessed r at hr
    rw [hpin] at hr
    unfold pinnedOpenings at hpo1 hr
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpo1 hr
    split at hpo1; · cases hpo1
    · rename_i hpp; rw [ite_eq_right hpp] at hr
      generalize hsp : splitPins ac.circuits ap.prepIndices pins = sp at hpo1 hr
      split at hpo1; · cases hpo1
      · rename_i hsp0; rw [ite_eq_right hsp0] at hr
        generalize hs1 : appendPinRows p.stage1Opened sp.mains = s1 at hpo1 hr
        split at hpo1; · cases hpo1
        · rename_i hs10; rw [ite_eq_right hs10] at hr
          cases hpr : p.preprocessedOpened with
          | noPreprocessed =>
            cases hfx : sp.fixeds with
            | nil => simp [hpr, hfx] at hr
            | cons _ _ => simp [hpr, hfx] at hpo1
          | somePreprocessed r0 =>
            simp only [hpr] at hpo1 hr hwP
            split at hpo1
            · cases hpo1
            · rename_i hpr0
              rw [ite_eq_right hpr0] at hr; cases hr
              exact cw_appendPinRows_opened3Widths _ r0 sp.fixeds hwP
                (by simpa [beq_iff_eq] using hpr0)
  have hpcs := hsa.pcs_accepted
  have hraw := hpcs.raw_accepted
  rw [hpin] at hraw
  unfold pcsFriVerify at hraw
  dsimp only at hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  cases hio : p.openingProof.inputOpenings with
  | nil => simp [hio] at hraw
  | cons boS1 io1 =>
  cases io1 with
  | nil => simp [hio] at hraw
  | cons boS2 io2 =>
  cases io2 with
  | nil => simp [hio] at hraw
  | cons boQ io3 =>
  simp only [hio] at hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨-, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨hpck, hraw⟩ := cw_ite_one_nat hraw
  obtain ⟨hqloop, hcomm⟩ := cw_ite_one_nat hraw
  have hqloopNe := hqloop
  simp only [beq_iff_eq] at hqloopNe
  have hsteps := verifyCommitMulti_steps_spec _ _ _ _ _ _ hcomm
  have hsteps' : ∀ st ∈ commitStepListToList p.openingProof.commitPhaseOpenings,
      1 ≤ st.logArity ∧ st.logArity ≤ m.params.maxLogArity ∧
        extGlListListLen st.siblingValues = m.params.numQueries := by
    intro st hst
    simpa only [bitListListLen_sampleQueryIndices] using hsteps st hst
  have hpoEq : pinnedOpenings 1 z0 p.logDegrees m.params.logBlowup ac.circuits ap.prepIndices pins
      p.stage1Opened p.preprocessedOpened = po := by simp [po, hpin]
  have hlogEq : sumNatList (extractStepArities p.openingProof.commitPhaseOpenings) +
      (m.params.logBlowup + m.params.logFinalPolyLen) =
      (natListToList (heightsAll p.logDegrees m.params.logBlowup)).foldr max 0 := by
    apply Nat.le_antisymm
    · apply le_foldr_max
      cases hnq' : m.params.numQueries with
      | zero => omega
      | succ n' =>
        simp only [hnq', sampleQueryIndices] at hqloopNe
        exact cw_queryLoop_logGmax_mem hqloopNe
    · apply foldr_max_le
      intro h hm
      rw [natListToList_heightsAll] at hm
      obtain ⟨ld, hld, rfl⟩ := List.mem_map.mp hm
      exact hpcs.heights_fit ld (cw_natInList_of_mem' hld)
  have hwidths : inputWidthsOk (keyMainWidths ac.circuits) (keyStage2Widths ac.circuits)
      (keyQuotientWidths ac.circuits) (keyPrepWidths ac.circuits ap.prepIndices)
      p.openingProof.inputOpenings = true := by
    rw [hpoEq] at hqloopNe hpck
    obtain ⟨hrw1, hrw2, hrwQ, hrwP⟩ := cw_queryLoop_rowWidths _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hpoStage1 hw2 hwQ hpoPrep _ _ _ _ _ _ hqloopNe
    rw [hio]
    cases hpo' : po.prepOpt with
    | noPreprocessed =>
      cases io3 with
      | nil => simp [inputWidthsOk, hrw1, hrw2, hrwQ]
      | cons _ _ => simp [hpo'] at hpck
    | somePreprocessed round =>
      cases io3 with
      | nil => simp [hpo'] at hpck
      | cons boP io4 =>
        cases io4 with
        | nil =>
          have h4 := hrwP round hpo'
          simp only [hpo'] at h4
          simp [inputWidthsOk, hrw1, hrw2, hrwQ, h4]
        | cons _ _ => simp [hpo'] at hpck
  have hstepLe := commitStepListLen_le_sum_arities _ (fun st hst => (hsteps' st hst).1)
  have hle32 := hpcs.logGmax_le_32
  exact
    { inputWidths := hwidths
      finalPolyLen := hpcs.finalPoly_len
      commitPowCount := hpcs.commitPow_count
      commitOpenCount := hpcs.commitOpen_count
      stepsArity := hsteps'
      logGmaxEq := hlogEq
      logGmaxLe32 := hle32
      commitStepsLe32 := by omega }

/-! ## Per-shard facts bundle for multi-arity PCS bridging -/

/-- All derived per-shard mirror and CertiFRI invariants for shard `i` of an accepted outer-hop
batch, packaged for a multi-arity PCS tensor acceptance lemma. -/
structure OuterShardFacts (qlog : Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch)
    (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) : Prop where
  keyRel : SysKeyRel m k
  keyCheck : k.check = true
  toPinned : k.toPinnedSystem = some S
  pinning : m.params.pinning = 1
  ranked : OptIdxRanked 0 m.prepIndices
  fixedOk : S.FixedOk
  batchRel : PinnedBatchRel mb a
  headerAt : (shardHeaderListToList mb.headers)[i]? = some h
  proofAt : (shardProofListToList mb.proofs)[i]? = some p
  certProofAt : a.batch.proofs[i]? = some P
  shardLt : i < 2 ^ 32
  shardRel : ShardRel p P
  shardOk : (verifyShardWithFloor 1 m h i p
    (batchChallenges m mb.headers mb.messages mb.pinned).input
    (batchChallenges m mb.headers mb.messages mb.pinned).lch
    (batchChallenges m mb.headers mb.messages mb.pinned).fch
    (batchChallenges m mb.headers mb.messages mb.pinned).z0
    (nextPins (restPinsN mb.pinned i))).ok = 1
  pcsArgsAccepts : (mirrorShardArgs m mb i p).Accepts
  batchChalRel : ChallengerRel
    { input := (batchChallenges m mb.headers mb.messages mb.pinned).input, output := .nil }
    (lcOf (v6BatchInit k) S a).2.2
  z0Rel : ExtRel (batchChallenges m mb.headers mb.messages mb.pinned).z0
    (zOf (v6BatchInit k) S a).1
  firstSize : (challenger3V6Batch.observeAll (v6BatchInit k)
    (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  shardBufSize : (challenger3V6Batch.observeAll (shardState k S a i)
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  pcsBuffer : pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) P).state
    S.fri (shardClaims k S a i P) P.openingProof = true
  shapeOk : Stark.shapeOkWith qlog S P = true
  zetaOk : zetaOk P (mainChallenges challenger3V6Batch (shardState k S a i) P).zeta = true
  pinningPoint : pinningPointOk S.fri.logBlowup P (zOf (v6BatchInit k) S a).1 = true
  shardPins : Stark.shardPinsOk S P.active (a.pinned.getD i #[]) = true
  fixedActive : FixedActive S P.active
  tensorCap : tensorCapOk S.fri (claimShape (shardClaims k S a i P)) = true
  proofLayout : proofLayoutOk (claimShape (shardClaims k S a i P)) P.openingProof = true
  claimsShape : claimsShapeOk S.fri P.logDegrees (shardClaims k S a i P) P.openingProof = true
  pcsLayout : pcsLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P) = true
  witnessBytes : witnessBytesOk p.openingProof = true
  openedBytes : openedBytesOk p.openingProof = true
  mirrorShape : OuterPcsMirrorShape m p
  friRel : FriRel p.openingProof P.openingProof

/-- Weaken `OuterShardFacts qlog` to `OuterShardFacts (fun _ => 0)`. -/
theorem OuterShardFacts.toWeak {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (f : OuterShardFacts qlog k m S mb a i h p P) :
    OuterShardFacts (fun _ => 0) k m S mb a i h p P :=
  { f with shapeOk := shapeOkWeak_of_with f.shapeOk }

/-- Discharge `OuterBatchPrePcsQ qlog` and per-shard `OuterShardFacts qlog` from
`verifyRootBytesWithFloor 1`, `streamsFit`, system admissibility/main-width/tensor-key checks, and
`OuterQuotientDomainOk qlog`. -/
theorem outerPrePcs_and_facts_of_root_streamsFit {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hfit : VerifierEntries.streamsFit (ofBytes kb.data.toList) .nil (ofBytes pb.data.toList) = true)
    (ha : decodeBatchPinned pb = some a)
    (hqdom : ∀ (i : Nat) (P' : Wire.ShardProof), a.batch.proofs[i]? = some P' → OuterQuotientDomainOk qlog S P') :
    let m := (readSystem (ofBytes kb.data.toList)).val
    let mb := (readBatchProof 1 (ofBytes pb.data.toList)).val
    OuterBatchPrePcsQ qlog k S mb a ∧
      ∀ (i : Nat) (p : StarkWire.ShardProof) (P' : Wire.ShardProof), (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P' →
        ∃ h, OuterShardFacts qlog k m S mb a i h p P' := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hfixed, hheight, -⟩ := Stark.System.admissible_sound hadm
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'; cases ha'
  obtain ⟨hsys1, hba1, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hba1 hvb
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := verifyBatchWithFloor_parts hvb
  obtain ⟨-, hbeq⟩ := batchChallenges_pinned hp1 hbch
  have hfirst := TranscriptBuffers.firstSize_of_streamsFit hk hS ha hfit
  have hpinned := TranscriptBuffers.pinnedSize_of_streamsFit hk hS ha hfit
  have hbch' := hbch
  rw [hbeq] at hbch'
  obtain ⟨hz0, -, -, hch⟩ := pinnedFiatShamir_of_bytes kb pb hk hS hsys1 hba1 hrelB
    hfirst hpinned hbch'
  rw [← hbeq] at hz0 hch
  have hrank := (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (readSystem (ofBytes kb.data.toList)).val.prepCommit = .someCommit c →
      rankedCount (readSystem (ofBytes kb.data.toList)).val.prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ hsys1
    rw [hc] at ht
    exact rankedCount_of_trailerOk ht
  have hne := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hfacts : ∀ (i : Nat) (p : StarkWire.ShardProof) (P' : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some P' →
      ∃ h, OuterShardFacts qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' := by
    intro i p P' hp hP'
    have hip : i < (shardProofListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
      (List.getElem?_eq_some_iff.mp hp).1
    have hih : i < (shardHeaderListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
      rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hip
    have hsh : i < 2 ^ 32 := by
      rw [shardHeaderListLen_eq] at hn65; omega
    have hh := List.getElem?_eq_getElem hih
    set h := (shardHeaderListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.headers)[i]'hih
    obtain ⟨P'', hP'', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
    rw [Array.getElem?_toList, hP'] at hP''; cases hP''
    have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne i h p hh hp
    rw [Nat.zero_add] at hok
    have hsa := verifyShard_core_sound (show (verifyShard _ _ _ _ _ _ _ _ _).ok = 1 from hok)
    obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_fixed hrel (decodeKey_check hk) hS hp1 hrelB
      hbch hh hp hP' hok
    have hshapeW := shapeOkWeak_of_verifyShard_outer hrel hS (decodeKey_check hk) hrank htr hok
      hPrel hfa
    have hshape := shapeOkWith_of_weak hshapeW (hqdom i P' hP')
    have hmshape := outerPcsMirrorShape_of_verifyShard hp1 hok
    obtain ⟨hwit, hopen⟩ := cw_readBatchProof_bytesOk hba1 p (List.mem_of_getElem? hp)
    have hbuf := TranscriptBuffers.shardSize_of_streamsFit i hk hS ha (Array.mem_of_getElem? hP') hfit
    have hcount : (activeIndices P'.active).length ≤ P'.logDegrees.size := by
      unfold Stark.shapeOkWith at hshapeW
      simp only [Bool.and_eq_true, beq_iff_eq] at hshapeW; omega
    have hzeta := cw_zetaOk_of_verifyShard hok hPrel hch hsh hbuf hcount
    have hpp : pinningPointOk S.fri.logBlowup P' (zOf (v6BatchInit k) S a).1 = true := by
      have hpo := hsa.pinned_openings_ok
      rw [hp1] at hpo
      have hlb : S.fri.logBlowup = (readSystem (ofBytes kb.data.toList)).val.params.logBlowup := by
        rw [toPinnedSystem_fri hS, hrel.1.1]; rfl
      rw [hlb]
      exact pinningPointOk_bridge hz0 (lrel_eq hPrel.2.2.2.2.2.1) hcount
        (cw_pinningPointOk_of_pinnedOpenings hpo)
    have htc : tensorCapOk S.fri (claimShape (shardClaims k S a i P')) = true :=
      KeyBounds.tensorCapOk_of_keyOk S P' htb hshapeW hfixed hheight _ _ _ hpins
    have hpcsBuf := TranscriptBuffers.pcsBufferOk_of_streamsFit hk hS ha hP' hfit hshapeW hfixed
      hpins htc
    have hlay : proofLayoutOk (claimShape (shardClaims k S a i P')) P'.openingProof = true :=
      proofLayoutOk_of_shard hrel (decodeKey_check hk) hS hrank hfixed hp1 hok hPrel
        (pins_rel hrelB.2 i) hshape hpins hfa _ _
    have hcl := claimsShapeOk_of_layoutWith hshape hfixed hpins hfa hlay
    have hpcsLay : pcsLayoutOk (mirrorShardArgs (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p) S.fri
        (shardClaims k S a i P') = true :=
      pcsLayoutOk_of_shard hrel (decodeKey_check hk) hS hrank hp1 hmw hok hPrel
        (pins_rel hrelB.2 i) hshape hpins hfa _ _
    exact ⟨h,
      { keyRel := hrel, keyCheck := decodeKey_check hk, toPinned := hS, pinning := hp1
        ranked := hrank, fixedOk := hfixed, batchRel := hrelB, headerAt := hh, proofAt := hp
        certProofAt := hP', shardLt := hsh, shardRel := hPrel, shardOk := hok
        pcsArgsAccepts := hsa.pcs_accepted.raw_accepted
        batchChalRel := hch, z0Rel := hz0, firstSize := hfirst, pinnedSize := hpinned
        shardBufSize := hbuf, pcsBuffer := hpcsBuf, shapeOk := hshape, zetaOk := hzeta
        pinningPoint := hpp, shardPins := hpins, fixedActive := hfa, tensorCap := htc
        proofLayout := hlay, claimsShape := hcl, pcsLayout := hpcsLay
        witnessBytes := hwit, openedBytes := hopen, mirrorShape := hmshape
        friRel := hPrel.2.2.2.2.2.2.1 }⟩
  exact ⟨⟨hfirst, hpinned, fun i p P' hp hP' => by
    have ⟨_, hf⟩ := hfacts i p P' hp hP'
    exact ⟨hf.shardBufSize, hf.shapeOk, hf.zetaOk, hf.pinningPoint, hf.tensorCap⟩⟩, hfacts⟩

/-- Size-bound convenience wrapper (`kb.size < 2 ^ 40`, `pb.size < 2 ^ 40`). -/
theorem outerPrePcs_and_facts_of_root {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hqdom : ∀ (i : Nat) (P' : Wire.ShardProof), a.batch.proofs[i]? = some P' → OuterQuotientDomainOk qlog S P') :
    let m := (readSystem (ofBytes kb.data.toList)).val
    let mb := (readBatchProof 1 (ofBytes pb.data.toList)).val
    OuterBatchPrePcsQ qlog k S mb a ∧
      ∀ (i : Nat) (p : StarkWire.ShardProof) (P' : Wire.ShardProof), (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P' →
        ∃ h, OuterShardFacts qlog k m S mb a i h p P' :=
  outerPrePcs_and_facts_of_root_streamsFit hacc hk hS hadm hmw htb
    (cw_streamsFit_nil_of_sizeLt hkb hpb) ha hqdom

/-! ## End-to-end outer-hop bridges (parametric `qlog`, weak, and strong) -/

/-- **General `Profile.verifyBytesPinnedWith qlog` from `verifyRootBytesWithFloor 1`**, discharging
every pre-PCS shard obligation and supplying `OuterShardFacts qlog` to the PCS tensor bridge. -/
theorem verifyBytesPinnedWith_of_outerRoot {qlog : Circuit Goldilocks → Nat}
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
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof), decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFacts qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOk P.multiArity S P' (a.pinned.getD i #[])
        (zOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedWith_of_root_outer hacc hk hS hgate hstmt hBrows hBlookup hcov
    (fun a ha => (outerPrePcs_and_facts_of_root hacc hk hS hadm hmw htb hkb hpb ha
      (fun i P' => hqdom a i P' ha)).1)
    (fun a ha i p P' hp hP' => by
      obtain ⟨h, f⟩ := (outerPrePcs_and_facts_of_root hacc hk hS hadm hmw htb hkb hpb ha
        (fun i P' => hqdom a i P' ha)).2 i p P' hp hP'
      exact hpcs a i h p P' ha f)

/-- For `qlog = fun _ => 0`, `OuterQuotientDomainOk` holds unconditionally on every shard of an
accepted outer-hop root batch (derived from `shapeOkWeak_of_verifyShard_outer`). -/
theorem outerQuotientDomainOk_weak_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    {S : System Goldilocks Digest}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    {a : PinnedBatch} (ha : decodeBatchPinned pb = some a)
    {i : Nat} {P' : Wire.ShardProof} (hP' : a.batch.proofs[i]? = some P') :
    OuterQuotientDomainOk (fun _ => 0) S P' := by
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'; cases ha'
  obtain ⟨hsys1, -, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, hbch, -, hshs⟩ := verifyBatchWithFloor_parts hvb
  have hne := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hP'' : a.batch.proofs.toList[i]? = some P' := by rw [Array.getElem?_toList]; exact hP'
  have hiA : i < a.batch.proofs.toList.length := (List.getElem?_eq_some_iff.mp hP'').1
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length := by
    rw [hrelB.1.2.2.length_eq]; exact hiA
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hip
  have hp := List.getElem?_eq_getElem hip
  have hh := List.getElem?_eq_getElem hih
  obtain ⟨Q, hQ, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [hP''] at hQ; cases hQ
  have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne i _ _ hh hp
  rw [Nat.zero_add] at hok
  obtain ⟨-, hfa⟩ := pins_fixedActive_of_fixed hrel (decodeKey_check hk) hS hp1 hrelB hbch hh hp
    hP' hok
  have hrank := (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (readSystem (ofBytes kb.data.toList)).val.prepCommit = .someCommit c →
      rankedCount (readSystem (ofBytes kb.data.toList)).val.prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ hsys1; rw [hc] at ht; exact rankedCount_of_trailerOk ht
  have hw := shapeOkWeak_of_verifyShard_outer hrel hS (decodeKey_check hk) hrank htr hok hPrel hfa
  intro ci pos hget
  unfold Stark.shapeOkWith at hw
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Nat.add_zero] at hw
  exact (hw.2 (ci, pos) (List.mem_zipIdx_iff_getElem?.mpr hget)).1.1.1.1.1.1

/-- **Weak `Profile.verifyBytesPinnedWeak` from `verifyRootBytesWithFloor 1`** (zero quotient-domain
hypothesis). -/
theorem verifyBytesPinnedWeak_of_outerRoot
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
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFacts (fun _ => 0) k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOk P.multiArity S P' (a.pinned.getD i #[])
        (zOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinnedWeak kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedWith_of_outerRoot (qlog := fun _ => 0) hacc hk hS hgate hstmt hadm hmw htb hkb
    hpb hBrows hBlookup hcov (fun _ _ _ ha hP' => outerQuotientDomainOk_weak_of_root hacc hk hS ha hP') hpcs

/-- **Strong `Profile.verifyBytesPinned` from `verifyRootBytesWithFloor 1`**, assuming
`ld + Nat.log2 qd ≤ 32 - k.params.logBlowup` on every active circuit. -/
theorem verifyBytesPinned_of_outerRoot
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
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof), decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFacts Stark.quotientLog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOk P.multiArity S P' (a.pinned.getD i #[])
        (zOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinned kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedWith_of_outerRoot (qlog := Stark.quotientLog) hacc hk hS hgate hstmt hadm hmw
    htb hkb hpb hBrows hBlookup hcov
    (fun a i P' ha hP' ci pos hget => by
      rw [pinnedSystem_maxLogDegree hS]; exact hqdom a i P' ha hP' ci pos hget)
    hpcs

/-! ## `outerSegProfile` and `outerTiling2Profile` outer-hop bridges -/

/-- Segmented outer hop (`outerSegProfile k S`, `Preset.ultraZk`, `L = 10`) from
`verifyRootBytesWithFloor 1`, parametric in `qlog` and a multi-arity PCS tensor bridge consuming
`OuterShardFacts qlog`. -/
theorem verifyBytesPinnedWith_seg_of_outerRoot {qlog : Circuit Goldilocks → Nat}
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
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof), decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFacts qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    (outerSegProfile k S).verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedWith_seg_of_root hacc hk hS hfriS hnomem hunsegOk hwt hone
    (fun a ha => (outerPrePcs_and_facts_of_root hacc hk hS hadm hmw htb hkb hpb ha
      (fun i P' => hqdom a i P' ha)).1)
    (fun a i p P' ha hp hP' => by
      obtain ⟨h, f⟩ := (outerPrePcs_and_facts_of_root hacc hk hS hadm hmw htb hkb hpb ha
        (fun i P' => hqdom a i P' ha)).2 i p P' hp hP'
      exact hpcs a i h p P' ha f)

/-- Strong `Profile.verifyBytesPinned` for `outerSegProfile k S` (`Preset.ultraZk`, `L = 10`). -/
theorem verifyBytesPinned_seg_of_outerRoot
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
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof), decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFacts Stark.quotientLog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    (outerSegProfile k S).verifyBytesPinned kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      Pinned.batchPolicyOk k (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        Pinned.messagesOk k a.batch.preamble.headers.size a.batch.preamble.messages = true ∧
        Pinned.batchRowsOk k a.batch.preamble = true :=
  verifyBytesPinnedWith_seg_of_outerRoot (qlog := Stark.quotientLog) hacc hk hS hfriS hadm hmw htb
    hkb hpb hnomem hunsegOk hwt hone
    (fun a i P' ha hP' ci pos hget => by
      rw [pinnedSystem_maxLogDegree hS]; exact hqdom a i P' ha hP' ci pos hget)
    hpcs

/-- Pinned tiling2 outer hop (`outerTiling2Profile k S`, `Preset.ultraZk`, `L = 10`) from
`verifyRootBytesWithFloor 1`, parametric in `qlog` and a multi-arity PCS tensor bridge consuming
`OuterShardFacts qlog`. -/
theorem verifyBytesPinnedWith_tiling2_of_outerRoot {qlog : Circuit Goldilocks → Nat}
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
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof), decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFacts qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    (outerTiling2Profile k S).verifyBytesPinnedWith qlog kb cb (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2Profile k S).verifyBytesPinnedWith qlog kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedWith_tiling2_of_root hacc hk hS hfriS hmk hrom hempty hone
    (fun a ha => (outerPrePcs_and_facts_of_root hacc hk hS hadm hmw htb hkb hpb ha
      (fun i P' => hqdom a i P' ha)).1)
    (fun a i p P' ha hp hP' => by
      obtain ⟨h, f⟩ := (outerPrePcs_and_facts_of_root hacc hk hS hadm hmw htb hkb hpb ha
        (fun i P' => hqdom a i P' ha)).2 i p P' hp hP'
      exact hpcs a i h p P' ha f)

/-- Strong `Profile.verifyBytesPinned` for `outerTiling2Profile k S` (`Preset.ultraZk`,
`L = 10`). -/
theorem verifyBytesPinned_tiling2_of_outerRoot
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
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof), decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFacts Stark.quotientLog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch
        (mainChallenges challenger3V6Batch (shardState k S a i) P').state S.fri
        (shardClaims k S a i P') P'.openingProof = true) :
    (outerTiling2Profile k S).verifyBytesPinned kb cb (Wire.encodeMessages #[]) pb = true ∧
      (outerTiling2Profile k S).verifyBytesPinned kb cb
        (Pinned.proofMessagesBytes pb) pb = true ∧
      ∃ a, decodeBatchPinned pb = some a ∧
        a.batch.preamble.headers.size = 1 ∧ a.batch.preamble.messages = #[] :=
  verifyBytesPinnedWith_tiling2_of_outerRoot (qlog := Stark.quotientLog) hacc hk hS hfriS hadm hmw
    htb hkb hpb hmk hrom hempty hone
    (fun a i P' ha hP' ci pos hget => by
      rw [pinnedSystem_maxLogDegree hS]; exact hqdom a i P' ha hP' ci pos hget)
    hpcs

/-! ## `verifyBatchBytesCore 1` and `verifyMultiStarkProofPure` entry points -/

/-- General `Profile.verifyBytesPinnedWith qlog` from `RecursionEntryPure.verifyBatchBytesCore 1`. -/
theorem verifyBytesPinnedWith_of_outerCore {qlog : Circuit Goldilocks → Nat}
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
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof), decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFacts qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOk P.multiArity S P' (a.pinned.getD i #[])
        (zOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinnedWith_of_outerRoot (verifyRootBytes_of_core hacc) hk hS hgate hstmt hadm hmw htb
    hkb hpb hBrows hBlookup hcov hqdom hpcs

/-- General `Profile.verifyBytesPinnedWith qlog` from `RecursionEntryPure.verifyMultiStarkProofPure`,
also recording the packed BLAKE3 digest equalities for `kb` and `cb`. -/
theorem verifyBytesPinnedWith_of_outerRecursionEntry {qlog : Circuit Goldilocks → Nat}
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
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof), decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFacts qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOk P.multiArity S P' (a.pinned.getD i #[])
        (zOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinnedWith qlog kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, hcore⟩ := verifyMultiStarkProofWithFloor_eq_one_iff.mp hacc
  exact ⟨verifyBytesPinnedWith_of_outerCore hcore hk hS hgate hstmt hadm hmw htb hkb hpb hBrows
    hBlookup hcov hqdom hpcs, hs, hcl⟩

/-- Strong `Profile.verifyBytesPinned` from `RecursionEntryPure.verifyBatchBytesCore 1`, assuming
`ld + Nat.log2 qd ≤ 32 - k.params.logBlowup` on every active circuit. -/
theorem verifyBytesPinned_of_outerCore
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
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFacts Stark.quotientLog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOk P.multiArity S P' (a.pinned.getD i #[])
        (zOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinned kb cb (Pinned.proofMessagesBytes pb) pb = true :=
  verifyBytesPinned_of_outerRoot (verifyRootBytes_of_core hacc) hk hS hgate hstmt hadm hmw htb
    hkb hpb hBrows hBlookup hcov hqdom hpcs

/-- Strong `Profile.verifyBytesPinned` from `RecursionEntryPure.verifyMultiStarkProofPure`, also
recording the packed BLAKE3 digest equalities for `kb` and `cb`. -/
theorem verifyBytesPinned_of_outerRecursionEntry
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
    (hpcs : ∀ a i h p P', decodeBatchPinned pb = some a →
      OuterShardFacts Stark.quotientLog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a i h p P' →
      OuterShardPcsOk P.multiArity S P' (a.pinned.getD i #[])
        (zOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.2 i) :
    P.verifyBytesPinned kb cb (Pinned.proofMessagesBytes pb) pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, hcore⟩ := verifyMultiStarkProofWithFloor_eq_one_iff.mp hacc
  exact ⟨verifyBytesPinned_of_outerCore hcore hk hS hgate hstmt hadm hmw htb hkb hpb hBrows
    hBlookup hcov hqdom hpcs, hs, hcl⟩

end WireBridge
