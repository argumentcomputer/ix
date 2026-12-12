import IxCCAiur.Compression.Refine.Pcs.FriCommitOk
import IxCCAiur.Compression.Refine.Pcs.QueryRows
import IxCCAiur.Compression.Refine.Pcs.VerifyMirror

/-! # The callees of the PCS entry, as its proof uses them (`Refine.Pcs.EntryLeaves`)

`PcsEntryLeaves` lists the refinements of the callees of `Pcs::pcs_fri_verify` that its proof
(`Pcs/Verify.lean`) takes as hypotheses. The commit phase's Merkle checks
(`verify_commit_multi_ok`) and the MMCS verifier (`mmcs_verify_multi_pcs`) are not among
them: the proof applies them directly. The query loop's statement (`QueryLoopLeaf'`) carries
the facts the entry knows about the folding height: it is at most `32`
(`assert_eq!(less_than_fields(log_gmax, 33), 1)`) and it is the log blowup plus the number of
folding rounds (`log_gmax = num_rounds + log_blowup`, one challenge per commitment).

`PcsRowsNative`: the side condition of the leaf hash on the opened rows of the input
openings, that every query's rows have fewer than `2^61` words in all (`Mmcs.LeafNative`). It
is not a consequence of the proof's well-formedness (`PcsWf` bounds each count by `2^56`); it
comes from the widths the verifying key fixes. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-- **The leaf hash's size condition on the input openings**: every query's opened rows of
every input opening have fewer than `2^61` words in all. -/
def PcsRowsNative (opening : FriProof) : Prop :=
  ∀ bo ∈ opening.inputOpenings.toL, ∀ q ∈ bo.openedValues.toL, Refine.Mmcs.LeafNative q

/-- Bucket heights are weakly descending from `prevH`. -/
def BucketsDesc (prevH : Nat) : BucketList → Prop
  | .nil => True
  | .cons b rest => b.height ≤ prevH ∧ BucketsDesc b.height rest

def QueryLoopLeaf' : Prop :=
  ∀ {indices : BitListList} {s1rows s2rows qrows prows : U64List3} {stepSibs : OpenedRound}
    {arities : NatList} {initBuckets : BucketList} {heightInfos : HeightInfoList}
    {colWs : ExtGlList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl} {logBlowup logGmax : Nat}
    {betas : ExtGlList} {finalEval : ExtGl} {pinning : Nat} {z0 : ExtGl}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepBitListList h indices v1 → RepU64List3 h s1rows v2 → RepU64List3 h s2rows v3 →
    RepU64List3 h qrows v4 → RepU64List3 h prows v5 → RepRound h stepSibs v6 →
    RepBucketList h initBuckets v7 → RepHeightInfoList h heightInfos v8 →
    RepExtList h colWs v9 → RepRound h stage1 v10 → RepRound h stage2 v11 →
    RepRound h qOpened v12 → RepPrep h prepOpt v13 → RepOptIdxList h prepIndices v14 →
    RepU8List h logDegrees v15 → ExtOk zeta → logBlowup < 2 ^ 32 → Canon logGmax →
    RepExtList h betas v16 → ExtOk finalEval → (pinning = 0 ∨ pinning = 1) → ExtOk z0 →
    (∀ a ∈ arities.toL, a = 1) → natListLen arities = extGlListLen betas →
    openedRoundLen stepSibs = extGlListLen betas →
    logGmax ≤ 32 → logGmax = logBlowup + extGlListLen betas →
    BucketsDesc logGmax initBuckets →
    ObsFn W "Pcs::query_loop"
      [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, extV zeta,
        natV logBlowup, natV logGmax, v16, extV finalEval, natV pinning, extV z0] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧
      (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets heightInfos colWs
        stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logBlowup 1
        betas (.cons finalEval .nil) pinning z0).ok = 1 ∧
      RepU64List3 h' (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets
        heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
        logGmax logBlowup 1 betas (.cons finalEval .nil) pinning z0).allRows r

/-- **The callees of the PCS entry** whose refinements its proof takes as hypotheses. -/
structure PcsEntryLeaves : Prop where
  appendPinRows : AppendPinRowsLeaf
  roundOnto : RoundOntoLeaf
  prepOnto : PrepOntoLeaf
  extRowOnto : ExtRowOntoLeaf
  roundMaxWidth : RoundMaxWidthLeaf
  maxOpenings : MaxOpeningsLeaf
  sampleExtN : SampleExtNLeaf
  tensorWeights : TensorWeightsLeaf
  buildHeightInfos : BuildHeightInfosLeaf
  pcsBetas : PcsBetasLeaf
  obsLogArities : ObsLogAritiesLeaf
  pcsCheckWitness : PcsCheckWitnessLeaf
  sampleQueryIndices : SampleQueryIndicesLeaf
  dropIndexBits : DropIndexBitsLeaf
  extractStepSibs : ExtractStepSibsLeaf
  queryLoop : QueryLoopLeaf'

/-! ## Lengths of the proof's lists -/

theorem u64List3Len_eq : ∀ x : U64List3, u64List3Len x = (ProofDes.u64sssL x).length
  | .nil => rfl
  | .cons _ xs => by simp [u64List3Len, ProofDes.u64sssL, u64List3Len_eq xs]; omega

theorem digestBytesListLen_eq : ∀ x : DigestBytesList,
    digestBytesListLen x = (ProofDes.digestsL x).length
  | .nil => rfl
  | .cons _ xs => by simp [digestBytesListLen, ProofDes.digestsL, digestBytesListLen_eq xs]; omega

theorem extGlListListLen_eq : ∀ x : ExtGlListList,
    extGlListListLen x = (ProofDes.extssL x).length
  | .nil => rfl
  | .cons _ xs => by simp [extGlListListLen, ProofDes.extssL, extGlListListLen_eq xs]; omega

theorem sampleQueryIndices_len : ∀ (n : Nat) (st : ChallengerState) (g : Nat),
    bitListListLen (sampleQueryIndices st n g) = n
  | 0, _, _ => by simp [sampleQueryIndices, bitListListLen]
  | n + 1, st, g => by
    rw [sampleQueryIndices_succ, bitListListLen, sampleQueryIndices_len n]; omega

theorem canon_of_count {n : Nat} (h : n < ProofDes.countBound) : Canon n :=
  lt_trans h countBound_lt_p

/-- The counts of a well-formed batch opening are canonical. -/
theorem batchOpening_lens {bo : BatchMultiOpening}
    (w : ProofDes.BatchOpeningWf ProofDes.countBound bo) :
    Canon (u64List3Len bo.openedValues) ∧ Canon (digestBytesListLen bo.openingProof) := by
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := w
  exact ⟨by rw [u64List3Len_eq]; exact canon_of_count h1,
    by rw [digestBytesListLen_eq]; exact canon_of_count h2⟩

/-- The counts of a well-formed commit-phase step are canonical. -/
theorem commitStep_lens {st : CommitPhaseMultiStep}
    (w : ProofDes.CommitStepWf ProofDes.countBound st) :
    extGlListListLen st.siblingValues < p ∧ Canon (digestBytesListLen st.openingProof) := by
  obtain ⟨-, ⟨h1, -⟩, ⟨h2, -⟩⟩ := w
  exact ⟨by rw [extGlListListLen_eq]; exact canon_of_count h1,
    by rw [digestBytesListLen_eq]; exact canon_of_count h2⟩

end Refine.Pcs
