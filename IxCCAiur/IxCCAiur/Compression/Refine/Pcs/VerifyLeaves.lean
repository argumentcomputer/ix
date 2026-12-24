import IxCCAiur.Compression.Refine.Pcs.OpenSide

/-! # The callees of the PCS entry (`Refine.Pcs.VerifyLeaves`)

`Pcs::pcs_fri_verify` calls the PCS helpers of this area, the FRI commit phase and query loop,
the transcript's samplers and the MMCS verifier. Each statement here is the refinement of one of
them that the entry's proof uses: a derivation on represented arguments yields a represented
result of the mirror function of the same role (`CompressWrapPure`), on the side conditions
listed. `PcsLeaves` collects them; the entry's refinement (`Pcs/Verify.lean`) is proved from
`PcsLeaves`, so that each field is discharged by the lemma that proves it.

Every statement is over observed derivations with the execution bound of their calls
(`FieldArgsBounded cs callBound`), which the entry passes on (`FieldArgsBounded.mono`). -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-! ## This area's helpers -/

def AppendPinRowsLeaf : Prop :=
  ∀ {round : OpenedRound} {pins : ExtGlListList} {vr vp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepRound h round vr → RepExtListList h pins vp →
    ObsFn W "Pcs::append_pin_rows" [vr, vp] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ (appendPinRows round pins).ok = 1 ∧
      RepRound h' (appendPinRows round pins).round r

def RoundOntoLeaf : Prop :=
  ∀ {round : OpenedRound} {tail : ByteList} {vr vt r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepRound h round vr → RepBytes h tail vt →
    ObsFn W "Pcs::round_onto" [vr, vt] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepBytes h' (roundOnto round tail) r

def PrepOntoLeaf : Prop :=
  ∀ {po : PreprocessedOpt} {tail : ByteList} {vp vt r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepPrep h po vp → RepBytes h tail vt →
    ObsFn W "Pcs::prep_onto" [vp, vt] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepBytes h' (prepOnto po tail) r

def ExtRowOntoLeaf : Prop :=
  ∀ {row : ExtGlList} {tail : ByteList} {vr vt r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepExtList h row vr → RepBytes h tail vt →
    ObsFn W "Pcs::ext_row_onto" [vr, vt] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepBytes h' (extRowOnto row tail) r

def RoundMaxWidthLeaf : Prop :=
  ∀ {round : OpenedRound} {acc : Nat} {vr r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepRound h round vr → acc < 2 ^ 32 →
    (∀ mat ∈ round.toL, ∀ row ∈ mat.toL, extGlListLen row < p) →
    ObsFn W "Pcs::round_max_width" [vr, natV acc] h r h' cs → FieldArgsBounded cs callBound →
    h' = h ∧ r = natV (roundMaxWidth round acc) ∧ roundMaxWidth round acc < 2 ^ 32

def MaxOpeningsLeaf : Prop :=
  ∀ {hs : NatList} {lb : Nat} {lds : NatList} {po : PreprocessedOpt} {pis : OptIdxList}
    {pin acc : Nat} {vh vld vpo vpi r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepNatList h hs vh → lb < 2 ^ 32 → RepU8List h lds vld → RepPrep h po vpo →
    RepOptIdxList h pis vpi → (pin = 0 ∨ pin = 1) → acc < 2 ^ 32 → natListLen lds < 2 ^ 56 →
    ObsFn W "Pcs::max_openings_across_heights"
      [vh, natV lb, vld, vpo, vpi, natV pin, natV acc] h r h' cs →
    FieldArgsBounded cs callBound →
    h' = h ∧ r = natV (maxOpeningsAcrossHeights hs lb lds po pis pin acc) ∧
      maxOpeningsAcrossHeights hs lb lds po pis pin acc < 2 ^ 32

def SampleExtNLeaf : Prop :=
  ∀ {st : ChallengerState} {n : Nat} {vi vo r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepBytes h st.input vi → RepBytes h st.output vo → byteListLen st.input < 2 ^ 64 →
    Canon n → (sampleExtN st n).ok = 1 →
    ObsFn W "Pcs::sample_ext_n" [vi, vo, natV n] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ ∃ vl vi' vo', r = .tuple [vl, vi', vo'] ∧
      RepExtList h' (sampleExtN st n).vals vl ∧ RepBytes h' (sampleExtN st n).state.input vi' ∧
      RepBytes h' (sampleExtN st n).state.output vo' ∧
      byteListLen (sampleExtN st n).state.input < 2 ^ 64

def TensorWeightsLeaf : Prop :=
  ∀ {chals : ExtGlList} {len : Nat} {vc r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepExtList h chals vc → len < 2 ^ 32 →
    ObsFn W "Pcs::tensor_weights" [vc, natV len] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepExtList h' (tensorWeights chals len) r

def BuildHeightInfosLeaf : Prop :=
  ∀ {hs : NatList} {lb : Nat} {zeta : ExtGl} {vh r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepNatList h hs vh → lb < 2 ^ 32 → ExtOk zeta → (∀ x ∈ hs.toL, lb ≤ x ∧ x ≤ 32) →
    ObsFn W "Pcs::build_height_infos" [vh, natV lb, extV zeta] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepHeightInfoList h' (buildHeightInfos hs lb zeta) r

/-! ## The FRI commit phase and query loop -/

def PcsBetasLeaf : Prop :=
  ∀ {input : ByteList} {comms : MerkleCapList} {ws : U64List} {bits : Nat}
    {vi vc vw r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBytes h input vi → RepMerkleCapList h comms vc → RepU64List h ws vw → bits ≤ 32 →
    u64ListLen ws = merkleCapListLen comms → BetasSampleOk input comms ws bits →
    ObsFn W "Pcs::pcs_betas" [vi, vc, vw, natV bits] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ (pcsBetas input comms ws bits).ok = 1 ∧
      ∃ vb vi', r = .tuple [vb, vi'] ∧ RepExtList h' (pcsBetas input comms ws bits).vals vb ∧
        RepBytes h' (pcsBetas input comms ws bits).state.input vi'

def ObsLogAritiesLeaf : Prop :=
  ∀ {input : ByteList} {comms : MerkleCapList} {vi vc r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepBytes h input vi → RepMerkleCapList h comms vc →
    ObsFn W "Pcs::obs_log_arities" [vi, vc] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepBytes h' (obsOnes input comms) r

def PcsCheckWitnessLeaf : Prop :=
  ∀ {input : ByteList} {w : U64Bytes} {bits : Nat} {vi r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepBytes h input vi → U64Ok w → bits ≤ 32 → byteListLen input + 8 < 2 ^ 64 →
    ObsFn W "Pcs::pcs_check_witness" [vi, u64V w, natV bits] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ (pcsCheckWitness input w bits).ok = 1 ∧
      ∃ vi' vo', r = .tuple [vi', vo'] ∧
        RepBytes h' (pcsCheckWitness input w bits).state.input vi' ∧
        RepBytes h' (pcsCheckWitness input w bits).state.output vo' ∧
        byteListLen (pcsCheckWitness input w bits).state.input < 2 ^ 64

def SampleQueryIndicesLeaf : Prop :=
  ∀ {st : ChallengerState} {n g : Nat} {vi vo r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepBytes h st.input vi → RepBytes h st.output vo → byteListLen st.input < 2 ^ 64 →
    Canon n → g ≤ 32 →
    ObsFn W "Pcs::sample_query_indices" [vi, vo, natV n, natV g] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepBitListList h' (sampleQueryIndices st n g) r

def DropIndexBitsLeaf : Prop :=
  ∀ {idx : BitListList} {n : Nat} {vi r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBitListList h idx vi → Canon n →
    ObsFn W "Pcs::drop_index_bits" [vi, natV n] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepBitListList h' (dropIndexBits idx n) r

def ExtractStepSibsLeaf : Prop :=
  ∀ {steps : CommitPhaseMultiStepList} {vs r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepCommitStepList h steps vs →
    ObsFn W "Pcs::extract_step_sibs" [vs] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepRound h' (extractStepSibs steps) r

def QueryLoopLeaf : Prop :=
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

def VerifyCommitMultiLeaf : Prop :=
  ∀ {steps : CommitPhaseMultiStepList} {comms : MerkleCapList} {allRows : U64List3}
    {indices : BitListList} {logCur : Nat} {v1 v2 v3 v4 r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepCommitStepList h steps v1 → RepMerkleCapList h comms v2 → RepU64List3 h allRows v3 →
    RepBitListList h indices v4 → Canon logCur →
    ObsFn W "Pcs::verify_commit_multi" [v1, v2, v3, v4, natV logCur] h r h' cs →
    FieldArgsBounded cs callBound →
    r = .field 1 → verifyCommitMulti steps comms allRows indices logCur 1 = 1 ∧
      ∀ st ∈ steps.toL, st.logArity = 1

/-! ## The MMCS verifier -/

def MmcsVerifyMultiLeaf : Prop :=
  ∀ {cap : DigestBytesList} {rows : U64List3} {lhs : NatList} {idx : BitListList}
    {proof : DigestBytesList} {logMax : Nat} {vc vr vl vi vp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepMerkleCap h cap vc → RepU64List3 h rows vr → RepNatList h lhs vl →
    RepBitListList h idx vi → RepMerkleCap h proof vp → Canon logMax →
    ObsFn W "Mmcs::mmcs_verify_multi" [vc, vr, vl, vi, vp, natV logMax] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ (r = .field 1 → mmcsVerifyMulti cap rows lhs idx proof logMax = 1)

/-- **The callees of the PCS entry not proved in this area's files**, as hypotheses of its
refinement. -/
structure PcsLeaves : Prop where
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
  queryLoop : QueryLoopLeaf
  verifyCommitMulti : VerifyCommitMultiLeaf
  mmcsVerifyMulti : MmcsVerifyMultiLeaf

end Refine.Pcs
