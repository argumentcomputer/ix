import IxCCAiur.Compression.Refine.Pcs.Verify
import IxCCAiur.Compression.Refine.Pcs.OpenRow
import IxCCAiur.Compression.Refine.Pcs.OpenMax
import IxCCAiur.Compression.Refine.Pcs.OpenQuery

/-! # Closed PCS entry refinement (`Refine.Pcs.VerifyOpen`)

Every field of `PcsEntryLeaves` is discharged: `append_pin_rows`, `round_max_width`,
`tensor_weights`, `ext_row_onto` (and `round_onto`, `prep_onto`), `max_openings_across_heights`,
`sample_ext_n`, `build_height_infos`, the FRI transcript helpers (`pcs_betas`, `obs_log_arities`,
`pcs_check_witness`, `sample_query_indices`, `drop_index_bits`, `extract_step_sibs`), and the
query loop (`queryLoop_leaf` in `OpenQuery`). `pcs_fri_verify_refines_closed` discharges the
`Pcs::pcs_fri_verify` entry with zero open leaves. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

/-- The callees of `Pcs::pcs_fri_verify` whose refinements are supplied via `OpenQuery`. -/
structure PcsOpenLeaves : Prop where
  queryLoop : QueryLoopLeaf'

/-- The entry's callees from `PcsOpenLeaves` and this area's lemmas. -/
theorem PcsOpenLeaves.leaves (L : PcsOpenLeaves) : PcsEntryLeaves where
  appendPinRows := appendPinRows_leaf
  roundOnto := roundOnto_leaf extRowOnto_leaf
  prepOnto := prepOnto_leaf extRowOnto_leaf
  extRowOnto := extRowOnto_leaf
  roundMaxWidth := roundMaxWidth_leaf
  maxOpenings := maxOpenings_leaf
  sampleExtN := sampleExtN_leaf
  tensorWeights := tensorWeights_leaf
  buildHeightInfos := buildHeightInfos_leaf
  pcsBetas := pcsBetas_leaf
  obsLogArities := obsLogArities_leaf
  pcsCheckWitness := pcsCheckWitness_leaf
  sampleQueryIndices := sampleQueryIndices_leaf
  dropIndexBits := dropIndexBits_leaf
  extractStepSibs := extractStepSibs_leaf
  queryLoop := L.queryLoop

/-- All `PcsOpenLeaves` discharged unconditionally by `queryLoop_leaf`. -/
theorem pcsOpenLeaves : PcsOpenLeaves := ⟨queryLoop_leaf⟩

/-- Complete `PcsEntryLeaves` bundle with zero open leaves. -/
theorem pcsEntryLeaves : PcsEntryLeaves := pcsOpenLeaves.leaves

/-- Closed refinement of `Pcs::pcs_fri_verify` with zero open callee leaves. -/
theorem pcs_fri_verify_refines_closed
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
    (hnc : numCircuits = natListLen logDegrees) (hlb : logBlowup < 2 ^ 32)
    (hnq : Canon numQueries) (hcb : commitPowBits ≤ 32) (hqb : queryPowBits ≤ 32)
    (hpin : Canon pinning)
    (wf : PcsWf (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening logDegrees)
    (hnat : PcsRowsNative opening)
    (hsamp : PcsSamplesOk postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening logDegrees logBlowup prepIndices pinning
      commitPowBits)
    (hb : FieldArgsBounded cs callBound)
    (ob : ObsFn W "Pcs::pcs_fri_verify"
      [vin, vs1, vs2, vq, vpo, vop, vs1c, vs2c, vqc, vpc, vpi, vld, extV zeta, natV numCircuits,
        natV logBlowup, natV numQueries, natV commitPowBits, natV queryPowBits, natV pinning,
        extV z0, vmp, vfp] h r h' cs) :
    Heap.Extends h h' ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      (r = .field 1 →
        pcsFriVerify postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
          zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1) :=
  pcs_fri_verify_refines pcsEntryLeaves hin hs1 hs2 hq hpo hop hs1c hs2c hqc hpc hpi hld
    hzeta hz0 hmp hfp hnc hlb hnq hcb hqb hpin wf hnat hsamp hb ob

/-- info: 'Refine.Pcs.pcs_fri_verify_refines_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcs_fri_verify_refines_closed

end Refine.Pcs
