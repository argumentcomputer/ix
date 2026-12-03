import IxCCAiur.Compression.Refine.Pcs.Verify

/-! # The PCS entry from its remaining callees (`Refine.Pcs.VerifyOpen`)

`PcsLeaves` with the fields this area proves discharged: `append_pin_rows`, `round_max_width`,
`tensor_weights`, and `round_onto`/`prep_onto` from `ext_row_onto`. `PcsOpenLeaves` lists the
callees whose refinements the entry still takes as hypotheses. -/

set_option autoImplicit false

namespace Refine.Pcs

/-- The callees of `Pcs::pcs_fri_verify` whose refinements are not proved in this area. -/
structure PcsOpenLeaves : Prop where
  extRowOnto : ExtRowOntoLeaf
  maxOpenings : MaxOpeningsLeaf
  sampleExtN : SampleExtNLeaf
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

/-- The entry's callees from the remaining ones and this area's lemmas. -/
theorem PcsOpenLeaves.leaves (L : PcsOpenLeaves) : PcsLeaves where
  appendPinRows := appendPinRows_leaf
  roundOnto := roundOnto_leaf L.extRowOnto
  prepOnto := prepOnto_leaf L.extRowOnto
  extRowOnto := L.extRowOnto
  roundMaxWidth := roundMaxWidth_leaf
  maxOpenings := L.maxOpenings
  sampleExtN := L.sampleExtN
  tensorWeights := tensorWeights_leaf
  buildHeightInfos := L.buildHeightInfos
  pcsBetas := L.pcsBetas
  obsLogArities := L.obsLogArities
  pcsCheckWitness := L.pcsCheckWitness
  sampleQueryIndices := L.sampleQueryIndices
  dropIndexBits := L.dropIndexBits
  extractStepSibs := L.extractStepSibs
  queryLoop := L.queryLoop
  verifyCommitMulti := L.verifyCommitMulti
  mmcsVerifyMulti := L.mmcsVerifyMulti

end Refine.Pcs
