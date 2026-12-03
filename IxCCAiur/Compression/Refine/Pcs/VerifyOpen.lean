import IxCCAiur.Compression.Refine.Pcs.Verify
import IxCCAiur.Compression.Refine.Pcs.OpenRow
import IxCCAiur.Compression.Refine.Pcs.OpenMax

/-! # The PCS entry from its remaining callees (`Refine.Pcs.VerifyOpen`)

`PcsEntryLeaves` with every field proved in this area discharged: `append_pin_rows`,
`round_max_width`, `tensor_weights`, `ext_row_onto` (and from it `round_onto`, `prep_onto`),
`max_openings_across_heights`, `sample_ext_n`, `build_height_infos`, and the FRI transcript
helpers `pcs_betas`, `obs_log_arities`, `pcs_check_witness`, `sample_query_indices`,
`drop_index_bits`, `extract_step_sibs`. `PcsOpenLeaves` lists the callees whose refinements the
entry still takes as hypotheses: the query loop. -/

set_option autoImplicit false

namespace Refine.Pcs

/-- The callees of `Pcs::pcs_fri_verify` whose refinements are not proved in this area. -/
structure PcsOpenLeaves : Prop where
  queryLoop : QueryLoopLeaf'

/-- The entry's callees from the remaining ones and this area's lemmas. -/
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

end Refine.Pcs
