import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCore

/-! # Derived `.obs` path lemma for `Pcs::pcs_fri_verify` (`Refine.Outer.NarrowRec.Obs`)

Parallel shard 2 of 3 for `Refine.Outer.NarrowRec.Obs`: derives `«Pcs::pcs_fri_verify».Path`
and `«Pcs::pcs_fri_verify».obs` (`Refine.Outer.NarrowRecElab.narrowObsPcsEntry`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Outer.NarrowRecDerive

elab "#narrow_obs_pcs_entry" : command =>
  @elabNarrowObsBucket narrowTarget "pcs entry" Refine.Outer.NarrowRecElab.narrowObsPcsEntry

end Refine.Outer.NarrowRecDerive

#narrow_obs_pcs_entry
