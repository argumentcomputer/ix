import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCore

/-! # Derived `.obs` path lemmas for `StarkVerifierOuterHop` (`Refine.Outer.NarrowRec.Obs`)

Parallel shard 3 of 3 for `Refine.Outer.NarrowRec.Obs`: derives `«f».Path` and `«f».obs` for
`StarkVerifier::{verify_shard, verify_shards, verify_batch, verify_batch_at}`
(`Refine.Outer.NarrowRecElab.narrowObsSvNames`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Outer.NarrowRecDerive

elab "#narrow_obs_sv" : command =>
  @elabNarrowObsBucket narrowTarget "stark verifier" Refine.Outer.NarrowRecElab.narrowObsSvNames

end Refine.Outer.NarrowRecDerive

#narrow_obs_sv
