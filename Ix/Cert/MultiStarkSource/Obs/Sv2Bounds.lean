import Ix.Cert.MultiStarkSource.Obs.Gadgets

set_option autoImplicit false

/-! The path lemmas of `StarkVerifier::at_most_row_bound`, `StarkVerifier::assert_row_budget`
and `StarkVerifier::assert_unpinned_shards`: `«f».Path` and `«f».obs`
(`MultiStarkSource.Aggregate.Obs`), derived under the deriver's larger caps
(`Target.obsGenerous`). -/

namespace MultiStarkSource.Derive

open Lean Elab Command

/-- The functions of this file. -/
def sv2BoundsFns : List String :=
  ["StarkVerifier::at_most_row_bound", "StarkVerifier::assert_row_budget",
    "StarkVerifier::assert_unpinned_shards"]

/-- `#multistark_obs_sv2_bounds` declares the path lemmas of `sv2BoundsFns` under the larger
caps. -/
elab "#multistark_obs_sv2_bounds" : command => do
  letI : Aiur.Generic.Derive.Target MultiStark.F :=
    { aggregateTarget with obsGenerous := sv2BoundsFns }
  Aiur.Generic.Derive.deriveObs MultiStarkSource.Aggregate.source
    (fun n => sv2BoundsFns.contains n)

end MultiStarkSource.Derive

#multistark_obs_sv2_bounds
