import Ix.Cert.MultiStarkSource.Obs.Names
import Ix.Cert.MultiStarkSource.Derive

set_option autoImplicit false

/-! The path lemmas of single aggregator functions outside `StarkHash`: `«f».Path` and
`«f».obs` (`MultiStarkSource.Aggregate.Obs`), derived from `MultiStarkSource.Aggregate.source`
for the functions named, not for their whole modules. -/

namespace MultiStarkSource.Derive
open Lean Elab Command

/-- `#multistark_obs_fns "M::f" …` declares `«M::f».Path` and `«M::f».obs` for the functions
named. -/
syntax "#multistark_obs_fns" (ppSpace str)+ : command

elab_rules : command
  | `(#multistark_obs_fns $names*) => do
    let names := names.toList.map (·.getString)
    letI := aggregateTarget
    Aiur.Generic.Derive.deriveObs MultiStarkSource.Aggregate.source (names.contains ·)

end MultiStarkSource.Derive

#multistark_obs_fns "Transcript::ch_sample8" "StarkVerifier::rev_onto"
  "StarkVerifier::two_adic_gen" "Pcs::exp_by_bits" "Pcs::glist_rev" "Pcs::rows_pop"
  "Pcs::eg3_add" "Pcs::eg3_mul"
