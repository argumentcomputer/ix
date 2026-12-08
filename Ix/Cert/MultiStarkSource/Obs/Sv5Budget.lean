import Ix.Cert.MultiStarkSource.Obs.MExtNames

set_option autoImplicit false

/-! The path lemmas `«f».Path` and `«f».obs` (`MultiStarkSource.Aggregate.Obs`) of the row-budget
checks `StarkVerifier::assert_row_budget` and `StarkVerifier::assert_unpinned_shards` (matches on
literal arms and the compound constants `UInt64::ZERO`, `UInt64::ONE`), derived by the extended
deriver (`Obs.ExtDerive`). The instance names and constant facts they normalize that
`Obs.MExtNames` does not declare are declared first. -/

#multistark_obs_ext_names "StarkVerifier::assert_row_budget" "StarkVerifier::assert_unpinned_shards"

#multistark_obs_ext "StarkVerifier::assert_row_budget" "StarkVerifier::assert_unpinned_shards"
