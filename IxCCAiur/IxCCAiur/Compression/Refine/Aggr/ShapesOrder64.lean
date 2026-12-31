import Ix.Cert.MultiStarkSource.Obs.ExtDerive
import Ix.Cert.MultiStarkSource.Obs.MAggregation1
import Ix.Cert.MultiStarkSource.Obs.MAggregation2

/-! # Observation paths for the two-block address comparison

The second branch loads two full 64-byte cells and packs all 32 big-endian
words before returning. The standard path budget only handles the shorter branch. -/

set_option autoImplicit false

#multistark_obs_ext "Aggregation::aggr_address_order"
