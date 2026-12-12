import Ix.Cert.MultiStarkSource.Obs.MExtNames

set_option autoImplicit false

/-! The path lemmas `«f».Path` and `«f».obs` (`MultiStarkSource.Aggregate.Obs`) of the byte readers: `StarkIO::read_byte_stream` (an or-pattern of literals), and the hint readers `ProofDeserialize::read_u8_at`, `ProofDeserialize::read_u64_at` and `UInt64::from_field`, derived by the extended deriver (`Obs.ExtDerive`). -/

#multistark_obs_ext "StarkIO::read_byte_stream" "ProofDeserialize::read_u8_at" "ProofDeserialize::read_u64_at" "UInt64::from_field"
