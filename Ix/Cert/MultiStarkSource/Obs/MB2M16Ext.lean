import Ix.Cert.MultiStarkSource.Obs.MExtNames

set_option autoImplicit false

/-! The path lemmas `«f».Path` and `«f».obs` (`MultiStarkSource.Aggregate.Obs`) of the `B2M16`
and `Blake2b512` functions handled by the extended deriver (`Obs.ExtDerive`). -/

#multistark_obs_ext "B2M16::take_word8" "B2M16::take_words4" "B2M16::take_block128"
  "B2M16::take_chunk_blocks" "B2M16::compress_chunk_blocks" "B2M16::hash"
  "Blake2b512::compress_pair"
