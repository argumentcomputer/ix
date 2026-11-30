# `ep1-goldilocks-pfree-small`: small operands, no constant `p`

`ep1-goldilocks-small`'s wrapper (operands below `2^31`, products below `2^62`)
over `ep1-goldilocks-pfree`'s field code (CertiFRI `9ae7dc7`
`CertiFriP3/Goldilocks.lean` with `ofUInt64` deciding `x ≥ p` as "`x + (2^32 - 1)`
wraps"; see `../ep1-goldilocks-pfree/VARIANT.md`). Every word the program
computes or names is below `2^63`, so it is the Goldilocks variant that can
run on a route that represents every `UInt64` as a `Nat` below `2^63`.
Namespace `Ep1GoldilocksPfreeSmall`. The oracle, the expected output and the
twin (`../ep1-goldilocks-small/ep1_goldilocks_small.c`) are
`ep1-goldilocks-small`'s.
