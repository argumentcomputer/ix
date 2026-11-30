# `ep1-goldilocks-small`: CertiFRI's Goldilocks multiplication, words below 2^63

**Source.** As `ep1-goldilocks` (CertiFRI `9ae7dc7`,
`CertiFriP3/Goldilocks.lean`), copied with the namespace changed to
`Ep1GoldilocksSmall`.

**Wrapper.** `smallLoop n x acc` multiplies `x mod 2^31` by
`(x >>> 16) mod 2^31` with `Goldilocks.mul`, XORs the product into `acc`, and
steps `x` by `0x9E3779B9`; `entry n = smallLoop n 12345 0`. Every product is
below `2^62`, so `mulHigh` returns 0, `reduce128` takes its no-borrow,
no-carry path, and every word the program computes, intermediate or stored,
is below `2^63` while `x` is (for `n < 3 * 10^9`). Only the constant
`p = 0xFFFFFFFF00000001` of the comparisons in `ofUInt64` is not.

**Oracle.** The C twin `ep1_goldilocks_small.c` reduces each product with a
128-bit remainder. It agrees with the compiled Lean program at `n` = 0, 1, 2,
10, 20, 22–24, 30, 100, 1000, 10^5 and 10^8.
