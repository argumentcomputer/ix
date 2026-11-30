# `ep1-goldilocks`: CertiFRI's Goldilocks multiplication, full range

**Source.** CertiFRI `9ae7dc7dc778f5ccee8a85255fe33a09fa59da2b`
(`remediation/t4-certifri`), `CertiFriP3/Goldilocks.lean`: `order`,
`Goldilocks` (a `UInt64` with the proof that it is below `p`),
`sub_order_lt`, `ofUInt64`, `one`, `mulHigh`, `reduce128` and `mul`. They are
copied, not imported (IxCC may not import CertiFRI).

**Deviations.** The namespace is `Ep1Goldilocks` instead of `CertiFri.P3`. The
rest of the file (`add`, `sub`, `neg`, `inv`, the `FieldOps`/`TwoAdicOps`
instances, the two-adic generators) is left out.

**Wrapper.** `entry n` computes `7^n mod p` by `n` calls of `Goldilocks.mul`
and returns the XOR of the high and low 32-bit halves of its word, below
`2^32`, so the answer is never a large `Nat`. The words of the loop are below
`2^63` up to `n = 24`; from `n = 25` on, half of the products are at least
`2^63` (499,973 of the first 10^6). For two uniformly random elements, 97% of
products have some word (operand, intermediate or result) at least `2^63`.
`ep1-goldilocks-small` is the variant whose words all stay below `2^63`.

**Oracle.** The C twin `ep1_goldilocks.c` reduces each product with a 128-bit
remainder instead of `reduce128`, so it is an independent check of the
reduction. It agrees with the compiled Lean program at `n` = 0, 1, 2, 10,
20, 22–24, 30, 100, 1000, 10^5 and 10^8.

**On the certified route (2026-11-30, `fbecd6b15`).** Every `n ≥ 1` exits with
`natOverflow` (67) under `--rc off`, `on` and `auto`, although every word is
below `2^63` up to `n = 24`: the constant `p` in `ofUInt64`'s `x < p` overflows
(`natBlt v16 18446744069414584321` in the Cfg). `n = 0` runs because the
compiler folds `ofUInt64 1` and `ofUInt64 7`. `ep1-goldilocks-pfree` removes
the constant and then fails exactly from `n = 25`, the first product at least
`2^63`.
