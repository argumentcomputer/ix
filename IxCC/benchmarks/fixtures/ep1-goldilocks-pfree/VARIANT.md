# `ep1-goldilocks-pfree`: `ep1-goldilocks` without the constant `p` in `ofUInt64`

**Why.** On today's certified route, `UInt64.decLt`/`decLe` have no word
equation (`ix compile`'s `WordEquations`: "their reference bodies reduce to
`Nat`'s own"), so `x < 0xFFFFFFFF00000001` compiles to `natBlt x p` with the
`Nat` literal `p ≥ 2^63`, which raises `natOverflow` the first time it runs
(Cfg dump of `ep1-goldilocks`: `v17 := natBlt v16 18446744069414584321`).
`ep1-goldilocks` therefore fails at every `n ≥ 1`, whatever the data. This
variant removes the constant so that the data's own overflows can be seen.

**Source.** As `ep1-goldilocks` (CertiFRI `9ae7dc7`,
`CertiFriP3/Goldilocks.lean`), namespace `Ep1GoldilocksPfree`.

**Deviation.** `sub_order_lt` and `ofUInt64` are replaced. `x ≥ p` exactly when
`x + (2^32 - 1)` wraps (`¬ x ≤ x + EPS`), and the wrapped sum is then `x - p`:

```lean
if h : x ≤ x + EPS then ⟨x, lt_order_of_le_add h⟩ else ⟨x + EPS, add_lt_order_of_not_le h⟩
```

The two theorems are proved by `omega` from `UInt64.toNat_add` (standard axioms
only). The value of `ofUInt64` is CertiFRI's for every word, so the oracle,
the expected output and the twin (`../ep1-goldilocks/ep1_goldilocks.c`) are
`ep1-goldilocks`'s.
