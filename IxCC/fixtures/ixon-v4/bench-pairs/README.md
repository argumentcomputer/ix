# A benchmark closure whose root returns a pair

The named Ixon v5 closure of the `entry` function of
[`benchmarks/fixtures/const_fold/ConstFold.lean`](../../../benchmarks/fixtures/const_fold/ConstFold.lean)
(`Nat → Nat × Nat`), with its unfolding equations. HOOK (a) types `Nat` and
enumeration roots only, so `compile` with no level flag certifies this root
`--replay-only` with a note, and `--grounded` / `--shape-only` refuse it
(`tests-exe`).

The table below includes the [version 5 binding](../README.md#role-bound-closures).
The producer details describe the original declaration records.

| File | SHA-256 |
| --- | --- |
| `const_fold.ixe` | `6f558f12cdda28a4a9416da33126af664cef2e4e7d951e08975a07b394ebc7f5` |
| `const_fold.equations.json` | `ad04f16673d66dccacfee943850065f4a958341b9bf1abf389f08e0ba47382b9` |

Producer: `ix compile --no-build --consts entry --equations --word-equations
--out const_fold.ixe --equations-out const_fold.equations.json
const_fold/ConstFold.lean` (source SHA-256
`6908c609f2d26b2a182d8191040868f631d0749e26b47f06f0035d3bb999bc91`, ix
`4.34.1|0.0.1`, repository `18fc329ad`).

`entry 15` is `(93011, 93011)` (`benchmarks/fixtures/const_fold/expected.txt`).
