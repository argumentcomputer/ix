# A benchmark closure whose root returns a pair

The anonymous Ixon v4 closure of the `entry` function of
[`benchmarks/fixtures/const_fold/ConstFold.lean`](../../../benchmarks/fixtures/const_fold/ConstFold.lean)
(`Nat → Nat × Nat`), with its unfolding equations. HOOK (a) types `Nat` and
enumeration roots only, so `compile` with no level flag certifies this root
`--replay-only` with a note, and `--grounded` / `--shape-only` refuse it
(`tests-exe`).

| File | SHA-256 |
| --- | --- |
| `const_fold.ixe` | `984b40a0cf66a39805648f1ca3a9cc064abdd9aeb817c9b5735eaac85edd5635` |
| `const_fold.equations.json` | `ad04f16673d66dccacfee943850065f4a958341b9bf1abf389f08e0ba47382b9` |

Producer: `ix compile --no-build --consts entry --equations --word-equations
--out const_fold.ixe --equations-out const_fold.equations.json
const_fold/ConstFold.lean` (source SHA-256
`6908c609f2d26b2a182d8191040868f631d0749e26b47f06f0035d3bb999bc91`, ix
`4.34.1|0.0.1`, repository `18fc329ad`).

`entry 15` is `(93011, 93011)` (`benchmarks/fixtures/const_fold/expected.txt`).
