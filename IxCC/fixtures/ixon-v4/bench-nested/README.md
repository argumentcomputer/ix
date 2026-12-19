# Nested wrapper and array roots

The anonymous Ixon v4 closure of `entry` in [`src/NestedRoots.lean`](src/NestedRoots.lean), with
its unfolding equations. Its roots nest one-field wrappers and arrays:

| root | result |
| --- | --- |
| `NestedRoots.bytes` | `ByteArray` |
| `NestedRoots.wrapped` | `Wrapped` (one field, a `ByteArray`): a wrapper of a wrapper |
| `NestedRoots.arrBytes` | `Array ByteArray`: a wrapper as an array element |
| `NestedRoots.nats` | `Array Nat` |
| `NestedRoots.nested` | `Array (Array Nat)` |
| `NestedRoots.pairs` | `Pairs` (one field, an `Array (Nat × Nat)`): a wrapper of an array of pairs |
| `NestedRoots.withArr` | `WithArr` (fields `Array Nat` and `Nat`) |

| File | SHA-256 |
| --- | --- |
| `nested-roots.ixe` | `015dbeca5ee444742a0182fe253261df9c052d4be00200306875786e76c46408` |
| `nested-roots.equations.json` | `24e06d3b3b09bffdbfe469f0c489b58f23a34d451864a975f41f93f36962afbe` |
| `src/NestedRoots.lean` | `c92b117e8aa97299253389acbee2506d8b2eb3975b3186433f05be30943fbbbb` |

Producer, run in `src/`: `ix compile --no-build --consts entry --equations --word-equations
--out ../nested-roots.ixe --equations-out ../nested-roots.equations.json NestedRoots.lean`, ix
`4.34.1|0.0.1` (binary SHA-256
`2c9974908a03ad6e7fc82763b1f8a3ad6ae2ba567d322a0711a3bb455e920cfe`, the binary that produced
`../bench-arrays`), Lean 4.34.1; 2950 constants, 42 unfolding theorems, 0 failures.
