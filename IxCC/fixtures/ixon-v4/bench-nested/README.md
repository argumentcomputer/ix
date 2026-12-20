# Nested wrapper and array roots

The named Ixon v5 closure of `entry` in [`src/NestedRoots.lean`](src/NestedRoots.lean), with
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

The table below includes the [version 5 binding](../README.md#role-bound-closures).
The producer details describe the original declaration records.

| File | SHA-256 |
| --- | --- |
| `nested-roots.ixe` | `7af20dafd9b263ec2c24ce23966beb62fa0a844695e44cba900ba6f791138f70` |
| `nested-roots.equations.json` | `24e06d3b3b09bffdbfe469f0c489b58f23a34d451864a975f41f93f36962afbe` |
| `src/NestedRoots.lean` | `c92b117e8aa97299253389acbee2506d8b2eb3975b3186433f05be30943fbbbb` |

Producer, run in `src/`: `ix compile --no-build --consts entry --equations --word-equations
--out ../nested-roots.ixe --equations-out ../nested-roots.equations.json NestedRoots.lean`, ix
`4.34.1|0.0.1` (binary SHA-256
`2c9974908a03ad6e7fc82763b1f8a3ad6ae2ba567d322a0711a3bb455e920cfe`, the binary that produced
`../bench-arrays`), Lean 4.34.1; 2950 constants, 42 unfolding theorems, 0 failures.
