# Array benchmark closures with unfolding equations

Named Ixon v5 closures of the `entry` functions of two array benchmarks, with their
unfolding equations:

- [`benchmarks/fixtures/array-qsort/ArrayQsort.lean`](../../../benchmarks/fixtures/array-qsort/ArrayQsort.lean)
  (`entry : Nat → Nat`, `Array Nat` internally). It is the array program of the certified
  executable route's tests (`tests-exe`): it is refused by the scalar shape check
  (`SrcShape.certOk`) and accepted by the trap-allowing one (`SrcShape.certOkT`). Its
  `ArrayQsortBench.mkArray : Nat → Array UInt32` is the array-of-words root of the same tests.
- [`benchmarks/fixtures/blake3/Blake3.lean`](../../../benchmarks/fixtures/blake3/Blake3.lean)
  (`entry : Nat → ByteArray`). `Blake3Bench.mkInput : Nat → ByteArray` is the `ByteArray` root
  of `tests-exe`; `Blake3Bench.sched0 : Array Nat` is an `Array` root whose closure accepts no
  array primitive.

The table below includes the [version 5 binding](../README.md#role-bound-closures).
The producer details describe the original declaration records.

| File | SHA-256 |
| --- | --- |
| `array-qsort.ixe` | `8d400d0ddccccb539fca3feb2044c61462f46e184a214da1b48c3217315a7fbc` |
| `array-qsort.equations.json` | `ac817d8fcfb7a8127d265792fc72cc24aca8c8d9b8230674a1634be427dd8430` |
| `blake3.ixe` | `f7ca465b29e510fc1af39a89ea7b742c29c8dac5d1611deb8309ccba545d5710` |
| `blake3.equations.json` | `c56809c270e989eb59789e19215ff9643997c7bcdeb0cb92a4ead6526dd262ae` |

Producer (both): `ix compile --no-build --consts entry --equations --word-equations
--out X.ixe --equations-out X.equations.json SRC`, ix `4.34.1|0.0.1` (ix binary SHA-256
`2c9974908a03ad6e7fc82763b1f8a3ad6ae2ba567d322a0711a3bb455e920cfe`), repository `18fc329ad`.
Source SHA-256: `array-qsort/ArrayQsort.lean`
`28f713ba820fb348f68ed9cba96657d0e3a5f43f200bbe99afd96c1214e741f9`, `blake3/Blake3.lean`
`5fd4c999b5e1bc1950d77d819b0b6a9cc614fa7f17b613eb0e78f1f20fa7d0bd`. The blake3 files are copies
of the frozen peer-benchmark closures (`bench-peers-closures/2`), not regenerated.

`entry 1000` is `1000413603308` for array-qsort (`benchmarks/fixtures/array-qsort/expected.txt`).
