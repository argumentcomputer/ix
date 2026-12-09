# Array benchmark closures with unfolding equations

The anonymous Ixon v4 closure of the `entry` function of
[`benchmarks/fixtures/array-qsort/ArrayQsort.lean`](../../../benchmarks/fixtures/array-qsort/ArrayQsort.lean)
(`Nat → Nat`, `Array Nat` internally), with its unfolding equations. It is the
array program of the certified executable route's tests (`tests-exe`): it is
refused by the scalar shape check (`SrcShape.certOk`) and accepted by the
trap-allowing one (`SrcShape.certOkT`).

| File | SHA-256 |
| --- | --- |
| `array-qsort.ixe` | `d0921da6f2a816cad41af0307d043386bcafa25815cdefecc4d64af6f2766b0c` |
| `array-qsort.equations.json` | `ac817d8fcfb7a8127d265792fc72cc24aca8c8d9b8230674a1634be427dd8430` |

Producer: `ix compile --no-build --consts entry --equations --word-equations
--out array-qsort.ixe --equations-out array-qsort.equations.json
array-qsort/ArrayQsort.lean` (source SHA-256
`28f713ba820fb348f68ed9cba96657d0e3a5f43f200bbe99afd96c1214e741f9`, ix
`4.34.1|0.0.1`, repository `18fc329ad`).

`entry 1000` is `1000413603308` (`benchmarks/fixtures/array-qsort/expected.txt`).
