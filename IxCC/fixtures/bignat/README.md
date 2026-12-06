# Frozen BigNat Grounding Fixture (`fixtures/bignat/`)

Frozen Ixon v5 closure of pure-Lean `IxCC.BigNat` + `IxCC.BigNat.Entry` plus
its Layer-1 specification theorems and `Array`/`List`/`LimbOps` grounding
seeds (`IxCC/BigNat/Bootstrap.lean`), verified by `IxCCTests/Grounding/BigNat.lean`
(`lake exe tests-grounding`).

- `bignat-ground.ixe`: anonymous Ixon v5 closure compiled from `IxCC/BigNat/Bootstrap.lean`
  via `ix compile --no-build --consts <92 seeds> --equations --word-equations`
  (5,020 constants, 111 unfolding equations, 0 failures, 0 ungrounded).
- `bignat-ground.raw.equations.json`: `ix/compile-equations/2` sidecar plus the 7
  `array` (`Array.{emptyWithCapacity,size,push,pop,setIfInBounds,getD,set}`) and
  5 `limb` (`IxCC.BigNat.{clz64,mulWide64,divWide64,addCarry64,subBorrow64}`)
  theorem entries.
- `bignat-ground.equations.json`: address-resolved `ixcc/k1-equations/1` sidecar
  generated from `bignat-ground.ixe` + `bignat-ground.raw.equations.json` via
  `lake exe tests-grounding gen-bignat`.
