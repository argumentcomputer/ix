import IxCC.Lir.Opt.Check

/-!
# Tests of the difference-bound decision procedure (`linCond`)

`linCond` decides chains through constant offsets (`hi - 1 <u sz` from `lo <u hi`, `hi <u sz`;
`j + 3 <u m` from `j + 7 <u m`) and refuses the wrong ones (`hi + 1 <u sz`, `j + 8 <u m`, a
wrapping offset); `condFromFactsEx` reaches it.
-/

namespace IxCCTests.Lir.Opt.LinTests

open IxCC IxCC.Lir IxCC.Lir.Opt

private def ult (a b : SymExpr) : PFact := { cond := .ult, width := .w64, lhs := a, rhs := b, result := true }

private def r (x : Nat) : SymExpr := .reg x

private def addK (x : Nat) (k : Word) : SymExpr :=
  (SymExpr.bin .add .w64 (.reg x) (.imm k)).norm

-- `hi - 1 <u sz` from `lo <u hi` and `hi <u sz`
#guard linCond [ult (r 0) (r 1), ult (r 1) (r 2)] .ult (addK 1 0xffffffffffffffff) (r 2) == some true
-- `lo <u sz` through `hi` (two facts)
#guard linCond [ult (r 0) (r 1), ult (r 1) (r 2)] .ult (r 0) (r 2) == some true
-- `j + 3 <u m` from `j + 7 <u m` once `j` is bounded (no wrap), and its negation decided false
#guard linCond [ult (r 0) (.imm 0x400000000000000), ult (addK 0 7) (r 1)] .ult (addK 0 3) (r 1) == some true
#guard linCond [ult (r 0) (.imm 0x400000000000000), ult (addK 0 7) (r 1)] .uge (addK 0 3) (r 1) == some false
-- refused without the bound: `j + 7` may have wrapped while `j + 3` did not
#guard linCond [ult (addK 0 7) (r 1)] .ult (addK 0 3) (r 1) == none
-- refused: `hi + 1 <u sz` does not follow from `hi <u sz`
#guard linCond [ult (r 0) (r 1), ult (r 1) (r 2)] .ult (addK 1 1) (r 2) == none
-- refused: `j + 8 <u m` from `j + 7 <u m`
#guard linCond [ult (r 0) (.imm 0x400000000000000), ult (addK 0 7) (r 1)] .ult (addK 0 8) (r 1) == none
-- refused: `hi - 1` may wrap when nothing bounds `hi` below
#guard linCond [ult (r 1) (r 2)] .ult (addK 1 0xffffffffffffffff) (r 2) == none
-- the validator's entry point reaches the walk
#guard condFromFactsEx [ult (r 0) (r 1), ult (r 1) (r 2)] .ult .w64 (addK 1 0xffffffffffffffff) (r 2) == some true

end IxCCTests.Lir.Opt.LinTests
