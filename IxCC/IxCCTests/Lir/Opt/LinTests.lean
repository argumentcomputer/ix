import IxCC.Lir.Opt.Check

/-!
# Tests of the difference-bound decision procedure (`linCond`)

`linCond` decides chains through constant offsets (`hi - 1 <u sz` from `lo <u hi`, `hi <u sz`;
`j + 3 <u m` from `j + 7 <u m`) and refuses the wrong ones (`hi + 1 <u sz`, `j + 8 <u m`, a
wrapping offset); `condFromFactsEx` reaches it. `normFacts` folds a `test` its range facts decide.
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

-- `normFacts` decides a `test` from a range fact: `65 ≤u p` false bounds `p >>> 1` by 32, so
-- `p >>> 1 >u 63` is false; with `200 ≤u p` false the bound is 99 and the test stays.

private def notUle (k : Word) (x : Nat) : PFact :=
  { cond := .ule, width := .w64, lhs := .imm k, rhs := .reg x, result := false }

private def shrTest : SymExpr :=
  .test .ugt .w64 (.bin .shr .w64 (.reg 0) (.imm 1)) (.imm 63)

#guard shrTest.normFacts [notUle 65 0] == .imm 0
#guard shrTest.normFacts [notUle 200 0] != .imm 0 && shrTest.normFacts [notUle 200 0] != .imm 1

-- The folded test makes `(t ||| (p >>> 1 >u 63)) &&& 1` equivalent to `t &&& 1` under the bound,
-- and only under it.

private def orTest : SymExpr :=
  .bin .and .w64 (.bin .or .w64 (.test .ne .w64 (.reg 1) (.imm 2)) shrTest) (.imm 1)

private def plain : SymExpr := .bin .and .w64 (.test .ne .w64 (.reg 1) (.imm 2)) (.imm 1)

#guard exprEquivFacts [notUle 65 0] orTest.norm plain.norm
#guard !exprEquivFacts [notUle 200 0] orTest.norm plain.norm

-- `exprEquivPinned`: with `1 ≤u x` false the facts pin `x` to `0`; `normFacts` folds the masked
-- side to `1` but keeps `(x <<< 1) + 1`, so only the pinned comparison relates the two tagged
-- values. Without the fact, or against a different value, they stay apart.

private def tagged (e : SymExpr) : SymExpr :=
  (SymExpr.bin .add .w64 (.bin .shl .w64 e (.imm 1)) (.imm 1)).norm

private def maskedTag : SymExpr := tagged (.bin .and .w64 (.reg 0) (.imm 0xffffffff))

#guard !exprEquivFactsEx [notUle 1 0] maskedTag (tagged (.reg 0))
#guard exprEquivPinned [notUle 1 0] maskedTag (tagged (.reg 0))
#guard !exprEquivPinned [] maskedTag (tagged (.reg 0))
#guard !exprEquivPinned [notUle 2 0] maskedTag (tagged (.bin .add .w64 (.reg 0) (.imm 1)))
#guard !exprEquivPinned [notUle 1 0] maskedTag (tagged (.reg 1))

end IxCCTests.Lir.Opt.LinTests
