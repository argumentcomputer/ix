import IxCCAiur.Translate.Slice.Hand
import IxCK.Kernel.Checker.EqFast

/-! # The vertical slice: the kernel's first-order level and `Nat`-list functions

One `ixcc_sat` per definition; each proves the definition and what it calls that is not yet
proved. The log lines give, per generated theorem, the generator's time, the time of a
`Meta.check` of the proof term, and the kernel's time. -/

ixcc_sat IxccSlice Ix.Kernel.levelIsZeroLitFO
ixcc_sat IxccSlice Ix.Kernel.levelIsOneLitFO
ixcc_sat IxccSlice Ix.Kernel.levelCombiningNonZeroFO
ixcc_sat IxccSlice Ix.Kernel.levelCombiningFO
ixcc_sat IxccSlice Ix.Kernel.boolEqFO
ixcc_sat IxccSlice Ix.Kernel.levelSubstGoFO
ixcc_sat IxccSlice Ix.Kernel.levelSubstFO
ixcc_sat IxccSlice Ix.Kernel.levelSubstListFO
ixcc_sat IxccSlice Ix.Kernel.levelSubstParamsFO
ixcc_sat IxccSlice Ix.Kernel.levelSimplifyFO
ixcc_sat IxccSlice Ix.Kernel.levelIsZeroFO
ixcc_sat IxccSlice Ix.Kernel.levelEqFO
ixcc_sat IxccSlice Ix.Kernel.levelListEqFO
ixcc_sat IxccSlice Ix.Kernel.levelAllParamsDefinedFO
ixcc_sat IxccSlice Ix.Kernel.levelListAllParamsDefinedFO
ixcc_sat IxccSlice Ix.Kernel.natListEqFO
ixcc_sat IxccSlice Ix.Kernel.natListContainsFO
ixcc_sat IxccSlice Ix.Kernel.natListSubsetFO
ixcc_sat IxccSlice Ix.Kernel.natListNodupFO
