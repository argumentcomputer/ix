import IxCCTests.GuardRunner
import IxCCTests.ProdGuards
import IxCCTests.X86.Avx2Tests
import IxCCTests.X86.CodeSizeTests
import IxCCTests.X86.ColdSplitTests
import IxCCTests.X86.CtDoitTests
import IxCCTests.X86.CtTests
import IxCCTests.X86.Ix10IsaTests
import IxCCTests.X86.PerfW3Tests
import IxCCTests.Xv.AdxBmi2Tests
import IxCCTests.Xv.AllocSplitTests
import IxCCTests.Xv.CarryChainTests
import IxCCTests.Xv.LoopXmmTests
import IxCCTests.Xv.MulxTests
import IxCCTests.Xv.RegSimdMultiTests
import IxCCTests.Xv.RegSimdTests
import IxCCTests.Xv.RegSimdU64Tests
import IxCCTests.Xv.RegSimdU8Tests
import IxCCTests.Xv.StackTailTests
import IxCCTests.Xv.IsaTargetLiveTests
import IxCCTests.Xv.IsaVerifyTests
import IxCCTests.Sys.PanicTests
import IxCCTests.Lir.InlineStoreTests
import IxCCTests.Lir.Opt.Accept
import IxCCTests.Lir.Opt.StripMineTests
import IxCCTests.Lir.Opt.TrmcTests
import IxCCTests.Lir.Opt.WideningBceTests
import IxCCTests.Recheck.BinaryCertTests
import IxCCTests.Recheck.PerfContractTests
import IxCCTests.Recheck.SplitTests
import IxCCTests.Recheck.NatLibTests
import IxCCTests.Fir.UnitTests
import IxCCTests.Ring0.UpperHalfTests
import IxCCTests.Shape.FlatLayoutTests
import IxCCTests.Word.WordTests
import IxCCTests.IxMP.FastKernelsTests
import IxCCTests.IxMP.FieldTests
import IxCCTests.IxMP.FixedTests
import IxCCTests.IxMP.Frodo1344Tests
import IxCCTests.Cli.DefaultsTests
import IxCCTests.Src.GuessWiring
import IxCCTests.Own.Plain.ArityRaiseTests
import IxCCTests.Own.Plain.ArrLayoutRepairTests
import IxCCTests.Own.Plain.ArrayReuseTests
import IxCCTests.Own.Plain.CheckedRawTests
import IxCCTests.Own.Plain.ContractTests
import IxCCTests.Own.Plain.CopyGateTests
import IxCCTests.Own.Plain.ModeLoweringTests
import IxCCTests.Own.Plain.NatCellsOwnTests
import IxCCTests.Own.Plain.NatCtorFreeTests
import IxCCTests.Own.Plain.NatRawTests
import IxCCTests.Own.Plain.PlainTests
import IxCCTests.Own.Plain.SpaceBoundTests
import IxCCTests.Own.Plain.TailAssocTests
import IxCCTests.Own.Plain.UnboxReturnTests
import IxCCTests.Own.Plain.UniqTests

/-! # Compiled Native Runner for Migrated `#guard` & `#eval` Suites (`tests-guards`)

Executes all migrated production `#guard` checks (`ProdGuards`), `IxCCTests.Checks`
suites (41 modules including `AllocSplitTests` and `Lir.Opt.Accept.run`), and
`IxCCTests.Own.Plain.Suite` `#guard` modules (15 modules) natively, exiting non-zero
if any check fails or any suite runs zero checks. -/

def main : IO UInt32 := do
  let suites : List (String × IO (Nat × Nat)) := [
    ("ProdGuards", IxCCTests.ProdGuards.runChecks),
    ("X86.Avx2Tests", IxCCTests.X86.Avx2Tests.runChecks),
    ("X86.CodeSizeTests", IxCCTests.X86.CodeSizeTests.runChecks),
    ("X86.ColdSplitTests", IxCCTests.X86.ColdSplitTests.runChecks),
    ("X86.CtDoitTests", IxCCTests.X86.CtDoitTests.runChecks),
    ("X86.CtTests", IxCCTests.X86.CtTests.runChecks),
    ("X86.Ix10IsaTests", IxCCTests.X86.Ix10IsaTests.runChecks),
    ("X86.PerfW3Tests", IxCCTests.X86.PerfW3Tests.runChecks),
    ("Xv.AdxBmi2Tests", IxCCTests.Xv.AdxBmi2Tests.runChecks),
    ("Xv.AllocSplitTests", IxCCTests.Xv.AllocSplitTests.runChecks),
    ("Xv.CarryChainTests", IxCCTests.Xv.CarryChainTests.runChecks),
    ("Xv.LoopXmmTests", IxCCTests.Xv.LoopXmmTests.runChecks),
    ("Xv.MulxTests", IxCCTests.Xv.MulxTests.runChecks),
    ("Xv.RegSimdMultiTests", IxCCTests.Xv.RegSimdMultiTests.runChecks),
    ("Xv.RegSimdTests", IxCCTests.Xv.RegSimdTests.runChecks),
    ("Xv.RegSimdU64Tests", IxCCTests.Xv.RegSimdU64Tests.runChecks),
    ("Xv.RegSimdU8Tests", IxCCTests.Xv.RegSimdU8Tests.runChecks),
    ("Xv.StackTailTests", IxCCTests.Xv.StackTailTests.runChecks),
    ("Xv.IsaTargetLiveTests", IxCCTests.Xv.IsaTargetLiveTests.runChecks),
    ("Xv.IsaVerifyTests", IxCCTests.Xv.IsaVerifyTests.runChecks),
    ("Sys.PanicTests", IxCCTests.Sys.PanicTests.runChecks),
    ("Lir.InlineStoreTests", IxCCTests.Lir.InlineStoreTests.runChecks),
    ("Lir.Opt.Accept", IxCCTests.Lir.Opt.Accept.runChecks),
    ("Lir.Opt.StripMineTests", IxCCTests.Lir.Opt.StripMineTests.runChecks),
    ("Lir.Opt.TrmcTests", IxCCTests.Lir.Opt.TrmcTests.runChecks),
    ("Lir.Opt.WideningBceTests", IxCCTests.Lir.Opt.WideningBceTests.runChecks),
    ("Recheck.BinaryCertTests", IxCCTests.Recheck.BinaryCertTests.runChecks),
    ("Recheck.PerfContractTests", IxCCTests.Recheck.PerfContractTests.runChecks),
    ("Recheck.SplitTests", IxCCTests.Recheck.SplitTests.runChecks),
    ("Recheck.NatLibTests", IxCCTests.Recheck.NatLibTests.runChecks),
    ("Fir.UnitTests", IxCCTests.Fir.UnitTests.runChecks),
    ("Ring0.UpperHalfTests", IxCCTests.Ring0.UpperHalf.runChecks),
    ("Shape.FlatLayoutTests", IxCCTests.Shape.FlatLayoutTests.runChecks),
    ("Word.WordTests", IxCCTests.Word.WordTests.runChecks),
    ("IxMP.FastKernelsTests", IxCCTests.IxMP.FastKernelsTests.runChecks),
    ("IxMP.FieldTests", IxCCTests.IxMP.FieldTests.runChecks),
    ("IxMP.FixedTests", IxCCTests.IxMP.FixedTests.runChecks),
    ("IxMP.Frodo1344Tests", IxCCTests.IxMP.Frodo1344Tests.runChecks),
    ("Cli.DefaultsTests", IxCCTests.Cli.DefaultsTests.runChecks),
    ("Src.GuessWiring", IxCCTests.Src.GuessWiring.runChecks),
    ("Own.Plain.ArityRaiseTests", IxCCTests.Own.Plain.ArityRaiseTests.runChecks),
    ("Own.Plain.ArrLayoutRepairTests", IxCCTests.Own.Plain.ArrLayoutRepairTests.runChecks),
    ("Own.Plain.ArrayReuseTests", IxCCTests.Own.Plain.ArrayReuseTests.runChecks),
    ("Own.Plain.CheckedRawTests", IxCCTests.Own.Plain.CheckedRawTests.runChecks),
    ("Own.Plain.ContractTests", IxCCTests.Own.Plain.ContractTests.runChecks),
    ("Own.Plain.CopyGateTests", IxCCTests.Own.Plain.CopyGateTests.runChecks),
    ("Own.Plain.ModeLoweringTests", IxCCTests.Own.Plain.ModeLoweringTests.runChecks),
    ("Own.Plain.NatCellsOwnTests", IxCCTests.Own.Plain.NatCellsOwnTests.runChecks),
    ("Own.Plain.NatCtorFreeTests", IxCCTests.Own.Plain.NatCtorFreeTests.runChecks),
    ("Own.Plain.NatRawTests", IxCCTests.Own.Plain.NatRawTests.runChecks),
    ("Own.Plain.PlainTests", IxCCTests.Own.Plain.PlainTests.runChecks),
    ("Own.Plain.SpaceBoundTests", IxCCTests.Own.Plain.SpaceBoundTests.runChecks),
    ("Own.Plain.TailAssocTests", IxCCTests.Own.Plain.TailAssocTests.runChecks),
    ("Own.Plain.UnboxReturnTests", IxCCTests.Own.Plain.UnboxReturnTests.runChecks),
    ("Own.Plain.UniqTests", IxCCTests.Own.Plain.UniqTests.runChecks)
  ]
  let mut totalPassed := 0
  let mut totalFailed := 0
  let mut emptySuites : Array String := #[]
  for (name, run) in suites do
    let (passed, failed) ← run
    IO.println s!"[tests-guards] {name}: {passed} passed, {failed} failed"
    if passed + failed == 0 then
      emptySuites := emptySuites.push name
    totalPassed := totalPassed + passed
    totalFailed := totalFailed + failed
  if !emptySuites.isEmpty then
    IO.eprintln s!"[tests-guards] FAIL: empty suite(s): {", ".intercalate emptySuites.toList}"
    return 1
  if totalFailed > 0 then
    IO.eprintln s!"[tests-guards] FAIL: {totalFailed} failed, {totalPassed} passed"
    return 1
  IO.println s!"[tests-guards] PASS: {totalPassed} checks across {suites.length} suites"
  return 0
