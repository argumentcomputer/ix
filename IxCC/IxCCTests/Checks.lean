import IxCCTests.X86.Avx2Tests
import IxCCTests.X86.CodeSizeTests
import IxCCTests.X86.ColdSplitTests
import IxCCTests.X86.CtDoitTests
import IxCCTests.X86.CtTests
import IxCCTests.X86.Ix10IsaTests
import IxCCTests.X86.PerfW3Tests
import IxCCTests.X86.ReferenceModelTests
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
import IxCCTests.Sys.NetTests
import IxCCTests.Sys.PanicTests
import IxCCTests.Sys.SessionTests
import IxCCTests.Sys.ThreadCliTests
import IxCCTests.Sys.ThreadTests
import IxCCTests.Lir.InlineStoreTests
import IxCCTests.Lir.Opt.Accept
import IxCCTests.Lir.Opt.StripMineTests
import IxCCTests.Lir.Opt.TrmcTests
import IxCCTests.Lir.Opt.WideningBceTests
import IxCCTests.Recheck.BinaryCertTests
import IxCCTests.Recheck.PerfContractTests
import IxCCTests.Recheck.SplitTests
import IxCCTests.EvalCert.RecheckFibEval
import IxCCTests.EvalCert.RecheckFibCheck
import IxCCTests.Lam.KernelK1
import IxCCTests.Fir.UnitTests
import IxCCTests.Rt.BigNat.LowerRepBigTests
import IxCCTests.Ring0.UpperHalfTests
import IxCCTests.Shape.FlatLayoutTests
import IxCCTests.Word.WordTests
import IxCCTests.IxMP.FastKernelsTests
import IxCCTests.IxMP.FieldTests
import IxCCTests.IxMP.FixedTests
import IxCCTests.IxMP.Frodo1344Tests
import IxCCTests.Cli.DefaultsTests
import IxCCTests.Src.GuessWiring

/-! Elaboration-time test collection: the `#guard`, `example` and `decide +kernel`
checks of the subsystem test modules that no executable imports, so building this
module runs them. Built explicitly as its own target (`lake build IxCCTests.Checks`);
the production library and the proof aggregate (`IxCCTests.Proofs`) do not import it.
`IxCCTests.X86.ReferenceModelTests` reads `docs/x86-reference-model.json` from the
package root, where Lake runs Lean. The ownership checker tests under
`IxCCTests.Own.Plain` are built by `IxCCTests.Own.Plain.Suite` (through the proof
aggregate), not here.

Left out, and built by hand only: the kernel-recheck samples beyond `IxCCTests.Recheck.Kernel`
(`IxCCTests.Recheck.KernelSlow`, `IxCCTests.Corpus.KernelSample`), the IxVM measurement
probes under `IxCCTests.EvalCert` (`KernelCompile` does not finish; `RecheckFibExeKernel`
runs without a heartbeat limit), and the roots of manual executables. -/
