import LSpec
import IxCCAiurTests.Groth16X86Tests
import IxCCAiurTests.PairingPureTests
import IxCCAiurTests.CompressWrapPureTests
import IxCCAiurTests.KzgTests
import IxCCAiurTests.StarkAndAggrTests
import IxCCAiurTests.LowerAndIntrinsicsTests
import IxCCAiurTests.IxVMGuardsTests
import IxCCAiurTests.CompilerPassTests
import IxCCAiurTests.BackendGuardsTests
import IxCCAiurTests.PlonkVerifierTests
import IxCCAiurTests.ExamplesTests
import IxCCAiurTests.DriverAndBuildGuardsTests

/-! # Compiled `ixcc-aiur-tests` LSpec Executable

Runs all migrated `IxCCAiur`, `IxCCAiurCompression`, and `IxCCAiurExamples`
regression checks natively via LSpec. -/

def main (args : List String) : IO UInt32 :=
  LSpec.lspecMain (LSpec.describe "IxCCAiur" (LSpec.parallel do
    IxCCAiurTests.Groth16X86Tests.suite
    IxCCAiurTests.PairingPureTests.suite
    IxCCAiurTests.CompressWrapPureTests.suite
    IxCCAiurTests.KzgTests.suite
    IxCCAiurTests.StarkAndAggrTests.suite
    IxCCAiurTests.LowerAndIntrinsicsTests.suite
    IxCCAiurTests.IxVMGuardsTests.suite
    IxCCAiurTests.CompilerPassTests.suite
    IxCCAiurTests.BackendGuardsTests.suite
    IxCCAiurTests.PlonkVerifierTests.suite
    IxCCAiurTests.ExamplesTests.suite
    IxCCAiurTests.DriverAndBuildGuardsTests.suite)) args
