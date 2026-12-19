import IxCCTests.EvalCert.RecheckFibEval

/-! # The executable claim of the intermediate certificate in Lean's kernel (manual)

`exeInput` (the standalone executable `IxCC.Compile.executable` builds from
`Recheck.run`'s artifact on the committed fib artifact) against the native run's
executable, by `decide +kernel`. Kept out of `RecheckFibEval`: with the default
heartbeat limit the kernel times out (5 min, 50 GB); built by hand under a timeout
and a memory cap (`lake build IxCCTests.EvalCert.RecheckFibExeKernel`). -/

namespace IxCCTests.EvalCert.RecheckFibExeKernel

open IxCCTests.EvalCert.RecheckFib IxCCTests.Recheck.Kernel

set_option maxHeartbeats 0 in
theorem exeInput_eq_exeOutput : exeInput = exeOutput := by decide +kernel

end IxCCTests.EvalCert.RecheckFibExeKernel
