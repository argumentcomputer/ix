import IxCCTests.EvalCert.FibCompile
import IxCCTests.Recheck.Kernel.Support

/-! # `compile` on fib by `decide +kernel` (manual measurement)

The whole pure compiler, applied to the fib closure's bytes, its `entry` root and
the default options, against the executable the native run returns. Built by
hand only (`lake build IxCCTests.EvalCert.KernelCompile`, under a timeout and a
memory cap): no library imports it. It does not finish today: the decoder walks
the closure's `ByteArray` by index (a `List` in the kernel, so each read walks the
prefix) and hashes every object with `Blake3.Pure`, and then inserts into a
`Std.HashMap`, whose bucket index is a `USize` of `System.Platform.numBits` bits,
which no kernel computes (`plans/NOTES.md` of the evaluation-certificate lane has
the measurements and the full list of what blocks `compile`). -/

namespace IxCCTests.EvalCert.KernelCompile

open IxCC IxCCTests.EvalCert.FibCompile IxCCTests.Recheck.Kernel

set_option maxRecDepth 1000000

example : (Compile.compile envBytes target {}).map (fun o => o.exe.data.toList) = .ok exe := by
  decide +kernel

end IxCCTests.EvalCert.KernelCompile
