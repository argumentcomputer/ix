import IxCC.Src.Table.Build
import IxCCTests.Recheck.Artifacts.Fib

/-! # Reduction probe for `Src.Table.addrIndex` over `Src.AddrMap`

The producer's address index of the committed fib program (`IxCCTests.Recheck.Artifacts.Fib`),
read back at every constant: `indexIn` is `true` exactly when every constant's address maps to
that constant. Before the rewrite the index was a `Std.HashMap`, which neither Lean's kernel nor
IxVM can evaluate (`VmProbes.hashMapIn` is refused); `Eval(indexIn, yes)` is the IxVM probe and the
example below Lean's. Manual: compiled by `ix compile` for the evaluation-certificate lane. -/

namespace IxCCTests.EvalCert.AddrMapProbe

set_option autoImplicit false

open IxCC IxCC.Src IxCCTests.Recheck.Artifacts.Fib

noncomputable def indexIn : Bool :=
  let idx := Table.addrIndex program
  (List.range program.size).all fun c => idx.get? (program.addr c) == some c

def yes : Bool := true

example : indexIn = true := by decide +kernel

end IxCCTests.EvalCert.AddrMapProbe
