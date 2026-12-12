import IxCC.Src.Admit
import IxCCTests.Recheck.Artifacts.Fib

/-! # Reduction probe for `Src.admit` (the relevant closure's walk)

`admit` on the program the certificate checker's front end makes of the committed fib
artifact (`Recheck.front` on `IxCCTests.Recheck.Artifacts.Fib`: the table, the annotation
installed, `Lazify`; the producer's `src`, on which `Recheck.produceSource` runs `admit`).
`AdmittedFib`'s probes cannot reach `admit` (they stop earlier, in IxCK's canonical decoder
on ingress's walk), so the walk is probed here on the committed program, as `AddrMapProbe`
does for the table's index. Before the rewrite the walk was a `while` loop over a
`Std.HashSet`, which neither Lean's kernel nor IxVM can evaluate. `pAdmitOk` is the IxVM
probe (`Eval(pAdmitOk, yes)`) and `KernelProbe`'s. Manual: compiled by `ix compile` for the
evaluation-certificate lane. -/

namespace IxCCTests.EvalCert.AdmitProbe

set_option autoImplicit false

open IxCC IxCC.Src IxCCTests.Recheck.Artifacts.Fib

/-- The closure `admit` computes: the constants reached (discovery order), the instances, and
the number of runtime terms; `none` if the front end or `admit` refuses. -/
noncomputable def closure : Option (List CId × List Inst × Nat) :=
  match Recheck.front cfg program cert with
  | .ok (src, _) =>
    match admit src with
    | .ok a => some (a.reached.toList, a.instances.toList, a.keys.size)
    | .error _ => none
  | .error _ => none

noncomputable def pAdmitOk : Bool := closure.isSome

def yes : Bool := true

end IxCCTests.EvalCert.AdmitProbe
