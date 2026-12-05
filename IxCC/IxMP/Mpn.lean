import IxMP.Mpn.Add
import IxMP.Mpn.Sub
import IxMP.Mpn.Cmp
import IxMP.Mpn.Mul
import IxMP.Mpn.Row
import IxMP.Mpn.Proof.Add
import IxMP.Mpn.Proof.Sub
import IxMP.Mpn.Proof.Cmp
import IxMP.Mpn.Proof.Mul
import IxMP.Mpn.Proof.Row
import IxMP.Mpn.Proof.WordCarry

/-!
# IxMP's kernel layer (`IxMP.Mpn`)

Loops over windows `(array, offset, length)` of `Array UInt64` with carries in and out, each proved by
a windowed value equation against `IxMP.Spec.natOfWindow` (`IxMP.Mpn.Proof.*`):
`addN`, `addNIn` (with `incLoop`), `subN`, `subNIn` (with `decLoop`), `cmpN`, `mul1`, `addMul1`,
`subMul1`, and the schoolbook rows `mulRow`, `addMulRow`.
-/
