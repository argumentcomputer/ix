import IxMP.Spec.Int
import IxMP.Int.Basic
import IxMP.Int.Ops
import IxMP.Int.Div
import IxMP.Int.Pow
import IxMP.Int.More
import IxMP.Int.Proof.Basic
import IxMP.Int.Proof.Ops
import IxMP.Int.Proof.Div
import IxMP.Int.Proof.Pow
import IxMP.Int.Proof.More

/-!
# `IxMP.Int`: the explicit arbitrary-precision integer (lane A)

`IxMP.Integer` is a sign and an `IxMP.Natural` magnitude; each operation is proved equal to Lean's `Int`
function on `toInt`. The operation table is `IxMP.Spec.Int`.
-/
