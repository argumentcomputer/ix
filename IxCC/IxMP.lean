import IxMP.Spec
import IxMP.Word
import IxMP.Bridge
import IxMP.Mpn
import IxMP.Nat
import IxMP.Algs
import IxMP.Int

/-!
# IxMP, the certified numeric library

* `IxMP.Spec`: what things mean (limb readings, the operation table, result checks, limb
  arithmetic); imports nothing beyond `Init`.
* `IxMP.Word`: the 64-bit limb primitives, with bodies that run on the certified route.
* `IxMP.Mpn`, `IxMP.Nat`: the kernel layer and the operations (lane M).
* `IxMP.Algs`: subquadratic multiplication, Karatsuba in one work buffer (lane A).
* `IxMP.Int`: the explicit integer, a sign and a `Natural` magnitude (lane A).
* `IxMP.Bridge`: the existing limb readings of the compiler and its libraries equal IxMP's.

Every IxMP theorem is fenced in `IxCCTests.Fences.IxMP*`, within the three standard axioms.
Lanes add their top modules to the imports above.
-/
