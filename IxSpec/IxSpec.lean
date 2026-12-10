import IxSpec.IxCK
import IxSpec.Aiur
import IxSpec.IxCC
import IxSpec.IxVM

/-!
# IxSpec

Four results, each building on the ones before:

* `IxSpec.IxCK`: the proof checker IxCK is sound.
* `IxSpec.Aiur`: the circuit compiler Aiur is sound.
* `IxSpec.IxCC`: the compiler IxCC → Aiur does not change what a program means.
* `IxSpec.IxVM`: the IxVM, which is IxCK as a program IxCC compiles, is sound
  and consistent.

Open `Tour.lean` first. It explains the system from the ground up, with
examples that run.
-/
