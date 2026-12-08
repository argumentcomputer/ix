import IxSpec.IxCK
import IxSpec.IxCC
import IxSpec.IxVM

/-!
# IxSpec

Three results, each building on the one before:

* `IxSpec.IxCK`: the proof checker IxCK is sound.
* `IxSpec.IxCC`: the compiler IxCC does not change what a program means.
* `IxSpec.IxVM`: the IxVM, which is IxCK as a program IxCC compiles, is sound
  and consistent.

Open `Tour.lean` first. It explains the system from the ground up, with
examples that run.
-/
