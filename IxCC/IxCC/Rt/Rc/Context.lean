import IxCC.Rt.Layout
import IxCC.Lir.Semantics

/-!
# Runtime RC context address helpers (`IxCC.Rt.Rc.Context`)

`bumpAddress` and `limitAddress`, separated from `IxCC.Rt.Rc.Proof.AllocBump` so
executable runtime helpers (`IxCC.Rt.PlaceNat`) do not import LIR/RC allocation
proof modules.
-/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Procs

open IxCC.Lir (Word dispWord)

def bumpAddress (context : Word) : Word := context + dispWord bumpOff
def limitAddress (context : Word) : Word := context + dispWord limitOff

end IxCC.Rt.Rc.Procs
