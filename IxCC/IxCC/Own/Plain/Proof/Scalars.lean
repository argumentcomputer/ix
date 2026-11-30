import IxCC.Own.Plain.Proof.Values
import IxCC.Own.Plain.Check
import IxCC.Own.Plain.Proof.Actions
import IxCC.Own.Plain.Proof.Unfold

/-! An immediate added to the roots changes no balance. (The earlier scratch lemmas relating a
primitive's result to `Own.primResult` read every argument as a literal; on the reference-counted
route a scalar primitive is `Own.Plain.evalPrim`, whose contract is `evalPrim_sound`,
`Proof/Owned/Rhs.lean`.) -/

set_option autoImplicit false

namespace IxCC.Own.Plain

open Rc
open IxCC.Sem (Result)

theorem balance_immediate {H : Heap} {external : Nat → Nat}
    {roots : List RVal} {v : RVal}
    (hb : Balance H external roots) (hv : ∀ l, v ≠ .loc l) :
    Balance H external (v :: roots) := by
  intro l
  simpa [refsIn, hv l] using hb l

end IxCC.Own.Plain
