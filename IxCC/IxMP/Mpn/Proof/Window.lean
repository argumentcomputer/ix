import IxMP.Spec.Limbs

/-!
# Window facts used by the kernel proofs (`IxMP.Mpn.Proof.Window`)

Small consequences of `IxMP.Spec.Limbs` about writing one limb and about the value bound of a window.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

/-- Writing a limb at `p` leaves every other limb unchanged. -/
theorem limbAt_set_ne (a : Array UInt64) (p : Nat) (v : UInt64) (hp : p < a.size) (j : Nat)
    (h : p ≠ j) : limbAt (a.set p v hp) j = limbAt a j := by
  rw [limbAt_set, ite_eq_right h]

/-- Writing a limb at `p` makes it read `v`. -/
theorem limbAt_set_self (a : Array UInt64) (p : Nat) (v : UInt64) (hp : p < a.size) :
    limbAt (a.set p v hp) p = v := by
  rw [limbAt_set, ite_eq_left rfl]

/-- Writing a limb outside a window leaves the window's value unchanged. -/
theorem natOfWindow_set_outside (a : Array UInt64) (p : Nat) (v : UInt64) (hp : p < a.size)
    (off len : Nat) (h : p < off ∨ off + len ≤ p) :
    natOfWindow (a.set p v hp) off len = natOfWindow a off len := by
  apply natOfWindow_congr
  intro i hi
  exact limbAt_set_ne a p v hp (off + i) (by omega)

/-- `o + (i + 1) = o + i + 1`, the form `natOfWindow_succ` produces. -/
theorem add_succ_eq (o i : Nat) : o + (i + 1) = o + i + 1 := (Nat.add_assoc o i 1).symm

end IxMP.Mpn
