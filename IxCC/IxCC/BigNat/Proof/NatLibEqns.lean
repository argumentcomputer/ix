import IxCC.BigNat.Proof.NatEntry

/-! # The canonical entry equations of the `Nat` library (`IxCC.BigNat.Proof.NatLibEqns`)

One theorem per slow `Nat` primitive (`Rt.NatCells.natPrims`), stating that the library entry
is the primitive, in the exact form the stored-statement check compares term for term:

* `natAdd` … `natShr`: `∀ a b : Nat, @Eq Nat (c a b) (P a b)`, with `P` the role-bound
  `Nat.add` … `Nat.shiftRight`;
* `natPred`: `∀ a : Nat, @Eq Nat (c a) (Nat.pred a)`;
* `natBeq`, `natBle`: `∀ a b : Nat, @Eq Bool (c a b) (P a b)`;
* `natBlt`: `∀ a b : Nat, @Eq Bool (c a b) (Nat.ble (Nat.succ a) b)`, the meaning of
  `Lam.Prim.natBlt` (`decide (a < b)`) unfolded to role-bound constants.

Each is a restatement of the matching `NatEntry.*_eq`. The theorems are level-monomorphic and
depend only on the standard axioms. Their proofs are part of a closure that carries the
library, and the kernel re-checks them whenever such a closure is admitted.
-/

set_option autoImplicit false

namespace IxCC.BigNat.NatEntry

theorem add_eqn : ∀ a b : Nat, @Eq Nat (add a b) (Nat.add a b) :=
  fun a b => add_eq a b

theorem sub_eqn : ∀ a b : Nat, @Eq Nat (sub a b) (Nat.sub a b) :=
  fun a b => sub_eq a b

theorem mul_eqn : ∀ a b : Nat, @Eq Nat (mul a b) (Nat.mul a b) :=
  fun a b => mul_eq a b

theorem div_eqn : ∀ a b : Nat, @Eq Nat (div a b) (Nat.div a b) :=
  fun a b => div_eq a b

theorem mod_eqn : ∀ a b : Nat, @Eq Nat (mod a b) (Nat.mod a b) :=
  fun a b => mod_eq a b

theorem pow_eqn : ∀ a b : Nat, @Eq Nat (pow a b) (Nat.pow a b) :=
  fun a b => pow_eq a b

theorem gcd_eqn : ∀ a b : Nat, @Eq Nat (gcd a b) (Nat.gcd a b) :=
  fun a b => gcd_eq a b

theorem land_eqn : ∀ a b : Nat, @Eq Nat (land a b) (Nat.land a b) :=
  fun a b => land_eq a b

theorem lor_eqn : ∀ a b : Nat, @Eq Nat (lor a b) (Nat.lor a b) :=
  fun a b => lor_eq a b

theorem xor_eqn : ∀ a b : Nat, @Eq Nat (xor a b) (Nat.xor a b) :=
  fun a b => xor_eq a b

theorem shiftLeft_eqn : ∀ a b : Nat, @Eq Nat (shiftLeft a b) (Nat.shiftLeft a b) :=
  fun a b => shiftLeft_eq a b

theorem shiftRight_eqn : ∀ a b : Nat, @Eq Nat (shiftRight a b) (Nat.shiftRight a b) :=
  fun a b => shiftRight_eq a b

theorem pred_eqn : ∀ a : Nat, @Eq Nat (pred a) (Nat.pred a) :=
  fun a => (pred_eq a).trans (Nat.pred_eq_sub_one).symm

theorem beq_eqn : ∀ a b : Nat, @Eq Bool (beq a b) (Nat.beq a b) :=
  fun a b => (beq_eq a b).trans
    (Bool.eq_iff_iff.mpr (beq_iff_eq.trans (Nat.beq_eq).symm.to_iff))

theorem ble_eqn : ∀ a b : Nat, @Eq Bool (ble a b) (Nat.ble a b) :=
  fun a b => (ble_eq a b).trans
    (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (Nat.ble_eq).symm.to_iff))

theorem blt_eqn : ∀ a b : Nat, @Eq Bool (blt a b) (Nat.ble (Nat.succ a) b) :=
  fun a b => (blt_eq a b).trans
    (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (Nat.ble_eq).symm.to_iff))

end IxCC.BigNat.NatEntry
