import IxVM_A_Refinement.Ordinary.Surface
import IxVM_A_Refinement.Ordinary.Authentication
import Ix.IxVM_A.Consistency.CircuitToSource

namespace IxVM_A.Ordinary
open Aiur (Heap)
open Aiur.Generic.SourceSemantics (Call)
open IxVM.Consistency

set_option autoImplicit false

/-- Every family in the verifier trace, including the family of a
recursor reached directly, passed the same positional reconstruction.
Every reverse lookup fed an ordinary hash-checked record load. -/
def OrdinaryFamilies (calls : List (Call F)) (_d : IxVM.Refinement.Digest) : Prop :=
  IxVM_A.program.functions.all ordinaryIO = true ∧
  (∀ rc block locator h,
    (⟨"KernelModeled::check_family", [rc, block, locator], h⟩ : Call F) ∈ calls →
    ∃ after, CheckedFamily rc block locator h after) ∧
  ∀ rc block h,
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ calls →
    ∃ locator mid after, Observed "KernelModeled::family_locator" [block] h locator mid ∧
      Authenticated calls locator mid ∧ CheckedFamily rc block locator mid after

theorem ordinaryFamilies_source : SourceSoundBounded OrdinaryFamilies := by
  intro d value heap calls run _
  exact ⟨ordinaryIO_checked, fun _ _ _ _ member => verified_family run member,
    fun _ _ _ member => authenticated_family run member⟩

theorem ordinaryFamilies_circuit : IxVM.Refinement.CircuitSound OrdinaryFamilies :=
  circuitSound_of_bounded circuitToSource ordinaryFamilies_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamilies_circuit [propext, Classical.choice, Quot.sound]
