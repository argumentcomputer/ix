import Ix.IxVM.ClaimSeeds
import IxCCAiur.IxVM.ClaimVerify
import IxCK.Kernel.Audit.Axioms

/-! # Alignment of implicit role edges with the compiled checker -/

namespace IxVM.ClaimHarness

open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify

theorem rolePrerequisites_eq (r : Ix.Kernel.Role) :
    rolePrerequisites r = roleImplicitRoles r := by
  cases r <;> rfl

/-- A role found by the checker contributes exactly the planner's list,
    resolved against the checker's own role table. -/
theorem implicitDepsForConst_eq (rt : WRoleTable) (addr : DigestWords)
    (natLit strLit : Bool) (r : Ix.Kernel.Role) (lookup : lookupRoleByAddr rt addr = some r) :
    implicitDepsForConst rt addr natLit strLit =
      listAppendDigestWords (lookupRoleListAddrs rt (litImplicitRoles natLit strLit))
        (lookupRoleListAddrs rt (rolePrerequisites r)) := by
  simp only [implicitDepsForConst, lookup, rolePrerequisites_eq]

/-- Cycle filtering of literal edges never removes a resolved role prerequisite. -/
theorem roleEdge_mem_walkEdgesWithLits (idx : LitRoleIndex) (addr dep : Address)
    (c : Ixon.Constant) (edge : dep ∈ idx.roleEdges.getD addr #[]) :
    dep ∈ walkEdgesWithLits addr c idx := by
  have mem : dep ∈ implicitEdges addr c idx := Array.mem_append.mpr (.inl edge)
  unfold walkEdgesWithLits
  dsimp only
  split
  · rename_i h
    rw [Array.isEmpty_iff.mp h] at mem
    simp at mem
  · exact Array.mem_append.mpr (.inr mem)

#guard_kernel_axioms rolePrerequisites_eq [propext]
#guard_kernel_axioms implicitDepsForConst_eq [propext]
#guard_kernel_axioms roleEdge_mem_walkEdgesWithLits [propext, Quot.sound, Classical.choice]

end IxVM.ClaimHarness
