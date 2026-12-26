import IxVM_A_Refinement.Binding.Glue
import IxVM_A_Refinement.Binding.UnitDefn

/-! # What the binding store covers

* `StoreCovered E₀ R'`: **the store after a group's admission agrees with the run's store and
  is closed under what its records name.** Its records are the run's records at the same
  addresses; its blobs are exactly the run's blobs; the block of every record, the record at
  every constant reference a record uses, and the projection records of every block's members
  and constructors are records of the store. `storeCovered_of_admits` derives it.

  The closure is under the references a record *uses* (`usedRefIdxs`: the entries of its
  reference table that an expression of the record names as a constant) and under literal
  blobs through the run's blobs. It is not under every entry of a record's reference table: an
  entry no expression names is not walked by a run, so nothing puts a record or a blob at it in
  the store.
-/

set_option linter.unusedVariables false

namespace IxVM.Refinement.Binding

open IxVM.Consistency
open IxVM.Refinement.Typing

/-- **The store `R'` agrees with the run's store `E₀` and is closed under what its records
name** (module docstring). -/
structure StoreCovered (E₀ R' : Ixon.Env) : Prop where
  /-- A record of the store is the run's record at its address. -/
  records : ∀ a c, recordOf R' a = some c → recordOf E₀ a = some c
  /-- The store's blobs are exactly the run's. -/
  blobs : ∀ x b, R'.blobs.get? x = some b ↔ E₀.blobs.get? x = some b
  /-- The block of a record is a record of the store. -/
  owner : ∀ a c, recordOf R' a = some c →
    (recordOf R' (Ix.Cert.ownerOf a c)).isSome = true
  /-- The record at every constant reference a record uses is a record of the store. -/
  usedRefs : ∀ a c, recordOf R' a = some c → ∀ i ∈ usedRefIdxs c, ∀ x, c.refs[i]? = some x →
    (recordOf R' x).isSome = true
  /-- The projection records of a block's members and constructors are records of the store. -/
  members : ∀ (B : _root_.Address) (c : Ixon.Constant) (ms : Array Ixon.MutConst),
    recordOf R' B = some c → c.info = .muts ms → ∀ (i : Nat) (m : Ixon.MutConst),
      ms[i]? = some m →
      recordOf R' (IxVM.V05.memberAddr B i m) = some (memberProjection B i m) ∧
      ∀ (ind : Ixon.Inductive), m = .indc ind → ∀ (j : Nat), j < ind.ctors.size →
        recordOf R' (IxVM.V05.ctorAddr B i j) = some (constructorProjection B i j)

/-- **The store after a group's admission is covered**, from the admission and its reading
clause. -/
theorem storeCovered_of_admits {ρ : BRun} {t : Ix.Kernel.RoleTable} {g : Nat}
    {R R' : Ixon.Env} (hadm : Admits ρ t g R R') (hrd : AdmitsReads ρ t R R') :
    StoreCovered ρ.E₀ R' where
  records := fun _ _ h => recordOf_of_loaded hadm.loaded h
  blobs := fun x b => ⟨hadm.loadedBlobs x b, hrd.blobs x b⟩
  owner := fun a c h => (hadm.usedClosed.1 a c h).1
  usedRefs := fun a c h => (hadm.usedClosed.1 a c h).2
  members := hadm.usedClosed.2

end IxVM.Refinement.Binding
