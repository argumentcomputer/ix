import IxVM_A_Refinement.Ordinary.ElimGate
import IxVM_A_Refinement.Ordinary.RecordGate

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (ixAddr)

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 100000

private theorem matchFirst {calls : List (Call F)} {a : ByteAddr} {block : SV}
    {source : Ixon.Constant} {members : Array Ixon.MutConst} {first : Ixon.Inductive}
    {env : Ixon.Env} (store : LoadedReads.RunStore calls env)
    (record : recordOf env (ixAddr a) = some source) (shape : source.info = .muts members)
    (atZero : members[0]? = some (.indc first)) (rows : CheckedOriginals calls a block) :
    ∃ clean np nl, CheckedOriginal calls a clean block np nl source members 0 first := by
  obtain ⟨input, c, ms, clean, np, nl, hash, key, decode, info, _, _, _, every⟩ := rows
  have same := store.record_eq (store.recordOf_eq_recordAt _ ▸ record) hash key decode
  subst c
  have sameMembers := Ixon.ConstantInfo.muts.inj (info.symm.trans shape)
  subst ms
  exact ⟨clean, np, nl, every 0 first atZero⟩

private theorem offsetEq {calls : List (Call F)} {first : Ixon.Inductive}
    {rs : Array Ixon.MutConst} {x y : SV} {d d' : Nat}
    (large : 1 < rs.size) (only : ∀ m ∈ rs.toList, ∃ r, m = .recr r)
    (firstPins : RecursorsPinned calls x d first rs)
    (secondPins : RecursorsPinned calls y d' first rs) : d = d' := by
  have lt : 0 < rs.size := by omega
  obtain ⟨r, eq⟩ := only rs[0] (Array.mem_toList_iff.mpr (Array.getElem_mem lt))
  have zero := Array.getElem?_eq_getElem lt
  rw [eq] at zero
  have left := (firstPins.1 0 r zero).2.2.2.2.1
  have right := (secondPins.1 0 r zero).2.2.2.2.1
  exact Nat.add_left_cancel (left.symm.trans right)

/-- Evaluate the host elimination test on the actual declared members
of the selected pair of ordinary records, regardless of which other
locator responses the run may also contain. -/
theorem WireGateAt.large {calls : List (Call F)} {t : Ix.Kernel.RoleTable} {env : Ixon.Env}
    {a b : ByteAddr} {block locator flat : SV} {h mid : Heap F} {delta : Nat}
    {source c : Ixon.Constant} {members rs : Array Ixon.MutConst} {first : Ixon.Inductive}
    (gate : WireGateAt calls block h a b locator mid)
    (ht : t.check = .ok ()) (store : LoadedReads.RunStore calls env) (bounded : Bounded calls)
    (checked : CheckedOriginals calls a block)
    (owner : recordOf env (ixAddr a) = some source) (info : source.info = .muts members)
    (firstAt : members[0]? = some (.indc first))
    (recAt : recordOf env (ixAddr b) = some c) (shape : c.info = .muts rs)
    (pins : RecursorsPinned calls flat delta first rs) :
    LargeOK t (fun x => env.blobs.get? x) a source members first delta rs.size := by
  obtain ⟨_, src, ms, head, _, _, record, entries, _, _, _, _,
    _, hash, key, parsed, table, zero, _, elimRead, _, _, hashed, loc, decode, recShape, many,
    only, bit, _, _, _, _, verified, _⟩ := gate
  have same := store.record_eq (store.recordOf_eq_recordAt _ ▸ owner) hash key parsed
  subst src
  have sameMembers := Ixon.ConstantInfo.muts.inj (table.symm.trans info)
  subst ms
  have sameFirst := Ixon.MutConst.indc.inj (Option.some.inj (zero.symm.trans firstAt))
  subst head
  have sameRecord := store.record_eq (store.recordOf_eq_recordAt _ ▸ recAt) hashed loc decode
  subst record
  have sameRows := Ixon.ConstantInfo.muts.inj (recShape.symm.trans shape)
  subst entries
  have equal := offsetEq many only verified pins
  rw [equal] at elimRead bit
  obtain ⟨_, _, _, covered⟩ := matchFirst store owner info firstAt checked
  exact elimination ht store.blobs bounded many bit covered elimRead

end IxVM_A.Ordinary
