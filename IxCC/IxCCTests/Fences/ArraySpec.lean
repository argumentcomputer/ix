import IxCC.Src.ArraySpec
import IxCC.Src.Table.Array
import IxCC.Shape.Src.Check
import IxCC.Ground.WordCheck

/-! Exact axiom fences for DR3/DR4 `Src.ArraySpec` & `Src.Table.Array`
conservativity specifications (`Array`, `ByteArray`, `String`). Every theorem
depends strictly on subsets of `[propext, Classical.choice, Quot.sound]`. -/

/-- info: 'IxCC.Src.ArraySpec.emptyWithCapacity_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.emptyWithCapacity_eq

/-- info: 'IxCC.Src.ArraySpec.size_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.size_eq

/-- info: 'IxCC.Src.ArraySpec.getInternal_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.getInternal_eq

/-- info: 'IxCC.Src.ArraySpec.set_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.set_eq

/-- info: 'IxCC.Src.ArraySpec.push_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.push_eq

/-- info: 'IxCC.Src.ArraySpec.pop_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.pop_eq

/-- info: 'IxCC.Src.ArraySpec.extract_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.extract_eq

/-- info: 'IxCC.Src.ArraySpec.copySlice_model_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.copySlice_model_eq

/-- info: 'IxCC.Src.ArraySpec.swap_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.swap_eq

/-- info: 'IxCC.Src.ByteArraySpec.size_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ByteArraySpec.size_eq

/-- info: 'IxCC.Src.ByteArraySpec.get_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ByteArraySpec.get_eq

/-- info: 'IxCC.Src.ByteArraySpec.set_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ByteArraySpec.set_eq

/-- info: 'IxCC.Src.ByteArraySpec.push_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ByteArraySpec.push_eq

/-- info: 'IxCC.Src.ByteArraySpec.copySlice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.ByteArraySpec.copySlice_eq

/-- info: 'IxCC.Src.ByteArraySpec.extract_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.ByteArraySpec.extract_eq

/-- info: 'IxCC.Src.ByteArraySpec.append_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.ByteArraySpec.append_eq

/-- info: 'IxCC.Src.StringSpec.utf8ByteSize_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.StringSpec.utf8ByteSize_eq

/-- info: 'IxCC.Src.StringSpec.toBytes_eq_toUTF8' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.StringSpec.toBytes_eq_toUTF8

/-- info: 'IxCC.Src.StringSpec.ofByteArray_toByteArray' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.StringSpec.ofByteArray_toByteArray

/-- info: 'IxCC.Src.StringSpec.fromUTF8?_toByteArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.StringSpec.fromUTF8?_toByteArray

/-- info: 'IxCC.Src.StringSpec.append_toBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.StringSpec.append_toBytes

/-- info: 'IxCC.Src.StringSpec.eq_iff_toBytes_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.StringSpec.eq_iff_toBytes_eq

/-- info: 'IxCC.Src.Table.checkArrayOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Table.checkArrayOp_sound

/-- info: 'IxCC.Src.Table.checkByteArrayOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Table.checkByteArrayOp_sound

/-- info: 'IxCC.Src.Table.checkStringOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Table.checkStringOp_sound

/-! DR3/DR4 wiring extensions (`mkEmpty`, `setIfInBounds`, `uget`, `uset`, `swapIfInBounds`). -/

/-- info: 'IxCC.Src.ArraySpec.mkEmpty_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.mkEmpty_eq

/-- info: 'IxCC.Src.ArraySpec.setIfInBounds_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.setIfInBounds_eq

/-- info: 'IxCC.Src.ArraySpec.uget_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.uget_eq

/-- info: 'IxCC.Src.ArraySpec.uset_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.uset_eq

/-- info: 'IxCC.Src.ArraySpec.swapIfInBounds_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ArraySpec.swapIfInBounds_eq

/-- info: 'IxCC.Src.ByteArraySpec.emptyWithCapacity_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ByteArraySpec.emptyWithCapacity_eq

/-- info: 'IxCC.Src.ByteArraySpec.empty_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ByteArraySpec.empty_eq

/-- info: 'IxCC.Src.ByteArraySpec.uget_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.ByteArraySpec.uget_eq

/-- info: 'IxCC.Src.ByteArraySpec.uset_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.ByteArraySpec.uset_eq

/-! ## The non-array certified levels' gates refuse array entries (array-entry review + E1)

Theorem-free array entries (`Table.Array.checkArrayPrim`) for operations other than `Array.mk`
mean a hand-written rule no theorem ties to the pinned Lean bodies, so only the uncertified level
admits them. Two gates keep `.array` entries off the standard non-array certified levels: the
standard shape check (`certOk`, HOOK (a)) has no rule for an `.array` entry, and the grounding's
word check (`wordB`, HOOK (b)) refuses a closure holding one. These two statements pin both
refusals, for every array entry, so a later widening of either gate cannot admit them silently
(`Array.mk`'s stored-equation refusal and `ArrayTheoremFree` on the array route are pinned in
`IxCCGrounding/Fence.lean`). -/

namespace IxCCTests.Fences.ArrayEntryGates

open IxCC.Src

/-- The shape check accepts no instance of a constant with an `.array` entry. -/
theorem shape_entryOk_array {p : Program} {cert c ls σ} {op : ArrayOp} {thm : CId}
    (h : p.table.resolveOf c = some (.array op thm)) :
    IxCC.SrcShape.entryOk p cert c ls σ = false := by
  simp [IxCC.SrcShape.entryOk, h]

/-- The grounding's word check refuses any closure `Sl` holding a constant with an `.array`
entry. -/
theorem wordB_array {p : Program} {env κ lpsOf} {Sl : List CId} {c : CId} (hc : c ∈ Sl)
    {op : ArrayOp} {thm : CId} (h : p.table.resolveOf c = some (.array op thm)) :
    IxCC.Grounding.wordB p env κ lpsOf Sl = false := by
  simp only [IxCC.Grounding.wordB, List.all_eq_false]
  exact ⟨c, hc, by simp [h]⟩

end IxCCTests.Fences.ArrayEntryGates

/-- info: 'IxCCTests.Fences.ArrayEntryGates.shape_entryOk_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.Fences.ArrayEntryGates.shape_entryOk_array

/-- info: 'IxCCTests.Fences.ArrayEntryGates.wordB_array' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCCTests.Fences.ArrayEntryGates.wordB_array
