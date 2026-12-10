import IxCCAiur.Compression.Refine.StarkVerifier.BatchPinPoint

/-! # Library leaves of `verify_batch` (`Refine.StarkVerifier.BatchLeafProofs`)

The leaves of `VerifyBatchLeaves` that are library functions, discharged by the library
refinements: `Lists::length` (`Refine.Pcs.length_spec`), `Lists::concat`
(`Refine.Pcs.concat_spec`), `Pcs::eg3_add` (`Refine.Pcs.eg3_add_refines`) and
`StarkVerifier::ext_is_zero` (`ext_is_zero_refines`). -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names

/-- `Lists::length` at the element type `t`. -/
theorem length_leaf (t : Generic.Ty) (fname : String)
    (hf : fname = (Instance.mk "Lists::length" [t]).symbol) :
    LengthLeaf fname (Aiur.Library.List.nodeEnumName t) := by
  intro α R xs v r h h' cs hl ob
  rw [hf] at ob
  obtain ⟨rfl, rfl⟩ := Refine.Pcs.length_spec (t := t) (R := R) ob hl
  exact ⟨rfl, rfl⟩

theorem lenHeaders_leaf :
    LengthLeaf «Lists::length<ProofDeserialize::ShardHeader>» headerNodeEnum :=
  length_leaf (namedT "ProofDeserialize::ShardHeader") _ (by decide +kernel)

theorem lenProofs_leaf : LengthLeaf «Lists::length<ProofDeserialize::Proof>» proofNodeEnum :=
  length_leaf (namedT "ProofDeserialize::Proof") _ (by decide +kernel)

theorem len3_leaf : LengthLeaf «Lists::length<[Field; 3]>» extNodeEnum :=
  length_leaf extT _ (by decide +kernel)

/-- `Lists::concat` of word lists. -/
theorem concatClaims_leaf : ConcatLeaf «Lists::concat<&Lists::Node<[Field; 8]>>» u64ListNodeEnum := by
  intro α R hR xs ys xv yv r h h' cs hx hy ob
  rw [show «Lists::concat<&Lists::Node<[Field; 8]>>» =
      (Instance.mk "Lists::concat" [.ptr (.named "Lists::Node" [.array .field 8])]).symbol by
    decide +kernel] at ob
  exact ⟨ob.heap_extends, Refine.Pcs.concat_spec hR ob hx hy⟩

/-- `Pcs::eg3_add` is `extAdd`. -/
theorem eg3Add_leaf : Eg3AddLeaf := by
  intro a b av bv r h h' cs ha hb ob
  obtain ⟨rfl, -⟩ := ha
  obtain ⟨rfl, -⟩ := hb
  obtain ⟨rfl, hr⟩ := Refine.Pcs.eg3_add_refines ob.erase
  exact ⟨Heap.Extends.refl _, hr⟩

/-- `StarkVerifier::ext_is_zero` is `extIsZero`. -/
theorem extIsZero_leaf : ExtIsZeroLeaf := fun he ob => ext_is_zero_refines he ob

end Refine.StarkVerifier
