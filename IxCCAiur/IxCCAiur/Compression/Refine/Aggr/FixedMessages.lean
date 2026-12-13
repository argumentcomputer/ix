import IxCCAiur.Compression.Refine.Range.Preamble
import IxCCAiur.Compression.Refine.SysDes.Claims
import IxCCAiur.Compression.Refine.ProofDes.Leaves
import IxCCAiur.Compression.Refine.Rep.Names
import Ix.Cert.MultiStarkSource.Obs.MAggregation2

/-! # Batch message decoding for a range preamble -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedMessages

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStarkSource.Aggregate (W)
open MultiStark (F)
open StarkWire WireBridge Range

private theorem message {s : ByteList} {sp mv rest : SourceValue F} {h t : Heap F}
    {cs : List (Call F)} (hs : RepBytes h s sp)
    (ob : ObsFn W "Aggregation::aggr_read_message" [sp] h (.tuple [mv, rest]) t cs) :
    (readBatchMessageLax s).ok = 1 ∧ RepBatchMessage t (readBatchMessageLax s).val mv ∧
      RepBytes t (readBatchMessageLax s).rest rest := by
  obtain ⟨l, rfl, stream⟩ := hs
  obtain ⟨_, _, args, _, _, _, _, _, _, x, _, _, _, _, read, checked, _, word, lt, accepted,
    pair, rfl, _⟩ := MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_read_message».obs ob
  obtain ⟨_, b0, b1, b2, b3, b4, b5, b6, b7, l1, vs, l2, cv, q, rfl, top, parsed, eq, repr, tail⟩ :=
    SysDes.read_one_claim_obs stream read
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at pair eq
  obtain ⟨rfl, rfl⟩ := pair
  obtain ⟨rfl, rfl⟩ := eq
  have ext := checked.heap_extends
  obtain ⟨rfl, ok, _, same, valid, remain⟩ :=
    ProofDeserialize.read_u64_refines (s := ofBytes l2)
      ⟨l2, rfl, SysDes.stream_mono ext tail⟩ word.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨rfl, bound⟩ := ProofDes.gl_lt_p_word valid lt
  simp [readBatchMessageLax, show Range.readCountLax = SysDes.readCountLax from rfl,
    SysDes.readCountLax_of_bytes top, parsed, ok, (bound accepted).2]
  exact ⟨⟨_, rfl, repU64List_mono ext repr, valid⟩, remain⟩

/-- Each observed step consumes exactly the argument and multiplicity bytes
of one canonical message, leaving the residual stream in the final heap. -/
theorem result {s : ByteList} {sp mv rest : SourceValue F} {h t : Heap F}
    {cs : List (Call F)} {n : Nat} (hs : RepBytes h s sp) (hn : Canon n)
    (ob : ObsFn W "Aggregation::aggr_read_messages_n" [sp, natV n] h (.tuple [mv, rest]) t cs) :
    (readBatchMessageVecNLax s n).ok = 1 ∧
      RepBatchMessageList t (readBatchMessageVecNLax s n).val mv ∧
      RepBytes t (readBatchMessageVecNLax s n).rest rest := by
  induction n generalizing h t s sp mv rest cs with
  | zero =>
    cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_read_messages_n».obs ob with
    | other => contradiction
    | n0 m _ pair eq finish _ =>
      subst eq finish
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at pair
      obtain ⟨rfl, rfl⟩ := pair
      rw [readBatchMessageVecNLax]
      refine ⟨rfl, ?_, RepBytes.mono (Heap.Extends.snoc _ _) hs⟩
      unfold RepBatchMessageList
      rw [messageNodeEnum_eq]
      exact SysDes.repList_nil_snoc _ _ h
  | succ n ih =>
    cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_read_messages_n».obs ob with
    | n0 _ zero => exact (SysDes.natV_succ_ne_zero hn zero).elim
    | other _ _ _ _ _ _ _ _ _ _ _ step sub recCall pair eq finish _ =>
      subst eq finish
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at pair
      obtain ⟨rfl, rfl⟩ := pair
      obtain rfl := SysDes.natV_sub_one sub
      obtain ⟨good, hd, tail⟩ := message hs step
      obtain ⟨ok, tl, remain⟩ := ih tail (Nat.lt_of_succ_lt hn) recCall
      simp only [readBatchMessageVecNLax, good, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
      refine ⟨ok, ?_, RepBytes.mono (Heap.Extends.snoc _ _) remain⟩
      unfold RepBatchMessageList at tl ⊢
      rw [messageNodeEnum_eq] at tl ⊢
      exact SysDes.repList_cons_snoc repBatchMessage_mono
        (repBatchMessage_mono recCall.heap_extends hd) tl

/-- info: 'Refine.Aggr.FixedMessages.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedMessages
