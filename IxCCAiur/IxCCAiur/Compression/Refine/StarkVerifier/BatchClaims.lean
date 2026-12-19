import IxCCAiur.Compression.Refine.StarkVerifier.BatchBasic
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier1
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier2
import Ix.Cert.MultiStarkSource.Obs.MStarkVerifier3

/-! # The claims of a batch (`Refine.StarkVerifier.BatchClaims`)

`StarkVerifier::batch_claims(headers)` concatenates the headers' claims in order: it is
`batchClaims`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.ProofDes (headersL)

/-- **`StarkVerifier::batch_claims(headers)`** is `batchClaims`, in an extension of the heap. -/
theorem batch_claims_refines
    (Lcat : ConcatLeaf MultiStarkSource.Aggregate.Obs.Names.«Lists::concat<&Lists::Node<[Field; 8]>>»
      u64ListNodeEnum) :
    ∀ (H : ShardHeaderList) {hv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepHeaders h H hv → ObsFn W "StarkVerifier::batch_claims" [hv] h r h' cs →
    Heap.Extends h h' ∧ RepU64ListList h' (batchClaims H) r := by
  intro H
  induction H with
  | nil =>
    intro hv r h h' cs hH ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::batch_claims».obs ob with
      ⟨-, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, ldH, -⟩
    · subst hr hh
      refine ⟨Heap.Extends.snoc _ _, ?_⟩
      show Aiur.Library.List.RepList u64ListNodeEnum RepU64List _ [] _
      rw [u64ListNodeEnum_eq]
      exact .nil (by simp)
    · rw [← headerNodeEnum_eq] at ldH
      obtain ⟨_, _, e, -⟩ := repList_cons hH ldH
      simp [headersL] at e
  | cons hd Hr ih =>
    intro hv r h h' cs hH ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::batch_claims».obs ob with
      ⟨ldH, -⟩ | ⟨xr, _, _, _, xcl, _, vrest, m1, _, ldH, eRec, eCat, -⟩
    · rw [← headerNodeEnum_eq] at ldH
      have := repList_nil hH ldH
      simp [headersL] at this
    · rw [← headerNodeEnum_eq] at ldH
      obtain ⟨hd', hds, e, hhd, hHr⟩ := repList_cons hH ldH
      simp only [headersL, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨_, _, _, kv, hmk, -, -, -, hcl⟩ := hhd
      simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hmk
      obtain ⟨-, -, -, rfl⟩ := hmk
      obtain ⟨x1, hrest⟩ := ih hHr eRec
      obtain ⟨x2, hcat⟩ := Lcat RepU64List repU64List_mono (repU64ListList_mono x1 hcl) hrest eCat
      refine ⟨x1.trans x2, ?_⟩
      show Aiur.Library.List.RepList u64ListNodeEnum RepU64List _ (batchClaims _).toL _
      rw [batchClaims, u64ListListAppend_toL]
      exact hcat

end Refine.StarkVerifier
