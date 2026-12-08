import IxCCAiur.Compression.Refine.Transcript.Sample
import IxCCAiur.Compression.Refine.StarkVerifier.BatchRep
import Ix.Cert.MultiStarkSource.Obs.MTranscript

/-! # The pinned values of the batch transcript (`Refine.Transcript`)

`Transcript::pins_onto(pinned, tail)` is `Pcs::round_onto`: the claimed values at `z₀`, as
extension elements in the order shard, active circuit, column. Its refinement is stated over the
refinement of `Pcs::round_onto` (`RoundOntoLeaf`, the shape of the PCS area's lemma). -/

set_option autoImplicit false

namespace Refine.Transcript

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine.StarkVerifier (RepRound)

/-- `Pcs::round_onto(round, tail)` is the mirror's `roundOnto`. -/
def RoundOntoLeaf : Prop :=
  ∀ {round : OpenedRound} {tail : ByteList} {vr vt r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepRound h round vr → RepBytes h tail vt →
    ObsFn W "Pcs::round_onto" [vr, vt] h r h' cs → FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ RepBytes h' (roundOnto round tail) r

/-- **`Transcript::pins_onto(pinned, tail)`** is the mirror's `roundOnto`. -/
theorem pins_onto_refines (L : RoundOntoLeaf) {round : OpenedRound} {tail : ByteList}
    {vr vt r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hr : RepRound h round vr) (ht : RepBytes h tail vt)
    (ob : ObsFn W "Transcript::pins_onto" [vr, vt] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ RepBytes h' (roundOnto round tail) r := by
  obtain ⟨cs1, ev, hcs⟩ := MultiStarkSource.Aggregate.Obs.«Transcript::pins_onto».obs ob
  subst hcs
  exact L hr ht ev (hb.mono fun c hc => List.mem_cons_of_mem _ hc)

end Refine.Transcript
