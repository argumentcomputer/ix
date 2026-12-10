import IxCCAiur.Compression.Refine.Transcript.Absorb

/-! # Small transcript helpers against the mirror (`Refine.StarkVerifier`)

* `rev_onto_refines`: `StarkVerifier::rev_onto(l, acc)` is the mirror's `byteListRevOnto`.
* `opt_commit_cap_refines`: `StarkVerifier::opt_commit_cap(commit)` is the mirror's
  `optCommitCap`: the fixed-trace cap, or a fresh empty cap. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open WireBridge (ofBytes)

/-- **`StarkVerifier::rev_onto(l, acc)`** is the mirror's `byteListRevOnto`. -/
theorem rev_onto_refines {xs acc : ByteList} {lp ap r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hl : RepBytes h xs lp) (ha : RepBytes h acc ap)
    (ob : ObsFn W "StarkVerifier::rev_onto" [lp, ap] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (byteListRevOnto xs acc) r := by
  obtain ⟨l, rfl, s⟩ := hl
  obtain ⟨a, rfl, sa⟩ := ha
  obtain ⟨ext, s'⟩ := MultiStarkSource.Aggregate.Sample.rev_onto_obs l s sa ob
  exact ⟨ext, _, Refine.Transcript.revOnto_ofBytes l a, s'⟩

/-- **`StarkVerifier::opt_commit_cap(commit)`** is the mirror's `optCommitCap`. -/
theorem opt_commit_cap_refines {oc : OptCommit} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ho : RepOptCommit h oc v)
    (ob : ObsFn W "StarkVerifier::opt_commit_cap" [v] h r h' cs) :
    Heap.Extends h h' ∧ RepDigestList h' (optCommitCap oc) r := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::opt_commit_cap».obs ob with
    ⟨hv, hr, hh, -⟩ | ⟨xc, hne, hv, hr, hh, -⟩
  · subst hv hr hh
    cases oc with
    | noCommit =>
      rw [capNode_eq]
      refine ⟨Heap.Extends.snoc _ _, ?_⟩
      show Aiur.Library.List.RepList digNodeEnum RepDigestP _ [] _
      exact .nil (by simp)
    | someCommit c =>
      obtain ⟨cv, hcv, -⟩ := ho
      simp at hcv
  · subst hv hr hh
    cases oc with
    | noCommit => exact absurd ho (hne [] rfl)
    | someCommit c =>
      obtain ⟨cv, hcv, hc⟩ := ho
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hcv
      subst hcv
      exact ⟨Heap.Extends.refl _, hc⟩

end Refine.StarkVerifier
