import IxCCAiur.Compression.Refine.Aggr.ShapesRead

/-! # Shapes 0 and 1: `Aggregation::aggr_wrap` against `AggregatePure.verifyShapeWrap`

`aggr_wrap(kind, …, out)` runs one child check `aggr_child_check_env_digest(kind, 0, …)` and
asserts that the child's claim digest is the output claim digest. The child check is the
vertical slice's leaf (`Refine.Aggr`): its statement is taken here as the hypothesis
`ChildDigestLeaf`, which says that every derivation of the child check returns the packed digest
of the mirror's `verifyChildDigestWithFloor` on the decoded child witness, and that the mirror
accepts. Under it, every derivation of `aggr_wrap` is an accepting run of `verifyShapeWrap`. -/

set_option autoImplicit false

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs

/-- The deployed arguments of a shape's child check for the allowed parameters `ap`, the allowed
digest and the child slot `key`. -/
def childArgs (kind key : Nat) (ap : AllowedParams) (allowed : Digest32Words) :
    List (SourceValue F) :=
  [natV kind, natV key, digestWV ap.ixvmVkDigest, digestWV ap.selfVkDigest, natV ap.verifyIdx,
    natV ap.aggrIdx, digestWV allowed]

/-- **The child-check leaf** for one call: every derivation of
`aggr_child_check_env_digest(kind, key, …)` from `h` returns the packed digest of an accepting
`verifyChildDigestWithFloor 1 kind ap allowed w`, whose words are canonical. -/
def ChildDigestLeaf (kind key : Nat) (ap : AllowedParams) (allowed : Digest32Words)
    (w : ChildProofWitness) (h : Heap F) : Prop :=
  ∀ {r : SourceValue F} {h1 : Heap F} {cs : List (Call F)},
    ObsFn W "Aggregation::aggr_child_check_env_digest" (childArgs kind key ap allowed) h r h1 cs →
      (verifyChildDigestWithFloor 1 kind ap allowed w).ok = 1 ∧
      r = digestWV (verifyChildDigestWithFloor 1 kind ap allowed w).digest ∧
      DigestCanon (verifyChildDigestWithFloor 1 kind ap allowed w).digest

/-- **Shapes 0 and 1.** Every derivation of `aggr_wrap(kind, …, out)` on represented allowed
parameters and a canonical output digest is an accepting run of the mirror's `verifyShapeWrap`
on any step witness whose first child satisfies the child-check leaf. -/
theorem aggr_wrap_refines {kind : Nat} {ap : AllowedParams} {allowed out : Digest32Words}
    {w : AggrStepWitness} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hout : DigestCanon out) (leaf : ChildDigestLeaf kind 0 ap allowed w.child0 h)
    (ob : ObsFn W "Aggregation::aggr_wrap"
      [natV kind, digestWV ap.ixvmVkDigest, digestWV ap.selfVkDigest, natV ap.verifyIdx,
        natV ap.aggrIdx, digestWV allowed, digestWV out] h r h' cs) :
    verifyShapeWrap 1 kind ap allowed out w = 1 := by
  obtain ⟨v, m, cs0, cs1, evc, eva, -⟩ := «Aggregation::aggr_wrap».obs ob
  have e : childArgs kind 0 ap allowed = [natV kind, .field 0, digestWV ap.ixvmVkDigest,
      digestWV ap.selfVkDigest, natV ap.verifyIdx, natV ap.aggrIdx, digestWV allowed] := by
    simp [childArgs]
  obtain ⟨hok, rfl, hcan⟩ := leaf (by rw [e]; exact evc)
  obtain ⟨heq, -, -, -, -⟩ := assert_digest_refines hcan hout eva
  simp [verifyShapeWrap, hok, heq]

end Refine.Aggregation
