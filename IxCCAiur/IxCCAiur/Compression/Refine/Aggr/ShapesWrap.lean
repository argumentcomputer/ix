import IxCCAiur.Compression.Refine.Aggr.ShapesRead

/-! # Shapes 0 and 1

The first theorem keeps the historical packed-key contract.
`aggr_wrap64_child` gives the exact current pointer-key execution.

## `Aggregation::aggr_wrap` against `AggregatePure.verifyShapeWrap`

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

/-- Historical packed-key arguments of a shape's child check for the allowed parameters `ap`, the allowed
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

open Refine.Aggr.B2M16 (AllowedParams64 RepAddr64)

/-- The current wrap dispatch uses both key pointers unchanged. It checks
all eight fields of the child result and leaves the child heap intact. -/
theorem aggr_wrap64_child {kind : Nat} {ap : AllowedParams64} {allowed out : Digest32Words}
    {v a r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hv : RepAddr64 h ap.ixvmVkAddr v) (ha : RepAddr64 h ap.selfVkAddr a)
    (ob : ObsFn W "Aggregation::aggr_wrap"
      [natV kind, v, a, natV ap.verifyIdx, natV ap.aggrIdx, digestWV allowed, digestWV out]
      h r h' cs) :
    r = .tuple [] ∧ RepAddr64 h' ap.ixvmVkAddr v ∧ RepAddr64 h' ap.selfVkAddr a ∧
    ∃ child calls,
      ObsFn W "Aggregation::aggr_child_check_env_digest"
        [natV kind, .field 0, v, a, natV ap.verifyIdx, natV ap.aggrIdx, digestWV allowed]
        h child h' calls ∧
      ∀ i : Fin 8, projectValue child i = projectValue (digestWV out) i := by
  obtain ⟨child, m, calls, _, evc, eva, -⟩ := «Aggregation::aggr_wrap».obs ob
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    p0, q0, e0, p1, q1, e1, p2, q2, e2, p3, q3, e3, p4, q4, e4, p5, q5, e5,
    p6, q6, e6, p7, q7, e7, rfl, rfl, rfl⟩ := «Aggregation::aggr_assert_digest».obs eva
  refine ⟨rfl, hv.mono evc.heap_extends, ha.mono evc.heap_extends, child, calls, evc, ?_⟩
  intro i
  fin_cases i
  · exact p0.trans ((congrArg Except.ok e0).trans q0.symm)
  · exact p1.trans ((congrArg Except.ok e1).trans q1.symm)
  · exact p2.trans ((congrArg Except.ok e2).trans q2.symm)
  · exact p3.trans ((congrArg Except.ok e3).trans q3.symm)
  · exact p4.trans ((congrArg Except.ok e4).trans q4.symm)
  · exact p5.trans ((congrArg Except.ok e5).trans q5.symm)
  · exact p6.trans ((congrArg Except.ok e6).trans q6.symm)
  · exact p7.trans ((congrArg Except.ok e7).trans q7.symm)

end Refine.Aggregation
