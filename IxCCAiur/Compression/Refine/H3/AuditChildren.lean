import IxCCAiur.Compression.Refine.H3.Children

/-! # Audit of the children by kind of an `ix_aggr` execution (`Refine.H3.Children`)

Axiom pins and full-statement locks for the decoder of the children by kind, the relation of the
calls to the children, the named refinement hypothesis `AggrExecH2` and its relation to
`Refine.Aggr.ix_aggr_children_accepted`. -/

set_option autoImplicit false

namespace Refine.H3.AuditChildren

/-- info: 'Refine.H3.skeleton_aggrChildrenDec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.H3.skeleton_aggrChildrenDec
/-- info: 'Refine.H3.checkChild_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.H3.checkChild_cases
/-- info: 'Refine.H3.uniform_of_checkChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.H3.uniform_of_checkChild
/-- info: 'Refine.H3.aggrExecH2_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Refine.H3.aggrExecH2_uniform

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 100000000
set_option pp.funBinderTypes true
set_option pp.fieldNotation false

/-- info: structure Refine.H3.AggrExecH2 (R : Aggr.RepIface) : Prop
number of parameters: 1
fields:
  Refine.H3.AggrExecH2.children_accepted : ∀ {args : List (Aiur.SourceValue MultiStark.F)}
      {r : Aiur.SourceValue MultiStark.F} {h : Aiur.Heap MultiStark.F}
      {cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)},
      Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "MultiStark::ix_aggr" args [] r h cs →
        FieldArgsBounded cs callBound →
          ∃ (blob : List UInt8),
            List.length blob = 80 ∧
              List.head? args = some (Aggr.wordsV (Aggr.keyDigest blob)) ∧
                ∀ i < List.length (Ix.Cert.Aggr.RecursionIx.childChecks cs),
                  WireBridge.AggrChildren.AggrChildAccepted (Aggr.allowedV blob) (Aggr.allowedA blob)
                    (checkChild R cs i)
constructor:
  Refine.H3.AggrExecH2.mk {R : Aggr.RepIface}
    (children_accepted :
      ∀ {args : List (Aiur.SourceValue MultiStark.F)} {r : Aiur.SourceValue MultiStark.F} {h : Aiur.Heap MultiStark.F}
        {cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)},
        Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "MultiStark::ix_aggr" args [] r h cs →
          FieldArgsBounded cs callBound →
            ∃ (blob : List UInt8),
              List.length blob = 80 ∧
                List.head? args = some (Aggr.wordsV (Aggr.keyDigest blob)) ∧
                  ∀ i < List.length (Ix.Cert.Aggr.RecursionIx.childChecks cs),
                    WireBridge.AggrChildren.AggrChildAccepted (Aggr.allowedV blob) (Aggr.allowedA blob)
                      (checkChild R cs i)) :
    AggrExecH2 R -/
#guard_msgs (whitespace := lax) in
#print Refine.H3.AggrExecH2
/-- info: def Refine.H3.aggrChildrenDec : Aggr.RepIface →
  List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List WireBridge.AggrChildren.AggrChild :=
fun (R : Aggr.RepIface) (cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)) =>
  List.map (checkChild R cs) (List.range (List.length (Ix.Cert.Aggr.RecursionIx.childChecks cs))) ++
    List.map (rangeAt cs) (positions rangeRootName cs) -/
#guard_msgs (whitespace := lax) in
#print Refine.H3.aggrChildrenDec
/-- info: def Refine.H3.execChildrenDec : Aggr.RepIface →
  StarkWire.Digest32Words →
    StarkWire.Digest32Words →
      List (Aiur.Generic.SourceSemantics.Call MultiStark.F) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun (R : Aggr.RepIface) (dV dA : StarkWire.Digest32Words) (cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F))
    (ns : List Ix.Cert.Aggr.Recursion.ByteNode) =>
  ∃ (acs : List WireBridge.AggrChildren.AggrChild),
    List.map WireBridge.AggrChildren.AggrChild.skeleton acs = aggrChildrenDec R cs ∧
      ns = List.map WireBridge.AggrChildren.AggrChild.node acs ∧
        ∀ c ∈ acs, WireBridge.AggrChildren.AggrChildAccepted dV dA c -/
#guard_msgs (whitespace := lax) in
#print Refine.H3.execChildrenDec
/-- info: @aggrExecH2_uniform : ∀ {R : Aggr.RepIface},
  AggrExecH2 R →
    ∀ {args : List (Aiur.SourceValue MultiStark.F)} {r : Aiur.SourceValue MultiStark.F} {h : Aiur.Heap MultiStark.F}
      {cs : List (Aiur.Generic.SourceSemantics.Call MultiStark.F)},
      Aiur.Generic.SourceSemantics.ObsFn MultiStarkSource.Aggregate.W "MultiStark::ix_aggr" args [] r h cs →
        FieldArgsBounded cs callBound →
          ∃ (blob : List UInt8),
            List.length blob = 80 ∧
              List.head? args = some (Aggr.wordsV (Aggr.keyDigest blob)) ∧
                ∀ i < List.length (Ix.Cert.Aggr.RecursionIx.childChecks cs),
                  IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit (Aggr.allowedV blob) (Aggr.allowedA blob)
                      (Aggr.childDec R cs i) ∨
                    Aggr.ExternalCheck cs i ∧ Aggr.CoreAccepted (Aggr.childDec R cs i) -/
#guard_msgs (whitespace := lax) in
#check @Refine.H3.aggrExecH2_uniform

end Refine.H3.AuditChildren

