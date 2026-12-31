import Ix.Cert.Aggr.V7ChildChain

/-! Axiom checks for recursive wrap observations. The heap controls run in
`Tests.Ix.FormalProdGuards`. -/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

/-- info: 'Ix.Cert.Aggr.V7Child.ObservedEntry.wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ObservedEntry.wrap

/-- info: 'Ix.Cert.Aggr.V7Child.WrapTrace.leafObservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WrapTrace.leafObservation

/-- info: 'Ix.Cert.Aggr.V7Child.WrapTrace.binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms WrapTrace.binding

/-- info: 'Ix.Cert.Aggr.V7Child.terminalBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminalBinding

end Ix.Cert.Aggr.V7Child
