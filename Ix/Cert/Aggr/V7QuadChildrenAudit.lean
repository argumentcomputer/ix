import Ix.Cert.Aggr.V7QuadChildren

/-! Axiom checks for ordered v7 quad inputs. The slot order and duplicate
cases run in `Tests.Ix.FormalProdGuards`. -/

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child

/-- info: 'Ix.Cert.Aggr.V7Child.quadDispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadDispatch

/-- info: 'Ix.Cert.Aggr.V7Child.quadSlotRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadSlotRows

/-- info: 'Ix.Cert.Aggr.V7Child.quadInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadInputs

/-- info: 'Ix.Cert.Aggr.V7Child.quadChildrenBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadChildrenBinding

/-- info: 'Ix.Cert.Aggr.V7Child.verifiedQuadChildren' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedQuadChildren

end Ix.Cert.Aggr.V7Child
