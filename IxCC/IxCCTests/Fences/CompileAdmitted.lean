import IxCC.Compile.Admitted

/-! Exact axiom fences for the compiler with the kernel taken out (`IxCC.Compile.Admitted`):
`compileAdmitted` equals `compile` given the decoding and the kernel's acceptance, and what
`checkAdmitted` computed. The certified-route theorem over it is fenced with the target
statements (`IxCCCorrect/Fence.lean`). -/

/-- info: 'IxCC.Compile.ok_bind' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Compile.ok_bind

/-- info: 'IxCC.Compile.error_bind' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Compile.error_bind

/-- info: 'IxCC.Compile.pure_eq_ok' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Compile.pure_eq_ok

/-- info: 'IxCC.Compile.mapError_ok_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Compile.mapError_ok_eq

/-- info: 'IxCC.Compile.mapError_error_eq' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Compile.mapError_error_eq

/-- info: 'IxCC.Compile.ingressRoots_eq_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Compile.ingressRoots_eq_admitted

/-- info: 'IxCC.Compile.ingressAs_eq_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Compile.ingressAs_eq_admitted

/-- info: 'IxCC.Compile.ingress_eq_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Compile.ingress_eq_admitted

/-- info: 'IxCC.Compile.check_eq_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Compile.check_eq_admitted

/-- info: 'IxCC.Compile.compile_eq_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Compile.compile_eq_admitted

/-- info: 'IxCC.Compile.compileAdmitted_of_compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Compile.compileAdmitted_of_compile

/-- info: 'IxCC.Compile.compile_of_compileAdmitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Compile.compile_of_compileAdmitted

/-- info: 'IxCC.Compile.checkAdmitted_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Compile.checkAdmitted_sound
