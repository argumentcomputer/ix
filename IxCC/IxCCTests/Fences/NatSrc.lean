import IxCC.Nat.Rep
import IxCC.Src.Proof.ArrayFire
import IxCC.Src.Relevance.Proof.P1.Arr
import IxCC.Lam.Erase.Proof.ArrHead

/-! Required axiom fences for bignat lane `nat-src`: the representation primitives of
arbitrary-precision `Nat` (`IxCC.NatRep.toLimbs`/`ofLimbs`) bound at the source (rule F6a at the
`limbs` family: the library's statements of the table entries, F6a's per-operation model and what
it keeps, the relevance proofs' word towers) and erased to `Lam.Prim.arr` (the `limbs` models
related to Lam's). Expected messages are preserved verbatim. -/

/-- info: 'IxCC.NatRep.toLimbs_canon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatRep.toLimbs_canon

/-- info: 'IxCC.NatRep.ofLimbs_canon' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.NatRep.ofLimbs_canon

/-- info: 'IxCC.Src.Program.mkWord?_w64' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.Program.mkWord?_w64

/-- info: 'IxCC.Src.Program.mkWord?_con' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.Program.mkWord?_con

/-- info: 'IxCC.Src.Program.limbsModel?_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.Program.limbsModel?_some

/-- info: 'IxCC.Src.Program.limbsModel_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.Program.limbsModel_cases

/-- info: 'IxCC.Src.Program.arrModelOf?_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.Program.arrModelOf?_some

/-- info: 'IxCC.Src.Relevance.Proof.P1.live_mkWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.live_mkWord

/-- info: 'IxCC.Src.Relevance.Proof.P1.specialHead?_arr' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.specialHead?_arr

/-- info: 'IxCC.Src.Relevance.Proof.P1.arr_tower_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.arr_tower_live

/-- info: 'IxCC.Lam.Erase.Proof.limbsModel_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lam.Erase.Proof.limbsModel_rel

/-- info: 'IxCC.Lam.Erase.Proof.Setting.arrModelOf_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lam.Erase.Proof.Setting.arrModelOf_rel

/-- info: 'IxCC.Lam.Erase.Proof.Setting.arr_value_refines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lam.Erase.Proof.Setting.arr_value_refines
