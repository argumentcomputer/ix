import IxMP.Mpn.Proof.Add
import IxMP.Mpn.Proof.Sub
import IxMP.Mpn.Proof.Cmp
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Cmp

/-! Exact axiom fences for IxMP's kernel layer (`IxMP.Mpn`: the windowed value theorems of `addN`,
`addNIn`, `subN`, `subNIn`, `cmpN` and the one-limb carry and borrow lemmas) and for the explicit
natural `IxMP.Natural` (`normalize`, `ofLimbs`, `add`, `sub`, `cmp`, `beq`, `blt`, `ble`). Every theorem
depends on a subset of `[propext, Classical.choice, Quot.sound]`: no `sorryAx`, no
`Lean.ofReduceBool` / `Lean.trustCompiler`, no custom axiom. Expected messages are verbatim. -/

/-- info: 'IxMP.Mpn.addHi_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addHi_spec

/-- info: 'IxMP.Mpn.subHi_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subHi_spec

/-- info: 'IxMP.Mpn.addN_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addN_spec

/-- info: 'IxMP.Mpn.natOfWindow_addN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_addN

/-- info: 'IxMP.Mpn.addNIn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addNIn_spec

/-- info: 'IxMP.Mpn.natOfWindow_addNIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_addNIn

/-- info: 'IxMP.Mpn.subN_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subN_spec

/-- info: 'IxMP.Mpn.natOfWindow_subN_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_subN_of_le

/-- info: 'IxMP.Mpn.subNIn_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subNIn_spec

/-- info: 'IxMP.Mpn.natOfWindow_subNIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.natOfWindow_subNIn

/-- info: 'IxMP.Mpn.cmpN_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.cmpN_eq

/-- info: 'IxMP.Natural.natOfLimbs_normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_normalize

/-- info: 'IxMP.Natural.canonical_normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.canonical_normalize

/-- info: 'IxMP.Natural.toNat_ofLimbs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_ofLimbs

/-- info: 'IxMP.Natural.natOfLimbs_addLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_addLimbs

/-- info: 'IxMP.Natural.toNat_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_add

/-- info: 'IxMP.Natural.natOfLimbs_subLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_subLimbs

/-- info: 'IxMP.Natural.toNat_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_sub

/-- info: 'IxMP.Natural.cmpLimbs_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.cmpLimbs_eq

/-- info: 'IxMP.Natural.cmp_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.cmp_eq

/-- info: 'IxMP.Natural.beq_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.beq_eq

/-- info: 'IxMP.Natural.blt_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.blt_eq

/-- info: 'IxMP.Natural.ble_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.ble_eq
