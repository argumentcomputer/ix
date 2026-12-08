import Ix.Cert.ProgramBridge.OuterKey
import Ix.Cert.ProgramBridge.OuterLink

set_option autoImplicit false

/-! # The runnable checks of the outer link

`outerLinkChecksB fri bc callableId plan key` decides what the outer link needs beyond the key
computation itself (`outerKeyOfPlan`), on the key's own system `sys`:

* the key of the UNPADDED outer lowering, `formalKeyOf` of `lowerFullInputs` at the profile's
  blowup with unsegmented ROM and the unpadded fixed tables, exists (its fixed tables are proved to
  be the program's maps, `fixedTableSem_of_formalKey_natView`);
* the padded and unpadded lowerings have, circuit by circuit, the same constraints and lookups
  (`loweredAgreeB`): padding changes only the fixed height and the lookup group size of a table;
* the lookup arguments of the fixed tables read only constants and fixed columns
  (`tablesPrepConstB`), and the padded fixed traces of `sys` pad the unpadded ones (`padRelB`);
* the bounds of the outer system (`outerBoundsOkB`) and `sys.maxLogDegree` within the two-adicity.

This module holds definitions only, so a runner can evaluate the checks compiled.
-/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open CertiFri CertiFri.P3 CertiFri.P3.Wire
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey

/-- **The runnable checks of the outer link** (see the module docstring). -/
def outerLinkChecksB (fri : FriParams) (bc : Bytecode Fp) (callableId : String → Nat)
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) (key : Key) : Bool :=
  match fixedMapsOf bc, key.toSystem with
  | .ok fixedMaps, some sys =>
    let romWidths := romWidthsOfPlan bc plan
    let lb := fri.logBlowup
    let tbls := lowerFixedTables (F := Fp) fixedMaps lb
    let nFn := (lowerPlanFunctionsOrdered callableId plan).length
    let tables₀ := (fixedSourceOf ZMod.val bc).fixedTables
    match formalKeyOf (outerPinnedParams fri)
        (lowerFullInputs callableId plan fixedMaps romWidths lb false .vectorized) tables₀ with
    | .ok k₀ =>
      match k₀.toPinnedSystem with
      | some sys₀ =>
        loweredAgreeB (lowerFullSystem callableId plan fixedMaps romWidths lb false 3 .vectorized)
            ((outerInputs fri callableId plan fixedMaps romWidths).map
              (Ix.Cert.MultiStark.KeyGraph.lowerInput lb goldilocksExtDegree)) &&
          tablesPrepConstB tbls &&
          padRelB sys₀ (Ix.Cert.MultiStark.FixedTables.fixedTrace sys₀ tables₀) sys
            (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (outerTables fri bc)) nFn tbls.length &&
          outerBoundsOkB sys romWidths &&
          decide (sys.maxLogDegree ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
      | none => false
    | .error _ => false
  | _, _ => false

/-- The outer key and the link checks of a program at an outer profile, as `ProgramSpec.buildOuter`
builds them: the checks on the certificate's bytecode, callable numbering and plan. -/
def ProgramSpec.outerChecks (s : ProgramSpec) (fri : FriParams) : Except String (Key × Bool) := do
  let (built, ex, key) ← s.buildOuter fri
  let bc := certBytecodeOf built.2 ex
  pure (key, outerLinkChecksB fri bc (callableIndexOf bc) built.2.plan key)

end Ix.Cert.ProgramBridge
