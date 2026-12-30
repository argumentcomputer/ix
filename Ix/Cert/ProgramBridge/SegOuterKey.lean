import Ix.Cert.ProgramBridge.SegOuterLink
import Ix.Cert.ProgramBridge.OuterLinkCheck

set_option autoImplicit false

/-! # The key of a segmented batch first hop, computed in Lean (`Ix.Cert.ProgramBridge.SegOuterKey`)

Hop 1 of the shipped `lean-tiling2-v1` ladder has the key the Rust builder
`Wrapper::new_with_fri_and_entry` makes (`crates/stark-verifier/src/compress_wrap.rs`): a batch
backend with a SEGMENTED vectorized ROM, the fixed tables padded to the outer profile's least
trace height, every circuit's lookup grouping retuned with `LookupGroupPolicy::FriAware` at the
profile's query count, and the stage-1 pinning flag set. `outerKeyOfPlan` (the key of the
unsegmented one-shard hop) differs in three of the four: unsegmented ROM, the grouping of
`Aiur.MultiStarkSpec.retune` (`FftDominance`), pinning flag cleared.

This module computes that key; its theorems are in `SegOuterLinkKey`:

* `segLowerInput fri`: the lowering of one circuit input under `FriAware` at the profile's blowup
  and query count, transparent (`Aiur.MultiStarkBridgeForward.compileRetuneWithPolicy`, the
  lowering of `lowerFullSystemWithPolicy`);
* `segOuterInputs`: the plan's function circuits, the padded fixed tables (`outerFixedTables`),
  the vectorized ROM circuits WITH their segment boundary lookups;
* `formalKeyOfWith lower`: `FormalKey.formalKeyOf` with a lowering `lower` in place of
  `KeyGraph.lowerInput`;
* `segOuterKeyOfPlan`, `segOuterKeyOfCertOf`: the key, under the outer parameters with the
  pinning flag set (`outerPinnedParams`), with the plan and fixed-table checks of
  `outerKeyOfPlan`;
* `segOuterLinkChecksB`: the runnable checks of the link on the key's PINNED system: the key of
  the unpadded segmented lowering exists (its fixed tables are the program's maps), the padded
  and unpadded lowerings agree on constraints and lookups (`loweredAgreeB`), the fixed-table
  lookups read constants and fixed columns (`tablesPrepConstB`), the padded fixed traces pad the
  unpadded ones (`padRelB`), and the key's ROM circuits are those of the plan's ROM widths
  (`segKeyRomOkB`).

`segOuterKeyOfPlan` is, input for input, the variant `fri-seg-pad` of the derivation experiment
`Scripts/KeyDiffHop1.lean` (`variantInputs … true true`, `lowerWith fri true`, `variantKey fri
true`), whose key bytes have the BLAKE3 digest of `hop_pins[0].vk_digest`.

This module holds definitions only, so a runner can evaluate the checks compiled.
-/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Ix.Cert.MultiStark.KeyGraph

/-- **The lowering of one circuit input of a segmented batch hop**: the lookup grouping of
`LookupGroupPolicy::FriAware` at the profile's blowup and query count, transparent
(`build_system_with_fri` passes `is_zk = false`). -/
def segLowerInput (fri : FriParams) (inp : CircuitInput Fp) : CompiledCircuit Fp :=
  Aiur.MultiStarkBridgeForward.compileRetuneWithPolicy fri.logBlowup goldilocksExtDegree false
    fri.numQueries .friAware inp

/-- **The circuit inputs of a segmented batch hop**: the plan's function circuits, the fixed
tables at the profile's blowup padded to its least trace height, and the vectorized ROM circuits
with their segment boundary lookups. -/
def segOuterInputs {source : Circuit.System Fp} {id : String → Except String Nat}
    (fri : FriParams) (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) : List (CircuitInput Fp) :=
  lowerPlanFunctionsOrdered callableId plan ++
    outerFixedTables (F := Fp) fixedMaps fri.logBlowup (2 ^ outerMinLogHeight fri) ++
    lowerRomCircuitsWithLayout (F := Fp) romWidths true .vectorized

/-- **`formalKeyOf` with a lowering `lower` in place of `KeyGraph.lowerInput`**: the key circuits
of the inputs, each against `lower` of it, assembled as `formalKeyOf` assembles them. -/
def formalKeyOfWith (lower : CircuitInput Fp → CompiledCircuit Fp) (params : KeyParams)
    (inputs : List (CircuitInput Fp)) (tables : Array Ix.Cert.MultiStark.FixedTables.Table) :
    Except String Key :=
  match inputs.mapM fun inp => keyCircuitOf toFelt inp (lower inp) with
  | .error e => .error e
  | .ok cs =>
    if cs.toArray.all (·.preprocessedHeight == 0) then assembleKey params cs.toArray none
    else
      match assembleKey params cs.toArray (some #[default]) with
      | .error e => .error e
      | .ok template => withFixedRoot template tables

/-- **The key of a segmented batch hop of a plan** at the FRI profile `fri` (see the module
docstring), with the stage-1 pinning flag set. -/
def segOuterKeyOfPlan (fri : FriParams) (bc : Bytecode Fp) (callableId : String → Nat)
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) : Except String Key :=
  match fixedMapsOf bc with
  | .error e => .error e
  | .ok fixedMaps =>
    match formalKeyOfWith (segLowerInput fri) (outerPinnedParams fri)
        (segOuterInputs fri callableId plan fixedMaps (romWidthsOfPlan bc plan))
        (outerTables fri bc) with
    | .error e => .error e
    | .ok k =>
      if outerPlanKeyCheck plan (romWidthsOfPlan bc plan) then
        if fixedTablesCheck bc source callableId then .ok k
        else .error "the fixed tables fail fixedTablesCheck"
      else .error "the plan fails outerPlanKeyCheck"

/-- **The key of a segmented batch hop of a compiled certificate**, failing closed unless `entry`
has callable number `entryIdx`. -/
def segOuterKeyOfCertOf {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (fri : FriParams) (cert : CompiledCertOf source entry id)
    (ex : Execution.Export Fp) (entryIdx : Nat) : Except String Key :=
  let bc := certBytecodeOf cert ex
  if callableIndexOf bc entry = entryIdx then
    segOuterKeyOfPlan fri bc (callableIndexOf bc) cert.plan
  else .error s!"{entry} is not callable {entryIdx}"

/-- **The runnable checks of the segmented link** (see the module docstring), on the key's pinned
system. -/
def segOuterLinkChecksB (fri : FriParams) (bc : Bytecode Fp) (callableId : String → Nat)
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) (key : Key) : Bool :=
  match fixedMapsOf bc, key.toPinnedSystem with
  | .ok fixedMaps, some sys =>
    let romWidths := romWidthsOfPlan bc plan
    let lb := fri.logBlowup
    let tbls := lowerFixedTables (F := Fp) fixedMaps lb
    let nFn := (lowerPlanFunctionsOrdered callableId plan).length
    let tables₀ := (fixedSourceOf ZMod.val bc).fixedTables
    match formalKeyOf (outerPinnedParams fri)
        (lowerFullInputs callableId plan fixedMaps romWidths lb true .vectorized) tables₀ with
    | .ok k₀ =>
      match k₀.toPinnedSystem with
      | some sys₀ =>
        loweredAgreeB (lowerFullSystem callableId plan fixedMaps romWidths lb true 3 .vectorized)
            ((segOuterInputs fri callableId plan fixedMaps romWidths).map
              (lowerInput lb goldilocksExtDegree)) &&
          tablesPrepConstB tbls &&
          padRelB sys₀ (Ix.Cert.MultiStark.FixedTables.fixedTrace sys₀ tables₀) sys
            (Ix.Cert.MultiStark.FixedTables.fixedTrace sys (outerTables fri bc)) nFn tbls.length &&
          segKeyRomOkB key romWidths (nFn + tbls.length)
      | none => false
    | .error _ => false
  | _, _ => false

end Ix.Cert.ProgramBridge
