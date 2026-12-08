import Ix.Cert.ProgramBridge.OuterKey
import CertiFriP3.KeygenZk

set_option autoImplicit false

/-! # The hiding verifying key of the outer (shrinker) lowering of a program

The hiding (`v6-zk`) outer system of the shrinker differs from the transparent one in four
places (`WideOuterSystem::build`, `tables::fixed_tables` with `is_zk`):

* the fixed-table circuits start at lookup group size `1` (`outerFixedTablesZk`);
* every circuit is retuned for the hiding quotient degree, the next power of two of the largest
  constraint degree rather than of one less (`retuneZk`, `lookup_groups::retune_with_zk` with
  `is_zk`);
* the key's digest is in the `v6-zk` domain (`vkDigestOfZk`), and it carries the randomizer width
  and the least log trace height of the hiding configuration (`ZkKey`);
* the fixed traces are committed at twice their height under the hiding commitment
  (`KeygenZk.fixedRootZk`).

`outerZkKeyOfPlan fri bc callableId plan` computes that key, failing closed unless it passes
`ZkKey.check` and CertiFRI's wire-format check. It is a computation for byte parity only: no
theorem of this file links it to the program.
-/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open CertiFri CertiFri.P3 CertiFri.P3.Wire CertiFri.Stark
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey

/-! ## The hiding retune -/

/-- The hiding quotient degree of a largest constraint degree `m` (`quotient_degree_from_max`
with `is_zk`): the next power of two of `max m 1`. -/
def zkQuotientDegreeFromMax (m : Nat) : Nat := nextPow2 (max m 1)

/-- A retune candidate: quotient degree, cost, group size and lookup order. -/
abbrev ZkCandidate := Nat × FftCost × Nat × Option (List Nat)

/-- Keep the cheaper candidate per quotient degree, preferring the original lookup order on
ties (`record` in `retune_with_policy`). -/
def zkRecordCandidate (byQ : List ZkCandidate) (quotient : Nat) (cost : FftCost) (group : Nat)
    (order : Option (List Nat)) : List ZkCandidate :=
  match byQ.findIdx? (fun e => e.1 == quotient) with
  | none => byQ ++ [(quotient, cost, group, order)]
  | some idx =>
    match byQ[idx]? with
    | none => byQ
    | some (_, prevCost, _, prevOrder) =>
      let better := cost.scoreLt prevCost ||
        (cost.scoreEq prevCost && order.isNone && prevOrder.isSome)
      if better then byQ.set idx (quotient, cost, group, order) else byQ

/-- The hiding candidates of a circuit, sorted by quotient degree. -/
def zkSortedCandidates (numLookups userMax blowup extDegree : Nat)
    (degs : List (Nat × Nat)) : List ZkCandidate :=
  let maxGroup := max 1 (min numLookups MultiStarkSpec.maxLookupGroup)
  let plain := (List.range maxGroup).foldl (fun acc g0 =>
    let group := g0 + 1
    let quotient := zkQuotientDegreeFromMax (max userMax (logupMaxDegreeForDegs degs group))
    if quotient > blowup then acc
    else match FftCost.make (stage2Width numLookups group extDegree) quotient blowup extDegree with
      | none => acc
      | some cost => zkRecordCandidate acc quotient cost group none) []
  let hasMixed := match degs with
    | [] => false
    | first :: rest => rest.any (· != first)
  let all := if !hasMixed then plain
    else (List.range (maxGroup - 1)).foldl (fun acc g0 =>
      let group := g0 + 2
      let order := balancedLookupOrder degs group
      let quotient :=
        zkQuotientDegreeFromMax (max userMax (logupMaxDegreeForOrder degs order group))
      if quotient > blowup then acc
      else match FftCost.make (stage2Width numLookups group extDegree) quotient blowup
          extDegree with
        | none => acc
        | some cost => zkRecordCandidate acc quotient cost group (some order)) plain
  all.mergeSort (fun a b => a.1 ≤ b.1)

/-- **The hiding retune** (`retune_with_zk` with `is_zk`): `retune` with the hiding quotient
degree. -/
def retuneZk (c : CompiledCircuit Fp) (blowup : Nat) (extDegree : Nat := goldilocksExtDegree) :
    CompiledCircuit Fp :=
  match FftCost.make c.stage2Width (zkQuotientDegreeFromMax c.maxConstraintDegree) blowup
      extDegree with
  | none => c
  | some initialCost =>
    let degs := lookupDegrees c.lookups
    let sorted := zkSortedCandidates c.lookups.length c.userMaxDegree blowup extDegree degs
    let (_, bestGroup, bestOrder) := sorted.foldl (fun (bestCost, bestGroup, bestOrder)
        (_, cost, group, order) =>
      if cost.noWorseThan bestCost && cost.scoreLt bestCost then (cost, group, order)
      else (bestCost, bestGroup, bestOrder)) (initialCost, c.lookupGroupSize, none)
    let newLookups :=
      match bestOrder with
      | none => c.lookups
      | some order =>
        letI : Inhabited (AirLookup Fp) := ⟨⟨.const 0, []⟩⟩
        permuteBy c.lookups order
    let newDegs := lookupDegrees newLookups
    { c with
      lookups := newLookups
      lookupGroupSize := bestGroup
      stage2Width := stage2Width newLookups.length bestGroup extDegree
      constraintCount :=
        c.constraints.length + logupConstraintCount newLookups.length bestGroup extDegree
      maxConstraintDegree := max c.userMaxDegree (logupMaxDegreeForDegs newDegs bestGroup) }

/-! ## The key -/

/-- The least log trace height of a hiding outer circuit (`min_outer_log_height` with
`is_zk`). -/
def outerMinLogHeightZk (fri : FriParams) : Nat :=
  max 1 (max (CertiFri.Stark.minZkLogDegree fri.numQueries 3 fri.maxLogArity) fri.logFinalPolyLen)

/-- The fixed-table circuits of the hiding outer lowering: padded as the transparent ones, at
lookup group size `1`. -/
def outerFixedTablesZk (fixedMaps : List FixedMapMeta) (logBlowup minHeight : Nat) :
    List (CircuitInput Fp) :=
  (outerFixedTables (F := Fp) fixedMaps logBlowup minHeight).map fun c =>
    { c with lookupGroupSize := 1 }

/-- The circuit inputs of the hiding outer lowering. -/
def outerInputsZk {source : Circuit.System Fp} {id : String → Except String Nat}
    (fri : FriParams) (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) : List (CircuitInput Fp) :=
  lowerPlanFunctionsOrdered callableId plan ++
    outerFixedTablesZk fixedMaps fri.logBlowup (2 ^ outerMinLogHeightZk fri) ++
    lowerRomCircuitsWithLayout (F := Fp) romWidths false .vectorized

/-- **The hiding outer key of a plan** at the FRI profile `fri` (see the module docstring). -/
def outerZkKeyOfPlan (fri : FriParams) (bc : Bytecode Fp) (callableId : String → Nat)
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) : Except String ZkKey := do
  let fixedMaps ← fixedMapsOf bc
  let inputs := outerInputsZk fri callableId plan fixedMaps (romWidthsOfPlan bc plan)
  let cs ← inputs.mapM fun inp =>
    Ix.Cert.MultiStark.KeyGraph.keyCircuitOf toFelt inp
      (retuneZk (compileCircuit inp goldilocksExtDegree) (2 ^ fri.logBlowup) goldilocksExtDegree)
  let circuits := cs.toArray
  let some userMax := circuits.mapM (KeyCircuit.validate fri.logBlowup)
    | throw "a hiding circuit record fails KeyCircuit.validate"
  let k₀ : ZkKey :=
    { key :=
        { vkDigest := vkDigestOfZk circuits userMax
          params := outerKeyParams fri
          circuits
          preprocessedCommit := some #[default]
          preprocessedIndices := prepIndices circuits }
      randomizerWidth := CertiFri.Stark.zkRandomizerWidthMin
      minLogDegree := CertiFri.Stark.minZkLogDegree fri.numQueries 3 fri.maxLogArity }
  let some sys := k₀.toSystem | throw "the hiding key has no system"
  let tables := (fixedSourceOf ZMod.val bc).fixedTables (2 ^ outerMinLogHeightZk fri)
  let k := KeygenZk.zkKeyWith k₀ (KeygenZk.fixedRootZk sys (Ix.Cert.MultiStark.FixedTables.fixedTrace sys tables))
  if k.check && k.key.wireOk then pure k else throw "the hiding key fails ZkKey.check or the wire format"

/-- The hiding outer key of a compiled certificate. -/
def outerZkKeyOfCertOf {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (fri : FriParams) (cert : CompiledCertOf source entry id)
    (ex : Execution.Export Fp) (entryIdx : Nat) : Except String ZkKey :=
  let bc := certBytecodeOf cert ex
  if callableIndexOf bc entry = entryIdx then
    outerZkKeyOfPlan fri bc (callableIndexOf bc) cert.plan
  else .error s!"{entry} is not callable {entryIdx}"

/-- **The preimage of the `shrinker_vk_digest` of a hiding outer key** in the pinned
configuration: `outerShrinkerVkPreimage` with mode `--stark-128-zk` (tag `2`) and the key's
randomizer width and least log trace height. -/
def outerZkShrinkerVkPreimage (k : ZkKey) (entryIdx : Nat) : List UInt8 :=
  let p := k.key.params
  encU16 3 ++ encU8 2 ++ encU16 6 ++ encU16 3 ++ encU8 1 ++ encU8 1 ++ encU8 1 ++ encU8 2 ++
    encU8 0 ++
    ([p.logBlowup, p.capHeight, p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits,
      p.queryPowBits, k.randomizerWidth, k.minLogDegree].flatMap encU16) ++
    encU64 1 ++ encU64 entryIdx ++ encU8 0 ++ encDigest k.key.vkDigest ++
    (match k.key.preprocessedCommit with
      | none => encU8 0
      | some roots => encU8 1 ++ encU16 roots.size ++ roots.toList.flatMap encDigest)

/-- **The `shrinker_vk_digest` of a hiding outer key** in the pinned configuration. -/
def outerZkShrinkerVkDigest (k : ZkKey) (entryIdx : Nat) : Digest :=
  Blake3.deriveKey shrinkerVkContext ⟨(outerZkShrinkerVkPreimage k entryIdx).toArray⟩

/-- The certificate, the execution export and the hiding outer key of a program. -/
def ProgramSpec.buildOuterZk (s : ProgramSpec) (fri : FriParams) :
    Except String ((Σ id : String → Except String Nat, CompiledCertOf s.source s.entry id) ×
      Aiur.Execution.Export Fp × ZkKey) := do
  let built ← buildExportedOf s.source s.entry MultiStark.functionGroups
  let ex ← s.source.exportExecution [s.entry]
  let key ← outerZkKeyOfCertOf fri built.2 ex s.entryIndex
  pure (built, ex, key)

end Ix.Cert.ProgramBridge
