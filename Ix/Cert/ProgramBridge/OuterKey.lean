import Ix.Cert.ProgramBridge.MultiStarkKeys
import Ix.Cert.MultiStark.OuterCompact
import CertiFri.MultiArityFast

set_option autoImplicit false

/-! # The verifying key of the outer (shrinker) lowering of a program

The 1-hop STARK shrinker proves the recursive verifier's entry under the `compiled-trace-v1`
lowering (`WideOuterBackend::from_plan_standalone`): the same function circuits as the batch
backend, its fixed-table circuits padded to the profile's least trace height (rows past the
table's own repeat row `0`; `outerFixedTables`), and vectorized ROM circuits WITHOUT memory
segmentation (no `MEMSEG` boundary messages: the first address of every ROM trace is `0`),
committed under an outer FRI profile (blowup `2 ^ 4`, folding arity up to `2 ^ 3`, a final
polynomial of `2 ^ 8` coefficients) without stage-1 pinning.

* `outerKeyParams fri`: the key parameters of an outer FRI profile.
* `outerKeyOfPlan fri bc callableId plan`: the transparent outer key of a plan, failing closed
  unless the key passes `Key.check`, the wire format, the fixed-trace shape check and commits
  to the root of the padded fixed traces of the bytecode under the key's own (unpinned) system,
  the static plan facts hold (`outerPlanKeyCheck`), and the fixed tables pass
  `fixedTablesCheck`.
* `outerShrinkerVkDigest`: the `shrinker_vk_digest` the shrinker derives from such a key
  (`compute_aiur_shrinker_vk_digest`), for the pinned configuration: one hop,
  `compiled-trace-v1`, pinned key policy.

The key is computed by `formalKeyOf` at the outer parameters with the pinning flag set, and the
flag is then cleared (`unpinKey`): the circuits, the digest and the fixed traces of a key do not
depend on the flag, and the final checks are run on the unpinned key and its own system.
-/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Execution Aiur.Optimized Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling.Bridge (checkChipEnables)
open Aiur.Tiling.Grouped (allChips circuitNames)
open CertiFri CertiFri.P3 CertiFri.P3.Wire
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey

/-! ## Profiles -/

/-- The outer FRI profiles the shrinker admits, by the names `tools/formal-aiur.keys` gives
them. -/
inductive OuterProfile where
  | balanced
  | fast
  | compact
  deriving DecidableEq, Repr, Inhabited

/-- The name of a profile. -/
def OuterProfile.name : OuterProfile → String
  | .balanced => "balanced"
  | .fast => "fast"
  | .compact => "compact"

/-- The profiles. -/
def OuterProfile.all : List OuterProfile := [.balanced, .fast, .compact]

/-- The FRI parameters of a profile (`OuterFriParams::COMPACT_400KB_BALANCED`, `…_FAST`,
`ULTRA_COMPACT_400KB_ZK`). -/
def OuterProfile.fri : OuterProfile → FriParams
  | .balanced => FriParams.compact400KBBalanced
  | .fast => FriParams.compact400KBFast
  | .compact => FriParams.ultraCompact400KBZk

/-- The FRI parameters of a profile are those of the Lean verifier's profile of the same name. -/
theorem OuterProfile.outerProfile_fri (p : OuterProfile) (zk : Bool) :
    (Ix.Cert.MultiStark.OuterCompact.outerProfile zk p.name).map (·.fri) = some p.fri := by
  cases p <;> rfl

/-- **The key parameters of an outer FRI profile**: root Merkle caps, no stage-1 pinning. -/
def outerKeyParams (fri : FriParams) : KeyParams where
  logBlowup := fri.logBlowup
  capHeight := 0
  logFinalPolyLen := fri.logFinalPolyLen
  maxLogArity := fri.maxLogArity
  numQueries := fri.numQueries
  commitPowBits := fri.commitPowBits
  queryPowBits := fri.queryPowBits
  stage1Pinning := false

/-- The least log trace height of a transparent outer circuit (`min_outer_log_height`): above
the log length of the final polynomial. -/
def outerMinLogHeight (fri : FriParams) : Nat :=
  if 0 < fri.logFinalPolyLen then fri.logFinalPolyLen + 1 else 1

/-! ## The key -/

/-- A key with the stage-1 pinning flag cleared. -/
def unpinKey (k : Key) : Key := { k with params := { k.params with stage1Pinning := false } }

/-- A fixed-table circuit padded to at least `minHeight` rows (`tables.rs`, `min_height`): a table
with rows gets the height `max height minHeight`, and its lookup group size is recomputed at that
height (`pair_lookups`); constraints and lookups are unchanged. -/
def padFixedTable {F : Type} (logBlowup minHeight : Nat) (c : CircuitInput F) : CircuitInput F :=
  if c.preprocessed.height = 0 then c
  else
    let h := max c.preprocessed.height minHeight
    { c with
      preprocessed := ⟨c.preprocessed.width, h⟩
      lookupGroupSize := if pairLookups c.mainWidth h logBlowup then 2 else 1 }

/-- The fixed-table circuits of the outer lowering: `lowerFixedTables`, each padded to at least
`minHeight` rows. -/
def outerFixedTables {F : Type} [Field F] (fixedMaps : List FixedMapMeta) (logBlowup minHeight : Nat) :
    List (CircuitInput F) :=
  (lowerFixedTables (F := F) fixedMaps logBlowup).map (padFixedTable logBlowup minHeight)

/-- The circuit inputs of the outer lowering: the plan's function circuits, the fixed tables at
the profile's blowup padded to its least trace height, and the vectorized ROM circuits without
segmentation. -/
def outerInputs {source : Circuit.System Fp} {id : String → Except String Nat}
    (fri : FriParams) (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) : List (CircuitInput Fp) :=
  lowerPlanFunctionsOrdered callableId plan ++
    outerFixedTables (F := Fp) fixedMaps fri.logBlowup (2 ^ outerMinLogHeight fri) ++
    lowerRomCircuitsWithLayout (F := Fp) romWidths false .vectorized

/-- The static facts of a plan and its ROM widths a consumer of an outer key needs: distinct
circuit names, distinct ROM widths and memory widths below `2 ^ 63`, boolean enables. -/
def outerPlanKeyCheck {source : Circuit.System Fp} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) (romWidths : List Nat) : Bool :=
  decide (circuitNames plan).Nodup && decide romWidths.Nodup &&
    romWidths.all (fun w => decide (w < 2 ^ 63)) &&
    (allChips plan).all (fun c => c.memory.all fun m => decide (m.value.words.length < 2 ^ 63)) &&
    (allChips plan).all checkChipEnables

/-- The checks of an outer key against its own system and the fixed tables `tables`: the key
checks and wire format, and a one-root commitment to the root of the fixed traces, which pass
the shape check. A key without fixed traces fails it: every Aiur program the shrinker proves has
fixed tables (its byte tables). -/
def outerKeyFixedOk (k : Key) (tables : Array Ix.Cert.MultiStark.FixedTables.Table) : Bool :=
  k.check && k.wireOk &&
    match k.toSystem with
    | none => false
    | some sys =>
      match k.preprocessedCommit with
      | none => false
      | some cap =>
        let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys tables
        cap.size == 1 && Exec.Stark.fixedTraceOk sys T &&
          cap[0]? == some (FixedKeygen.fixedRoot sys T)

/-- The outer key parameters with the stage-1 pinning flag set, under which `formalKeyOf`
computes the key before the flag is cleared. -/
def outerPinnedParams (fri : FriParams) : KeyParams :=
  { outerKeyParams fri with stage1Pinning := true }

/-- The fixed tables of a program padded to the outer profile's least trace height. -/
def outerTables (fri : FriParams) (bc : Bytecode Fp) :
    Array Ix.Cert.MultiStark.FixedTables.Table :=
  (fixedSourceOf ZMod.val bc).fixedTables (2 ^ outerMinLogHeight fri)

/-- **The transparent outer key of a plan** at the FRI profile `fri` (see the module docstring). -/
def outerKeyOfPlan (fri : FriParams) (bc : Bytecode Fp) (callableId : String → Nat)
    {source : Circuit.System Fp} {id : String → Except String Nat}
    (plan : Grouping.Plan source id) : Except String Key :=
  match fixedMapsOf bc with
  | .error e => .error e
  | .ok fixedMaps =>
    match formalKeyOf (outerPinnedParams fri)
        (outerInputs fri callableId plan fixedMaps (romWidthsOfPlan bc plan))
        (outerTables fri bc) with
    | .error e => .error e
    | .ok k =>
      if outerKeyFixedOk (unpinKey k) (outerTables fri bc) then
        if outerPlanKeyCheck plan (romWidthsOfPlan bc plan) then
          if fixedTablesCheck bc source callableId then .ok (unpinKey k)
          else .error "the fixed tables fail fixedTablesCheck"
        else .error "the plan fails outerPlanKeyCheck"
      else .error "the outer key fails its key or fixed-trace checks"

/-- **The outer key of a compiled certificate**, failing closed unless `entry` has callable
number `entryIdx`. -/
def outerKeyOfCertOf {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (fri : FriParams) (cert : CompiledCertOf source entry id)
    (ex : Execution.Export Fp) (entryIdx : Nat) : Except String Key :=
  let bc := certBytecodeOf cert ex
  if callableIndexOf bc entry = entryIdx then outerKeyOfPlan fri bc (callableIndexOf bc) cert.plan
  else .error s!"{entry} is not callable {entryIdx}"

/-- The certificate, the execution export, the circuit names and the outer key of a program at an
outer profile. -/
def ProgramSpec.buildOuter (s : ProgramSpec) (fri : FriParams) :
    Except String ((Σ id : String → Except String Nat, CompiledCertOf s.source s.entry id) ×
      Aiur.Execution.Export Fp × Key) := do
  let built ← buildExportedOf s.source s.entry MultiStark.functionGroups
  let ex ← s.source.exportExecution [s.entry]
  let key ← outerKeyOfCertOf fri built.2 ex s.entryIndex
  pure (built, ex, key)

/-! ## The shrinker key digest -/

/-- The `derive_key` context of the shrinker key digest (`AIUR_SHRINKER_VK_CONTEXT`). -/
def shrinkerVkContext : String := "ix/stark-shrinker/aiur-wide/v3/vk"

/-- **The preimage of the `shrinker_vk_digest` of a transparent outer key** in the pinned
configuration (`compute_aiur_shrinker_vk_digest`): envelope version `3`, mode `--stark-128`
(tag `1`), protocol `6`, extension degree `3`, tensor batching, the `compact-v1` codec, one hop,
`compiled-trace-v1` (tag `2`), the pinned key policy (tag `0`); the commitment and FRI
parameters, randomizer width `0` and least log degree `0` as `u16`; the entry's claim words `0`
and `1` (`CALL` channel `1`, the entry index) as `u64`; no hop-1 pin; the key's digest and its
fixed-trace roots. -/
def outerShrinkerVkPreimage (k : Key) (entryIdx : Nat) : List UInt8 :=
  encU16 3 ++ encU8 1 ++ encU16 6 ++ encU16 3 ++ encU8 1 ++ encU8 1 ++ encU8 1 ++ encU8 2 ++
    encU8 0 ++
    ([k.params.logBlowup, k.params.capHeight, k.params.logFinalPolyLen, k.params.maxLogArity,
      k.params.numQueries, k.params.commitPowBits, k.params.queryPowBits, 0, 0].flatMap encU16) ++
    encU64 1 ++ encU64 entryIdx ++ encU8 0 ++ encDigest k.vkDigest ++
    (match k.preprocessedCommit with
      | none => encU8 0
      | some roots => encU8 1 ++ encU16 roots.size ++ roots.toList.flatMap encDigest)

/-- **The `shrinker_vk_digest` of a transparent outer key** in the pinned configuration. -/
def outerShrinkerVkDigest (k : Key) (entryIdx : Nat) : Digest :=
  Blake3.deriveKey shrinkerVkContext ⟨(outerShrinkerVkPreimage k entryIdx).toArray⟩

end Ix.Cert.ProgramBridge
