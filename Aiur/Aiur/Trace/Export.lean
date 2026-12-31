import Aiur.Trace.Compile
import Aiur.Trace.Parallel
import Aiur.Optimized.Activation
import Aiur.Optimized.Physical
import Aiur.Optimized.Grouping.Plan
import Aiur.Optimized.Vectorize.Plan
import Aiur.Optimized.EndToEnd
import Aiur.Optimized.DegreeBudget
import Aiur.Optimized.Depth.Basic
import Aiur.Optimized.Depth.Classify
import Aiur.Optimized.Depth.Structural
import Aiur.Optimized.Depth.StructuralEndToEnd
import Aiur.Artifact
import Aiur.Tiling.Enables
import Std.Data.HashMap
import Std.Data.HashSet

/-! Ixon encoding of companion population plans and physical circuits: the
trace section of an artifact. The grammar is documented with its Rust reader,
`aiur::artifact`; `Aiur.Artifact` frames the complete files. -/

namespace Aiur.Trace
open Optimized Aiur.Ixon Execution

/-- The trace plan semantics version. Version 3 adds the depth pass (Track A,
H1): the gap limb widths, and per circuit its depth column, SCC rank and call
slots. -/
def planVersion : Nat := 3

/-! ## Node pool

A section's polynomials share one pool of distinct nodes, written before the
section (`withNodes`); a polynomial is written as the index of its root. -/

/-- A node pool under construction, holding each distinct node once, in the
order a left-to-right post-order walk of the polynomials, in writing order,
first completes it. `bytes` are the encoded nodes, each operand as its
distance back; `index` keys a node by its tag and fields, operands as node
indices. -/
structure NodePool where
  bytes : ByteArray := .empty
  count : Nat := 0
  index : Std.HashMap (Nat × Nat × Nat) Nat := {}
  fieldEncoding : FieldEncoding := .narrow
  modulus : Option Nat := none

/-- Writes a section whose polynomials share one `NodePool`. -/
abbrev PoolM := StateT NodePool PutM

/-- The index of the node with tag `tag` and fields `a` and `b` (a leaf's `b`
is 0), added unless already present. -/
def NodePool.node (tag a b : Nat) : PoolM Nat := do
  let encoding := (← getThe NodePool).fieldEncoding
  if tag != 0 || encoding == .narrow then
    unless a < 2 ^ 64 do throw s!"integer {a} exceeds UInt64"
  match (← getThe NodePool).index[(tag, a, b)]? with
  | some i => return i
  | none =>
    let i := (← getThe NodePool).count
    let modulus := (← getThe NodePool).modulus
    let putNode : PutM Unit := do
      u8 tag.toUInt8
      if tag == 0 then
        match modulus with
        | some modulus => encoding.putScalar modulus a
        | none => encoding.put a
      else if tag == 1 then nat a
      else do nat (i - a); nat (i - b)
    -- Validate in a small buffer without retaining a second reference to the
    -- growing pool bytes; appending can then keep its linear allocation cost.
    let node ← MonadExcept.ofExcept (Ixon.run putNode 40)
    modifyThe NodePool fun pool => { pool with
      bytes := pool.bytes.append node
      count := i + 1
      index := pool.index.insert (tag, a, b) i }
    return i

/-- The index of `p`'s root, adding the nodes not yet in the pool. -/
def internPolynomial (encode : F → Nat) : Polynomial F → PoolM Nat
  | .const x => NodePool.node 0 (encode x) 0
  | .var x => NodePool.node 1 x 0
  | .add a b => do
    let ia ← internPolynomial encode a
    let ib ← internPolynomial encode b
    NodePool.node 2 ia ib
  | .sub a b => do
    let ia ← internPolynomial encode a
    let ib ← internPolynomial encode b
    NodePool.node 3 ia ib
  | .mul a b => do
    let ia ← internPolynomial encode a
    let ib ← internPolynomial encode b
    NodePool.node 4 ia ib

/-- `body` after the node pool its polynomials reference. Only constant
payloads use the selected field encoding; variables and backreferences stay TagN. -/
def withNodesWithEncoding (encoding : FieldEncoding) (body : PoolM Unit)
    (modulus : Option Nat := none) : PutM Unit := do
  let outer ← getThe ByteArray
  modifyThe ByteArray fun _ => ByteArray.emptyWithCapacity (1 <<< 16)
  let (_, pool) ← body.run { fieldEncoding := encoding, modulus }
  let inner ← getThe ByteArray
  modifyThe ByteArray fun _ => outer
  nat pool.count
  raw pool.bytes
  raw inner

/-- Version-two polynomial node encoding. -/
def withNodes (body : PoolM Unit) : PutM Unit :=
  withNodesWithEncoding .narrow body

/-- `Ixon.list` over `PoolM`. -/
@[specialize] def listP (xs : List α) (item : α → PoolM Unit) : PoolM Unit := do
  nat xs.length
  for x in xs do item x

/-- `Ixon.array` over `PoolM`. -/
@[specialize] def arrayP (xs : Array α) (item : α → PoolM Unit) : PoolM Unit := do
  nat xs.size
  for x in xs do item x

def putPolynomial (encode : F → Nat) (p : Polynomial F) : PoolM Unit := do
  nat (← internPolynomial encode p)

private def putPolynomials (encode : F → Nat) (ps : List (Polynomial F)) : PoolM Unit :=
  listP ps (putPolynomial encode)

def putOperation (encode : F → Nat) (hintPCs : List Nat) : Operation F → PoolM Unit
  | .assign dest values => do u8 0; nats dest; putPolynomials encode values
  | .inverse dest value => do u8 1; nat dest; putPolynomial encode value
  | .choose dest tests => do u8 2; nats dest; listP tests (putPolynomials encode)
  | .failure dest differences => do u8 3; nats dest; putPolynomials encode differences
  | .call name args dest => do u8 4; str name; putPolynomials encode args; nats dest
  | .store type values dest => do u8 5; putTy type; putPolynomials encode values; nat dest
  | .load type address dest => do u8 6; putTy type; putPolynomial encode address; nats dest
  | .hint site type keyType key dest channel => do
      let some pc := hintPCs[site]? | throw "missing execution hint site"
      u8 7; str channel; nat pc; putTy type; putTy keyType
      putPolynomials encode key; nats dest

def putChip [Field F] [DecidableEq F] (encode : F → Nat) (source : Circuit.Chip F) :
    PoolM Unit := do
  let chip := Activation.compile source
  unless chip.wellFormed do throw s!"invalid activated circuit {source.name}"
  unless chip.stats.maxConstraintDegree ≤ max 2 source.stats.maxConstraintDegree &&
      chip.maxLookupGuardDegree ≤ max 1 source.maxLookupGuardDegree do
    throw s!"activation increased the degree budget in {source.name}"
  let poly := putPolynomial encode
  str chip.name
  nat chip.numVars
  nat source.numVars
  nats (chip.inputs.flatMap WireValue.words)
  listP chip.output.words poly
  listP chip.constraints poly
  listP chip.sends fun send => do
    str send.channel
    listP (send.args.flatMap WireValue.words) poly
    nats send.result.words
    poly send.enable
  listP chip.memory fun cell => do
    putTy cell.value.type
    poly cell.address
    listP cell.value.words poly
    poly cell.enable

/-- The actual layout functions replayed from the source function alone, to
retain their otherwise discarded definitions and compaction columns. The
replay does not depend on the certified layout, so it can run while the
certified compiler runs; `putFunctionOf` then checks it against the layout. -/
structure Replay (F : Type) where
  source : Compiler.Result F
  degree : Degree.State F
  layout : ColumnLayout
  /-- The final chip this replay reproduces, before comparison with the layout. -/
  chip : Circuit.Chip F
  columns : List Nat
  /-- Post-propagation materialized degree-2 lookup-argument expressions (in
  pre-materialization physical column coordinates `0 ..< columns.length`). -/
  matAssigns : List (Circuit.ArithExpr F) := []

/-- Companion logical witness steps, physical column writes, and total logical
witness count for any post-propagation materialized lookup arguments in `replay`.
Returns `(extraSteps, extraWrites, totalRoles)` and is empty/identity when
`replay.matAssigns.isEmpty`. -/
def Replay.matPlan [Field F] [DecidableEq F] (replay : Replay F) :
    Array (Step F) × List (Nat × Nat × Circuit.ArithExpr F) × Nat :=
  if replay.matAssigns.isEmpty then
    (#[], [], replay.degree.chip.roles.size)
  else Id.run do
    let baseRole := replay.degree.chip.roles.size
    let wProp := replay.columns.length
    let colsArr := replay.columns.toArray
    let mut nextRole := baseRole
    let mut colExpr : Std.HashMap Nat (Circuit.ArithExpr F) := {}
    let mut extraSteps : Array (Step F) := #[]
    for e in replay.matAssigns do
      for c in Polynomial.vars e do
        if !colExpr.contains c then
          let old := colsArr[c]?.getD 0
          let occ := replay.layout.occupants[old]?.getD []
          match occ with
          | [] => colExpr := colExpr.insert c (.const 0)
          | [id] =>
            match replay.degree.chip.roles[id]? with
            | some (.auxiliary scope) =>
              let tmp := nextRole
              nextRole := nextRole + 1
              extraSteps := extraSteps.push (Step.mk scope (.assign [tmp] [.var id]))
              colExpr := colExpr.insert c (.var tmp)
            | _ =>
              colExpr := colExpr.insert c (.var id)
          | ids =>
            let tmp := nextRole
            nextRole := nextRole + 1
            for id in ids do
              let scope := match replay.degree.chip.roles[id]? with
                | some (.auxiliary s) => s
                | _ => 0
              extraSteps := extraSteps.push (Step.mk scope (.assign [tmp] [.var id]))
            colExpr := colExpr.insert c (.var tmp)
    let mut extraWritesRev : List (Nat × Nat × Circuit.ArithExpr F) := []
    for (e, j) in replay.matAssigns.zipIdx do
      let matRole := nextRole
      nextRole := nextRole + 1
      let lifted := Polynomial.subst (fun c => colExpr.getD c (.const 0)) e
      extraSteps := extraSteps.push (Step.mk 0 (.assign [matRole] [lifted]))
      extraWritesRev := (wProp + j, matRole, .const 1) :: extraWritesRev
    (extraSteps, extraWritesRev.reverse, nextRole)

@[nospecialize] def replayFunctionFromSource [Field F] [DecidableEq F] (config : Config)
    (source : Compiler.Result F) : Except String (Replay F) := do
  let aliases ← resolveAliases source.chip
  let propagatedScopes ← if config.propagateScopes then (ScopedPropagation.run aliases).map (·.chip) else pure aliases
  let simplified := if config.simplifyConstraints then (ConstraintElimination.run propagatedScopes).chip
    else propagatedScopes
  let degree ← Degree.boundState config simplified
  let layout := allocateColumns config degree.chip
  let merged := (LookupMerging.run config degree.chip layout).chip
  let (propChip, columns) ←
    if config.propagateValues then
      let (propagated, columns) ← Propagation.runWithColumns merged
      pure (propagated.chip, columns)
    else
      pure (merged, List.range merged.numVars)
  if hwf : propChip.wellFormed = true then
    let (matChecked, matAssigns) :=
      if config.mergeLookups && !degree.chip.choices.isEmpty then
        MaterializeLookupArgs.run propChip hwf
      else
        (.identity propChip, [])
    return ⟨source, degree, layout, matChecked.chip, columns, matAssigns⟩
  else
    return ⟨source, degree, layout, propChip, columns, []⟩

@[nospecialize] def replayFunction [Field F] [DecidableEq F] (program : Program F) (config : Config)
    (func : Function F) (validateInputs : Bool := true) : Except String (Replay F) := do
  let source ← Compiler.function program config func validateInputs
  replayFunctionFromSource config source

/-- Check a replay against the certified layout and write its population
plan. Equality checks fail closed if either compiler evolves without updating
its companion metadata. -/
def putFunctionOf [Field F] [DecidableEq F] (encode : F → Nat) (config : Config)
    (func : Function F) (replay : Replay F) (layout : LaidOutChip F) (representative : String)
    (bytecode : Execution.Function F) : PoolM Unit := do
  let ⟨source, degree, replayed, chip, columns, matAssigns⟩ := replay
  unless degree.chip == layout.logical do throw s!"trace logical layout mismatch in {func.name}"
  unless replayed == layout.layout do throw s!"trace column allocation mismatch in {func.name}"
  unless chip == layout.chip do
    throw (if config.propagateValues then s!"trace final compaction mismatch in {func.name}"
      else s!"trace final layout mismatch in {func.name}")
  let hintPCs := bytecode.code.toList.zipIdx.filterMap fun (op, pc) =>
    match op with | .hint .. => some pc | _ => none
  unless source.hints == hintPCs.length do throw s!"trace hint occurrence mismatch in {func.name}"
  let (matSteps, matWrites, totalRoles) :=
    Replay.matPlan ⟨source, degree, replayed, chip, columns, matAssigns⟩
  let steps := source.steps ++ (degree.cache.reverse.map fun (scope, value, dest) =>
    Step.mk scope (.assign [dest] [value])).toArray ++ matSteps
  let writes := (columns.zipIdx.flatMap fun (old, column) =>
    (layout.layout.occupants[old]?.getD []).map fun id =>
      let guard := match degree.chip.roles[id]? with
        | some (.auxiliary scope) => source.chip.activation scope
        | _ => .const 1
      (column, id, guard)) ++ matWrites
  str func.name
  str representative
  nat totalRoles
  nats (source.chip.inputs.flatMap WireValue.words)
  nats source.chip.output.words
  arrayP steps fun step => do
    putPolynomial encode (source.chip.activation step.scope)
    putOperation encode hintPCs step.operation
  listP writes fun (column, id, guard) => do
    nat column; nat id; putPolynomial encode guard

def putFunction [Field F] [DecidableEq F] (encode : F → Nat) (program : Program F)
    (config : Config) (func : Function F) (layout : LaidOutChip F) (representative : String)
    (bytecode : Execution.Function F) (validateInputs : Bool := true) : PoolM Unit := do
  putFunctionOf encode config func
    (← MonadExcept.ofExcept (replayFunction program config func validateInputs)) layout
    representative bytecode

def putGroup [Field F] [DecidableEq F] (encode : F → Nat) (group : Grouping.Layout F) :
    PoolM Unit := do
  let poly := putPolynomial encode
  str group.name
  nat group.width
  poly group.activation
  listP group.constraints poly
  listP group.receive poly
  listP group.sends fun s => do poly s.enable; listP s.args poly
  listP group.members fun m => do
    str m.name
    array m.columns nat
    nat m.selector
    listP (m.writes ++ m.sharedWrites) fun (column, value) => do nat column; poly value

/-- A function grouping artifact: checked groups alone, as `grouping_tune` writes
them for hosts that replace a package's grouping. -/
def exportGroups [Field F] [DecidableEq F] (encode : F → Nat) (groups : List (Grouping.Layout F)) :
    Except String ByteArray :=
  Ixon.run do
    raw Artifact.groupsMagic
    nat Artifact.formatVersion
    withNodes (listP groups (putGroup encode))

/-! ## Depth pass (Track A, H1) -/

/-- Gap limb widths, low limb first: `[16, 8]` (`k = 24`) whenever the field
holds all `2^16` rows of the `range16` table. A smaller test field gets one
limb that fits, so that no range table repeats a row; the acyclicity theorem
needs a large field anyway (`Depth.goldilocks_characteristic`). -/
def depthLimbs (modulus : Nat) : List Nat :=
  if 2 ^ 16 ≤ modulus then [16, 8] else [Nat.log2 modulus]

/-- The depth pass configuration of the physical circuits compiled from `program`, with the
measures of its exempt SCCs (`Depth.Structural`): recursive circuits whose calls descend on the
structure of an argument, or count a field argument down, carry no depth word. It is the
untrusted planners' output (`Depth.planPrepared`, then `Depth.Structural.plan`), refused unless
both halves of the depth certificate check (`Physical.Prepared.DepthCertified`). A plan without
a gap slot needs no limbs, so it adds no range maps or tables. -/
@[nospecialize] def depthConfig [Field F] [DecidableEq F] (modulus : Nat) (program : Program F)
    {artifact : Optimized.Artifact F} (physical : Physical.Prepared artifact) :
    Except String (Depth.Config × Depth.Structural.Plan) := do
  let base := Depth.planPrepared physical (depthLimbs modulus)
  let (cfg, measures) :=
    Depth.Structural.plan base physical.system program physical.representative
  let cfg := if cfg.plans.any (fun (_, plan) => plan.slots.contains .gap) then cfg
    else { cfg with limbs := [] }
  unless Depth.Structural.certify cfg physical.system do
    throw "the depth plan does not certify (Depth.Structural.certify)"
  unless Depth.Structural.check cfg program physical.representative measures do
    throw "the depth plan's measures do not check (Depth.Structural.check)"
  return (cfg, measures)

/-- The execution bytecode with the depth pass's range maps and their tables
(`Depth.rangeDecl`, `Depth.rangeTables`) appended, so that their callable IDs
follow every original callable. Execution never calls them; witness
population counts their uses. -/
def depthBytecode [NatCast F] (cfg : Depth.Config) (bytecode : Execution.Bytecode F) :
    Execution.Bytecode F :=
  let widths := cfg.limbs.dedup
  let base := bytecode.tables.length
  { bytecode with
    tables := bytecode.tables ++ widths.flatMap fun width =>
      [⟨Depth.rangeInputs width, .tuple [.field], (List.range (2 ^ width)).map fun n => [(n : F)]⟩,
       ⟨Depth.rangeUnits width, .tuple [], (List.range (2 ^ width)).map fun _ => []⟩]
    maps := bytecode.maps ++ widths.zipIdx.map fun (width, i) =>
      ⟨Depth.rangeName width, [.field], .tuple [], base + 2 * i, base + 2 * i + 1⟩ }

/-- Each call slot's kind and first new column, in send order, as
`Depth.compileChip` allocates them. -/
def slotColumns (limbs : List Nat) : Nat → List Depth.SlotKind → List (Depth.SlotKind × Nat)
  | _, [] => []
  | column, kind :: rest => (kind, column) :: slotColumns limbs (column + kind.width limbs) rest

/-- Population metadata of a depth chip, from its physical source chip: the
depth column of a recursive chip, its SCC rank, and one slot per original
send (the limb range checks follow those sends). -/
def putDepth (cfg : Depth.Config) (source : Circuit.Chip F) : PutM Unit := do
  let plan := cfg.plan source.name
  option (if plan.recursive then some source.numVars else none) nat
  nat (cfg.rank source.name)
  list (slotColumns cfg.limbs (plan.base source) plan.slots) fun (kind, column) =>
    match kind with
    | .plain => u8 0
    | .exact => u8 1
    | .gap => do u8 2; nat column
    | .external => do u8 3; nat column

/-- The depth configuration of `physical` and the bytecode the package
carries: `exported`'s with the depth pass's range maps (`depthBytecode`).
Every map of `program` must be an exported map, so that the package's map
names cover the map claims of the circuits. -/
@[nospecialize] def exportBytecode [Field F] [DecidableEq F] (modulus : Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (exported : Execution.Export F) (replays : Option (List (Except String (Replay F))) := none) :
    Except String (Depth.Config × Depth.Structural.Plan × Execution.Bytecode F) := do
  let original := exported.bytecode
  unless program.functions.length == artifact.layouts.length && program.functions.length == original.functions.length do
    throw "trace program/function count mismatch"
  if let some replays := replays then
    unless replays.length == program.functions.length do throw "trace replay count mismatch"
  let (cfg, measures) ← depthConfig modulus program physical
  unless program.maps.all (fun m => original.maps.any (·.name == m.name)) do
    throw "a program map is not among the exported maps"
  return (cfg, measures, depthBytecode cfg original)

/-- Linear-time duplicate check for exported callable, circuit, and group names. -/
def allDistinctNames (xs : List String) : Bool :=
  (xs.foldl (fun (seen, ok) s =>
    if !ok || seen.contains s then (seen, false)
    else (seen.insert s, true)) (({} : Std.HashSet String), true)).2

/-- Verify that every memory lookup payload width in `chips` fits strictly below `modulus`,
preventing width-tag wraparound in LogUp ROM channel tags (`S7-09`). -/
def allMemWidthsBelowModulus {F : Type} (modulus : Nat) (chips : List (Circuit.Chip F)) : Bool :=
  chips.all fun c => c.memory.all fun m => decide (m.value.words.length < modulus)

theorem allMemWidthsBelowModulus_sound {F : Type} {modulus : Nat} {chips : List (Circuit.Chip F)}
    (h : allMemWidthsBelowModulus modulus chips = true) :
    ∀ c ∈ chips, ∀ m ∈ c.memory, m.value.words.length < modulus := by
  simp only [allMemWidthsBelowModulus, List.all_eq_true, decide_eq_true_eq] at h
  exact h

/-- Fast non-enables portion of the exporter safety gate (`exportSafetyOk`), shared directly
by both pure (`exportTraceSection`, `exportTraceCore`, `exportTraceSectionWithVectorize`)
and parallel timed IO (`exportPreparedPlanTimedIO`, `exportPreparedPlanTimedWithVectorizeIO`)
paths so no safety predicate can silently diverge between pure and IO exporters (`S7-07`, `S7-09`). -/
def exportCoreSafetyOk [Field F] [DecidableEq F]
    (modulus : Nat) (program : Program F) {artifact : Optimized.Artifact F}
    (physical : Physical.Prepared artifact)
    (cfg : Depth.Config) (measures : Depth.Structural.Plan)
    (callableNames : List String)
    (chips : List (Circuit.Chip F)) {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id) : Bool :=
  physical.checkDepthPlan program cfg measures plan &&
    allDistinctNames callableNames &&
    allDistinctNames (chips.map (·.name) ++ plan.groups.map (·.checked.layout.name)) &&
    allMemWidthsBelowModulus modulus chips

/-- Executable exporter safety gate checked before emitting trace bytes:
depth-grouped plan certificate, distinct callable names, distinct circuit and
group names, memory lookup payload widths strictly below `modulus` (`S7-09`), and
booleanity of every send and memory enable across all exported chips. -/
def exportSafetyOk [Field F] [DecidableEq F]
    (modulus : Nat) (program : Program F) {artifact : Optimized.Artifact F}
    (physical : Physical.Prepared artifact)
    (cfg : Depth.Config) (measures : Depth.Structural.Plan)
    (callableNames : List String)
    (chips : List (Circuit.Chip F)) {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id) : Bool :=
  exportCoreSafetyOk modulus program physical cfg measures callableNames chips plan &&
    Dedup.parAllChunked 8 Tiling.Bridge.checkChipEnables chips

/-- Unpack every machine-checked guarantee established by `exportSafetyOk = true`. -/
theorem exportSafetyOk_sound [Field F] [DecidableEq F]
    {modulus : Nat} {program : Program F} {artifact : Optimized.Artifact F}
    {physical : Physical.Prepared artifact}
    {cfg : Depth.Config} {measures : Depth.Structural.Plan}
    {callableNames : List String}
    {chips : List (Circuit.Chip F)} {id : String → Except String Nat}
    {plan : Grouping.Plan (Depth.system cfg physical.system) id}
    (h : exportSafetyOk modulus program physical cfg measures callableNames chips plan = true) :
    physical.checkDepthPlan program cfg measures plan = true ∧
      allDistinctNames callableNames = true ∧
      allDistinctNames (chips.map (·.name) ++ plan.groups.map (·.checked.layout.name)) = true ∧
      allMemWidthsBelowModulus modulus chips = true ∧
      (∀ c ∈ chips, ∀ m ∈ c.memory, m.value.words.length < modulus) ∧
      (∀ c ∈ chips, Tiling.Bridge.checkChipEnables c = true) := by
  simp only [exportSafetyOk, exportCoreSafetyOk, Dedup.parAllChunked_eq_all,
    Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hdp, hdc⟩, hdg⟩, hmem⟩, hen⟩ := h
  exact ⟨hdp, hdc, hdg, hmem, allMemWidthsBelowModulus_sound hmem, hen⟩

/-- Specific error message when `exportSafetyOk` rejects an export. -/
def exportSafetyError [Field F] [DecidableEq F]
    (modulus : Nat) (program : Program F) {artifact : Optimized.Artifact F}
    (physical : Physical.Prepared artifact)
    (cfg : Depth.Config) (measures : Depth.Structural.Plan)
    (callableNames : List String)
    (chips : List (Circuit.Chip F)) {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id) : String :=
  if !physical.checkDepthPlan program cfg measures plan then
    "depth-grouped plan failed executable safety certificate (Physical.Prepared.checkDepthPlan)"
  else if !allDistinctNames callableNames then
    "duplicate callable name in exported bytecode"
  else if !allDistinctNames (chips.map (·.name) ++ plan.groups.map (·.checked.layout.name)) then
    "duplicate circuit or group name in exported trace section"
  else if !allMemWidthsBelowModulus modulus chips then
    match chips.find? fun c => !(c.memory.all fun m => decide (m.value.words.length < modulus)) with
    | some c => s!"memory lookup width meets or exceeds field modulus {modulus} in exported circuit {c.name}"
    | none => s!"memory lookup width meets or exceeds field modulus {modulus} in exported trace section"
  else
    match chips.find? fun c => !Tiling.Bridge.checkChipEnables c with
    | some c => s!"non-boolean lookup enable in exported circuit {c.name}"
    | none => "exported trace section failed safety gate"

/-- Shared pure callable-ID numbering built from `bytecode`: functions followed by maps. -/
def buildCallableLookup {F : Type} (bytecode : Execution.Bytecode F) :
    List String × Std.HashMap String Nat × (String → Except String Nat) :=
  let callableNames := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  let callableMap : Std.HashMap String Nat :=
    callableNames.zipIdx.foldl (init := {}) fun m (nm, idx) =>
      if m.contains nm then m else m.insert nm idx
  let id : String → Except String Nat := fun name => match callableMap[name]? with
    | some idx => pure idx
    | none => throw s!"unknown grouped callable {name}"
  (callableNames, callableMap, id)

/-- Shared pure group-candidate selection over `system.chips`, deduplicating representative
names and excluding entrypoints and tiny singletons. -/
def selectGroupingCandidates {F : Type} [Field F] [DecidableEq F]
    {artifact : Optimized.Artifact F} (physical : Physical.Prepared artifact)
    (system : Circuit.System F) (groups : List (String × List String)) :
    List (String × List (Circuit.Chip F)) :=
  Id.run do
    let mut used : List String := []
    let mut selected : List (String × List (Circuit.Chip F)) := []
    for (name, names) in groups do
      let names := (names.map physical.representative).dedup
      let chips := system.chips.filter fun c =>
        names.contains c.name && !used.contains c.name && !artifact.entries.contains c.name
      match chips with
      | [] => continue
      | [c] =>
        if name == c.name || c.sends.length + c.memory.length < 2 then continue
        used := used ++ [c.name]
        selected := selected ++ [(name, [c])]
      | _ =>
        used := used ++ chips.map (·.name)
        selected := selected ++ [(name, chips)]
    return selected

/-- Serialize the population plans, activated depth chips, and checked function
groups into the format-v3 trace section byte array. Shared by pure
`exportTraceCore` and `exportTraceSectionWithVectorize`. -/
def serializeTraceSection [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (original : Execution.Bytecode F) (cfg : Depth.Config)
    (system : Circuit.System F) {id : String → Except String Nat}
    (plan : Grouping.Plan system id)
    (replays : Option (List (Except String (Replay F))) := none) : Except String ByteArray := do
  let replaysArr := replays.map List.toArray
  Ixon.run do
    nat planVersion
    encoding.putModulus modulus
    nats cfg.limbs
    withNodesWithEncoding encoding (modulus := some modulus) do
      listP ((program.functions.zip artifact.layouts).zip original.functions).zipIdx
          fun (((func, layout), code), index) => do
        unless func.name == code.name do throw "trace bytecode function order mismatch"
        let replay ← match replaysArr with
          | some arr => MonadExcept.ofExcept (arr[index]?.getD (throw "missing trace replay"))
          | none => MonadExcept.ofExcept (replayFunction program artifact.config func
              (artifact.entries.contains func.name))
        putFunctionOf encode artifact.config func replay layout (physical.representative func.name) code
      listP (system.chips.zip physical.system.chips) fun (chip, source) => do
        putChip encode chip
        putDepth cfg source
      listP plan.groups fun p => putGroup encode p.checked.layout

/-- True when single-chip `C2` lookup-slot compaction strictly reduces the
lookup count of `c` without increasing quotient degree `q` and strictly reduces
total base-field FFT width `W1 + W2 + extDegree * q` at the given STARK
`(blowup, extDegree)` parameters (defaults `(4, 5)`; pass `blowup := 8, extDegree := 5`
for Protocol v7 `logBlowup = 3`, `ExtVal5`). -/
private def singletonC2Profitable [Field F] [DecidableEq F]
    (c : Circuit.Chip F) (layout : Grouping.Layout F)
    (blowup : Nat := 4) (extDegree : Nat := 5) : Bool :=
  let origLookups := c.sends.length + c.memory.length
  if !(layout.sends.length < origLookups) then false
  else
    let (s2Orig, qOrig) := Grouping.chipRetuneShape c blowup extDegree
    let (s2New, qNew) := Grouping.layoutRetuneShape layout blowup extDegree
    qNew ≤ qOrig &&
      (layout.width + s2New + extDegree * qNew) < (c.numVars + s2Orig + extDegree * qOrig)

/-- Serialize the supplied depth and grouping plan with the population replay and all
exporter safety checks. The untrusted group selection has already finished at this point. -/
@[nospecialize] def exportSelectedTrace [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat) (program : Program F) (artifact : Optimized.Artifact F)
    (physical : Physical.Prepared artifact) (original : Execution.Bytecode F)
    (cfg : Depth.Config) (measures : Depth.Structural.Plan) (bytecode : Execution.Bytecode F)
    {id : String → Except String Nat} (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    (replays : Option (List (Except String (Replay F))) := none) : Except String ByteArray := do
  let system := Depth.system cfg physical.system
  let callableNames := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  -- Enforce all executable exporter safety certificates (`PlanCertificate`, both
  -- halves of the depth certificate, `cfg.bits ≤ 24`, `Plan.WellFormedActivation`,
  -- callable/circuit/group name distinctness, and boolean lookup enables) before
  -- emitting bytes.
  unless Grouping.checkPlanCertificate system plan.singles plan.groups do
    throw "grouping partition failed executable certificate check (Grouping.checkPlanCertificate)"
  unless exportSafetyOk modulus program physical cfg measures callableNames system.chips plan do
    throw (exportSafetyError modulus program physical cfg measures callableNames system.chips plan)
  let replaysArr := replays.map List.toArray
  let trace ← Ixon.run do
    nat planVersion
    encoding.putModulus modulus
    nats cfg.limbs
    withNodesWithEncoding encoding (modulus := some modulus) do
      listP ((program.functions.zip artifact.layouts).zip original.functions).zipIdx
          fun (((func, layout), code), index) => do
        unless func.name == code.name do throw "trace bytecode function order mismatch"
        let replay ← match replaysArr with
          | some arr => MonadExcept.ofExcept (arr[index]?.getD (throw "missing trace replay"))
          | none => MonadExcept.ofExcept (replayFunction program artifact.config func
              (artifact.entries.contains func.name))
        putFunctionOf encode artifact.config func replay layout (physical.representative func.name) code
      listP (system.chips.zip physical.system.chips) fun (chip, source) => do
        putChip encode chip
        putDepth cfg source
      listP plan.groups fun p => putGroup encode p.checked.layout
  return trace

/-- The trace section for the depth configuration `cfg`, exempt-SCC measures
`measures`, and the package bytecode `bytecode` (`exportBytecode`): population
plans for every function of `original`, the activated depth circuits
(`Depth.system` of the physical circuits), and the checked function groups over
them. Supports both multi-member groups and profitable singleton `C2` lookup
compaction groups (`chips.length == 1` with `singletonC2Profitable`). -/
@[nospecialize] def exportTraceSection [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (original : Execution.Bytecode F) (cfg : Depth.Config) (measures : Depth.Structural.Plan)
    (bytecode : Execution.Bytecode F)
    (groups : List (String × List String) := [])
    (replays : Option (List (Except String (Replay F))) := none)
    (c2Blowup : Nat := 4) (c2ExtDegree : Nat := 5) : Except String ByteArray := do
  let system := Depth.system cfg physical.system
  let callableNames := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  let callableMap : Std.HashMap String Nat :=
    callableNames.zipIdx.foldl (init := {}) fun m (nm, idx) =>
      if m.contains nm then m else m.insert nm idx
  let id := fun name => match callableMap[name]? with
    | some idx => pure idx
    | none => throw s!"unknown grouped callable {name}"
  let mut used : List String := []
  let mut selected : List (String × List (Circuit.Chip F)) := []
  for (name, names) in groups do
    let names := (names.map physical.representative).dedup
    let chips := system.chips.filter fun c =>
      names.contains c.name && !used.contains c.name && !artifact.entries.contains c.name
    match chips with
    | [] => continue
    | [c] =>
      if name == c.name || c.sends.length + c.memory.length < 2 then continue
      used := used ++ [c.name]
      selected := selected ++ [(name, [c])]
    | _ =>
      used := used ++ chips.map (·.name)
      selected := selected ++ [(name, chips)]
  let packedOpt ← selected.parMapM fun (name, chips) => do
    let res ← Grouping.compile name id chips (maxDegree := artifact.config.maxDegree)
    match chips with
    | [c] =>
      if singletonC2Profitable c res.layout c2Blowup c2ExtDegree then
        return some (⟨[c], res⟩ : Grouping.Packed F id)
      else
        return none
    | cs => return some (⟨cs, res⟩ : Grouping.Packed F id)
  let plan ← Grouping.preparePlan system id (packedOpt.filterMap _root_.id)
  exportSelectedTrace encoding modulus encode program artifact physical original cfg measures
    bytecode plan replays

/-- Certified output of the pure trace export core (`exportTraceCore`), bundling
the depth config, measures, bytecode, callable numbering, checked grouping plan,
serialized trace section bytes, and machine-checked proofs of `checkPlanCertificate`
and `exportSafetyOk`. -/
structure ExportTraceCoreResult (F : Type) [Field F] [DecidableEq F]
    (modulus : Nat) (program : Program F) {artifact : Optimized.Artifact F}
    (physical : Physical.Prepared artifact) where
  cfg : Depth.Config
  measures : Depth.Structural.Plan
  bytecode : Execution.Bytecode F
  callableNames : List String
  id : String → Except String Nat
  plan : Grouping.Plan (Depth.system cfg physical.system) id
  traceBytes : ByteArray
  planCert : Grouping.checkPlanCertificate (Depth.system cfg physical.system)
    plan.singles plan.groups = true
  safetyOk : exportSafetyOk modulus program physical cfg measures
    callableNames (Depth.system cfg physical.system).chips plan = true

/-- Shared pure certified trace-export core (`S7-07`): computes `(cfg, measures, bytecode)`
via `exportBytecode`, selects and compiles grouping candidates via `buildCallableLookup` and
`selectGroupingCandidates`, enforces `Grouping.checkPlanCertificate` and `exportSafetyOk`
(including `allMemWidthsBelowModulus` and `checkChipEnables`), and emits bytes via
`serializeTraceSection`. -/
def exportTraceCore [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F)
    (physical : Physical.Prepared artifact)
    (exported : Execution.Export F)
    (groups : List (String × List String) := [])
    (replays : Option (List (Except String (Replay F))) := none)
    (c2Blowup : Nat := 4) (c2ExtDegree : Nat := 5) :
    Except String (ExportTraceCoreResult F modulus program physical) := do
  let (cfg, measures, bytecode) ← exportBytecode modulus program artifact physical exported replays
  let system := Depth.system cfg physical.system
  let (callableNames, _, id) := buildCallableLookup bytecode
  let selected := selectGroupingCandidates physical system groups
  let packedOpt ← selected.parMapM fun (name, chips) => do
    let res ← Grouping.compile name id chips (maxDegree := artifact.config.maxDegree)
    match chips with
    | [c] =>
      if singletonC2Profitable c res.layout c2Blowup c2ExtDegree then
        return some (⟨[c], res⟩ : Grouping.Packed F id)
      else
        return none
    | cs => return some (⟨cs, res⟩ : Grouping.Packed F id)
  let plan ← Grouping.preparePlan system id (packedOpt.filterMap _root_.id)
  if hcert : Grouping.checkPlanCertificate system plan.singles plan.groups = true then
    if hsafety : exportSafetyOk modulus program physical cfg measures callableNames system.chips plan = true then
      let traceBytes ← serializeTraceSection encoding modulus encode program artifact physical
        exported.bytecode cfg system plan replays
      return ExportTraceCoreResult.mk cfg measures bytecode callableNames id plan traceBytes
        hcert hsafety
    else
      throw (exportSafetyError modulus program physical cfg measures callableNames system.chips plan)
  else
    throw "grouping partition failed executable certificate check (Grouping.checkPlanCertificate)"

/-- Timed `IO` wrapper delegating directly to the certified pure core `exportTraceCore`
(which runs grouping and enable verification in parallel via `parMapM` and `parAllChunked`
and bundles kernel-checked `planCert` and `safetyOk` proofs), guaranteeing byte-identical
output with zero duplicated safety or serialization logic. -/
@[nospecialize] def exportPreparedPlanTimedIO [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (exported : Execution.Export F) (groups : List (String × List String) := [])
    (replays : Option (List (Except String (Replay F))) := none)
    (quiet : Bool := false)
    (c2Blowup : Nat := 4) (c2ExtDegree : Nat := 5) :
    IO (Execution.Export F × ByteArray) := do
  let t0 ← IO.monoMsNow
  let res ← IO.ofExcept (exportTraceCore encoding modulus encode program artifact physical
    exported groups replays c2Blowup c2ExtDegree)
  let t1 ← IO.monoMsNow
  unless quiet do
    IO.println s!"export-plan: total={t1 - t0}ms (groups={res.plan.groups.length}, \
      singles={res.plan.singles.length}, bytes={res.traceBytes.size})"
  return ({ exported with bytecode := res.bytecode }, res.traceBytes)

/-- The trace section of an artifact (`exportTraceSection`), with `exported`
carrying the range maps (`exportBytecode`), which the package must carry. -/
@[nospecialize] def exportPreparedPlanWithEncoding [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (exported : Execution.Export F) (groups : List (String × List String) := [])
    (replays : Option (List (Except String (Replay F))) := none)
    (c2Blowup : Nat := 4) (c2ExtDegree : Nat := 5) :
    Except String (Execution.Export F × ByteArray) := do
  let (cfg, measures, bytecode) ← exportBytecode modulus program artifact physical exported replays
  let trace ← exportTraceSection encoding modulus encode program artifact physical exported.bytecode cfg
    measures bytecode groups replays c2Blowup c2ExtDegree
  return ({ exported with bytecode }, trace)

/-- The version-two trace section with UInt64 field values. -/
def exportPreparedPlan [Field F] [DecidableEq F] (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (exported : Execution.Export F) (groups : List (String × List String) := [])
    (replays : Option (List (Except String (Replay F))) := none) :
    Except String (Execution.Export F × ByteArray) :=
  exportPreparedPlanWithEncoding .narrow modulus encode program artifact physical exported groups replays

/-- `exportPreparedPlan` after physical deduplication of `artifact`. -/
def exportPlan [Field F] [DecidableEq F] (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (exported : Execution.Export F)
    (groups : List (String × List String) := []) :
    Except String (Execution.Export F × ByteArray) := do
  exportPreparedPlan modulus encode program artifact (← Physical.prepare artifact) exported groups

/-- Parallel variant of `exportPreparedPlan` (`A8`). Evaluates per-function
population replays concurrently via `Task.spawn` and delegates to
`exportPreparedPlan` (which compiles groups in parallel and encodes a single
format-v2 shared `NodePool`), producing a byte-for-byte identical trace section
without altering pure `exportPreparedPlan` or `Optimized.compile`. -/
def exportPreparedPlanPar [Field F] [DecidableEq F] (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (exported : Execution.Export F) (groups : List (String × List String) := []) :
    Except String (Execution.Export F × ByteArray) := do
  let replays := (program.functions.map fun func =>
    Task.spawn (prio := .default) fun _ =>
      replayFunction program artifact.config func (artifact.entries.contains func.name)).map (·.get)
  exportPreparedPlan modulus encode program artifact physical exported groups (some replays)

/-- `exportPreparedPlanPar` after physical deduplication of `artifact`. -/
def exportPlanPar [Field F] [DecidableEq F] (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (exported : Execution.Export F)
    (groups : List (String × List String) := []) :
    Except String (Execution.Export F × ByteArray) := do
  exportPreparedPlanPar modulus encode program artifact (← Physical.prepare artifact) exported groups

/-- A trace section for a version-three wide-field package. The caller must
pair it with `Artifact.packageWide`, which selects the corresponding decoder. -/
def exportPlanWide [Field F] [DecidableEq F] (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (exported : Execution.Export F)
    (groups : List (String × List String) := []) : Except String (Execution.Export F × ByteArray) := do
  exportPreparedPlanWithEncoding .wide modulus encode program artifact
    (← Physical.prepare artifact) exported groups

private def exprWeight : Expr F → Nat
  | .literal _ | .var _ => 1
  | .tuple xs | .construct _ _ xs | .call _ xs => 1 + (xs.map exprWeight).sum
  | .project x _ | .store x | .load x | .hint _ x _ | .neg x => 1 + exprWeight x
  | .binary .mul x b => 2 + exprWeight x + exprWeight b
  | .letValue _ x b | .binary _ x b | .assertEq _ x b | .ptrEq x b => 1 + exprWeight x + exprWeight b
  | .matchValue x arms =>
      1 + exprWeight x + arms.length * arms.length + (arms.map fun a => exprWeight a.2).sum
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; first | omega | cases ‹_ × _›; simp_all only [Prod.mk.sizeOf_spec]; omega

private def scatterTasks {β : Type} (out : Array (Option β)) :
    List (Nat × Task (Except String β)) → Except String (Array (Option β))
  | [] => .ok out
  | (i, t) :: rest => do
      let v ← t.get
      scatterTasks (out.setIfInBounds i (some v)) rest

private def parMapMLpt {α β : Type} (weight : α → Nat) (xs : List α)
    (f : α → Except String β) : Except String (List β) := do
  let xsArr := xs.toArray
  let weights := xsArr.map weight
  let orderIdx := (Array.range xsArr.size).qsort fun i j => weights[i]! > weights[j]!
  let tasks := orderIdx.toList.filterMap fun i =>
    xsArr[i]?.map fun x => (i, Task.spawn (prio := .default) fun _ => f x)
  let out ← scatterTasks (Array.replicate xsArr.size none) tasks
  out.toList.mapM fun
    | some v => .ok v
    | none => .error "internal LPT task ordering error"

private theorem scatterTasks_spec {α β : Type} {xsArr : Array α} {f : α → Except String β}
    {tasks : List (Nat × Task (Except String β))} {out res : Array (Option β)}
    (hrun : scatterTasks out tasks = .ok res)
    (htasks : ∀ p ∈ tasks, ∃ x, xsArr[p.1]? = some x ∧ p.2.get = f x)
    (hsz : out.size = xsArr.size)
    (hinv : ∀ (j : Nat) v, out[j]? = some (some v) → ∃ x, xsArr[j]? = some x ∧ f x = .ok v) :
    res.size = xsArr.size ∧
      (∀ (j : Nat) v, res[j]? = some (some v) → ∃ x, xsArr[j]? = some x ∧ f x = .ok v) := by
  induction tasks generalizing out with
  | nil =>
      cases hrun
      exact ⟨hsz, hinv⟩
  | cons p rest ih =>
      rcases p with ⟨i, t⟩
      unfold scatterTasks at hrun
      obtain ⟨v, hv, hrest⟩ := except_bind_ok.mp hrun
      have hp := htasks (i, t) (List.mem_cons.mpr (Or.inl rfl))
      rcases hp with ⟨x, hx, hget⟩
      have hfx : f x = .ok v := hget.symm.trans hv
      refine ih hrest (fun q hq => htasks q (List.mem_cons.mpr (Or.inr hq)))
        (by rw [Array.size_setIfInBounds]; exact hsz) ?_
      intro j w hjw
      by_cases hij : i = j
      · subst hij
        rw [Array.getElem?_setIfInBounds_self] at hjw
        split at hjw
        · cases hjw
          exact ⟨x, hx, hfx⟩
        · cases hjw
      · rw [Array.getElem?_setIfInBounds_ne hij] at hjw
        exact hinv j w hjw

private theorem forall₂_of_mapM_ok' {ε α β : Type} {f : α → Except ε β}
    {xs : List α} {ys : List β} (mapped : xs.mapM f = .ok ys) :
    List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil => simp only [List.mapM_nil] at mapped; cases mapped; exact .nil
  | cons x xs ih =>
      cases hx : f x with
      | error error => simp [hx] at mapped; cases mapped
      | ok y =>
          cases hxs : xs.mapM f with
          | error error => simp [hx, hxs] at mapped; cases mapped
          | ok rest =>
              simp [hx, hxs] at mapped
              cases mapped
              exact .cons hx (ih hxs)

private theorem eq_map_some_of_mapM_extract {β : Type} {err : String}
    {opts : List (Option β)} {ys : List β}
    (h : opts.mapM (fun | some v => Except.ok v | none => Except.error err) = Except.ok ys) :
    opts = ys.map some := by
  have hfor := forall₂_of_mapM_ok' h
  clear h
  induction hfor with
  | nil => rfl
  | @cons o y os ys ho _ ih =>
      cases o with
      | none => cases ho
      | some v =>
          cases ho
          simp [ih]

private theorem forall₂_of_getElem?_spec {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length)
    (hget : ∀ (j : Nat) x y, xs[j]? = some x → ys[j]? = some y → R x y) :
    List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact .nil
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          refine .cons (hget 0 x y (by simp) (by simp)) (ih (by simpa using hlen) ?_)
          intro j a b ha hb
          exact hget (j + 1) a b (by simpa using ha) (by simpa using hb)

private theorem parMapMLpt_spec {α β : Type} {weight : α → Nat} {xs : List α}
    {f : α → Except String β} {ys : List β}
    (h : parMapMLpt weight xs f = .ok ys) :
    List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  unfold parMapMLpt at h
  dsimp only at h
  obtain ⟨out, hscat, hmap⟩ := except_bind_ok.mp h
  have hinit : ∀ (j : Nat) v, (Array.replicate xs.toArray.size (none : Option β))[j]? = some (some v) →
      ∃ x, xs.toArray[j]? = some x ∧ f x = .ok v := by
    intro j v hj
    rw [Array.getElem?_replicate] at hj
    split at hj <;> cases hj
  obtain ⟨hsz, hout⟩ := scatterTasks_spec (xsArr := xs.toArray) (f := f) hscat (by
    intro p hp
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hp
    cases hx : xs.toArray[i]? with
    | none => simp [hx] at hi
    | some x =>
        simp only [hx, Option.map_some, Option.some.injEq] at hi
        subst hi
        exact ⟨x, hx, rfl⟩) (by simp only [Array.size_replicate]) hinit
  have hopts : out.toList = ys.map some := eq_map_some_of_mapM_extract hmap
  have hlen : xs.length = ys.length := by
    have h1 : out.toList.length = ys.length := by rw [hopts, List.length_map]
    have h2 : out.toList.length = out.size := by simp only [Array.length_toList]
    have h3 : xs.toArray.size = xs.length := by simp only [List.size_toArray]
    omega
  apply forall₂_of_getElem?_spec hlen
  intro j x y hx hy
  have hjOut : out[j]? = some (some y) := by
    rw [← Array.getElem?_toList, hopts, List.getElem?_map, hy]
    rfl
  obtain ⟨x', hx', hfx'⟩ := hout j y hjOut
  rw [List.getElem?_toArray] at hx'
  have hxeq : x' = x := Option.some.inj (hx'.symm.trans hx)
  subst hxeq
  exact hfx'

/-- Result of `compileAndReplayPar`, carrying the already-proved `typecheck`
certificate so downstream execution bytecode compilation skips re-checking. -/
structure CompiledPar (F : Type) [Field F] [DecidableEq F] where
  program : Program F
  typechecked : typecheck program = .ok ()
  artifact : Artifact F
  replays : List (Except String (Replay F))
  maxChosenDegree : Nat

private def layoutAndReplayFromSrc [Field F] [DecidableEq F]
    (config : Config) (perChipDegreeBudget : Bool) (logBlowup extDegree : Nat) (isZk : Bool)
    (src : Compiler.Result F) : Except String (LaidOutChip F × Replay F × Nat) := do
  if perChipDegreeBudget then
    let (chosenCfg, laid, _) ←
      DegreeBudget.layOutQuotientAwareWithReplay src.chip logBlowup config extDegree isZk
    let replay : Replay F := ⟨src, laid.degreeState, laid.layout, laid.chip, laid.columns, laid.matAssigns⟩
    pure (laid.toCheckedLayout.toLaidOutChip, replay, chosenCfg.maxDegree)
  else
    let pre ← preDegree config src.chip
    let laid ← checkedLayOutFromPreWithReplay config src.chip pre
    let replay : Replay F := ⟨src, laid.degreeState, laid.layout, laid.chip, laid.columns, laid.matAssigns⟩
    pure (laid.toCheckedLayout.toLaidOutChip, replay, config.maxDegree)

private theorem layoutAndReplayFromSrc_checked [Field F] [DecidableEq F]
    {config : Config} {perChipDegreeBudget : Bool} {logBlowup extDegree : Nat} {isZk : Bool}
    {src : Compiler.Result F} {laidOut : LaidOutChip F} {replay : Replay F} {deg : Nat}
    (h : layoutAndReplayFromSrc config perChipDegreeBudget logBlowup extDegree isZk src =
      .ok (laidOut, replay, deg)) :
    ∃ cl : CheckedLayout src.chip, cl.toLaidOutChip = laidOut := by
  unfold layoutAndReplayFromSrc at h
  split at h
  · obtain ⟨⟨_, laid, _⟩, _, hret⟩ := except_bind_ok.mp h
    obtain ⟨rfl, _⟩ := Prod.mk.inj (except_pure_ok.mp hret)
    exact ⟨laid.toCheckedLayout, rfl⟩
  · obtain ⟨pre, _, rest₁⟩ := except_bind_ok.mp h
    obtain ⟨laid, _, hret⟩ := except_bind_ok.mp rest₁
    obtain ⟨rfl, _⟩ := Prod.mk.inj (except_pure_ok.mp hret)
    exact ⟨laid.toCheckedLayout, rfl⟩

private def layoutAndReplayOne [Field F] [DecidableEq F]
    (ctx : Optimized.Compiler.Ctx F) (entries : List String)
    (compileCfg config : Config)
    (perChipDegreeBudget : Bool) (logBlowup extDegree : Nat) (isZk : Bool)
    (func : Function F) : Except String (LaidOutChip F × Replay F × Nat) := do
  let src ← Compiler.functionFast ctx compileCfg func (entries.contains func.name)
  layoutAndReplayFromSrc config perChipDegreeBudget logBlowup extDegree isZk src

private theorem layoutAndReplayOne_valid [Field F] [DecidableEq F]
    {program : Program F} (htc : typecheck program = .ok ())
    {entries : List String} {compileCfg config : Config} {maxDeg : Nat}
    (hlo : 3 ≤ compileCfg.maxDegree) (hhi : compileCfg.maxDegree ≤ maxDeg)
    {perChipDegreeBudget : Bool} {logBlowup extDegree : Nat} {isZk : Bool}
    {func : Function F} (hmem : func ∈ program.functions)
    {laidOut : LaidOutChip F} {replay : Replay F} {deg : Nat}
    (h : layoutAndReplayOne (Optimized.Compiler.Ctx.ofProgram program) entries
      compileCfg config perChipDegreeBudget logBlowup extDegree isZk func =
      .ok (laidOut, replay, deg)) :
    FunctionValid program entries maxDeg func laidOut := by
  unfold layoutAndReplayOne at h
  obtain ⟨src, hsrc, hlay⟩ := except_bind_ok.mp h
  have hfn := Compiler.functionFast_chip_eq htc hmem hsrc
  obtain ⟨cl, hcl⟩ := layoutAndReplayFromSrc_checked hlay
  exact ⟨compileCfg, src.chip, cl, hlo, hhi, hfn, hcl⟩

private def finishCompiledPar [Field F] [DecidableEq F]
    (program : Program F) (htc : typecheck program = .ok ()) (entries : List String)
    (config : Config) (perChipDegreeBudget : Bool)
    (pairs : List (LaidOutChip F × Replay F × Nat)) : Except String (CompiledPar F) := do
  let layouts := pairs.map (·.1)
  let replays := pairs.map (fun p => Except.ok p.2.1)
  let maxChosenDeg := pairs.foldl (fun acc p => max acc p.2.2) 3
  let artifactConfig : Config :=
    { config with maxDegree := if perChipDegreeBudget then maxChosenDeg else config.maxDegree }
  let initial : Circuit.System F := ⟨layouts.map (·.chip), program.enums, program.tables, program.maps⟩
  let deduplicate : Except String (Dedup.CheckedResult initial entries) :=
    if config.deduplicate then Dedup.run initial entries
    else Dedup.certify initial entries (Dedup.identity initial)
  let result ← deduplicate
  -- `result.certificate` already proves `Circuit.checkChips [] result.system.chips = .ok ()`
  -- (via parallel `Dedup.checkChipsOkFast`), so no third serial `checkChips` pass is needed.
  if h : Dedup.parAllChunked 64 (fun chip => decide
      (chip.stats.maxConstraintDegree ≤ artifactConfig.maxDegree ∧
       chip.stats.maxLookupDegree ≤ 2 ∧
       chip.maxLookupGuardDegree ≤ 1)) result.system.chips = true then
    let artifact : Artifact F := {
      config := artifactConfig, entries, layouts, system := result.system
      representatives := result.representatives, unmerged := initial
      deduplication := result.certificate
      degreeBound := by
        intro chip member
        rw [Dedup.parAllChunked_eq_all] at h
        exact of_decide_eq_true (List.all_eq_true.mp h chip member)
    }
    return { program, typechecked := htc, artifact, replays, maxChosenDegree := maxChosenDeg }
  else throw "optimized degree bound failed"

private theorem finishCompiledPar_spec [Field F] [DecidableEq F]
    {program : Program F} {htc : typecheck program = .ok ()} {entries : List String}
    {config : Config} {perChipDegreeBudget : Bool}
    {pairs : List (LaidOutChip F × Replay F × Nat)} {cp : CompiledPar F}
    (h : finishCompiledPar program htc entries config perChipDegreeBudget pairs = .ok cp) :
    cp.program = program ∧
    cp.artifact.entries = entries ∧
    cp.artifact.layouts = pairs.map (·.1) ∧
    cp.artifact.config.maxDegree =
      (if perChipDegreeBudget then pairs.foldl (fun acc p => max acc p.2.2) 3 else config.maxDegree) ∧
    cp.artifact.unmerged =
      ⟨cp.artifact.layouts.map (·.chip), program.enums, program.tables, program.maps⟩ := by
  unfold finishCompiledPar at h
  dsimp only at h
  obtain ⟨result, _, finished⟩ := except_bind_ok.mp h
  by_cases hall : Dedup.parAllChunked 64 (fun chip => decide
      (chip.stats.maxConstraintDegree ≤
         (if perChipDegreeBudget then pairs.foldl (fun acc p => max acc p.2.2) 3 else config.maxDegree) ∧
       chip.stats.maxLookupDegree ≤ 2 ∧
       chip.maxLookupGuardDegree ≤ 1)) result.system.chips = true
  · rw [dif_pos hall] at finished
    obtain rfl := except_pure_ok.mp finished
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [dif_neg hall] at finished
    cases finished

private theorem forIn_yield_ok' {ε α : Type} {f : α → PUnit → Except ε (ForInStep PUnit)} :
    ∀ {items : List α}, forIn items PUnit.unit f = .ok PUnit.unit →
      (∀ x s, f x PUnit.unit = .ok s → s = .yield PUnit.unit) →
      ∀ x ∈ items, ∃ s, f x PUnit.unit = .ok s
  | [], _, _, x, hx => by simp at hx
  | y :: ys, h, yields, x, hx => by
      rw [List.forIn_cons] at h
      cases hy : f y PUnit.unit with
      | error e => simp [hy, bind, Except.bind] at h
      | ok s =>
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨s, hy⟩
          · obtain rfl := yields y s hy
            simp only [hy, bind, Except.bind] at h
            exact forIn_yield_ok' h yields x hx

private theorem le_foldl_max {α : Type} (g : α → Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ xs.foldl (fun acc x => max acc (g x)) init
  | [], init => Nat.le_refl init
  | x :: xs, init => Nat.le_trans (Nat.le_max_left init (g x)) (le_foldl_max g xs (max init (g x)))

private theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    (himp : ∀ x y, x ∈ xs → R x y → S x y) : List.Forall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | @cons x y xs ys hxy _ ih =>
      exact .cons (himp x y (List.mem_cons.mpr (Or.inl rfl)) hxy)
        (ih fun a b ha hab => himp a b (List.mem_cons.mpr (Or.inr ha)) hab)

/-- Single-pass parallel compilation + population replay of an already-inlined,
already-typechecked `Program F`, with optional per-chip quotient-aware degree
budgeting (`DegreeBudget.layOutQuotientAwareWithReplay`). Certified by
`compileAndReplayParProgram_valid`. -/
@[nospecialize] def compileAndReplayParProgram [Field F] [DecidableEq F]
    (program : Program F) (htc : typecheck program = .ok ()) (entries : List String)
    (config : Config := {})
    (perChipDegreeBudget : Bool := false)
    (logBlowup : Nat := 2)
    (extDegree : Nat := DegreeBudget.v7ExtDegree)
    (isZk : Bool := false) :
    Except String (CompiledPar F) := do
  let effectiveMaxDeg :=
    if perChipDegreeBudget then DegreeBudget.effectiveMaxDegree logBlowup isZk
    else config.maxDegree
  if effectiveMaxDeg < 3 then
    throw "the optimized compiler requires a degree cap of at least three"
  for entry in entries do
    if (program.findFunction? entry).isNone then throw s!"unknown entrypoint {entry}"
    let _ ← (checkEntry program entry).mapError reprStr
  for declaration in program.enums do
    let _ ← (Circuit.checkEnumTags F declaration).mapError reprStr
  let ctx := Optimized.Compiler.Ctx.ofProgram program
  let compileCfg : Config :=
    if perChipDegreeBudget then { config with maxDegree := 3 } else config
  let pairs ← parMapMLpt (fun f => exprWeight f.body) program.functions
    (layoutAndReplayOne ctx entries compileCfg config perChipDegreeBudget logBlowup extDegree isZk)
  finishCompiledPar program htc entries config perChipDegreeBudget pairs

/-- Parallel trace export from an already-specialized, inlined, and typechecked program.
Uses certified single-pass `compileAndReplayParProgram` so each function is laid out
and replayed once instead of twice. -/
def exportPlanParallelFromInlinedWithEncoding [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (program : Program F) (htc : typecheck program = .ok ())
    (entries : List String) (exported : Execution.Export F)
    (groups : List (String × List String) := []) (config : Config := {}) :
    IO (Execution.Export F × ByteArray) := do
  let cp ← IO.ofExcept (compileAndReplayParProgram program htc entries config)
  let physical ← IO.ofExcept (Physical.prepare cp.artifact)
  exportPreparedPlanTimedIO encoding modulus encode program cp.artifact physical exported groups
    (some cp.replays) (quiet := true)

/-- Parallel trace export from an already-inlined program using the default narrow field encoding. -/
def exportPlanParallelFromInlined [Field F] [DecidableEq F] (modulus : Nat) (encode : F → Nat)
    (program : Program F) (htc : typecheck program = .ok ())
    (entries : List String) (exported : Execution.Export F)
    (groups : List (String × List String) := []) (config : Config := {}) :
    IO (Execution.Export F × ByteArray) :=
  exportPlanParallelFromInlinedWithEncoding .narrow modulus encode program htc entries exported groups config

/-- `exportPlan` of the generic program `source` with entries `entries`, as
`Generic.Specialized.compileOptimized` compiles it, using every core: the
certified layouts and population replays come from `compileAndReplayParProgram`
(proven valid by `compileAndReplayParProgram_valid`) in a single parallel pass. -/
def exportPlanParallelWithEncoding [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (source : Generic.Source F) (entries : List String) (exported : Execution.Export F)
    (groups : List (String × List String) := []) (config : Config := {}) :
    IO (Execution.Export F × ByteArray) := do
  let specialized ← IO.ofExcept (Generic.specializeWithKey encode source entries)
  let inlined ← IO.ofExcept (Inlining.prepareChecked specialized.program specialized.valid.1
    specialized.inlineNames entries)
  exportPlanParallelFromInlinedWithEncoding encoding modulus encode inlined.program inlined.valid.1
    entries exported groups config

/-- Parallel export with the default version-two field encoding. -/
def exportPlanParallel [Field F] [DecidableEq F] (modulus : Nat) (encode : F → Nat)
    (source : Generic.Source F) (entries : List String) (exported : Execution.Export F)
    (groups : List (String × List String) := []) (config : Config := {}) :
    IO (Execution.Export F × ByteArray) :=
  exportPlanParallelWithEncoding .narrow modulus encode source entries exported groups config

/-- Parallel export for an explicitly selected version-three wide package. -/
def exportPlanParallelWide [Field F] [DecidableEq F] (modulus : Nat) (encode : F → Nat)
    (source : Generic.Source F) (entries : List String) (exported : Execution.Export F)
    (groups : List (String × List String) := []) (config : Config := {}) :
    IO (Execution.Export F × ByteArray) :=
  exportPlanParallelWithEncoding .wide modulus encode source entries exported groups config

/-- Every artifact produced by `compileAndReplayParProgram` satisfies
`ArtifactValid` (with either uniform `config` or per-chip quotient-aware degree
budgets), enabling direct composition with Formal Aiur's end-to-end soundness
and completeness theorems without losing per-chip degree budgets. -/
theorem compileAndReplayParProgram_valid [Field F] [DecidableEq F]
    {program : Program F} {htc : typecheck program = .ok ()} {entries : List String}
    {config : Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool} {cp : CompiledPar F}
    (h : compileAndReplayParProgram program htc entries config perChipDegreeBudget
      logBlowup extDegree isZk = .ok cp) :
    cp.program = program ∧ ArtifactValid program entries cp.artifact := by
  unfold compileAndReplayParProgram at h
  dsimp only at h
  generalize heff :
      (if perChipDegreeBudget then DegreeBudget.effectiveMaxDegree logBlowup isZk
       else config.maxDegree) = effDeg at h
  split at h
  · simp [bind, Except.bind] at h
  · rename_i heffDeg
    simp only [pure_bind] at h
    obtain ⟨⟨⟩, entryLoop, rest₁⟩ := except_bind_ok.mp h
    have hentries : ∀ name ∈ entries, (program.findFunction? name).isSome = true := by
      intro name entry
      obtain ⟨_, step⟩ := forIn_yield_ok' entryLoop (by
        intro x s hs
        split at hs
        · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hs
        · cases e : Except.mapError reprStr (checkEntry program x) <;>
            simp [e, bind, Except.bind, pure, Except.pure] at hs
          exact hs.symm) name entry
      cases found : program.findFunction? name with
      | some _ => rfl
      | none => simp [found, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at step
    obtain ⟨⟨⟩, tagsLoop, rest₂⟩ := except_bind_ok.mp rest₁
    have htags : program.enums.tagsValid F = true := by
      apply (Declarations.tagsValid_spec program.enums).mpr
      have each := forIn_ok (items := program.enums)
        (action := fun declaration => (Circuit.checkEnumTags F declaration).mapError reprStr) (by
          have combined := congrArg (fun result : Except String PUnit => result >>= fun _ =>
            (pure () : Except String Unit)) tagsLoop
          simpa only [bind, Except.bind, pure, Except.pure] using combined)
      intro declaration member
      have accepted := each declaration member
      cases found : Circuit.checkEnumTags F declaration with
      | error error => simp [found, Except.mapError] at accepted
      | ok unit =>
          unfold Circuit.checkEnumTags at found
          split at found
          · assumption
          · cases found
    obtain ⟨pairs, hpairs, hfin⟩ := except_bind_ok.mp rest₂
    obtain ⟨hprog, hentriesEq, hlayoutsEq, hmaxDegEq, hunmerged⟩ := finishCompiledPar_spec hfin
    have hfor := parMapMLpt_spec hpairs
    have hdegBounds :
        3 ≤ (if perChipDegreeBudget then { config with maxDegree := 3 } else config).maxDegree ∧
        (if perChipDegreeBudget then { config with maxDegree := 3 } else config).maxDegree ≤
          cp.artifact.config.maxDegree := by
      by_cases hpc : perChipDegreeBudget = true
      · simp only [hpc, ↓reduceIte] at hmaxDegEq ⊢
        rw [hmaxDegEq]
        exact ⟨Nat.le_refl 3, le_foldl_max (fun p => p.2.2) pairs 3⟩
      · have hpf : perChipDegreeBudget = false := Bool.eq_false_iff.mpr hpc
        simp only [hpf, Bool.false_eq_true, ↓reduceIte] at heff hmaxDegEq ⊢
        rw [hmaxDegEq]
        exact ⟨by omega, Nat.le_refl _⟩
    refine ⟨hprog, ⟨htc, htags, hentriesEq, hentries, ?_, hunmerged⟩⟩
    rw [hlayoutsEq]
    apply List.forall₂_map_right_iff.mpr
    exact forall₂_imp_mem hfor fun func p hmem hp => by
      rcases p with ⟨laidOut, _, _⟩
      exact layoutAndReplayOne_valid htc hdegBounds.1 hdegBounds.2 hmem hp

/-- Single-pass parallel compilation + population replay, with optional per-chip
quotient-aware degree budgeting (`DegreeBudget.layOutQuotientAwareWithReplay`).
Runs `Trace.Compiler.functionFast` once per function (LPT-ordered by AST weight),
lays out each chip via either fixed `config` or per-chip
`DegreeBudget.layOutQuotientAwareWithReplay`, and constructs both the certified
`Optimized.Artifact F` and the matching `Replay F` list in one parallel pass. -/
@[nospecialize] def compileAndReplayPar [Field F] [DecidableEq F]
    (source : Generic.Source F) (entries : List String)
    (config : Config := {})
    (perChipDegreeBudget : Bool := false)
    (logBlowup : Nat := 2)
    (extDegree : Nat := DegreeBudget.v7ExtDegree)
    (isZk : Bool := false) :
    Except String (CompiledPar F) := do
  let specialized ← Generic.specialize source entries
  let inlined ← Inlining.prepareChecked specialized.program specialized.valid.1 specialized.inlineNames entries
  compileAndReplayParProgram inlined.program inlined.valid.1 entries config
    perChipDegreeBudget logBlowup extDegree isZk

/-- **Certified per-chip degree-budget compilation**: whenever `compileAndReplayPar`
succeeds (with either uniform `config` or per-chip quotient-aware budgets), it
produces a certified `GenericArtifact` whose inlined program and artifact match
`cp` and satisfy `ArtifactValid`. -/
theorem compileAndReplayPar_valid [Field F] [DecidableEq F]
    {source : Generic.Source F} {entries : List String} {config : Config}
    {perChipDegreeBudget : Bool} {logBlowup extDegree : Nat} {isZk : Bool}
    {cp : CompiledPar F}
    (h : compileAndReplayPar source entries config perChipDegreeBudget
      logBlowup extDegree isZk = .ok cp) :
    ∃ (specialized : Generic.Specialized source entries)
      (compiled : GenericArtifact specialized),
      compiled.inlined.program = cp.program ∧
      compiled.artifact = cp.artifact ∧
      ArtifactValid compiled.inlined.program entries cp.artifact := by
  unfold compileAndReplayPar at h
  obtain ⟨specialized, _, rest₁⟩ := except_bind_ok.mp h
  obtain ⟨inlined, _, hprog⟩ := except_bind_ok.mp rest₁
  obtain ⟨hprogEq, hvalid⟩ := compileAndReplayParProgram_valid hprog
  exact ⟨specialized, ⟨inlined, cp.artifact, cp.artifact.config, hvalid⟩,
    hprogEq.symm, rfl, hvalid⟩

/-- Computable certified per-chip compilation returning a full `ModulesArtifact prepared`
(backed by `compileAndReplayParProgram_valid`, ready for
`Modules.Prepared.depth_grouped_activated_heap_sound`) together with the matching
`Replay` list and `maxChosenDegree`. -/
@[nospecialize] def compileAndReplayParCertified [Field F] [DecidableEq F]
    {prog : Modules.Program F} (prepared : Modules.Prepared prog)
    (config : Config := {})
    (perChipDegreeBudget : Bool := true)
    (logBlowup : Nat := 2)
    (extDegree : Nat := DegreeBudget.v7ExtDegree)
    (isZk : Bool := false) :
    Except String (ModulesArtifact prepared × List (Except String (Replay F)) × Nat) := do
  let specialized ← Generic.specialize prepared.environment.source prepared.entries
  let inlined ← Inlining.prepareChecked specialized.program specialized.valid.1
    specialized.inlineNames prepared.entries
  match hcp : compileAndReplayParProgram inlined.program inlined.valid.1 prepared.entries
      config perChipDegreeBudget logBlowup extDegree isZk with
  | .error err => throw err
  | .ok cp =>
      let hvalid := (compileAndReplayParProgram_valid hcp).2
      let ga : GenericArtifact specialized :=
        ⟨inlined, cp.artifact, cp.artifact.config, hvalid⟩
      return (⟨specialized, ga⟩, cp.replays, cp.maxChosenDegree)

/-- Timed IO wrapper delegating directly to `Generic.specialize`, `Inlining.prepareChecked`,
and the certified pure `compileAndReplayParProgram` (proven valid by
`compileAndReplayParProgram_valid`), eliminating any unverified copy of compilation,
LPT layout/replay, deduplication, or degree-bound checking. -/
@[nospecialize] def compileAndReplayParTimedIO [Field F] [DecidableEq F]
    (source : Generic.Source F) (entries : List String)
    (config : Config := {})
    (perChipDegreeBudget : Bool := false)
    (logBlowup : Nat := 2)
    (extDegree : Nat := DegreeBudget.v7ExtDegree)
    (isZk : Bool := false) :
    IO (CompiledPar F) := do
  let t0 ← IO.monoMsNow
  let specialized ← IO.ofExcept (Generic.specialize source entries)
  let t1 ← IO.monoMsNow
  let inlined ← IO.ofExcept (Inlining.prepareChecked specialized.program specialized.valid.1
    specialized.inlineNames entries)
  let t2 ← IO.monoMsNow
  let cp ← IO.ofExcept (compileAndReplayParProgram inlined.program inlined.valid.1 entries
    config perChipDegreeBudget logBlowup extDegree isZk)
  let t3 ← IO.monoMsNow
  IO.println s!"compile-par: specialize={t1 - t0}ms, inline={t2 - t1}ms, \
    compileAndReplay={t3 - t2}ms (n={inlined.program.functions.length}, maxDeg={cp.maxChosenDegree})"
  return cp

/-! ## Opt-in Certified Horizontal Vectorization Export (Trace Plan v4 & `IXAIURV\0` Sidecar) -/

/-- Trace plan semantics version adding an optional trailing list of certified horizontally
vectorized ungrouped single chips `list(string(chip_name) nat(lanes))` immediately after
`list(group)`. Default exports with no vectorized chips continue emitting `planVersion = 3`
byte-identically. -/
def planVersionVectorized : Nat := 4

/-- Encode one certified horizontal vectorization entry `(chip_name, lanes)`. -/
def putVectorizedEntry (name : String) (lanes : Nat) : PutM Unit := do
  str name
  nat lanes

/-- Encode a list of `(chip_name, lanes)` pairs into the standalone `IXAIURV\0` wire format
matching `crates/aiur/src/artifact.rs:encode_vectorization`. -/
def encodeVectorizationEntries (entries : List (String × Nat)) : Except String ByteArray :=
  Ixon.run do
    raw Artifact.vectorizationMagic
    nat Artifact.formatVersion
    list entries fun (name, lanes) => putVectorizedEntry name lanes

/-- Decode a standalone `IXAIURV\0` vectorization overlay matching
`crates/aiur/src/artifact.rs:decode_vectorization`, rejecting bad magic, unsupported
format versions, or trailing bytes. -/
def decodeVectorization (bytes : ByteArray) : Except String (List (String × Nat)) :=
  Ixon.decode (do
    let magic ← Ixon.getRaw Artifact.vectorizationMagic.size
    unless magic.data == Artifact.vectorizationMagic.data do
      Ixon.fail "expected IXAIURV vectorization overlay header"
    let version ← Ixon.getNat
    unless version == Artifact.formatVersion do
      Ixon.fail s!"unsupported vectorization overlay version {version} (expected {Artifact.formatVersion})"
    let entries ← Ixon.getArray do
      let name ← Ixon.getString
      let lanes ← Ixon.getNat
      return (name, lanes)
    return entries.toList) bytes

/-- Serialize a format-v4 trace section carrying certified horizontal vectorization entries
immediately after `list(group)`. -/
def serializeVectorizedTraceSection [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (original : Execution.Bytecode F) (cfg : Depth.Config)
    (system : Circuit.System F) {id : String → Except String Nat}
    (vplan : Vectorize.VectorizedPlan system id)
    (replays : Option (List (Except String (Replay F))) := none) : Except String ByteArray := do
  let replaysArr := replays.map List.toArray
  Ixon.run do
    nat planVersionVectorized
    encoding.putModulus modulus
    nats cfg.limbs
    withNodesWithEncoding encoding (modulus := some modulus) do
      listP ((program.functions.zip artifact.layouts).zip original.functions).zipIdx
          fun (((func, layout), code), index) => do
        unless func.name == code.name do throw "trace bytecode function order mismatch"
        let replay ← match replaysArr with
          | some arr => MonadExcept.ofExcept (arr[index]?.getD (throw "missing trace replay"))
          | none => MonadExcept.ofExcept (replayFunction program artifact.config func
              (artifact.entries.contains func.name))
        putFunctionOf encode artifact.config func replay layout (physical.representative func.name) code
      listP (system.chips.zip physical.system.chips) fun (chip, source) => do
        putChip encode chip
        putDepth cfg source
      listP vplan.base.groups fun p => putGroup encode p.checked.layout
    list vplan.entries fun e => putVectorizedEntry e.orig.name e.lanes

/-- Return `true` when `c` is explicitly requested in `vectorize` or when
`autoVectorize = some vcfg` selects horizontal vectorization (`K ≥ 2`) for `c`
with strictly lower Multi-STARK v6 FFT cost than the 1-member `C2` lookup-compaction
group `layout`. Lets horizontal vectorization beat 1-member `C2` compaction instead
of trapping vectorizable narrow/medium singletons inside `plan.groups`. -/
private def singletonVecBeatsC2 [Field F] [DecidableEq F]
    (c : Circuit.Chip F) (layout : Grouping.Layout F)
    (entries : List String) (callableId : String → Nat)
    (explicitVecNames : Std.HashSet String)
    (autoVectorize : Option Vectorize.VectorizeConfig)
    (rowCounts : String → Option Nat)
    (enablesAlreadyChecked : Bool := false) : Bool :=
  if explicitVecNames.contains c.name then
    true
  else
    match autoVectorize with
    | none => false
    | some vcfg =>
        let dec := Vectorize.selectChipLanes vcfg callableId c
          (entries.contains c.name) (rowCounts c.name) enablesAlreadyChecked
        if dec.chosenLanes < 2 then
          false
        else
          let (s2C2, qC2) := Grouping.layoutRetuneShape layout (1 <<< vcfg.logBlowup) vcfg.extDegree
          let c2Opened := (layout.width + 1) + s2C2 + vcfg.extDegree * qC2
          let vecOpened := dec.vecMainWidth + dec.vecStage2 + vcfg.extDegree * dec.vecQuotient
          match vcfg.shardRows.find? (·.1 == c.name) with
          | some (_, rs) =>
              if rs.size > 0 then
                let actSh := rs.foldl (fun a r => if r > 0 then a + 1 else a) 0
                let c2Fft := Vectorize.multiShardFftCost (layout.width + 1) s2C2 qC2 rs 1
                  vcfg.logBlowup vcfg.extDegree
                decide (dec.vecFft + vcfg.aggrColOps * actSh * vecOpened <
                  c2Fft + vcfg.aggrColOps * actSh * c2Opened)
              else
                let evalRows := (rowCounts c.name).getD vcfg.defaultEvalRows
                let c2Fft := Vectorize.circuitFftCost (layout.width + 1) s2C2 qC2
                  (Vectorize.paddedHeight evalRows) vcfg.logBlowup vcfg.extDegree
                decide (dec.vecFft + vcfg.aggrColOps * vecOpened <
                  c2Fft + vcfg.aggrColOps * c2Opened)
          | none =>
              let evalRows := (rowCounts c.name).getD vcfg.defaultEvalRows
              let c2Fft := Vectorize.circuitFftCost (layout.width + 1) s2C2 qC2
                (Vectorize.paddedHeight evalRows) vcfg.logBlowup vcfg.extDegree
              decide (dec.vecFft < c2Fft)

/-- Verifying-key `u16` wire-limit check for a vectorized entry `(orig, lanes)` at
explicit STARK `(blowup, extDegree)` parameters (defaults `(8, 5)` for Protocol v7
`logBlowup = 3`, `ExtVal5`; pass `blowup := 4, extDegree := 3` for historical Protocol v6):
enforces `mainWidth < 65536`, `nodes < 65536`, `constraints.length < 65536`,
`lookups.length < 65536`, and `lookupGroupSize ≤ 255`. -/
def vectorizedEntryWireLimitsOk [Field F] [DecidableEq F]
    (callableId : String → Nat) (orig : Circuit.Chip F) (lanes : Nat)
    (blowup : Nat := 8) (extDegree : Nat := DegreeBudget.v7ExtDegree) : Bool :=
  let act := Activation.compile orig
  let rawMainWidth := orig.numVars + 2
  let predMainWidth := lanes * rawMainWidth
  let predZeros := lanes * (act.constraints.length + 1)
  let predLookups := lanes * (1 + act.sends.length + act.memory.length)
  if decide (predMainWidth ≥ 65536) || decide (predZeros ≥ 65536) ||
      decide (predLookups ≥ 65536) then
    false
  else
    let inp := Vectorize.lowerVectorizedChip callableId act orig.numVars lanes
    let cc := MultiStarkSpec.retune (MultiStarkSpec.compileCircuit inp extDegree) blowup extDegree
    let nodes := Vectorize.compiledCircuitNodes cc
    decide (cc.mainWidth < 65536) &&
    decide (nodes < 65536) &&
    decide (cc.constraints.length < 65536) &&
    decide (cc.lookups.length < 65536) &&
    decide (cc.lookupGroupSize ≤ 255)

/-- Check `u16` wire limits across all vectorized entries in `vplan` at explicit STARK
`(blowup, extDegree)` parameters (defaults `(8, 5)` for Protocol v7; pass `(4, 3)` for v6). -/
def vectorizedPlanWireLimitsOk [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (vplan : Vectorize.VectorizedPlan source id)
    (blowup : Nat := 8) (extDegree : Nat := DegreeBudget.v7ExtDegree) : Bool :=
  vplan.entries.all fun e => vectorizedEntryWireLimitsOk callableId e.orig e.lanes blowup extDegree

/-- Effective `(blowup, extDegree)` for single-chip `C2` profitability checks: uses explicit
overrides when supplied, otherwise `autoVectorize`'s `(2^logBlowup, extDegree)`, otherwise
`(4, DegreeBudget.v7ExtDegree)`. -/
def effectiveC2Params (autoVectorize : Option Vectorize.VectorizeConfig)
    (blowup? extDegree? : Option Nat) : Nat × Nat :=
  let b := blowup?.getD (match autoVectorize with | some vcfg => 1 <<< vcfg.logBlowup | none => 4)
  let d := extDegree?.getD
    (match autoVectorize with | some vcfg => vcfg.extDegree | none => DegreeBudget.v7ExtDegree)
  (b, d)

/-- Effective `(blowup, extDegree)` for vectorized verifying-key `u16` wire-limit checks: uses
explicit overrides when supplied, otherwise `autoVectorize`'s `(2^logBlowup, extDegree)`,
otherwise Protocol v7 defaults `(8, DegreeBudget.v7ExtDegree)` (`logBlowup = 3`, `ExtVal5`).
Does not silently fall back to `v6ExtDegree := 3` when `extDegree? := none`; pass explicit
`blowup? := some 4, extDegree? := some 3` for historical Protocol v6 checks. -/
def effectiveWireParams (autoVectorize : Option Vectorize.VectorizeConfig)
    (blowup? extDegree? : Option Nat) : Nat × Nat :=
  let b := blowup?.getD (match autoVectorize with | some vcfg => 1 <<< vcfg.logBlowup | none => 8)
  let d := extDegree?.getD
    (match autoVectorize with | some vcfg => vcfg.extDegree | none => DegreeBudget.v7ExtDegree)
  (b, d)

/-- Standalone certified horizontal vectorization overlay (`IXAIURV\0`), analogous to
`exportGroups` (`IXAIURG\0`): pairs with an existing `planVersion = 3` package to enable
`K`-lane horizontal vectorization on certified ungrouped single chips without altering default
package bytes. Fails closed unless `vplan.checkValidLanesCapped` and full verifying-key `u16`
wire limits (`vectorizedPlanWireLimitsOk` at `effectiveWireParams none blowup? extDegree?`,
defaulting to Protocol v7 `(8, 5)`) hold. -/
def exportVectorization [Field F] [DecidableEq F] {source : Circuit.System F}
    {id : String → Except String Nat}
    (vplan : Vectorize.VectorizedPlan source id)
    (callableId? : Option (String → Nat) := none)
    (blowup? : Option Nat := none)
    (extDegree? : Option Nat := none) : Except String ByteArray := do
  unless vplan.checkValidLanesCapped do
    throw s!"vectorization plan failed executable certificate check (VectorizedPlan.checkValidLanesCapped, max lanes {Vectorize.maxVectorizedLanes})"
  let callableId : String → Nat :=
    callableId?.getD fun name =>
      match id name with
      | .ok n => n
      | .error _ => 0
  let (wireBlowup, wireExtDegree) := effectiveWireParams none blowup? extDegree?
  unless vectorizedPlanWireLimitsOk callableId vplan wireBlowup wireExtDegree do
    throw s!"vectorized circuit exceeds u16 wire limits at blowup={wireBlowup}, extDegree={wireExtDegree} (main_width/nodes/zeros/lookups < 65536, lookupGroupSize <= 255)"
  encodeVectorizationEntries (vplan.entries.map fun e => (e.orig.name, e.lanes))

/-- Resolve the requested explicit or auto-selected horizontal vectorization specs. -/
def selectVectorizeSpecs [Field F] [DecidableEq F]
    {artifact : Optimized.Artifact F} (physical : Physical.Prepared artifact)
    {system : Circuit.System F} {id : String → Except String Nat}
    (plan : Grouping.Plan system id) (callableId : String → Nat)
    (vectorize : List (String × Nat))
    (autoVectorize : Option Vectorize.VectorizeConfig)
    (rowCounts : String → Option Nat) :
    List (String × Nat) × List Vectorize.VectorizeDecision :=
  if !vectorize.isEmpty then
    (vectorize.map fun (nm, k) => (physical.representative nm, k), [])
  else
    match autoVectorize with
    | some vcfg =>
        Vectorize.selectVectorizePlan vcfg plan artifact.entries callableId rowCounts
    | none => ([], [])

/-- Certified output of the pure vectorized trace export core
(`exportTraceCoreWithVectorize`), mirroring `ExportTraceCoreResult` and additionally
bundling the optional certified `VectorizedPlan`, `VectorizedPlan.checkValidLanesCapped`,
and `u16` wire-limit proofs (`vectorizedPlanWireLimitsOk`) at `(wireBlowup, wireExtDegree)`. -/
structure ExportTraceCoreVectorizedResult (F : Type) [Field F] [DecidableEq F]
    (modulus : Nat) (program : Program F) {artifact : Optimized.Artifact F}
    (physical : Physical.Prepared artifact) where
  cfg : Depth.Config
  measures : Depth.Structural.Plan
  bytecode : Execution.Bytecode F
  callableNames : List String
  callableId : String → Nat
  id : String → Except String Nat
  plan : Grouping.Plan (Depth.system cfg physical.system) id
  vplan : Option (Vectorize.VectorizedPlan (Depth.system cfg physical.system) id)
  decisions : List Vectorize.VectorizeDecision
  traceBytes : ByteArray
  wireBlowup : Nat
  wireExtDegree : Nat
  planCert : Grouping.checkPlanCertificate (Depth.system cfg physical.system)
    plan.singles plan.groups = true
  safetyOk : exportSafetyOk modulus program physical cfg measures
    callableNames (Depth.system cfg physical.system).chips plan = true
  vplanValid : ∀ vp, vplan = some vp → vp.checkValidLanesCapped = true
  vplanWireOk : ∀ vp, vplan = some vp →
    vectorizedPlanWireLimitsOk callableId vp wireBlowup wireExtDegree = true

/-- Pure certified vectorized trace-export core mirroring `exportTraceCore`: enforces
`Grouping.checkPlanCertificate`, `exportSafetyOk`, `VectorizedPlan.checkValidLanesCapped`,
and `u16` wire limits (`vectorizedPlanWireLimitsOk`) at `effectiveWireParams`. -/
def exportTraceCoreWithVectorize [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F)
    (physical : Physical.Prepared artifact)
    (exported : Execution.Export F)
    (groups : List (String × List String) := [])
    (vectorize : List (String × Nat) := [])
    (autoVectorize : Option Vectorize.VectorizeConfig := none)
    (rowCounts : String → Option Nat := fun _ => none)
    (replays : Option (List (Except String (Replay F))) := none)
    (blowup? : Option Nat := none) (extDegree? : Option Nat := none) :
    Except String (ExportTraceCoreVectorizedResult F modulus program physical) := do
  let (cfg, measures, bytecode) ← exportBytecode modulus program artifact physical exported replays
  let system := Depth.system cfg physical.system
  let (callableNames, callableMap, id) := buildCallableLookup bytecode
  let callableId (name : String) : Nat := callableMap[name]?.getD 0
  let (c2Blowup, c2ExtDegree) := effectiveC2Params autoVectorize blowup? extDegree?
  let (wireBlowup, wireExtDegree) := effectiveWireParams autoVectorize blowup? extDegree?
  let explicitVecNames : Std.HashSet String :=
    vectorize.foldl (init := {}) fun s (nm, _) => s.insert (physical.representative nm)
  let selected := selectGroupingCandidates physical system groups
  let packedOpt ← selected.parMapM fun (name, chips) => do
    let res ← Grouping.compile name id chips (maxDegree := artifact.config.maxDegree)
    match chips with
    | [c] =>
      if singletonC2Profitable c res.layout c2Blowup c2ExtDegree &&
          !singletonVecBeatsC2 c res.layout artifact.entries callableId
            explicitVecNames autoVectorize rowCounts false then
        return some (⟨[c], res⟩ : Grouping.Packed F id)
      else
        return none
    | cs => return some (⟨cs, res⟩ : Grouping.Packed F id)
  let plan ← Grouping.preparePlan system id (packedOpt.filterMap _root_.id)
  if hcert : Grouping.checkPlanCertificate system plan.singles plan.groups = true then
    if hsafety : exportSafetyOk modulus program physical cfg measures callableNames system.chips plan = true then
      let (specs, decisions) := selectVectorizeSpecs physical plan callableId vectorize autoVectorize rowCounts
      if specs.isEmpty then
        let traceBytes ← serializeTraceSection encoding modulus encode program artifact physical
          exported.bytecode cfg system plan replays
        return ExportTraceCoreVectorizedResult.mk cfg measures bytecode callableNames callableId id
          plan none decisions traceBytes wireBlowup wireExtDegree hcert hsafety
          (fun _ h => nomatch h) (fun _ h => nomatch h)
      else
        let vplan ← Vectorize.VectorizedPlan.build plan specs
        if hvvalid : vplan.checkValidLanesCapped = true then
          if hvwire : vectorizedPlanWireLimitsOk callableId vplan wireBlowup wireExtDegree = true then
            let traceBytes ← serializeVectorizedTraceSection encoding modulus encode program artifact
              physical exported.bytecode cfg system vplan replays
            return ExportTraceCoreVectorizedResult.mk cfg measures bytecode callableNames callableId id
              plan (some vplan) decisions traceBytes wireBlowup wireExtDegree hcert hsafety
              (fun vp h => by cases h; exact hvvalid)
              (fun vp h => by cases h; exact hvwire)
          else
            throw s!"vectorized circuit exceeds u16 wire limits at blowup={wireBlowup}, extDegree={wireExtDegree} (main_width/nodes/zeros/lookups < 65536, lookupGroupSize <= 255)"
        else
          throw s!"vectorization plan failed executable certificate check (VectorizedPlan.checkValidLanesCapped, max lanes {Vectorize.maxVectorizedLanes})"
    else
      throw (exportSafetyError modulus program physical cfg measures callableNames system.chips plan)
  else
    throw "grouping partition failed executable certificate check (Grouping.checkPlanCertificate)"

/-- Trace section exporter with opt-in certified horizontal vectorization (`K ∈ {2, 4, 8, 16}`).
* When `vectorize` is non-empty, certifies the explicit `(chipName, lanes)` overlay.
* Otherwise, when `autoVectorize = some vcfg`, runs `Vectorize.selectVectorizePlan` over
  ungrouped single chips (enforcing `main_width ≤ vcfg.maxNarrowMainWidth`, GPU quotient slot
  cap `< 195`, quotient-degree safety, `u16` wire limits, and strict FFT reduction),
  yielding 1-member `C2` lookup-compaction groups whenever vectorization wins on FFT cost.
* When no chips are vectorized, emits the exact byte-identical `planVersion = 3` trace section.
* Otherwise, emits `planVersionVectorized = 4` after checking `VectorizedPlan.checkValidLanesCapped`,
  `Grouping.checkPlanCertificate`, `exportSafetyOk`, and `u16` wire limits at `effectiveWireParams`. -/
def exportTraceSectionWithVectorize [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (original : Execution.Bytecode F) (cfg : Depth.Config) (measures : Depth.Structural.Plan)
    (bytecode : Execution.Bytecode F)
    (groups : List (String × List String) := [])
    (vectorize : List (String × Nat) := [])
    (autoVectorize : Option Vectorize.VectorizeConfig := none)
    (rowCounts : String → Option Nat := fun _ => none)
    (replays : Option (List (Except String (Replay F))) := none)
    (blowup? : Option Nat := none) (extDegree? : Option Nat := none) :
    Except String (ByteArray × List Vectorize.VectorizeDecision) := do
  let system := Depth.system cfg physical.system
  let (callableNames, callableMap, id) := buildCallableLookup bytecode
  let callableId (name : String) : Nat := callableMap[name]?.getD 0
  let (c2Blowup, c2ExtDegree) := effectiveC2Params autoVectorize blowup? extDegree?
  let (wireBlowup, wireExtDegree) := effectiveWireParams autoVectorize blowup? extDegree?
  let explicitVecNames : Std.HashSet String :=
    vectorize.foldl (init := {}) fun s (nm, _) => s.insert (physical.representative nm)
  let selected := selectGroupingCandidates physical system groups
  let packedOpt ← selected.parMapM fun (name, chips) => do
    let res ← Grouping.compile name id chips (maxDegree := artifact.config.maxDegree)
    match chips with
    | [c] =>
      if singletonC2Profitable c res.layout c2Blowup c2ExtDegree &&
          !singletonVecBeatsC2 c res.layout artifact.entries callableId
            explicitVecNames autoVectorize rowCounts false then
        return some (⟨[c], res⟩ : Grouping.Packed F id)
      else
        return none
    | cs => return some (⟨cs, res⟩ : Grouping.Packed F id)
  let plan ← Grouping.preparePlan system id (packedOpt.filterMap _root_.id)
  unless Grouping.checkPlanCertificate system plan.singles plan.groups do
    throw "grouping partition failed executable certificate check (Grouping.checkPlanCertificate)"
  unless exportSafetyOk modulus program physical cfg measures callableNames system.chips plan do
    throw (exportSafetyError modulus program physical cfg measures callableNames system.chips plan)
  let (specs, decisions) := selectVectorizeSpecs physical plan callableId vectorize autoVectorize rowCounts
  if specs.isEmpty then
    let trace ← serializeTraceSection encoding modulus encode program artifact physical
      original cfg system plan replays
    return (trace, decisions)
  else
    let vplan ← Vectorize.VectorizedPlan.build plan specs
    unless vplan.checkValidLanesCapped do
      throw s!"vectorization plan failed executable certificate check (VectorizedPlan.checkValidLanesCapped, max lanes {Vectorize.maxVectorizedLanes})"
    unless vectorizedPlanWireLimitsOk callableId vplan wireBlowup wireExtDegree do
      throw s!"vectorized circuit exceeds u16 wire limits at blowup={wireBlowup}, extDegree={wireExtDegree} (main_width/nodes/zeros/lookups < 65536, lookupGroupSize <= 255)"
    let trace ← serializeVectorizedTraceSection encoding modulus encode program artifact physical
      original cfg system vplan replays
    return (trace, decisions)

/-- Prepared plan exporter with opt-in certified horizontal chip vectorization. -/
@[nospecialize] def exportPreparedPlanWithVectorize [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (exported : Execution.Export F)
    (groups : List (String × List String) := [])
    (vectorize : List (String × Nat) := [])
    (autoVectorize : Option Vectorize.VectorizeConfig := none)
    (rowCounts : String → Option Nat := fun _ => none)
    (replays : Option (List (Except String (Replay F))) := none)
    (blowup? : Option Nat := none) (extDegree? : Option Nat := none) :
    Except String (Execution.Export F × ByteArray × List Vectorize.VectorizeDecision) := do
  let (cfg, measures, bytecode) ← exportBytecode modulus program artifact physical exported replays
  let (trace, decisions) ← exportTraceSectionWithVectorize encoding modulus encode program artifact
    physical exported.bytecode cfg measures bytecode groups vectorize autoVectorize rowCounts replays
    blowup? extDegree?
  return ({ exported with bytecode }, trace, decisions)

/-- Timed `IO` wrapper delegating directly to the certified pure core
`exportTraceCoreWithVectorize` (which enforces `Grouping.checkPlanCertificate`,
`exportSafetyOk`, `VectorizedPlan.checkValidLanesCapped`, and `vectorizedPlanWireLimitsOk`
at `effectiveWireParams`), eliminating any duplicated verification or serialization logic.
Returns `(exported, traceBytes, decisions, appliedSpecs)`. -/
@[nospecialize] def exportPreparedPlanTimedWithVectorizeIO [Field F] [DecidableEq F] (encoding : FieldEncoding)
    (modulus : Nat) (encode : F → Nat)
    (program : Program F) (artifact : Optimized.Artifact F) (physical : Physical.Prepared artifact)
    (exported : Execution.Export F)
    (groups : List (String × List String) := [])
    (vectorize : List (String × Nat) := [])
    (autoVectorize : Option Vectorize.VectorizeConfig := none)
    (rowCounts : String → Option Nat := fun _ => none)
    (replays : Option (List (Except String (Replay F))) := none)
    (blowup? : Option Nat := none) (extDegree? : Option Nat := none) :
    IO (Execution.Export F × ByteArray × List Vectorize.VectorizeDecision × List (String × Nat)) := do
  let t0 ← IO.monoMsNow
  let res ← IO.ofExcept (exportTraceCoreWithVectorize encoding modulus encode program artifact
    physical exported groups vectorize autoVectorize rowCounts replays blowup? extDegree?)
  let t1 ← IO.monoMsNow
  let appliedSpecs : List (String × Nat) :=
    match res.vplan with
    | some vp => vp.entries.map fun e => (e.orig.name, e.lanes)
    | none => []
  let k16Count := (appliedSpecs.filter fun (_, k) => k == 16).length
  let k8Count := (appliedSpecs.filter fun (_, k) => k == 8).length
  let k4Count := (appliedSpecs.filter fun (_, k) => k == 4).length
  let k2Count := (appliedSpecs.filter fun (_, k) => k == 2).length
  let modeLabel :=
    if !vectorize.isEmpty then "explicit"
    else match autoVectorize with
      | some vcfg =>
          let maxK := vcfg.candidateLanes.foldl max 1
          let slotStr := match vcfg.slotMode with
            | .pinned => "pinned"
            | .streamedZeros => "streamed-zeros"
            | .streamed => "streamed"
          s!"auto({slotStr},maxK={maxK},maxW={vcfg.maxNarrowMainWidth},maxTotW={vcfg.maxTotalMainWidth},maxSlots={vcfg.maxSlotCount})"
      | none => "off"
  IO.println s!"export-plan[vectorize]: {t1 - t0}ms ({modeLabel}, selected={appliedSpecs.length}/{res.plan.singles.length} \
    [K16={k16Count}, K8={k8Count}, K4={k4Count}, K2={k2Count}], \
    wire=({res.wireBlowup},{res.wireExtDegree}), \
    planVersion={if appliedSpecs.isEmpty then planVersion else planVersionVectorized})"
  let chosenDecs := res.decisions.filter fun d => decide (d.chosenLanes ≥ 2)
  unless chosenDecs.isEmpty do
    let sample := (chosenDecs.take 8).map fun d =>
      s!"{d.name}(K={d.chosenLanes},W1={d.origMainWidth}->{d.vecMainWidth},S2={d.origStage2}->{d.vecStage2},Q={d.vecQuotient},slots={d.estSlots})"
    IO.println s!"export-plan[vectorize-sample]: {", ".intercalate sample}"
  return ({ exported with bytecode := res.bytecode }, res.traceBytes, res.decisions, appliedSpecs)

/-! ## Pure Exporter Safety Theorems (`S7-07`, `S7-09`) -/

section ExportSafetyTheorems

/-- Every trace section accepted by `exportTraceSection` satisfies `Grouping.checkPlanCertificate`
and `exportSafetyOk` (including `Physical.Prepared.checkDepthPlan`, distinct callable/circuit/group
names, memory widths strictly below `modulus`, and boolean lookup enables). -/
theorem exportTraceSection_safety [Field F] [DecidableEq F]
    {encoding : FieldEncoding} {modulus : Nat} {encode : F → Nat}
    {program : Program F} {artifact : Optimized.Artifact F}
    {physical : Physical.Prepared artifact}
    {original : Execution.Bytecode F} {cfg : Depth.Config} {measures : Depth.Structural.Plan}
    {bytecode : Execution.Bytecode F}
    {groups : List (String × List String)}
    {replays : Option (List (Except String (Replay F)))}
    {c2Blowup c2ExtDegree : Nat}
    {trace : ByteArray}
    (h : exportTraceSection encoding modulus encode program artifact physical original cfg measures
      bytecode groups replays c2Blowup c2ExtDegree = .ok trace) :
    ∃ plan : Grouping.Plan (Depth.system cfg physical.system) (buildCallableLookup bytecode).2.2,
      Grouping.checkPlanCertificate (Depth.system cfg physical.system) plan.singles plan.groups = true ∧
      exportSafetyOk modulus program physical cfg measures (buildCallableLookup bytecode).1
        (Depth.system cfg physical.system).chips plan = true := by
  unfold exportTraceSection at h
  obtain ⟨_, _, h⟩ := except_bind_ok.mp h
  dsimp only at h
  obtain ⟨_, _, h⟩ := except_bind_ok.mp h
  obtain ⟨plan, _, h⟩ := except_bind_ok.mp h
  unfold exportSelectedTrace at h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hcert
  obtain ⟨_, _, h⟩ := except_bind_ok.mp h
  split at h
  case isFalse => cases h
  rename_i hsafety
  exact ⟨plan, hcert, hsafety⟩

/-- **Pure Exporter Safety Theorem (`S7-07`, `S7-09`):** whenever
`exportPreparedPlanWithEncoding` succeeds with `.ok (exp, trace)`, the exported bytecode,
depth configuration, measures, and grouping plan satisfy `Grouping.checkPlanCertificate`,
`exportSafetyOk`, `Physical.Prepared.checkDepthPlan`, callable and circuit/group name
distinctness, `allMemWidthsBelowModulus modulus`, and `Tiling.Bridge.checkChipEnables`. -/
theorem exportPreparedPlanWithEncoding_safety [Field F] [DecidableEq F]
    {encoding : FieldEncoding} {modulus : Nat} {encode : F → Nat}
    {program : Program F} {artifact : Optimized.Artifact F}
    {physical : Physical.Prepared artifact}
    {exported exp : Execution.Export F}
    {groups : List (String × List String)}
    {replays : Option (List (Except String (Replay F)))}
    {c2Blowup c2ExtDegree : Nat}
    {trace : ByteArray}
    (h : exportPreparedPlanWithEncoding encoding modulus encode program artifact physical exported
      groups replays c2Blowup c2ExtDegree = .ok (exp, trace)) :
    ∃ (cfg : Depth.Config) (measures : Depth.Structural.Plan) (bytecode : Execution.Bytecode F)
      (plan : Grouping.Plan (Depth.system cfg physical.system) (buildCallableLookup bytecode).2.2),
      exp = { exported with bytecode } ∧
      exportBytecode modulus program artifact physical exported replays = .ok (cfg, measures, bytecode) ∧
      Grouping.checkPlanCertificate (Depth.system cfg physical.system) plan.singles plan.groups = true ∧
      exportSafetyOk modulus program physical cfg measures (buildCallableLookup bytecode).1
        (Depth.system cfg physical.system).chips plan = true ∧
      physical.checkDepthPlan program cfg measures plan = true ∧
      allDistinctNames (buildCallableLookup bytecode).1 = true ∧
      allDistinctNames ((Depth.system cfg physical.system).chips.map (·.name) ++
        plan.groups.map (·.checked.layout.name)) = true ∧
      allMemWidthsBelowModulus modulus (Depth.system cfg physical.system).chips = true ∧
      (∀ c ∈ (Depth.system cfg physical.system).chips, ∀ m ∈ c.memory, m.value.words.length < modulus) ∧
      (∀ c ∈ (Depth.system cfg physical.system).chips, Tiling.Bridge.checkChipEnables c = true) := by
  unfold exportPreparedPlanWithEncoding at h
  obtain ⟨⟨cfg, measures, bytecode⟩, hb, h⟩ := except_bind_ok.mp h
  obtain ⟨tr, ht, h⟩ := except_bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (except_pure_ok.mp h)
  obtain ⟨plan, hcert, hsafety⟩ := exportTraceSection_safety ht
  obtain ⟨hdp, hdc, hdg, hmem, hmemLt, hen⟩ := exportSafetyOk_sound hsafety
  exact ⟨cfg, measures, bytecode, plan, rfl, hb, hcert, hsafety, hdp, hdc, hdg, hmem, hmemLt, hen⟩

/-- Specialized exporter safety corollary over a certified `GenericArtifact`: whenever
`exportPreparedPlanWithEncoding` succeeds on `compiled.inlined.program`, it delivers
`Physical.Prepared.DepthCertified compiled physical cfg`, `cfg.bits ≤ 24`,
`plan.WellFormedActivation`, `allDistinctNames`, `allMemWidthsBelowModulus modulus`,
and `Tiling.Bridge.checkChipEnables` in Lean. -/
theorem exportPreparedPlanWithEncoding_depthCertified [Field F] [DecidableEq F]
    {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {encoding : FieldEncoding} {modulus : Nat} {encode : F → Nat}
    {exported exp : Execution.Export F}
    {groups : List (String × List String)}
    {replays : Option (List (Except String (Replay F)))}
    {c2Blowup c2ExtDegree : Nat}
    {trace : ByteArray}
    (h : exportPreparedPlanWithEncoding encoding modulus encode compiled.inlined.program
      compiled.artifact physical exported groups replays c2Blowup c2ExtDegree = .ok (exp, trace)) :
    ∃ (cfg : Depth.Config) (measures : Depth.Structural.Plan) (bytecode : Execution.Bytecode F)
      (plan : Grouping.Plan (Depth.system cfg physical.system) (buildCallableLookup bytecode).2.2),
      exp = { exported with bytecode } ∧
      Physical.Prepared.DepthCertified compiled physical cfg ∧
      cfg.bits ≤ 24 ∧
      plan.WellFormedActivation ∧
      allDistinctNames (buildCallableLookup bytecode).1 = true ∧
      allDistinctNames ((Depth.system cfg physical.system).chips.map (·.name) ++
        plan.groups.map (·.checked.layout.name)) = true ∧
      allMemWidthsBelowModulus modulus (Depth.system cfg physical.system).chips = true ∧
      (∀ c ∈ (Depth.system cfg physical.system).chips, ∀ m ∈ c.memory, m.value.words.length < modulus) ∧
      (∀ c ∈ (Depth.system cfg physical.system).chips, Tiling.Bridge.checkChipEnables c = true) := by
  obtain ⟨cfg, measures, bytecode, plan, hexp, _, _, _, hdp, hdc, hdg, hmem, hmemLt, hen⟩ :=
    exportPreparedPlanWithEncoding_safety h
  obtain ⟨hcert, hbits, hact⟩ := physical.checkDepthPlan_sound hdp
  exact ⟨cfg, measures, bytecode, plan, hexp, hcert, hbits, hact, hdc, hdg, hmem, hmemLt, hen⟩

/-- Every trace section accepted by `exportTraceSectionWithVectorize` satisfies
`Grouping.checkPlanCertificate`, `exportSafetyOk`, and—whenever any chip is
vectorized—`VectorizedPlan.checkValidLanesCapped` and `u16` wire limits
(`vectorizedPlanWireLimitsOk`) at `effectiveWireParams autoVectorize blowup? extDegree?`. -/
theorem exportTraceSectionWithVectorize_safety [Field F] [DecidableEq F]
    {encoding : FieldEncoding} {modulus : Nat} {encode : F → Nat}
    {program : Program F} {artifact : Optimized.Artifact F}
    {physical : Physical.Prepared artifact}
    {original : Execution.Bytecode F} {cfg : Depth.Config} {measures : Depth.Structural.Plan}
    {bytecode : Execution.Bytecode F}
    {groups : List (String × List String)}
    {vectorize : List (String × Nat)}
    {autoVectorize : Option Vectorize.VectorizeConfig}
    {rowCounts : String → Option Nat}
    {replays : Option (List (Except String (Replay F)))}
    {blowup? extDegree? : Option Nat}
    {trace : ByteArray} {decisions : List Vectorize.VectorizeDecision}
    (h : exportTraceSectionWithVectorize encoding modulus encode program artifact physical
      original cfg measures bytecode groups vectorize autoVectorize rowCounts replays
      blowup? extDegree? = .ok (trace, decisions)) :
    ∃ plan : Grouping.Plan (Depth.system cfg physical.system) (buildCallableLookup bytecode).2.2,
      Grouping.checkPlanCertificate (Depth.system cfg physical.system) plan.singles plan.groups = true ∧
      exportSafetyOk modulus program physical cfg measures (buildCallableLookup bytecode).1
        (Depth.system cfg physical.system).chips plan = true ∧
      (let specs := (selectVectorizeSpecs physical plan
          (fun nm => (buildCallableLookup bytecode).2.1[nm]?.getD 0) vectorize autoVectorize rowCounts).1
       let wp := effectiveWireParams autoVectorize blowup? extDegree?
       specs.isEmpty = true ∨
       ∃ vp : Vectorize.VectorizedPlan (Depth.system cfg physical.system)
           (buildCallableLookup bytecode).2.2,
         Vectorize.VectorizedPlan.build plan specs = .ok vp ∧
         vp.checkValidLanesCapped = true ∧
         vectorizedPlanWireLimitsOk (fun nm => (buildCallableLookup bytecode).2.1[nm]?.getD 0) vp
           wp.1 wp.2 = true) := by
  unfold exportTraceSectionWithVectorize at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := except_bind_ok.mp h
  obtain ⟨plan, _, h⟩ := except_bind_ok.mp h
  split at h
  case isFalse => cases h
  rename_i hcert
  obtain ⟨_, _, h⟩ := except_bind_ok.mp h
  split at h
  case isFalse => cases h
  rename_i hsafety
  obtain ⟨_, _, h⟩ := except_bind_ok.mp h
  split at h
  · rename_i hempty
    exact ⟨plan, hcert, hsafety, Or.inl hempty⟩
  · obtain ⟨vp, hbuild, h⟩ := except_bind_ok.mp h
    split at h
    case isFalse => cases h
    rename_i hvvalid
    obtain ⟨_, _, h⟩ := except_bind_ok.mp h
    split at h
    case isFalse => cases h
    rename_i hvwire
    exact ⟨plan, hcert, hsafety, Or.inr ⟨vp, hbuild, hvvalid, hvwire⟩⟩

/-- Specialized exporter safety corollary for `exportPreparedPlanWithVectorize` over a
certified `GenericArtifact`: delivers `Physical.Prepared.DepthCertified`, `cfg.bits ≤ 24`,
`plan.WellFormedActivation`, distinct names, memory width bounds, boolean lookup enables,
and (whenever vectorized) `VectorizedPlan.checkValidLanesCapped` and `u16` wire limits
(`vectorizedPlanWireLimitsOk`) at `effectiveWireParams autoVectorize blowup? extDegree?`. -/
theorem exportPreparedPlanWithVectorize_depthCertified [Field F] [DecidableEq F]
    {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {encoding : FieldEncoding} {modulus : Nat} {encode : F → Nat}
    {exported exp : Execution.Export F}
    {groups : List (String × List String)}
    {vectorize : List (String × Nat)}
    {autoVectorize : Option Vectorize.VectorizeConfig}
    {rowCounts : String → Option Nat}
    {replays : Option (List (Except String (Replay F)))}
    {blowup? extDegree? : Option Nat}
    {trace : ByteArray} {decisions : List Vectorize.VectorizeDecision}
    (h : exportPreparedPlanWithVectorize encoding modulus encode compiled.inlined.program
      compiled.artifact physical exported groups vectorize autoVectorize rowCounts replays
      blowup? extDegree? = .ok (exp, trace, decisions)) :
    ∃ (cfg : Depth.Config) (measures : Depth.Structural.Plan) (bytecode : Execution.Bytecode F)
      (plan : Grouping.Plan (Depth.system cfg physical.system) (buildCallableLookup bytecode).2.2),
      exp = { exported with bytecode } ∧
      Physical.Prepared.DepthCertified compiled physical cfg ∧
      cfg.bits ≤ 24 ∧
      plan.WellFormedActivation ∧
      allDistinctNames (buildCallableLookup bytecode).1 = true ∧
      allDistinctNames ((Depth.system cfg physical.system).chips.map (·.name) ++
        plan.groups.map (·.checked.layout.name)) = true ∧
      allMemWidthsBelowModulus modulus (Depth.system cfg physical.system).chips = true ∧
      (∀ c ∈ (Depth.system cfg physical.system).chips, ∀ m ∈ c.memory, m.value.words.length < modulus) ∧
      (∀ c ∈ (Depth.system cfg physical.system).chips, Tiling.Bridge.checkChipEnables c = true) ∧
      (let specs := (selectVectorizeSpecs physical plan
          (fun nm => (buildCallableLookup bytecode).2.1[nm]?.getD 0) vectorize autoVectorize rowCounts).1
       let wp := effectiveWireParams autoVectorize blowup? extDegree?
       specs.isEmpty = true ∨
       ∃ vp : Vectorize.VectorizedPlan (Depth.system cfg physical.system)
           (buildCallableLookup bytecode).2.2,
         Vectorize.VectorizedPlan.build plan specs = .ok vp ∧
         vp.checkValidLanesCapped = true ∧
         vectorizedPlanWireLimitsOk (fun nm => (buildCallableLookup bytecode).2.1[nm]?.getD 0) vp
           wp.1 wp.2 = true) := by
  unfold exportPreparedPlanWithVectorize at h
  obtain ⟨⟨cfg, measures, bytecode⟩, _, h⟩ := except_bind_ok.mp h
  obtain ⟨⟨tr, decs⟩, ht, h⟩ := except_bind_ok.mp h
  have hp := except_pure_ok.mp h
  cases hp
  obtain ⟨plan, _, hsafety, hvec⟩ := exportTraceSectionWithVectorize_safety ht
  obtain ⟨hdp, hdc, hdg, hmem, hmemLt, hen⟩ := exportSafetyOk_sound hsafety
  obtain ⟨hcert, hbits, hact⟩ := physical.checkDepthPlan_sound hdp
  exact ⟨cfg, measures, bytecode, plan, rfl, hcert, hbits, hact, hdc, hdg, hmem, hmemLt, hen, hvec⟩

private theorem forIn_except_eq_id {α σ : Type} {xs : List α} {init : σ}
    {fE : α → σ → Except String (ForInStep σ)}
    (fI : α → σ → Id (ForInStep σ))
    (hf : ∀ a s, fE a s = .ok (fI a s)) :
    forIn (m := Except String) xs init fE = .ok (Id.run (forIn xs init fI)) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.forIn_cons, hf, bind, Except.bind, Id.run]
      cases fI x init with
      | done s' => rfl
      | yield s' => exact ih

/-- **Exact Pure Output Agreement (`exportTraceCore` ↔ `exportPreparedPlanWithEncoding`):**
Whenever `exportTraceCore` succeeds with `.ok res` (which is also the exact value returned by
`exportPreparedPlanTimedIO`), `exportPreparedPlanWithEncoding` returns the exact same bytecode
and byte-identical trace section. -/
theorem exportTraceCore_eq_exportPreparedPlanWithEncoding [Field F] [DecidableEq F]
    {encoding : FieldEncoding} {modulus : Nat} {encode : F → Nat}
    {program : Program F} {artifact : Optimized.Artifact F}
    {physical : Physical.Prepared artifact}
    {exported : Execution.Export F}
    {groups : List (String × List String)}
    {replays : Option (List (Except String (Replay F)))}
    {c2Blowup c2ExtDegree : Nat}
    {res : ExportTraceCoreResult F modulus program physical}
    (h : exportTraceCore encoding modulus encode program artifact physical exported
      groups replays c2Blowup c2ExtDegree = .ok res) :
    exportPreparedPlanWithEncoding encoding modulus encode program artifact physical exported
      groups replays c2Blowup c2ExtDegree =
      .ok ({ exported with bytecode := res.bytecode }, res.traceBytes) := by
  unfold exportTraceCore at h
  obtain ⟨⟨cfg, measures, bytecode⟩, hbc, h⟩ := except_bind_ok.mp h
  dsimp only [buildCallableLookup] at h
  obtain ⟨packedOpt, hpack, h⟩ := except_bind_ok.mp h
  obtain ⟨plan, hplan, h⟩ := except_bind_ok.mp h
  unfold exportPreparedPlanWithEncoding exportTraceSection
  rw [hbc]
  simp only [bind, Except.bind] at hpack hplan h ⊢
  rw [forIn_except_eq_id (fI := fun (x : String × List String)
      (r : MProd (List (String × List (Circuit.Chip F))) (List String)) =>
    let names := (x.2.map physical.representative).dedup
    let chips := (Depth.system cfg physical.system).chips.filter fun c =>
      names.contains c.name && !r.snd.contains c.name && !artifact.entries.contains c.name
    match chips with
    | [] => pure (ForInStep.yield ⟨r.fst, r.snd⟩)
    | [c] =>
      if (x.1 == c.name || decide (c.sends.length + c.memory.length < 2)) = true then
        pure (ForInStep.yield ⟨r.fst, r.snd⟩)
      else
        pure (ForInStep.yield ⟨r.fst ++ [(x.1, [c])], r.snd ++ [c.name]⟩)
    | _ =>
      pure (ForInStep.yield ⟨r.fst ++ [(x.1, chips)], r.snd ++ chips.map (·.name)⟩))]
  · dsimp only
    have hsel :
        (Id.run (forIn groups
          (MProd.mk ([] : List (String × List (Circuit.Chip F))) ([] : List String))
          fun (x : String × List String)
              (r : MProd (List (String × List (Circuit.Chip F))) (List String)) =>
            let names := (x.2.map physical.representative).dedup
            let chips := (Depth.system cfg physical.system).chips.filter fun c =>
              names.contains c.name && !r.snd.contains c.name && !artifact.entries.contains c.name
            match chips with
            | [] => pure (ForInStep.yield ⟨r.fst, r.snd⟩)
            | [c] =>
              if (x.1 == c.name || decide (c.sends.length + c.memory.length < 2)) = true then
                pure (ForInStep.yield ⟨r.fst, r.snd⟩)
              else
                pure (ForInStep.yield ⟨r.fst ++ [(x.1, [c])], r.snd ++ [c.name]⟩)
            | _ =>
              pure (ForInStep.yield ⟨r.fst ++ [(x.1, chips)], r.snd ++ chips.map (·.name)⟩))).fst =
        selectGroupingCandidates physical (Depth.system cfg physical.system) groups := by
      unfold selectGroupingCandidates
      dsimp only [Id.run]
      rfl
    rw [hsel, hpack]
    dsimp only
    rw [hplan]
    dsimp only
    unfold exportSelectedTrace
    dsimp only
    by_cases hcert : Grouping.checkPlanCertificate (Depth.system cfg physical.system) plan.singles plan.groups = true
    · rw [dite_cond_eq_true (eq_true hcert)] at h
      rw [ite_cond_eq_true _ _ (eq_true hcert), pure_bind]
      by_cases hsafety : exportSafetyOk modulus program physical cfg measures
          (bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name))
          (Depth.system cfg physical.system).chips plan = true
      · rw [dite_cond_eq_true (eq_true hsafety)] at h
        rw [ite_cond_eq_true _ _ (eq_true hsafety), pure_bind]
        obtain ⟨tr, htr, hret⟩ := except_bind_ok.mp h
        have hmk := except_pure_ok.mp hret
        subst hmk
        unfold serializeTraceSection at htr
        dsimp only at htr ⊢
        rw [htr]
        simp only [bind, Except.bind, pure, Except.pure]
      · rw [dite_cond_eq_false (eq_false hsafety)] at h; cases h
    · rw [dite_cond_eq_false (eq_false hcert)] at h; cases h
  · rintro ⟨name, names⟩ ⟨sel, used⟩
    dsimp only
    split
    · rfl
    · split <;> rfl
    · rfl

/-- **Exact Pure Output Agreement (`exportTraceCoreWithVectorize` ↔ `exportPreparedPlanWithVectorize`):**
Whenever `exportTraceCoreWithVectorize` succeeds with `.ok res` (which is also the exact value
returned by `exportPreparedPlanTimedWithVectorizeIO`), `exportPreparedPlanWithVectorize`
produces the exact same bytecode, byte-identical trace section, and decisions. -/
theorem exportTraceCoreWithVectorize_eq_exportPreparedPlanWithVectorize [Field F] [DecidableEq F]
    {encoding : FieldEncoding} {modulus : Nat} {encode : F → Nat}
    {program : Program F} {artifact : Optimized.Artifact F}
    {physical : Physical.Prepared artifact}
    {exported : Execution.Export F}
    {groups : List (String × List String)}
    {vectorize : List (String × Nat)}
    {autoVectorize : Option Vectorize.VectorizeConfig}
    {rowCounts : String → Option Nat}
    {replays : Option (List (Except String (Replay F)))}
    {blowup? extDegree? : Option Nat}
    {res : ExportTraceCoreVectorizedResult F modulus program physical}
    (h : exportTraceCoreWithVectorize encoding modulus encode program artifact physical exported
      groups vectorize autoVectorize rowCounts replays blowup? extDegree? = .ok res) :
    exportPreparedPlanWithVectorize encoding modulus encode program artifact physical exported
      groups vectorize autoVectorize rowCounts replays blowup? extDegree? =
      .ok ({ exported with bytecode := res.bytecode }, res.traceBytes, res.decisions) := by
  unfold exportTraceCoreWithVectorize at h
  obtain ⟨⟨cfg, measures, bytecode⟩, hbc, h⟩ := except_bind_ok.mp h
  dsimp only at h
  obtain ⟨packedOpt, hpack, h⟩ := except_bind_ok.mp h
  obtain ⟨plan, hplan, h⟩ := except_bind_ok.mp h
  unfold exportPreparedPlanWithVectorize exportTraceSectionWithVectorize
  rw [hbc]
  simp only [bind, Except.bind] at hpack hplan h ⊢
  rw [hpack]
  dsimp only
  rw [hplan]
  dsimp only
  split at h
  case isFalse => cases h
  rename_i hcert
  rw [ite_cond_eq_true _ _ (eq_true hcert)]
  simp only [pure, Except.pure]
  split at h
  case isFalse => cases h
  rename_i hsafety
  rw [ite_cond_eq_true _ _ (eq_true hsafety)]
  split at h
  · rename_i hempty
    rw [ite_cond_eq_true _ _ (eq_true hempty)]
    obtain ⟨tr, htr, hret⟩ := except_bind_ok.mp h
    have hmk := except_pure_ok.mp hret
    subst hmk
    rw [htr]
  · rename_i hne
    rw [ite_cond_eq_false _ _ (eq_false hne)]
    obtain ⟨vp, hvp, h⟩ := except_bind_ok.mp h
    rw [hvp]
    dsimp only
    split at h
    case isFalse => cases h
    rename_i hvvalid
    rw [ite_cond_eq_true _ _ (eq_true hvvalid)]
    split at h
    case isFalse => cases h
    rename_i hvwire
    rw [ite_cond_eq_true _ _ (eq_true hvwire)]
    obtain ⟨tr, htr, hret⟩ := except_bind_ok.mp h
    have hmk := except_pure_ok.mp hret
    subst hmk
    rw [htr]

/-- When `autoVectorize = none` and `extDegree? = none`, `effectiveWireParams` defaults to
Protocol v7 `(8, DegreeBudget.v7ExtDegree)` (`ExtVal5`), never silently falling back to `3`. -/
theorem effectiveWireParams_none_eq_v7 :
    effectiveWireParams none none none = (8, DegreeBudget.v7ExtDegree) := rfl

theorem effectiveWireParams_blowup_only_uses_v7_ext (b : Nat) :
    effectiveWireParams none (some b) none = (b, DegreeBudget.v7ExtDegree) := rfl

/-- Standalone vectorization overlay safety: whenever `exportVectorization` succeeds, both
`vplan.checkValidLanesCapped` and full verifying-key `u16` wire limits
(`vectorizedPlanWireLimitsOk`) at `effectiveWireParams none blowup? extDegree?` hold. -/
theorem exportVectorization_safety [Field F] [DecidableEq F]
    {source : Circuit.System F} {id : String → Except String Nat}
    {vplan : Vectorize.VectorizedPlan source id}
    {callableId? : Option (String → Nat)} {blowup? extDegree? : Option Nat}
    {bytes : ByteArray}
    (h : exportVectorization vplan callableId? blowup? extDegree? = .ok bytes) :
    vplan.checkValidLanesCapped = true ∧
    (let callableId : String → Nat :=
       callableId?.getD fun name =>
         match id name with
         | .ok n => n
         | .error _ => 0
     let wp := effectiveWireParams none blowup? extDegree?
     vectorizedPlanWireLimitsOk callableId vplan wp.1 wp.2 = true) := by
  unfold exportVectorization at h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hvvalid
  obtain ⟨_, _, h⟩ := except_bind_ok.mp h
  split at h
  case isFalse => cases h
  rename_i hvwire
  exact ⟨hvvalid, hvwire⟩

end ExportSafetyTheorems

section SelfTests

/-- info: 'Aiur.Trace.exportSafetyOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportSafetyOk_sound

/-- info: 'Aiur.Trace.exportTraceSection_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportTraceSection_safety

/-- info: 'Aiur.Trace.exportPreparedPlanWithEncoding_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportPreparedPlanWithEncoding_safety

/-- info: 'Aiur.Trace.exportPreparedPlanWithEncoding_depthCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportPreparedPlanWithEncoding_depthCertified

/-- info: 'Aiur.Trace.exportTraceSectionWithVectorize_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportTraceSectionWithVectorize_safety

/-- info: 'Aiur.Trace.exportPreparedPlanWithVectorize_depthCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportPreparedPlanWithVectorize_depthCertified

/-- info: 'Aiur.Trace.exportTraceCore_eq_exportPreparedPlanWithEncoding' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportTraceCore_eq_exportPreparedPlanWithEncoding

/-- info: 'Aiur.Trace.exportTraceCoreWithVectorize_eq_exportPreparedPlanWithVectorize' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportTraceCoreWithVectorize_eq_exportPreparedPlanWithVectorize

/-- info: 'Aiur.Trace.exportVectorization_safety' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportVectorization_safety

end SelfTests

end Aiur.Trace
