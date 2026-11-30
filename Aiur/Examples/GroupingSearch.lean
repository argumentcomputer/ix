import Lean.Data.Json
import Std.Data.HashMap

/-!
# Grouping policy search

Suggest a function-grouping policy from layout metrics (`grouping_tune --metrics`
or `ix-prover fft-compare --dump-profile`) and recorded per-function or per-shard
row counts. This is an untrusted search heuristic, not an artifact compiler: feed
its emitted JSON policy (`[[group_name, [member, ...]], ...]`) to `grouping_tune --policy`
or `ixcc-aiur --group-plan` to obtain certified layouts checked by
`Aiur.Optimized.Grouping.preparePlan`.

Every workload's estimated stage-1 cells and exact MultiSTARK v6 FFT element-ops
stay within the starting policy's budget; column count and circuit count are
smaller secondary objectives.

```sh
# Legacy single-workload mode (compatible with `grouping_tune --metrics` + `compare`):
grouping_search METRICS OUTPUT --prefix P --profile COUNTS SHAPES [--profile ...]
  [--log-blowup N] [--extension-degree N] [--max-lookup-group N]
  [--max-members N] [--max-cold-members N]
  [--max-group-nodes N] [--max-group-zeros N]
  [--sweeps N] [--init-ungrouped] [--report-only]

# Multi-shard corpus mode (direct from `ix-prover fft-compare --dump-profile`):
grouping_search PROFILE.json OUTPUT --prefix P --shard-profile PROFILE.json
  [--log-blowup 2] [--extension-degree 3] [--max-members 48]
  [--max-group-nodes 54000] [--max-group-zeros 54000] [--sweeps 12]
  [--swap-top-groups 24] [--fft-budget-only] [--try-both]
  [--col-weight-milli 50] [--circuit-weight-milli 10]
  [--cell-weight-milli 200] [--fft-weight-milli 1000]
```

In `--shard-profile` mode, each shard's power-of-two padding height is summed
independently across all shards in the corpus (e.g. all 153 `InitStd` shards),
using the exact MultiSTARK v6 Goldilocks (`ExtVal3`) FFT/NTT formula matching
`crates/ixvm/src/fft.rs`, while guarding cumulative per-group verifying-key DAG
`nodes` and `zeros` below the Protocol v6 `u16` limit (`65,535`).
-/

open Lean

namespace GroupingSearch

/-- One function chip's layout metrics (with optional Protocol v6 VK DAG size
bounds `nodes` and `zeros`). -/
structure Chip where
  name : String
  privateColumns : Nat
  lifted : Nat
  shared : Nat
  lookups : Array (Nat × Nat)
  constraintDegree : Nat
  nodes : Nat := 0
  zeros : Nat := 0
  deriving Inhabited

instance : FromJson Chip where
  fromJson? j := do
    let lookups : Array (Array Nat) ← j.getObjValAs? (Array (Array Nat)) "lookups"
    let nodes := (j.getObjValAs? Nat "nodes").toOption.getD 0
    let zeros := (j.getObjValAs? Nat "zeros").toOption.getD 0
    return {
      name := ← j.getObjValAs? String "name"
      privateColumns := ← j.getObjValAs? Nat "private"
      lifted := ← j.getObjValAs? Nat "lifted"
      shared := ← j.getObjValAs? Nat "shared"
      lookups := lookups.map fun p => (p[0]!, p[1]!)
      constraintDegree := ← j.getObjValAs? Nat "constraint_degree"
      nodes, zeros }

/-- A measured circuit shape: `(stage1_width, stage2_width, quotient_degree)`,
where `stage2_width` is already in base-field (`Val`) columns (`D * ext_cols`). -/
abbrev Shape := Nat × Nat × Nat

/-- Python's `int.bit_length`. -/
def bitLength (n : Nat) : Nat := if n == 0 then 0 else Nat.log2 n + 1

/-- The padded power-of-two trace height for `n` raw rows (`0` for `0`). -/
def padded (n : Nat) : Nat := if n == 0 then 0 else 2 ^ bitLength (n - 1)

/-- `n * log2(n)` base-field FFT element operations (`0` for `n <= 1`).
Exact radix-2 butterflies equal `nlogn n / 2`. -/
def nlogn (n : Nat) : Nat := if n ≤ 1 then 0 else n * Nat.log2 n

/-- Exact MultiSTARK v6 base-field FFT element-ops matching `crates/ixvm/src/fft.rs`:
- Stage 1 + Stage 2 `coset_lde_batch`: `(W1 + W2_base) * (B + 1) * H log2 H`
- Quotient split iDFT + chunk LDE: `D * (Q*H) log2 (Q*H) + (D*Q) * (B + 1) * H log2 H`
where `B = 2^logBlowup` and `D = extensionDegree` (`3` for `ExtVal3`). -/
def fftCost (main auxiliary quotient height : Nat) (logBlowup : Nat := 2)
    (extensionDegree : Nat := 3) : Nat :=
  if height == 0 then 0
  else
    let blowup := 1 <<< logBlowup
    let lde := (blowup + 1) * nlogn height
    (main + auxiliary + extensionDegree * quotient) * lde
      + extensionDegree * nlogn (quotient * height)

-- Cross-check against `crates/ixvm/src/fft.rs` unit-test vectors (`hot` & `fixed_u8`).
#guard fftCost 20 12 2 128 2 3 == 176384
#guard fftCost 1 3 1 256 2 3 == 77824
#guard fftCost 20 12 2 0 2 3 == 0

def lookupDegree (lookups : Array (Nat × Nat)) (size : Nat) : Nat := Id.run do
  let mut result := 1
  let mut at_ := 0
  while at_ < lookups.size do
    let chunk := lookups.extract at_ (at_ + size)
    let degree := chunk.foldl (· + ·.1) 0
    let worst := chunk.foldl (fun m p => max m (p.2 + degree - p.1)) 0
    result := max result (max (degree + 1) worst)
    at_ := at_ + size
  return result

/-- `ceil(a / b)` for positive `b`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def sorted (xs : Array Nat) : Array Nat := xs.qsort (· < ·)

def mergeLookupSlots (a b : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let n := max a.size b.size
  let mut out := Array.emptyWithCapacity n
  for j in [:n] do
    let pa := a[j]?.getD (0, 0)
    let pb := b[j]?.getD (0, 0)
    out := out.push (max pa.1 pb.1, max pa.2 pb.2)
  return out

def shapeFromSummary (width : Nat) (lookups : Array (Nat × Nat))
    (maxConstraintDeg : Nat) (extensionDegree maxLookupGroup : Nat) : Shape := Id.run do
  let constraints := max maxConstraintDeg 2
  let quotient := padded (max 2 (max constraints (lookupDegree lookups 1)) - 1)
  let mut size := 1
  let mut candidate := min maxLookupGroup lookups.size
  while candidate > 1 do
    if padded (max 2 (max constraints (lookupDegree lookups candidate)) - 1) ≤ quotient then
      size := candidate
      break
    candidate := candidate - 1
  let aux := extensionDegree * ceilDiv (max 1 lookups.size) size
  return (width, aux, quotient)

/-- One workload consists of `S >= 1` shards; each chip `i` stores a sparse
array of `(shardIdx, rawRows)` pairs so cold chips cost O(1). -/
structure Workload where
  numShards : Nat
  chipShards : Array (Array (Nat × Nat))
  deriving Inhabited

/-- Mutable state of one group slot during search. -/
structure GroupState where
  alive : Bool := false
  members : Array Nat := #[]
  hasEntry : Bool := false
  sumPrivLifted : Nat := 0
  maxShared : Nat := 0
  sumNodes : Nat := 0
  sumZeros : Nat := 0
  maxConstraintDeg : Nat := 2
  lookupSlots : Array (Nat × Nat) := #[]
  shape : Shape := (0, 0, 1)
  /-- Dense summed raw rows per `(workload, shard)` when `totalRows > 0`. -/
  shardRows : Array (Array Nat) := #[]
  totalRows : Nat := 0
  /-- `#[main, 1, cells_0, fft_0, ...]` -/
  cost : Array Int := #[]
  deriving Inhabited

structure Context where
  chips : Array Chip
  singletonShapes : Array Shape
  isEntry : Array Bool
  workloads : Array Workload
  chipTotalRows : Array Nat
  logBlowup : Nat
  extensionDegree : Nat
  maxLookupGroup : Nat
  maxMembers : Nat
  maxColdMembers : Nat
  maxGroupNodes : Nat
  maxGroupZeros : Nat

def emptyCost (numWorkloads : Nat) : Array Int :=
  Array.replicate (2 + 2 * numWorkloads) 0

def addAll (a b : Array Int) : Array Int :=
  (a.zip b).map fun (x, y) => x + y

def subAll (a b : Array Int) : Array Int :=
  (a.zip b).map fun (x, y) => x - y

def Context.evalRowsCost (ctx : Context) (shape : Shape)
    (shardRows : Array (Array Nat)) (totalRows : Nat) : Array Int := Id.run do
  let (main, aux, quot) := shape
  let mut values : Array Int := Array.emptyWithCapacity (2 + 2 * ctx.workloads.size)
  values := values.push (main : Int) |>.push (1 : Int)
  if totalRows == 0 then
    for _ in [:ctx.workloads.size] do
      values := values.push 0 |>.push 0
    return values
  for wIdx in [:ctx.workloads.size] do
    let rows := shardRows[wIdx]!
    let mut cells : Nat := 0
    let mut fft : Nat := 0
    for r in rows do
      if r > 0 then
        let h := padded r
        cells := cells + h * main
        fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    values := values.push (cells : Int) |>.push (fft : Int)
  return values

def Context.buildGroup (ctx : Context) (members : Array Nat) : GroupState := Id.run do
  if members.isEmpty then
    return { alive := false, cost := emptyCost ctx.workloads.size }
  let members := sorted members
  let mut hasEntry := false
  let mut sumPrivLifted := 0
  let mut maxShared := 0
  let mut sumNodes := 0
  let mut sumZeros := 0
  let mut maxConstraintDeg := 2
  let mut lookupSlots : Array (Nat × Nat) := #[]
  let mut totalRows := 0
  for m in members do
    let c := ctx.chips[m]!
    if ctx.isEntry[m]! then hasEntry := true
    sumPrivLifted := sumPrivLifted + c.privateColumns + c.lifted
    maxShared := max maxShared c.shared
    sumNodes := sumNodes + c.nodes
    sumZeros := sumZeros + c.zeros
    maxConstraintDeg := max maxConstraintDeg c.constraintDegree
    lookupSlots := mergeLookupSlots lookupSlots c.lookups
    totalRows := totalRows + ctx.chipTotalRows[m]!
  let shape :=
    if members.size == 1 then ctx.singletonShapes[members[0]!]!
    else
      let width := 1 + sumPrivLifted + maxShared
      shapeFromSummary width lookupSlots maxConstraintDeg ctx.extensionDegree ctx.maxLookupGroup
  let mut shardRows : Array (Array Nat) := #[]
  if totalRows > 0 then
    shardRows := Array.emptyWithCapacity ctx.workloads.size
    for w in ctx.workloads do
      let mut arr := Array.replicate w.numShards 0
      for m in members do
        for (s, r) in w.chipShards[m]! do
          arr := arr.modify s (· + r)
      shardRows := shardRows.push arr
  let cost := ctx.evalRowsCost shape shardRows totalRows
  return {
    alive := true, members, hasEntry, sumPrivLifted, maxShared,
    sumNodes, sumZeros, maxConstraintDeg, lookupSlots, shape,
    shardRows, totalRows, cost }

def Context.withinLimits (ctx : Context) (totalNodes totalZeros : Nat) : Bool :=
  (ctx.maxGroupNodes == 0 || totalNodes ≤ ctx.maxGroupNodes) &&
  (ctx.maxGroupZeros == 0 || totalZeros ≤ ctx.maxGroupZeros)

def Context.memberCap (ctx : Context) (combinedTotalRows : Nat) : Nat :=
  if combinedTotalRows == 0 then ctx.maxColdMembers else ctx.maxMembers

/-- Fast exact evaluation of adding chip `m` to an existing non-empty group `g`,
avoiding member re-scans and skipping the shard loop when both are cold. -/
def Context.evalAddMemberCost (ctx : Context) (g : GroupState) (m : Nat) : Array Int := Id.run do
  let c := ctx.chips[m]!
  let width := 1 + g.sumPrivLifted + c.privateColumns + c.lifted + max g.maxShared c.shared
  let slots := mergeLookupSlots g.lookupSlots c.lookups
  let deg := max g.maxConstraintDeg c.constraintDegree
  let shape := shapeFromSummary width slots deg ctx.extensionDegree ctx.maxLookupGroup
  let (main, aux, quot) := shape
  let mRows := ctx.chipTotalRows[m]!
  let mut values : Array Int := Array.emptyWithCapacity (2 + 2 * ctx.workloads.size)
  values := values.push (main : Int) |>.push (1 : Int)
  if g.totalRows == 0 && mRows == 0 then
    for _ in [:ctx.workloads.size] do
      values := values.push 0 |>.push 0
    return values
  for wIdx in [:ctx.workloads.size] do
    let w := ctx.workloads[wIdx]!
    let sparseM := w.chipShards[m]!
    let mut cells : Nat := 0
    let mut fft : Nat := 0
    if g.totalRows == 0 then
      for (_, r) in sparseM do
        let h := padded r
        cells := cells + h * main
        fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    else if mRows == 0 then
      let gRows := g.shardRows[wIdx]!
      for r in gRows do
        if r > 0 then
          let h := padded r
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    else
      let gRows := g.shardRows[wIdx]!
      let mut p := 0
      for s in [:w.numShards] do
        let mut r := gRows[s]!
        if p < sparseM.size then
          let (ms, mr) := sparseM[p]!
          if ms == s then
            r := r + mr
            p := p + 1
        if r > 0 then
          let h := padded r
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    values := values.push (cells : Int) |>.push (fft : Int)
  return values

/-- Fast exact evaluation of merging two existing non-empty groups `a` and `b`. -/
def Context.evalMergeGroupsCost (ctx : Context) (a b : GroupState) : Array Int := Id.run do
  let width := 1 + a.sumPrivLifted + b.sumPrivLifted + max a.maxShared b.maxShared
  let slots := mergeLookupSlots a.lookupSlots b.lookupSlots
  let deg := max a.maxConstraintDeg b.maxConstraintDeg
  let shape := shapeFromSummary width slots deg ctx.extensionDegree ctx.maxLookupGroup
  let (main, aux, quot) := shape
  let mut values : Array Int := Array.emptyWithCapacity (2 + 2 * ctx.workloads.size)
  values := values.push (main : Int) |>.push (1 : Int)
  if a.totalRows == 0 && b.totalRows == 0 then
    for _ in [:ctx.workloads.size] do
      values := values.push 0 |>.push 0
    return values
  for wIdx in [:ctx.workloads.size] do
    let w := ctx.workloads[wIdx]!
    let mut cells : Nat := 0
    let mut fft : Nat := 0
    if a.totalRows == 0 then
      for r in b.shardRows[wIdx]! do
        if r > 0 then
          let h := padded r
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    else if b.totalRows == 0 then
      for r in a.shardRows[wIdx]! do
        if r > 0 then
          let h := padded r
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    else
      let aRows := a.shardRows[wIdx]!
      let bRows := b.shardRows[wIdx]!
      for s in [:w.numShards] do
        let r := aRows[s]! + bRows[s]!
        if r > 0 then
          let h := padded r
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    values := values.push (cells : Int) |>.push (fft : Int)
  return values

def totalCost (groups : Array GroupState) (numWorkloads : Nat) : Array Int := Id.run do
  let mut sum := emptyCost numWorkloads
  for g in groups do
    if g.alive then
      sum := addAll sum g.cost
  return sum

def score (weights : Array Float) (delta : Array Int) : Float :=
  (delta.zip weights).foldl (fun acc (d, w) => acc + Float.ofInt d * w) 0

def fits (fftBudgetOnly : Bool) (budget current delta : Array Int) : Bool :=
  (List.range (current.size - 2)).all fun k =>
    if fftBudgetOnly && k % 2 == 0 then true
    else current[k + 2]! + delta[k + 2]! ≤ budget[k + 2]!

#guard fits false #[0, 0, 100, 1000] #[0, 0, 100, 1000] #[0, 0, 1, -10] == false
#guard fits true #[0, 0, 100, 1000] #[0, 0, 100, 1000] #[0, 0, 1, -10] == true
#guard fits true #[0, 0, 100, 1000] #[0, 0, 100, 1000] #[0, 0, -50, 1] == false

def totalFftOps (cost : Array Int) (numWorkloads : Nat) : Int := Id.run do
  let mut acc : Int := 0
  for k in [:numWorkloads] do
    acc := acc + cost[3 + 2 * k]!
  return acc

def maxGroupStats (groups : Array GroupState) : Nat × Nat × Nat :=
  groups.foldl (fun (mn, mz, mm) g =>
    if g.alive then (max mn g.sumNodes, max mz g.sumZeros, max mm g.members.size)
    else (mn, mz, mm)) (0, 0, 0)

def readJson (path : System.FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

/-- `representatives` is a list of `[name, representative]` pairs. -/
def representatives (metrics : Json) : IO (Std.HashMap String String) := do
  let pairs ← IO.ofExcept (metrics.getObjValAs? (Array (String × String)) "representatives")
  return pairs.foldl (fun m (k, v) => m.insert k v) {}

structure Options where
  metrics : System.FilePath
  output : System.FilePath
  profiles : Array (System.FilePath × System.FilePath) := #[]
  shardProfiles : Array System.FilePath := #[]
  prefix_ : String := ""
  logBlowup : Nat := 2
  extensionDegree : Nat := 3
  maxLookupGroup : Nat := 8
  maxMembers : Nat := 48
  maxColdMembers : Option Nat := none
  maxGroupNodes : Nat := 54000
  maxGroupZeros : Nat := 54000
  sweeps : Nat := 12
  swapTopGroups : Nat := 24
  colWeightMilli : Nat := 50
  circuitWeightMilli : Nat := 10
  cellWeightMilli : Nat := 200
  fftWeightMilli : Nat := 1000
  fftBudgetOnly : Bool := false
  initUngrouped : Bool := false
  tryBoth : Bool := false
  reportOnly : Bool := false

def parseArgs : List String → Options → Except String Options
  | [], o =>
    if (o.profiles.isEmpty && o.shardProfiles.isEmpty) || o.prefix_.isEmpty then
      .error "--prefix and at least one --profile or --shard-profile are required"
    else .ok o
  | "--profile" :: counts :: shapes :: rest, o =>
    parseArgs rest { o with profiles := o.profiles.push (counts, shapes) }
  | "--shard-profile" :: path :: rest, o =>
    parseArgs rest { o with shardProfiles := o.shardProfiles.push path }
  | "--prefix" :: p :: rest, o => parseArgs rest { o with prefix_ := p }
  | "--log-blowup" :: n :: rest, o => match n.toNat? with
    | some n => if n > 0 && n ≤ 4 then parseArgs rest { o with logBlowup := n }
      else .error "--log-blowup must be in 1..=4"
    | none => .error "--log-blowup expects a number"
  | "--extension-degree" :: n :: rest, o => match n.toNat? with
    | some n => if n > 0 then parseArgs rest { o with extensionDegree := n }
      else .error "--extension-degree must be positive"
    | none => .error "--extension-degree expects a number"
  | "--max-lookup-group" :: n :: rest, o => match n.toNat? with
    | some n => if n > 0 && n ≤ 8 then parseArgs rest { o with maxLookupGroup := n }
      else .error "--max-lookup-group must be in 1..=8"
    | none => .error "--max-lookup-group expects a number"
  | "--max-members" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with maxMembers := n }
    | none => .error "--max-members expects a number"
  | "--max-cold-members" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with maxColdMembers := some n }
    | none => .error "--max-cold-members expects a number"
  | "--max-group-nodes" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with maxGroupNodes := n }
    | none => .error "--max-group-nodes expects a number"
  | "--max-group-zeros" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with maxGroupZeros := n }
    | none => .error "--max-group-zeros expects a number"
  | "--sweeps" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with sweeps := n }
    | none => .error "--sweeps expects a number"
  | "--swap-top-groups" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with swapTopGroups := n }
    | none => .error "--swap-top-groups expects a number"
  | "--col-weight-milli" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with colWeightMilli := n }
    | none => .error "--col-weight-milli expects a number"
  | "--circuit-weight-milli" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with circuitWeightMilli := n }
    | none => .error "--circuit-weight-milli expects a number"
  | "--cell-weight-milli" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with cellWeightMilli := n }
    | none => .error "--cell-weight-milli expects a number"
  | "--fft-weight-milli" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with fftWeightMilli := n }
    | none => .error "--fft-weight-milli expects a number"
  | "--fft-budget-only" :: rest, o => parseArgs rest { o with fftBudgetOnly := true }
  | "--init-ungrouped" :: rest, o => parseArgs rest { o with initUngrouped := true }
  | "--try-both" :: rest, o => parseArgs rest { o with tryBoth := true }
  | "--report-only" :: rest, o => parseArgs rest { o with reportOnly := true }
  | arg :: _, _ => .error s!"unexpected argument {arg}"

def buildWeights (o : Options) (numWorkloads : Nat) (ref : Array Int) : Array Float := Id.run do
  let n := numWorkloads.toFloat
  let colW := o.colWeightMilli.toFloat / 1000.0
  let circW := o.circuitWeightMilli.toFloat / 1000.0
  let cellW := o.cellWeightMilli.toFloat / 1000.0
  let fftW := o.fftWeightMilli.toFloat / 1000.0
  let mut weights : Array Float :=
    #[colW / (Float.ofInt (max 1 ref[0]!)), circW / (Float.ofInt (max 1 ref[1]!))]
  for k in [:numWorkloads] do
    weights := weights.push (cellW / n / Float.ofInt (max 1 ref[2 + 2 * k]!))
      |>.push (fftW / n / Float.ofInt (max 1 ref[3 + 2 * k]!))
  return weights

def runSearch (ctx : Context) (o : Options) (startGroups : Array GroupState)
    (singletonCache : Array (Array Int)) (label : String) :
    IO (Array GroupState × Array Int × Array Int × Array Float) := do
  let mut groups := startGroups
  let mut owner : Array Nat := Array.replicate ctx.chips.size 0
  for (g, gid) in groups.zipIdx do
    for m in g.members do
      owner := owner.set! m gid
  let initial := totalCost groups ctx.workloads.size
  let weights := buildWeights o ctx.workloads.size initial
  let mut current := initial
  let mut aliveCount := groups.size
  if !o.reportOnly then
    for sweep in [:o.sweeps] do
      let mut movesA := 0
      let mut movesB := 0
      let mut movesC := 0
      -- Phase A: single-member moves (re-home to another group or split out as singleton).
      for member in [:ctx.chips.size] do
        if ctx.isEntry[member]! then continue
        let srcGid := owner[member]!
        let src := groups[srcGid]!
        if !src.alive then continue
        let chip := ctx.chips[member]!
        let mRows := ctx.chipTotalRows[member]!
        let remainder := src.members.filter (· != member)
        let remState := ctx.buildGroup remainder
        let baseDelta := subAll remState.cost src.cost
        let mut bestGain : Float := -1e-10
        let mut bestTarget : Option (Option Nat) := none
        let mut bestDelta : Array Int := #[]
        -- Candidate 1: split out as a new singleton (when currently in a multi-member group).
        if src.members.size > 1 then
          let delta := addAll baseDelta singletonCache[member]!
          let gain := score weights delta
          if gain < bestGain && fits o.fftBudgetOnly initial current delta then
            bestGain := gain
            bestTarget := some none
            bestDelta := delta
        -- Candidate 2: move into any compatible existing group.
        for dstGid in [:groups.size] do
          if dstGid == srcGid then continue
          let dst := groups[dstGid]!
          if !dst.alive || dst.hasEntry then continue
          let cap := ctx.memberCap (dst.totalRows + mRows)
          if dst.members.size ≥ cap then continue
          if !ctx.withinLimits (dst.sumNodes + chip.nodes) (dst.sumZeros + chip.zeros) then
            continue
          let combCost := ctx.evalAddMemberCost dst member
          let delta := addAll baseDelta (subAll combCost dst.cost)
          let gain := score weights delta
          if gain < bestGain && fits o.fftBudgetOnly initial current delta then
            bestGain := gain
            bestTarget := some (some dstGid)
            bestDelta := delta
        if let some targetOpt := bestTarget then
          match targetOpt with
          | none =>
            let newGid := groups.size
            groups := groups.push (ctx.buildGroup #[member])
            owner := owner.set! member newGid
            aliveCount := aliveCount + 1
          | some dstGid =>
            let dst := groups[dstGid]!
            groups := groups.set! dstGid (ctx.buildGroup (dst.members.push member))
            owner := owner.set! member dstGid
          if remainder.isEmpty then
            groups := groups.set! srcGid { alive := false }
            aliveCount := aliveCount - 1
          else
            groups := groups.set! srcGid remState
          current := addAll current bestDelta
          movesA := movesA + 1

      -- Phase B: whole-group merges (symmetric pairs `srcGid < dstGid`).
      let numSlots := groups.size
      for srcGid in [:numSlots] do
        let src := groups[srcGid]!
        if !src.alive || src.hasEntry then continue
        let mut bestGain : Float := -1e-10
        let mut bestDst : Option Nat := none
        let mut bestDelta : Array Int := #[]
        for dstGid in [(srcGid + 1):numSlots] do
          let dst := groups[dstGid]!
          if !dst.alive || dst.hasEntry then continue
          let cap := ctx.memberCap (src.totalRows + dst.totalRows)
          if src.members.size + dst.members.size > cap then continue
          if !ctx.withinLimits (src.sumNodes + dst.sumNodes) (src.sumZeros + dst.sumZeros) then
            continue
          let combCost := ctx.evalMergeGroupsCost src dst
          let delta := subAll combCost (addAll src.cost dst.cost)
          let gain := score weights delta
          if gain < bestGain && fits o.fftBudgetOnly initial current delta then
            bestGain := gain
            bestDst := some dstGid
            bestDelta := delta
        if let some dstGid := bestDst then
          let dst := groups[dstGid]!
          let merged := ctx.buildGroup (src.members ++ dst.members)
          groups := groups.set! dstGid merged
          groups := groups.set! srcGid { alive := false }
          for m in src.members do
            owner := owner.set! m dstGid
          aliveCount := aliveCount - 1
          current := addAll current bestDelta
          movesB := movesB + 1

      -- Phase C: targeted member swaps among top-K hottest groups by FFT.
      if o.swapTopGroups ≥ 2 then
        let mut hotGids : Array (Nat × Int) := #[]
        for gid in [:groups.size] do
          let g := groups[gid]!
          if g.alive && !g.hasEntry && g.totalRows > 0 then
            hotGids := hotGids.push (gid, totalFftOps g.cost ctx.workloads.size)
        hotGids := hotGids.qsort fun a b => a.2 > b.2
        let k := min o.swapTopGroups hotGids.size
        let topGids := (hotGids.extract 0 k).map (·.1)
        for i in [:topGids.size] do
          let gid1 := topGids[i]!
          for j in [(i + 1):topGids.size] do
            let gid2 := topGids[j]!
            let g1 := groups[gid1]!
            let g2 := groups[gid2]!
            if !g1.alive || !g2.alive || g1.hasEntry || g2.hasEntry then continue
            if g1.members.size ≤ 1 && g2.members.size ≤ 1 then continue
            let rems1 : Array GroupState := g1.members.map fun a =>
              ctx.buildGroup (g1.members.filter (· != a))
            let rems2 : Array GroupState := g2.members.map fun b =>
              ctx.buildGroup (g2.members.filter (· != b))
            let pairBaseCost := addAll g1.cost g2.cost
            let mut bestGain : Float := -1e-10
            let mut bestSwap : Option (Nat × Nat) := none
            let mut bestDelta : Array Int := #[]
            for idx1 in [:g1.members.size] do
              let a := g1.members[idx1]!
              let ca := ctx.chips[a]!
              let rem1 := rems1[idx1]!
              for idx2 in [:g2.members.size] do
                let b := g2.members[idx2]!
                let cb := ctx.chips[b]!
                if !ctx.withinLimits (rem1.sumNodes + cb.nodes) (rem1.sumZeros + cb.zeros) then
                  continue
                let rem2 := rems2[idx2]!
                if !ctx.withinLimits (rem2.sumNodes + ca.nodes) (rem2.sumZeros + ca.zeros) then
                  continue
                let cap1 := ctx.memberCap (rem1.totalRows + ctx.chipTotalRows[b]!)
                let cap2 := ctx.memberCap (rem2.totalRows + ctx.chipTotalRows[a]!)
                if g1.members.size > cap1 || g2.members.size > cap2 then continue
                let cost1 := if rem1.alive then ctx.evalAddMemberCost rem1 b else singletonCache[b]!
                let cost2 := if rem2.alive then ctx.evalAddMemberCost rem2 a else singletonCache[a]!
                let delta := subAll (addAll cost1 cost2) pairBaseCost
                let gain := score weights delta
                if gain < bestGain && fits o.fftBudgetOnly initial current delta then
                  bestGain := gain
                  bestSwap := some (a, b)
                  bestDelta := delta
            if let some (a, b) := bestSwap then
              let newG1 := ctx.buildGroup ((g1.members.filter (· != a)).push b)
              let newG2 := ctx.buildGroup ((g2.members.filter (· != b)).push a)
              groups := groups.set! gid1 newG1
              groups := groups.set! gid2 newG2
              owner := owner.set! a gid2
              owner := owner.set! b gid1
              current := addAll current bestDelta
              movesC := movesC + 1

      let moves := movesA + movesB + movesC
      let (maxNodes, _maxZeros, maxMem) := maxGroupStats groups
      let fft0Init := initial[3]!
      let fft0Cur := current[3]!
      IO.println s!"[{label}] sweep {sweep}: {moves} moves ({movesA}A/{movesB}B/{movesC}C), \
        {aliveCount} function circuits, {current[0]!} columns, \
        maxNodes {maxNodes}/{o.maxGroupNodes}, maxMembers {maxMem}/{o.maxMembers}, \
        fft0 {fft0Cur / 2} vs {fft0Init / 2} bfly, objective {score weights current}"
      if moves == 0 then break
  return (groups, initial, current, weights)

def pad2 (i : Nat) : String := if i < 10 then s!"0{i}" else toString i

private def loadShapesMap (j : Json) :
    IO (Std.HashMap String Shape × Std.HashMap String (Nat × Nat)) := do
  let mut shapes : Std.HashMap String Shape := {}
  let mut vkSizes : Std.HashMap String (Nat × Nat) := {}
  for c in ← IO.ofExcept (j.getObjValAs? (Array Json) "circuits") do
    let name ← IO.ofExcept (c.getObjValAs? String "name")
    let stage1 ← IO.ofExcept (c.getObjValAs? Nat "stage1_width")
    let stage2 ← IO.ofExcept (c.getObjValAs? Nat "stage2_width")
    let quotient ← IO.ofExcept (c.getObjValAs? Nat "quotient_degree")
    shapes := shapes.insert name (stage1, stage2, quotient)
    let nodes := (c.getObjValAs? Nat "nodes").toOption.getD 0
    let zeros := (c.getObjValAs? Nat "zeros").toOption.getD 0
    if nodes > 0 || zeros > 0 then
      vkSizes := vkSizes.insert name (nodes, zeros)
  return (shapes, vkSizes)

def run (o : Options) : IO Unit := do
  let metrics ← readJson o.metrics
  let mut chips ← IO.ofExcept (metrics.getObjValAs? (Array Chip) "chips")
  let indices : Std.HashMap String Nat :=
    chips.zipIdx.foldl (fun m (c, i) => m.insert c.name i) {}
  let reps ← representatives metrics
  let rep := fun (n : String) => (reps[n]?).getD n
  let index : String → IO Nat := fun n => match indices[rep n]? with
    | some i => pure i
    | none => throw (IO.userError s!"unknown chip {n}")
  let entryIndices ← (← IO.ofExcept (metrics.getObjValAs? (Array String) "entries")).mapM index
  let mut isEntry := Array.replicate chips.size false
  for e in entryIndices do
    isEntry := isEntry.set! e true

  let mut workloads : Array Workload := #[]
  let mut profileLabels : Array Json := #[]
  let mut singletonMap : Std.HashMap String Shape := {}
  let mut vkSizeMap : Std.HashMap String (Nat × Nat) := {}

  -- Load legacy single-shard `--profile COUNTS SHAPES` workloads.
  for (countPath, shapePath) in o.profiles do
    let mut rows := Array.replicate chips.size 0
    for f in ← IO.ofExcept ((← readJson countPath).getObjValAs? (Array Json) "function_rows") do
      let i ← index (← IO.ofExcept (f.getObjValAs? String "chip"))
      rows := rows.modify i (· + (f.getObjValAs? Nat "rows").toOption.getD 0)
    let sparse : Array (Array (Nat × Nat)) :=
      rows.map fun r => if r > 0 then #[(0, r)] else #[]
    workloads := workloads.push { numShards := 1, chipShards := sparse }
    profileLabels := profileLabels.push (toJson #[countPath.toString, shapePath.toString])
    if singletonMap.isEmpty then
      let (sm, vm) ← loadShapesMap (← readJson shapePath)
      singletonMap := sm
      vkSizeMap := vm

  -- Load multi-shard `--shard-profile PROFILE.json` workloads.
  for spPath in o.shardProfiles do
    let pj ← readJson spPath
    if singletonMap.isEmpty then
      let (sm, vm) ← loadShapesMap pj
      singletonMap := sm
      vkSizeMap := vm
    let chipNames ← IO.ofExcept (pj.getObjValAs? (Array String) "chip_names")
    let mut profToChip : Array (Option Nat) := Array.emptyWithCapacity chipNames.size
    for nm in chipNames do
      profToChip := profToChip.push indices[rep nm]?
    let shardsJson ← IO.ofExcept (pj.getObjValAs? (Array Json) "shards")
    let numShards := shardsJson.size
    let mut chipShards : Array (Array (Nat × Nat)) := Array.replicate chips.size #[]
    for (sj, sIdx) in shardsJson.zipIdx do
      let pairs ← IO.ofExcept (sj.getObjValAs? (Array (Array Nat)) "chip_rows")
      -- Accumulate per target chip in case multiple profile chips map to one representative.
      let mut shardAcc : Std.HashMap Nat Nat := {}
      for pair in pairs do
        let pIdx := pair[0]!
        let r := pair[1]!
        if r > 0 then
          if let some (some ci) := profToChip[pIdx]? then
            shardAcc := shardAcc.insert ci (shardAcc.getD ci 0 + r)
      for (ci, r) in shardAcc.toList do
        chipShards := chipShards.modify ci (·.push (sIdx, r))
    -- Ensure each chip's sparse shard list is sorted ascending by shard index.
    chipShards := chipShards.map fun arr => arr.qsort fun a b => a.1 < b.1
    workloads := workloads.push { numShards, chipShards }
    profileLabels := profileLabels.push (toJson #[spPath.toString, s!"{numShards}_shards"])

  -- Fill chip `nodes`/`zeros` from profile `circuits` if absent in `metrics`.
  for i in [:chips.size] do
    let c := chips[i]!
    if c.nodes == 0 && c.zeros == 0 then
      if let some (n, z) := vkSizeMap[c.name]? then
        chips := chips.set! i { c with nodes := n, zeros := z }

  let mut singletonShapes : Array Shape := Array.emptyWithCapacity chips.size
  for c in chips do
    let some shape := singletonMap[c.name]?
      | throw (IO.userError s!"no singleton shape for {c.name}")
    singletonShapes := singletonShapes.push shape

  let mut chipTotalRows := Array.replicate chips.size 0
  for w in workloads do
    for ci in [:chips.size] do
      let sum := w.chipShards[ci]!.foldl (fun acc (_, r) => acc + r) 0
      chipTotalRows := chipTotalRows.modify ci (· + sum)

  let ctx : Context := {
    chips, singletonShapes, isEntry, workloads, chipTotalRows,
    logBlowup := o.logBlowup,
    extensionDegree := o.extensionDegree,
    maxLookupGroup := o.maxLookupGroup,
    maxMembers := o.maxMembers,
    maxColdMembers := o.maxColdMembers.getD o.maxMembers,
    maxGroupNodes := o.maxGroupNodes,
    maxGroupZeros := o.maxGroupZeros }

  -- Build baseline groups from `metrics.groups` (for reference comparison).
  let mut baselineGroups : Array GroupState := #[]
  let mut used : Array Bool := Array.replicate chips.size false
  for g in ← IO.ofExcept (metrics.getObjValAs? (Array (String × Array String)) "groups") do
    let mut members : Array Nat := #[]
    for n in g.2 do
      if let some i := indices[rep n]? then
        if !isEntry[i]! && !used[i]! && !members.contains i then
          members := members.push i
    if members.size ≥ 2 then
      baselineGroups := baselineGroups.push (ctx.buildGroup members)
      for m in members do used := used.set! m true
  for i in [:chips.size] do
    if !used[i]! then
      baselineGroups := baselineGroups.push (ctx.buildGroup #[i])

  let baselineTotal := totalCost baselineGroups workloads.size
  let ungroupedGroups : Array GroupState :=
    (Array.range chips.size).map fun i => ctx.buildGroup #[i]
  let singletonCache : Array (Array Int) := ungroupedGroups.map (·.cost)

  let (selectedLabel, groups, initial, current) ←
    if o.tryBoth then do
      let (groupsB, initB, curB, weightsB) ←
        runSearch ctx o baselineGroups singletonCache "baseline"
      let (groupsU, initU, curU, _weightsU) ←
        runSearch ctx o ungroupedGroups singletonCache "ungrouped"
      let fftB := totalFftOps curB workloads.size
      let fftU := totalFftOps curU workloads.size
      let pickUngrouped :=
        fftU < fftB || (fftU == fftB && score weightsB curU < score weightsB curB)
      let label := if pickUngrouped then "ungrouped" else "baseline"
      IO.println s!"[try-both] selected {label} (baseline fft0 {curB[3]! / 2} vs \
        ungrouped fft0 {curU[3]! / 2} bfly)"
      if pickUngrouped then
        pure (label, groupsU, initU, curU)
      else
        pure (label, groupsB, initB, curB)
    else do
      let label := if o.initUngrouped then "ungrouped" else "baseline"
      let startGroups := if o.initUngrouped then ungroupedGroups else baselineGroups
      let (g, init, cur, _w) ← runSearch ctx o startGroups singletonCache label
      pure (label, g, init, cur)

  let ordered := (groups.filter (·.alive)).qsort fun a b => a.members[0]! < b.members[0]!
  let (maxNodesUsed, maxZerosUsed, maxMembersUsed) := maxGroupStats ordered
  let policy := (ordered.filter (·.members.size ≥ 2)).zipIdx.map fun (g, i) =>
    Json.arr #[toJson s!"{o.prefix_}_{pad2 i}", toJson (g.members.map (chips[·]!.name))]
  IO.FS.writeFile o.output ((Json.arr policy).pretty ++ "\n")
  let mut circuits : Array Json := #[]
  for g in ordered do
    let (main, auxiliary, quotient) := g.shape
    circuits := circuits.push <| Json.mkObj [
      ("members", toJson (g.members.map (chips[·]!.name))),
      ("shape", toJson #[main, auxiliary, quotient]),
      ("nodes", toJson g.sumNodes),
      ("zeros", toJson g.sumZeros),
      ("total_rows", toJson g.totalRows),
      ("cost", toJson g.cost)]
  let dimensions := #["stage1_columns", "function_circuits"] ++
    (Array.range workloads.size).flatMap fun i => #[s!"cells_{i}", s!"fft_{i}"]
  let report := Json.mkObj [
    ("log_blowup", toJson o.logBlowup),
    ("extension_degree", toJson o.extensionDegree),
    ("max_members", toJson o.maxMembers),
    ("max_cold_members", toJson (o.maxColdMembers.getD o.maxMembers)),
    ("max_group_nodes", toJson o.maxGroupNodes),
    ("max_group_zeros", toJson o.maxGroupZeros),
    ("max_group_nodes_used", toJson maxNodesUsed),
    ("max_group_zeros_used", toJson maxZerosUsed),
    ("max_group_members_used", toJson maxMembersUsed),
    ("sweeps", toJson o.sweeps),
    ("swap_top_groups", toJson o.swapTopGroups),
    ("fft_budget_only", toJson o.fftBudgetOnly),
    ("init_ungrouped", toJson o.initUngrouped),
    ("try_both", toJson o.tryBoth),
    ("selected_start", toJson selectedLabel),
    ("weights_milli", Json.mkObj [
      ("col", toJson o.colWeightMilli),
      ("circuit", toJson o.circuitWeightMilli),
      ("cell", toJson o.cellWeightMilli),
      ("fft", toJson o.fftWeightMilli)]),
    ("dimensions", toJson dimensions),
    ("baseline_groups", toJson baselineTotal),
    ("initial", toJson initial),
    ("optimized", toJson current),
    ("profiles", toJson profileLabels),
    ("circuits", Json.arr circuits)]
  IO.FS.writeFile (o.output.withExtension "report.json") (report.pretty ++ "\n")
  IO.println (Json.mkObj [
    ("selected_start", toJson selectedLabel),
    ("max_group_nodes_used", toJson maxNodesUsed),
    ("max_group_zeros_used", toJson maxZerosUsed),
    ("max_group_members_used", toJson maxMembersUsed),
    ("dimensions", toJson dimensions),
    ("baseline_groups", toJson baselineTotal),
    ("initial", toJson initial),
    ("optimized", toJson current)]).compress

end GroupingSearch

def main (args : List String) : IO UInt32 := do
  let metrics :: output :: rest := args
    | IO.eprintln "usage: grouping_search METRICS OUTPUT --prefix P \
        (--profile COUNTS SHAPES | --shard-profile PROFILE.json)... \
        [--log-blowup N] [--extension-degree N] [--max-lookup-group N] \
        [--max-members N] [--max-cold-members N] \
        [--max-group-nodes N] [--max-group-zeros N] \
        [--sweeps N] [--swap-top-groups N] \
        [--col-weight-milli N] [--circuit-weight-milli N] \
        [--cell-weight-milli N] [--fft-weight-milli N] \
        [--fft-budget-only] [--init-ungrouped] [--try-both] [--report-only]"
      return 2
  match GroupingSearch.parseArgs rest { metrics, output } with
  | .error e =>
    IO.eprintln e
    return 2
  | .ok options =>
    GroupingSearch.run options
    return 0
