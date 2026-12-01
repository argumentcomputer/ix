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

The cost model evaluates singletons and multi-member groups symmetrically using:
- an exact port of Rust `lookup_groups::retune` (`q = 2 -> 4` dominance +
  `balanced_lookup_order`),
- `C7a`-sorted send/memory lookup slots and `C7b` (`constraint_cap = 5`) width
  relaxation when `q >= 4`,
- exact MultiSTARK v6 Goldilocks (`ExtVal3`) FFT/NTT element-ops matching
  `crates/ixvm/src/fft.rs`,
- an explicit per-shard `MultiStark::ix_aggr` + FRI/MMCS opening cost (`aggr`),
- hard GPU host-hint isolation (never merging `gpu_eligible = false` chips with
  `gpu_eligible = true` chips),
- width and constraint-degree guards on cold chips, and
- 1-member `C2` lookup-compaction singleton emission for surviving eligible chips.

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
  [--aggr-weight-milli 0] [--aggr-circ-ops 8000000]
  [--aggr-col-ops 160000] [--aggr-static-ops 100000]
  [--fft-slack-bps 0] [--cold-max-width-pct 150] [--cold-max-width-pad 24]
  [--no-c2-singles]
```
-/

open Lean

namespace GroupingSearch

/-- Conservative host-only chip fallback when a legacy profile JSON omits
`"gpu_eligible"`. -/
def defaultChipGpuEligible (name : String) : Bool :=
  !(name == "IxVMIO::read_claim" ||
    name == "IxVMIO::read_info" ||
    name == "IxVMIO::read_tag" ||
    name == "StarkIO::read_info" ||
    name == "KzgIO::read_length" ||
    name == "KzgIO::div4")

/-- Sort send/memory lookup slots (`lookups[1..]`) descending by
`(argDeg, enableDeg)` matching `C7a` in `Aiur.Optimized.Grouping.Compile`, while
keeping `receive` pinned at slot `0`. -/
def sortLookupSlotsC7a (lookups : Array (Nat × Nat)) : Array (Nat × Nat) :=
  if lookups.size ≤ 2 then lookups
  else
    let recv := lookups[0]!
    let sends := (lookups.extract 1 lookups.size).qsort fun a b =>
      a.1 > b.1 || (a.1 == b.1 && a.2 > b.2)
    #[recv] ++ sends

#guard sortLookupSlotsC7a #[(1, 1), (1, 1), (2, 1), (1, 2), (2, 2)] ==
  #[(1, 1), (2, 2), (2, 1), (1, 2), (1, 1)]

/-- One function chip's layout metrics (with optional Protocol v6 VK DAG size
bounds `nodes` and `zeros`, optional `C7b` `cap = 5` metrics, and GPU population
eligibility). -/
structure Chip where
  name : String
  privateColumns : Nat
  lifted : Nat
  shared : Nat
  lookups : Array (Nat × Nat)
  constraintDegree : Nat
  nodes : Nat := 0
  zeros : Nat := 0
  privateCap5 : Nat := 0
  liftedCap5 : Nat := 0
  sharedCap5 : Nat := 0
  constraintDegreeCap5 : Nat := 0
  lookupsCap5 : Array (Nat × Nat) := #[]
  hasCap5 : Bool := false
  gpuEligible : Bool := true
  deriving Inhabited

def Chip.privLifted3 (c : Chip) : Nat := c.privateColumns + c.lifted

def Chip.privLifted5 (c : Chip) : Nat :=
  if c.hasCap5 then c.privateCap5 + c.liftedCap5 else c.privateColumns + c.lifted

def Chip.shared5 (c : Chip) : Nat :=
  if c.hasCap5 then c.sharedCap5 else c.shared

def Chip.constraintDeg5 (c : Chip) : Nat :=
  if c.hasCap5 then c.constraintDegreeCap5 else c.constraintDegree

def Chip.lookups5 (c : Chip) : Array (Nat × Nat) :=
  if c.hasCap5 && !c.lookupsCap5.isEmpty then c.lookupsCap5 else c.lookups

def Chip.origWidth (c : Chip) : Nat := c.privateColumns + c.shared

instance : FromJson Chip where
  fromJson? j := do
    let name ← j.getObjValAs? String "name"
    let privateColumns ← j.getObjValAs? Nat "private"
    let lifted ← j.getObjValAs? Nat "lifted"
    let shared ← j.getObjValAs? Nat "shared"
    let lookupsRaw : Array (Array Nat) ← j.getObjValAs? (Array (Array Nat)) "lookups"
    let lookups := sortLookupSlotsC7a (lookupsRaw.map fun p => (p[0]!, p[1]!))
    let constraintDegree ← j.getObjValAs? Nat "constraint_degree"
    let nodes := (j.getObjValAs? Nat "nodes").toOption.getD 0
    let zeros := (j.getObjValAs? Nat "zeros").toOption.getD 0
    let (privateCap5, liftedCap5, sharedCap5, constraintDegreeCap5, lookupsCap5, hasCap5) :=
      match (j.getObjValAs? Nat "private_cap5").toOption with
      | some p5 =>
        let l5 := (j.getObjValAs? Nat "lifted_cap5").toOption.getD lifted
        let s5 := (j.getObjValAs? Nat "shared_cap5").toOption.getD shared
        let d5 := (j.getObjValAs? Nat "constraint_degree_cap5").toOption.getD constraintDegree
        let lk5 :=
          match (j.getObjValAs? (Array (Array Nat)) "lookups_cap5").toOption with
          | some raw =>
            if raw.isEmpty then lookups
            else sortLookupSlotsC7a (raw.map fun p => (p[0]!, p[1]!))
          | none => lookups
        (p5, l5, s5, d5, lk5, true)
      | none => (privateColumns, lifted, shared, constraintDegree, lookups, false)
    let gpuEligible :=
      (j.getObjValAs? Bool "gpu_eligible").toOption.getD (defaultChipGpuEligible name)
    return {
      name, privateColumns, lifted, shared, lookups, constraintDegree, nodes, zeros,
      privateCap5, liftedCap5, sharedCap5, constraintDegreeCap5, lookupsCap5, hasCap5,
      gpuEligible }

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

/-- Per-active-shard recursive verifier (`MultiStark::ix_aggr`) + FRI/MMCS
opening cost in base-field FFT element-op equivalents for one active circuit. -/
def aggrCostActive (main auxiliary quotient extensionDegree aggrCircOps aggrColOps : Nat) : Nat :=
  aggrCircOps + aggrColOps * (main + auxiliary + extensionDegree * quotient)

#guard aggrCostActive 30 12 2 3 8000000 160000 == 15680000

def lookupDegree (lookups : Array (Nat × Nat)) (size : Nat) : Nat := Id.run do
  let step := max size 1
  let mut result := 1
  let mut at_ := 0
  while at_ < lookups.size do
    let chunk := lookups.extract at_ (at_ + step)
    let degree := chunk.foldl (· + ·.1) 0
    let worst := chunk.foldl (fun m p => max m (p.2 + degree - p.1)) 0
    result := max result (max (degree + 1) worst)
    at_ := at_ + step
  return result

/-- `ceil(a / b)` for positive `b`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def sorted (xs : Array Nat) : Array Nat := xs.qsort (· < ·)

/-- Slot-wise maximum of two `C7a`-sorted lookup-degree arrays. Associative and
commutative, matching `Aiur.Optimized.Grouping.Compile`'s per-member `C7a` slot
alignment. -/
def mergeLookupSlots (a b : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let n := max a.size b.size
  let mut out := Array.emptyWithCapacity n
  for j in [:n] do
    let pa := a[j]?.getD (0, 0)
    let pb := b[j]?.getD (0, 0)
    out := out.push (max pa.1 pb.1, max pa.2 pb.2)
  return out

/-- Group-dependent FFT cost dominance tuple matching `lookup_groups::FftCost`
in `crates/aiur/src/trace/stark/lookup_groups.rs`. -/
structure RetuneCost where
  one : Nat
  two : Nat
  slope : Nat
  intercept : Nat
  deriving BEq, Repr, Inhabited

def RetuneCost.of (stage2 quotient logBlowup extensionDegree : Nat) : RetuneCost :=
  let blowup := 1 <<< logBlowup
  let logQ := Nat.log2 quotient
  let logB := logBlowup
  let qd := quotient * extensionDegree
  let trace := (blowup + 1) * stage2
  let slope := (blowup + 1) * (stage2 + qd)
  let intercept := qd * (logQ + blowup * logB)
  let one := trace + qd * (max logQ 1 + blowup * max logB 1)
  let two := slope + intercept
  { one, two, slope, intercept }

def RetuneCost.noWorseThan (a b : RetuneCost) : Bool :=
  a.one ≤ b.one && a.two ≤ b.two && a.slope ≤ b.slope

def RetuneCost.scoreLt (a b : RetuneCost) : Bool :=
  a.slope < b.slope ||
    (a.slope == b.slope &&
      (a.intercept < b.intercept || (a.intercept == b.intercept && a.one < b.one)))

/-- Deterministically pack lookup pairs `(argDeg, enDeg)` into `ceil(n / group)`
chunks to minimize max chunk degree, matching `lookup_groups::balanced_lookup_order`. -/
def balancedLookupOrder (lookups : Array (Nat × Nat)) (group : Nat) : Array (Nat × Nat) := Id.run do
  let n := lookups.size
  if n ≤ 1 || group ≤ 1 then
    return lookups
  let numChunks := ceilDiv n group
  let rem := n % group
  let mut caps := Array.replicate numChunks group
  if rem != 0 then
    caps := caps.set! (numChunks - 1) rem
  let mut idxs := Array.range n
  idxs := idxs.qsort fun a b =>
    let pa := lookups[a]!
    let pb := lookups[b]!
    if pa.1 != pb.1 then pa.1 > pb.1
    else if pa.2 != pb.2 then pa.2 > pb.2
    else a < b
  let mut buckets : Array (Array (Nat × Nat)) := Array.replicate numChunks #[]
  let mut sumPayload : Array Nat := Array.replicate numChunks 0
  for idx in idxs do
    let p := lookups[idx]!
    let payloadD := p.1
    let multD := p.2
    let mut bestB := 0
    let mut found := false
    let mut bestKey : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
    for b in [:numChunks] do
      let bk := buckets[b]!
      if bk.size < caps[b]! then
        let newSum := sumPayload[b]! + payloadD
        let prod := newSum + 1
        let mut worstMult := multD + newSum - payloadD
        for prev in bk do
          let cand := prev.2 + newSum - prev.1
          if cand > worstMult then worstMult := cand
        let key := (max prod worstMult, newSum, caps[b]!, b)
        if !found ||
            key.1 < bestKey.1 ||
            (key.1 == bestKey.1 && (key.2.1 < bestKey.2.1 ||
              (key.2.1 == bestKey.2.1 && (key.2.2.1 < bestKey.2.2.1 ||
                (key.2.2.1 == bestKey.2.2.1 && key.2.2.2 < bestKey.2.2.2))))) then
          found := true
          bestB := b
          bestKey := key
    buckets := buckets.modify bestB (·.push p)
    sumPayload := sumPayload.modify bestB (· + payloadD)
  let mut out := Array.emptyWithCapacity n
  for bk in buckets do
    out := out ++ bk
  return out

/-- Exact mirror of Rust `lookup_groups::retune` (`q = 2 -> 4` dominance check +
`balanced_lookup_order` on mixed-degree lookups). -/
def shapeFromSummary (width : Nat) (lookups : Array (Nat × Nat))
    (maxConstraintDeg logBlowup extensionDegree maxLookupGroup : Nat) : Shape := Id.run do
  let blowup := 1 <<< logBlowup
  let n := max 1 lookups.size
  let constraints := max maxConstraintDeg 2
  let minQ := padded (max 2 constraints - 1)
  let initDeg := max constraints (lookupDegree lookups 1)
  let initQ := padded (max 2 initDeg - 1)
  let initS2 := extensionDegree * n
  let initCost := RetuneCost.of initS2 initQ logBlowup extensionDegree
  let maxGroup := max 1 (min maxLookupGroup n)
  let hasMixed := lookups.size > 1 && lookups.any (· != lookups[0]!)
  let mut byQ : Array (Nat × RetuneCost × Nat × Bool) := #[]
  let record (arr : Array (Nat × RetuneCost × Nat × Bool))
      (q : Nat) (cost : RetuneCost) (s2 : Nat) (reordered : Bool) :
      Array (Nat × RetuneCost × Nat × Bool) := Id.run do
    for i in [:arr.size] do
      let (eq, ec, _, er) := arr[i]!
      if eq == q then
        let better := cost.scoreLt ec || (cost == ec && !reordered && er)
        return if better then arr.set! i (q, cost, s2, reordered) else arr
    return arr.push (q, cost, s2, reordered)
  for g0 in [:maxGroup] do
    let g := g0 + 1
    let deg := max constraints (lookupDegree lookups g)
    let q := padded (max 2 deg - 1)
    if q ≤ blowup then
      let s2 := extensionDegree * ceilDiv n g
      let cost := RetuneCost.of s2 q logBlowup extensionDegree
      byQ := record byQ q cost s2 false
    if hasMixed && g ≥ 2 && q > minQ then
      let ord := balancedLookupOrder lookups g
      let degB := max constraints (lookupDegree ord g)
      let qB := padded (max 2 degB - 1)
      if qB ≤ blowup then
        let s2 := extensionDegree * ceilDiv n g
        let cost := RetuneCost.of s2 qB logBlowup extensionDegree
        byQ := record byQ qB cost s2 true
  byQ := byQ.qsort fun a b => a.1 < b.1
  let mut bestCost := initCost
  let mut bestQ := initQ
  let mut bestS2 := initS2
  for (q, cost, s2, _) in byQ do
    if cost.noWorseThan bestCost && cost.scoreLt bestCost then
      bestCost := cost
      bestQ := q
      bestS2 := s2
  return (width, bestS2, bestQ)

/-- Model `Grouping.Compile.candidate` including `C7b` and the `deg > 3` cap-5
fallback: when any member has constraint degree `> 3`, compile directly at
`cap = 5`; otherwise start at `cap = 3` and adopt `cap = 5` whenever `cap = 3`
already runs at `q >= 4` under `retune` and `cap = 5` strictly reduces stage-1
width without exceeding the quotient degree. -/
def shapeFromSummaryC7b (width3 : Nat) (slots3 : Array (Nat × Nat)) (deg3 : Nat)
    (width5 : Nat) (slots5 : Array (Nat × Nat)) (deg5 : Nat)
    (logBlowup extensionDegree maxLookupGroup : Nat) : Shape :=
  if deg3 > 3 then
    shapeFromSummary width5 slots5 deg5 logBlowup extensionDegree maxLookupGroup
  else
    let base := shapeFromSummary width3 slots3 deg3 logBlowup extensionDegree maxLookupGroup
    if base.2.2 ≥ 4 && width5 < width3 then
      let relaxed := shapeFromSummary width5 slots5 deg5 logBlowup extensionDegree maxLookupGroup
      if relaxed.2.2 ≤ base.2.2 then relaxed else base
    else
      base

-- `retune` unit tests: q=2->4 upgrade, standard q=2 optimum, balanced_lookup_order, C7b.
#guard shapeFromSummary 30 (Array.replicate 16 (2, 1)) 2 2 3 8 == (30, 24, 4)
#guard shapeFromSummary 20 (Array.replicate 8 (1, 1)) 2 2 3 8 == (20, 12, 2)
#guard lookupDegree #[(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3 == 6
#guard lookupDegree (balancedLookupOrder #[(2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1)] 3) 3 == 5
#guard shapeFromSummary 30 (Array.replicate 6 (2, 1) ++ Array.replicate 12 (1, 1)) 2 2 3 8 ==
  (30, 18, 4)
#guard shapeFromSummaryC7b 40 (Array.replicate 16 (2, 1)) 3
    32 (Array.replicate 16 (2, 1)) 4 2 3 8 == (32, 24, 4)
#guard shapeFromSummaryC7b 40 (Array.replicate 8 (1, 1)) 3
    32 (Array.replicate 8 (1, 1)) 4 2 3 8 == (40, 12, 2)
#guard shapeFromSummaryC7b 40 (Array.replicate 8 (1, 1)) 4
    34 (Array.replicate 8 (1, 1)) 4 2 3 8 == (34, 6, 4)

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
  hasPinned : Bool := false
  gpuEligible : Bool := true
  sumPrivLifted : Nat := 0
  maxShared : Nat := 0
  maxConstraintDeg : Nat := 2
  lookupSlots : Array (Nat × Nat) := #[]
  sumPrivLifted5 : Nat := 0
  maxShared5 : Nat := 0
  maxConstraintDeg5 : Nat := 2
  lookupSlots5 : Array (Nat × Nat) := #[]
  minMemberCols : Nat := 0
  maxMemberCols : Nat := 0
  minMemberLookups : Nat := 0
  maxMemberLookups : Nat := 0
  sumNodes : Nat := 0
  sumZeros : Nat := 0
  shape : Shape := (0, 0, 1)
  /-- Dense summed raw rows per `(workload, shard)` when `totalRows > 0`. -/
  shardRows : Array (Array Nat) := #[]
  totalRows : Nat := 0
  /-- `#[main, 1, cells_0, fft_0, aggr_0, ...]` -/
  cost : Array Int := #[]
  deriving Inhabited

structure Context where
  chips : Array Chip
  isPinned : Array Bool
  singletonShapes : Array Shape
  workloads : Array Workload
  chipTotalRows : Array Nat
  logBlowup : Nat
  extensionDegree : Nat
  maxLookupGroup : Nat
  maxMembers : Nat
  maxColdMembers : Nat
  maxGroupNodes : Nat
  maxGroupZeros : Nat
  aggrCircOps : Nat
  aggrColOps : Nat
  aggrStaticOps : Nat
  coldMaxWidthPct : Nat
  coldMaxWidthPad : Nat
  activeMaxSpanPct : Nat
  activeMaxSpanPad : Nat

def emptyCost (numWorkloads : Nat) : Array Int :=
  Array.replicate (2 + 3 * numWorkloads) 0

def addAll (a b : Array Int) : Array Int :=
  (a.zip b).map fun (x, y) => x + y

def subAll (a b : Array Int) : Array Int :=
  (a.zip b).map fun (x, y) => x - y

def Context.evalRowsCost (ctx : Context) (shape : Shape)
    (shardRows : Array (Array Nat)) (totalRows : Nat) : Array Int := Id.run do
  let (main, aux, quot) := shape
  let aggrAct := aggrCostActive main aux quot ctx.extensionDegree ctx.aggrCircOps ctx.aggrColOps
  let mut values : Array Int := Array.emptyWithCapacity (2 + 3 * ctx.workloads.size)
  values := values.push (main : Int) |>.push (1 : Int)
  if totalRows == 0 then
    for w in ctx.workloads do
      let staticAggr := w.numShards * ctx.aggrStaticOps
      values := values.push 0 |>.push 0 |>.push (staticAggr : Int)
    return values
  for wIdx in [:ctx.workloads.size] do
    let w := ctx.workloads[wIdx]!
    let rows := shardRows[wIdx]!
    let mut cells : Nat := 0
    let mut fft : Nat := 0
    let mut activeShards : Nat := 0
    for r in rows do
      if r > 0 then
        activeShards := activeShards + 1
        let h := padded r
        cells := cells + h * main
        fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    let aggr := w.numShards * ctx.aggrStaticOps + activeShards * aggrAct
    values := values.push (cells : Int) |>.push (fft : Int) |>.push (aggr : Int)
  return values

/-- Build one group state using measured ungrouped `singletonShapes` for
singletons (`members.size == 1`) and the `retune` + `C7a` + `C7b` shape model
for multi-member groups (`members.size ≥ 2`). -/
def Context.buildGroup (ctx : Context) (members : Array Nat) : GroupState := Id.run do
  if members.isEmpty then
    return { alive := false, cost := emptyCost ctx.workloads.size }
  let members := sorted members
  let firstChip := ctx.chips[members[0]!]!
  let mut hasPinned := false
  let mut gpuEligible := true
  let mut sumPrivLifted := 0
  let mut maxShared := 0
  let mut maxConstraintDeg := 2
  let mut lookupSlots : Array (Nat × Nat) := #[]
  let mut sumPrivLifted5 := 0
  let mut maxShared5 := 0
  let mut maxConstraintDeg5 := 2
  let mut lookupSlots5 : Array (Nat × Nat) := #[]
  let mut minMemberCols := firstChip.origWidth
  let mut maxMemberCols := firstChip.origWidth
  let mut minMemberLookups := firstChip.lookups.size
  let mut maxMemberLookups := firstChip.lookups.size
  let mut sumNodes := 0
  let mut sumZeros := 0
  let mut totalRows := 0
  for m in members do
    let c := ctx.chips[m]!
    if ctx.isPinned[m]! then hasPinned := true
    if !c.gpuEligible then gpuEligible := false
    sumPrivLifted := sumPrivLifted + c.privLifted3
    maxShared := max maxShared c.shared
    maxConstraintDeg := max maxConstraintDeg c.constraintDegree
    lookupSlots := mergeLookupSlots lookupSlots c.lookups
    sumPrivLifted5 := sumPrivLifted5 + c.privLifted5
    maxShared5 := max maxShared5 c.shared5
    maxConstraintDeg5 := max maxConstraintDeg5 c.constraintDeg5
    lookupSlots5 := mergeLookupSlots lookupSlots5 c.lookups5
    let ow := c.origWidth
    if ow < minMemberCols then minMemberCols := ow
    if ow > maxMemberCols then maxMemberCols := ow
    let lk := c.lookups.size
    if lk < minMemberLookups then minMemberLookups := lk
    if lk > maxMemberLookups then maxMemberLookups := lk
    sumNodes := sumNodes + c.nodes
    sumZeros := sumZeros + c.zeros
    totalRows := totalRows + ctx.chipTotalRows[m]!
  let shape :=
    if members.size == 1 then
      ctx.singletonShapes[members[0]!]!
    else
      let width3 := 1 + sumPrivLifted + maxShared
      let width5 := 1 + sumPrivLifted5 + maxShared5
      shapeFromSummaryC7b width3 lookupSlots maxConstraintDeg
        width5 lookupSlots5 maxConstraintDeg5
        ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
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
    alive := true, members, hasPinned, gpuEligible,
    sumPrivLifted, maxShared, maxConstraintDeg, lookupSlots,
    sumPrivLifted5, maxShared5, maxConstraintDeg5, lookupSlots5,
    minMemberCols, maxMemberCols, minMemberLookups, maxMemberLookups,
    sumNodes, sumZeros, shape,
    shardRows, totalRows, cost }

def Context.withinLimits (ctx : Context) (totalNodes totalZeros : Nat) : Bool :=
  (ctx.maxGroupNodes == 0 || totalNodes ≤ ctx.maxGroupNodes) &&
  (ctx.maxGroupZeros == 0 || totalZeros ≤ ctx.maxGroupZeros)

def Context.memberCap (ctx : Context) (combinedTotalRows : Nat) : Nat :=
  if combinedTotalRows == 0 then ctx.maxColdMembers else ctx.maxMembers

/-- Width- and lookup-spread guard applied to all merges so narrow/low-lookup
chips never get absorbed into outlier giants (e.g. `805`-col / `418`-lookup
chips) that blow up unprofiled shards or column budgets. -/
def Context.spanCompatible (ctx : Context)
    (minColsA maxColsA minColsB maxColsB minLkA maxLkA minLkB maxLkB : Nat) : Bool :=
  if ctx.activeMaxSpanPct == 0 then true
  else
    let newMaxC := max maxColsA maxColsB
    let newMinC := min minColsA minColsB
    let newMaxL := max maxLkA maxLkB
    let newMinL := min minLkA minLkB
    newMaxC ≤ (ctx.activeMaxSpanPct * newMinC) / 100 + ctx.activeMaxSpanPad &&
      newMaxL ≤ 4 * newMinL + 16

/-- Width and constraint-degree guard applied whenever either side is cold
(`totalRows == 0`) so unexercised chips only pack with compatible peers. -/
def Context.coldCompatible (ctx : Context)
    (estW1 degA degB minColsA maxColsA minColsB maxColsB : Nat) : Bool :=
  if ctx.coldMaxWidthPct == 0 then true
  else
    let degOk := (degA ≤ 3) == (degB ≤ 3)
    let newMax := max maxColsA maxColsB
    let newMin := min minColsA minColsB
    let ratioOk := estW1 ≤ (ctx.coldMaxWidthPct * newMax) / 100 + ctx.coldMaxWidthPad
    let spanOk := newMax ≤ 2 * newMin + 32
    degOk && ratioOk && spanOk

/-- Fast exact evaluation of adding chip `m` to an existing non-empty group `g`,
avoiding member re-scans and skipping the shard loop when both are cold. -/
def Context.evalAddMemberCost (ctx : Context) (g : GroupState) (m : Nat) : Array Int := Id.run do
  let c := ctx.chips[m]!
  let deg3 := max g.maxConstraintDeg c.constraintDegree
  let width5 := 1 + g.sumPrivLifted5 + c.privLifted5 + max g.maxShared5 c.shared5
  let shape :=
    if deg3 > 3 then
      let slots5 := mergeLookupSlots g.lookupSlots5 c.lookups5
      let deg5 := max g.maxConstraintDeg5 c.constraintDeg5
      shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
    else
      let width3 := 1 + g.sumPrivLifted + c.privLifted3 + max g.maxShared c.shared
      let slots3 := mergeLookupSlots g.lookupSlots c.lookups
      let base :=
        shapeFromSummary width3 slots3 deg3 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
      if base.2.2 ≥ 4 && width5 < width3 then
        let slots5 := mergeLookupSlots g.lookupSlots5 c.lookups5
        let deg5 := max g.maxConstraintDeg5 c.constraintDeg5
        let relaxed :=
          shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
        if relaxed.2.2 ≤ base.2.2 then relaxed else base
      else
        base
  let (main, aux, quot) := shape
  let aggrAct := aggrCostActive main aux quot ctx.extensionDegree ctx.aggrCircOps ctx.aggrColOps
  let mRows := ctx.chipTotalRows[m]!
  let mut values : Array Int := Array.emptyWithCapacity (2 + 3 * ctx.workloads.size)
  values := values.push (main : Int) |>.push (1 : Int)
  if g.totalRows == 0 && mRows == 0 then
    for w in ctx.workloads do
      let staticAggr := w.numShards * ctx.aggrStaticOps
      values := values.push 0 |>.push 0 |>.push (staticAggr : Int)
    return values
  for wIdx in [:ctx.workloads.size] do
    let w := ctx.workloads[wIdx]!
    let sparseM := w.chipShards[m]!
    let mut cells : Nat := 0
    let mut fft : Nat := 0
    let mut activeShards : Nat := 0
    if g.totalRows == 0 then
      for (_, r) in sparseM do
        if r > 0 then
          activeShards := activeShards + 1
          let h := padded r
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    else if mRows == 0 then
      let gRows := g.shardRows[wIdx]!
      for r in gRows do
        if r > 0 then
          activeShards := activeShards + 1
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
          activeShards := activeShards + 1
          let h := padded r
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    let aggr := w.numShards * ctx.aggrStaticOps + activeShards * aggrAct
    values := values.push (cells : Int) |>.push (fft : Int) |>.push (aggr : Int)
  return values

/-- Fast exact evaluation of merging two existing non-empty groups `a` and `b`. -/
def Context.evalMergeGroupsCost (ctx : Context) (a b : GroupState) : Array Int := Id.run do
  let deg3 := max a.maxConstraintDeg b.maxConstraintDeg
  let width5 := 1 + a.sumPrivLifted5 + b.sumPrivLifted5 + max a.maxShared5 b.maxShared5
  let shape :=
    if deg3 > 3 then
      let slots5 := mergeLookupSlots a.lookupSlots5 b.lookupSlots5
      let deg5 := max a.maxConstraintDeg5 b.maxConstraintDeg5
      shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
    else
      let width3 := 1 + a.sumPrivLifted + b.sumPrivLifted + max a.maxShared b.maxShared
      let slots3 := mergeLookupSlots a.lookupSlots b.lookupSlots
      let base :=
        shapeFromSummary width3 slots3 deg3 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
      if base.2.2 ≥ 4 && width5 < width3 then
        let slots5 := mergeLookupSlots a.lookupSlots5 b.lookupSlots5
        let deg5 := max a.maxConstraintDeg5 b.maxConstraintDeg5
        let relaxed :=
          shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
        if relaxed.2.2 ≤ base.2.2 then relaxed else base
      else
        base
  let (main, aux, quot) := shape
  let aggrAct := aggrCostActive main aux quot ctx.extensionDegree ctx.aggrCircOps ctx.aggrColOps
  let mut values : Array Int := Array.emptyWithCapacity (2 + 3 * ctx.workloads.size)
  values := values.push (main : Int) |>.push (1 : Int)
  if a.totalRows == 0 && b.totalRows == 0 then
    for w in ctx.workloads do
      let staticAggr := w.numShards * ctx.aggrStaticOps
      values := values.push 0 |>.push 0 |>.push (staticAggr : Int)
    return values
  for wIdx in [:ctx.workloads.size] do
    let w := ctx.workloads[wIdx]!
    let mut cells : Nat := 0
    let mut fft : Nat := 0
    let mut activeShards : Nat := 0
    if a.totalRows == 0 then
      for r in b.shardRows[wIdx]! do
        if r > 0 then
          activeShards := activeShards + 1
          let h := padded r
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    else if b.totalRows == 0 then
      for r in a.shardRows[wIdx]! do
        if r > 0 then
          activeShards := activeShards + 1
          let h := padded r
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    else
      let aRows := a.shardRows[wIdx]!
      let bRows := b.shardRows[wIdx]!
      for s in [:w.numShards] do
        let r := aRows[s]! + bRows[s]!
        if r > 0 then
          activeShards := activeShards + 1
          let h := padded r
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    let aggr := w.numShards * ctx.aggrStaticOps + activeShards * aggrAct
    values := values.push (cells : Int) |>.push (fft : Int) |>.push (aggr : Int)
  return values

def totalCost (groups : Array GroupState) (numWorkloads : Nat) : Array Int := Id.run do
  let mut sum := emptyCost numWorkloads
  for g in groups do
    if g.alive then
      sum := addAll sum g.cost
  return sum

def score (weights : Array Float) (delta : Array Int) : Float :=
  (delta.zip weights).foldl (fun acc (d, w) => acc + Float.ofInt d * w) 0

/-- Enforce both per-workload leaf-FFT slack (`fftSlackBps` basis points) and
non-increasing combined prover + `ix_aggr` budget (`fftW * fft + aggrW * aggr`). -/
def fits (fftBudgetOnly : Bool) (fftSlackBps fftWeightMilli aggrWeightMilli : Nat)
    (budget current delta : Array Int) : Bool := Id.run do
  let numWorkloads := (current.size - 2) / 3
  let slack : Int := fftSlackBps
  let fftW : Int := fftWeightMilli
  let aggrW : Int := aggrWeightMilli
  for k in [:numWorkloads] do
    let ci := 2 + 3 * k
    let fi := 3 + 3 * k
    let ai := 4 + 3 * k
    let newCells := current[ci]! + delta[ci]!
    let newFft := current[fi]! + delta[fi]!
    let newAggr := current[ai]! + delta[ai]!
    let maxFft := budget[fi]! + (budget[fi]! * slack) / 10000
    if newFft > maxFft then
      return false
    let newCombined := fftW * newFft + aggrW * newAggr
    let budgetCombined := fftW * budget[fi]! + aggrW * budget[ai]!
    if newCombined > budgetCombined then
      return false
    if !fftBudgetOnly then
      let maxCells := budget[ci]! + (budget[ci]! * slack) / 10000
      if newCells > maxCells then
        return false
  return true

#guard fits false 0 1000 0 #[0, 0, 100, 1000, 500] #[0, 0, 100, 1000, 500] #[0, 0, 1, -10, 0] == false
#guard fits true 0 1000 0 #[0, 0, 100, 1000, 500] #[0, 0, 100, 1000, 500] #[0, 0, 1, -10, 0] == true
#guard fits true 0 1000 0 #[0, 0, 100, 1000, 500] #[0, 0, 100, 1000, 500] #[0, 0, -50, 1, 0] == false
#guard fits true 100 1000 1000 #[0, 0, 100, 100000, 50000] #[0, 0, 100, 100000, 50000] #[0, 0, 10, 500, -10000] == true
#guard fits true 100 1000 1000 #[0, 0, 100, 100000, 50000] #[0, 0, 100, 100000, 50000] #[0, 0, 10, 1500, -10000] == false
#guard fits true 100 1000 1000 #[0, 0, 100, 100000, 50000] #[0, 0, 100, 100000, 50000] #[0, 0, 10, 500, -100] == false

def totalFftOps (cost : Array Int) (numWorkloads : Nat) : Int := Id.run do
  let mut acc : Int := 0
  for k in [:numWorkloads] do
    acc := acc + cost[3 + 3 * k]!
  return acc

def totalAggrOps (cost : Array Int) (numWorkloads : Nat) : Int := Id.run do
  let mut acc : Int := 0
  for k in [:numWorkloads] do
    acc := acc + cost[4 + 3 * k]!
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
  aggrWeightMilli : Nat := 0
  aggrCircOps : Nat := 8000000
  aggrColOps : Nat := 160000
  aggrStaticOps : Nat := 100000
  fftSlackBps : Nat := 0
  maxMemberConstraintDeg : Nat := 5
  coldMaxWidthPct : Nat := 150
  coldMaxWidthPad : Nat := 24
  activeMaxSpanPct : Nat := 200
  activeMaxSpanPad : Nat := 32
  noC2Singles : Bool := false
  fftBudgetOnly : Bool := false
  initUngrouped : Bool := false
  tryBoth : Bool := false
  reportOnly : Bool := false

def totalProverCost (o : Options) (cost : Array Int) (numWorkloads : Nat) : Int :=
  (o.fftWeightMilli : Int) * totalFftOps cost numWorkloads +
    (o.aggrWeightMilli : Int) * totalAggrOps cost numWorkloads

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
  | "--aggr-weight-milli" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with aggrWeightMilli := n }
    | none => .error "--aggr-weight-milli expects a number"
  | "--aggr-circ-ops" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with aggrCircOps := n }
    | none => .error "--aggr-circ-ops expects a number"
  | "--aggr-col-ops" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with aggrColOps := n }
    | none => .error "--aggr-col-ops expects a number"
  | "--aggr-static-ops" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with aggrStaticOps := n }
    | none => .error "--aggr-static-ops expects a number"
  | "--fft-slack-bps" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with fftSlackBps := n }
    | none => .error "--fft-slack-bps expects a number"
  | "--max-member-constraint-deg" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with maxMemberConstraintDeg := n }
    | none => .error "--max-member-constraint-deg expects a number"
  | "--cold-max-width-pct" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with coldMaxWidthPct := n }
    | none => .error "--cold-max-width-pct expects a number"
  | "--cold-max-width-pad" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with coldMaxWidthPad := n }
    | none => .error "--cold-max-width-pad expects a number"
  | "--active-max-span-pct" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with activeMaxSpanPct := n }
    | none => .error "--active-max-span-pct expects a number"
  | "--active-max-span-pad" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with activeMaxSpanPad := n }
    | none => .error "--active-max-span-pad expects a number"
  | "--no-c2-singles" :: rest, o => parseArgs rest { o with noC2Singles := true }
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
  let aggrW := o.aggrWeightMilli.toFloat / 1000.0
  let mut weights : Array Float :=
    #[colW / (Float.ofInt (max 1 ref[0]!)), circW / (Float.ofInt (max 1 ref[1]!))]
  for k in [:numWorkloads] do
    let refCells := max 1 ref[2 + 3 * k]!
    let refProver := max 1 (if o.aggrWeightMilli == 0 then ref[3 + 3 * k]!
      else ref[3 + 3 * k]! + ref[4 + 3 * k]!)
    weights := weights
      |>.push (cellW / n / Float.ofInt refCells)
      |>.push (fftW / n / Float.ofInt refProver)
      |>.push (aggrW / n / Float.ofInt refProver)
  return weights

/-- Execute one pure local-search sweep (Phase A single-member moves, Phase B
whole-group merges, Phase C hot-group swaps), enforcing GPU host-hint isolation,
VK `nodes`/`zeros` limits, cold width/degree guards, and combined prover budget. -/
def runSweep (ctx : Context) (o : Options) (weights : Array Float)
    (initial : Array Int) (singletonCache : Array (Array Int))
    (groupsIn : Array GroupState) (ownerIn : Array Nat)
    (currentIn : Array Int) (aliveIn : Nat) :
    Array GroupState × Array Nat × Array Int × Nat × Nat × Nat × Nat := Id.run do
  let mut groups := groupsIn
  let mut owner := ownerIn
  let mut current := currentIn
  let mut aliveCount := aliveIn
  let mut movesA := 0
  let mut movesB := 0
  let mut movesC := 0

  -- Phase A: single-member moves (re-home to another group or split out as singleton).
  for member in [:ctx.chips.size] do
    if ctx.isPinned[member]! then continue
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
      if gain < bestGain &&
          fits o.fftBudgetOnly o.fftSlackBps o.fftWeightMilli o.aggrWeightMilli
            initial current delta then
        bestGain := gain
        bestTarget := some none
        bestDelta := delta
    -- Candidate 2: move into any compatible existing group.
    for dstGid in [:groups.size] do
      if dstGid == srcGid then continue
      let dst := groups[dstGid]!
      if !dst.alive || dst.hasPinned then continue
      if dst.gpuEligible != chip.gpuEligible then continue
      let cap := ctx.memberCap (dst.totalRows + mRows)
      if dst.members.size ≥ cap then continue
      if !ctx.withinLimits (dst.sumNodes + chip.nodes) (dst.sumZeros + chip.zeros) then
        continue
      if !ctx.spanCompatible dst.minMemberCols dst.maxMemberCols chip.origWidth chip.origWidth
          dst.minMemberLookups dst.maxMemberLookups chip.lookups.size chip.lookups.size then
        continue
      if dst.totalRows == 0 || mRows == 0 then
        let estW3 := 1 + dst.sumPrivLifted + chip.privLifted3 + max dst.maxShared chip.shared
        let estW5 := 1 + dst.sumPrivLifted5 + chip.privLifted5 + max dst.maxShared5 chip.shared5
        if !ctx.coldCompatible (min estW3 estW5) dst.maxConstraintDeg chip.constraintDegree
            dst.minMemberCols dst.maxMemberCols chip.origWidth chip.origWidth then
          continue
      let combCost := ctx.evalAddMemberCost dst member
      let delta := addAll baseDelta (subAll combCost dst.cost)
      let gain := score weights delta
      if gain < bestGain &&
          fits o.fftBudgetOnly o.fftSlackBps o.fftWeightMilli o.aggrWeightMilli
            initial current delta then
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
    if !src.alive || src.hasPinned then continue
    let mut bestGain : Float := -1e-10
    let mut bestDst : Option Nat := none
    let mut bestDelta : Array Int := #[]
    for dstGid in [(srcGid + 1):numSlots] do
      let dst := groups[dstGid]!
      if !dst.alive || dst.hasPinned then continue
      if src.gpuEligible != dst.gpuEligible then continue
      let cap := ctx.memberCap (src.totalRows + dst.totalRows)
      if src.members.size + dst.members.size > cap then continue
      if !ctx.withinLimits (src.sumNodes + dst.sumNodes) (src.sumZeros + dst.sumZeros) then
        continue
      if !ctx.spanCompatible src.minMemberCols src.maxMemberCols dst.minMemberCols dst.maxMemberCols
          src.minMemberLookups src.maxMemberLookups dst.minMemberLookups dst.maxMemberLookups then
        continue
      if src.totalRows == 0 || dst.totalRows == 0 then
        let estW3 := 1 + src.sumPrivLifted + dst.sumPrivLifted + max src.maxShared dst.maxShared
        let estW5 := 1 + src.sumPrivLifted5 + dst.sumPrivLifted5 + max src.maxShared5 dst.maxShared5
        if !ctx.coldCompatible (min estW3 estW5) src.maxConstraintDeg dst.maxConstraintDeg
            src.minMemberCols src.maxMemberCols dst.minMemberCols dst.maxMemberCols then
          continue
      let combCost := ctx.evalMergeGroupsCost src dst
      let delta := subAll combCost (addAll src.cost dst.cost)
      let gain := score weights delta
      if gain < bestGain &&
          fits o.fftBudgetOnly o.fftSlackBps o.fftWeightMilli o.aggrWeightMilli
            initial current delta then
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
      if g.alive && !g.hasPinned && g.totalRows > 0 then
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
        if !g1.alive || !g2.alive || g1.hasPinned || g2.hasPinned then continue
        if g1.gpuEligible != g2.gpuEligible then continue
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
            let bRows := ctx.chipTotalRows[b]!
            let aRows := ctx.chipTotalRows[a]!
            let cap1 := ctx.memberCap (rem1.totalRows + bRows)
            let cap2 := ctx.memberCap (rem2.totalRows + aRows)
            if g1.members.size > cap1 || g2.members.size > cap2 then continue
            if rem1.alive &&
                !ctx.spanCompatible rem1.minMemberCols rem1.maxMemberCols cb.origWidth cb.origWidth
                  rem1.minMemberLookups rem1.maxMemberLookups cb.lookups.size cb.lookups.size then
              continue
            if rem2.alive &&
                !ctx.spanCompatible rem2.minMemberCols rem2.maxMemberCols ca.origWidth ca.origWidth
                  rem2.minMemberLookups rem2.maxMemberLookups ca.lookups.size ca.lookups.size then
              continue
            if rem1.alive && (rem1.totalRows == 0 || bRows == 0) then
              let w3 := 1 + rem1.sumPrivLifted + cb.privLifted3 + max rem1.maxShared cb.shared
              let w5 := 1 + rem1.sumPrivLifted5 + cb.privLifted5 + max rem1.maxShared5 cb.shared5
              if !ctx.coldCompatible (min w3 w5) rem1.maxConstraintDeg cb.constraintDegree
                  rem1.minMemberCols rem1.maxMemberCols cb.origWidth cb.origWidth then
                continue
            if rem2.alive && (rem2.totalRows == 0 || aRows == 0) then
              let w3 := 1 + rem2.sumPrivLifted + ca.privLifted3 + max rem2.maxShared ca.shared
              let w5 := 1 + rem2.sumPrivLifted5 + ca.privLifted5 + max rem2.maxShared5 ca.shared5
              if !ctx.coldCompatible (min w3 w5) rem2.maxConstraintDeg ca.constraintDegree
                  rem2.minMemberCols rem2.maxMemberCols ca.origWidth ca.origWidth then
                continue
            let cost1 := if rem1.alive then ctx.evalAddMemberCost rem1 b else singletonCache[b]!
            let cost2 := if rem2.alive then ctx.evalAddMemberCost rem2 a else singletonCache[a]!
            let delta := subAll (addAll cost1 cost2) pairBaseCost
            let gain := score weights delta
            if gain < bestGain &&
                fits o.fftBudgetOnly o.fftSlackBps o.fftWeightMilli o.aggrWeightMilli
                  initial current delta then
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

  return (groups, owner, current, aliveCount, movesA, movesB, movesC)

def searchPure (ctx : Context) (o : Options) (startGroups : Array GroupState)
    (singletonCache : Array (Array Int)) :
    Array GroupState × Array Int × Array Int × Array Float := Id.run do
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
    for _ in [:o.sweeps] do
      let (g', o', c', a', mA, mB, mC) :=
        runSweep ctx o weights initial singletonCache groups owner current aliveCount
      groups := g'
      owner := o'
      current := c'
      aliveCount := a'
      if mA + mB + mC == 0 then break
  return (groups, initial, current, weights)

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
      let (g', o', c', a', movesA, movesB, movesC) :=
        runSweep ctx o weights initial singletonCache groups owner current aliveCount
      groups := g'
      owner := o'
      current := c'
      aliveCount := a'
      let moves := movesA + movesB + movesC
      let (maxNodes, _maxZeros, maxMem) := maxGroupStats groups
      let fft0Init := initial[3]!
      let fft0Cur := current[3]!
      let aggr0Init := initial[4]!
      let aggr0Cur := current[4]!
      IO.println s!"[{label}] sweep {sweep}: {moves} moves ({movesA}A/{movesB}B/{movesC}C), \
        {aliveCount} function circuits, {current[0]!} columns, \
        maxNodes {maxNodes}/{o.maxGroupNodes}, maxMembers {maxMem}/{o.maxMembers}, \
        fft0 {fft0Cur / 2} vs {fft0Init / 2} bfly, \
        aggr0 {aggr0Cur / 2} vs {aggr0Init / 2} bfly, objective {score weights current}"
      if moves == 0 then break
  return (groups, initial, current, weights)

def pad2 (i : Nat) : String := if i < 10 then s!"0{i}" else toString i

/-- Partition a baseline group's member indices by `gpuEligible` so input groups
never mix host-only chips with GPU-eligible chips. -/
def partitionByGpuEligible (chips : Array Chip) (members : Array Nat) :
    Array Nat × Array Nat :=
  (members.filter fun m => chips[m]!.gpuEligible,
   members.filter fun m => !chips[m]!.gpuEligible)

/-- Whether surviving singleton chip `m` should be emitted as a 1-member `C2`
lookup-compaction group (non-pinned, `≥ 2` sends/memory lookups, and bounded lifting). -/
def isC2SingleEligible (chips : Array Chip) (isPinned : Array Bool) (m : Nat) : Bool :=
  if isPinned[m]! then false
  else
    let c := chips[m]!
    let rawLk := c.lookups.size - 1
    let origW := c.origWidth
    let effW := min (c.privLifted3 + c.shared) (c.privLifted5 + c.shared5)
    rawLk ≥ 2 && effW ≤ (135 * origW) / 100 + 16

/-- Emit JSON policy entries for all multi-member groups (`size >= 2`) and, when
`emitC2Singles` is enabled, eligible 1-member `C2` lookup-compaction singletons. -/
def emitPolicy (chips : Array Chip) (isPinned : Array Bool) (prefix_ : String)
    (emitC2Singles : Bool) (ordered : Array GroupState) : Array Json × Nat × Nat := Id.run do
  let mut out : Array Json := #[]
  let mut multiIdx := 0
  let mut c2Idx := 0
  for g in ordered do
    if g.members.size ≥ 2 then
      out := out.push <|
        Json.arr #[toJson s!"{prefix_}_{pad2 multiIdx}", toJson (g.members.map (chips[·]!.name))]
      multiIdx := multiIdx + 1
    else if emitC2Singles && g.members.size == 1 then
      let m := g.members[0]!
      if isC2SingleEligible chips isPinned m then
        out := out.push <|
          Json.arr #[toJson s!"{prefix_}_c2_{pad2 c2Idx}", toJson #[chips[m]!.name]]
        c2Idx := c2Idx + 1
  return (out, multiIdx, c2Idx)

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

  -- Pin entry chips and any chip whose raw constraint degree exceeds
  -- `maxMemberConstraintDeg` (default 5, matching `Grouping.Compile.candidate`'s
  -- cap-5 ceiling when `maxDegree ≥ 5`; pass `--max-member-constraint-deg 3` when
  -- compiling without `maxDegree ≥ 5` so `Grouping.compile` never throws
  -- `exceeds degree or column budget`).
  let mut pinnedDegChips := 0
  let mut isPinned := Array.replicate chips.size false
  for i in [:chips.size] do
    let overDeg :=
      o.maxMemberConstraintDeg > 0 && chips[i]!.constraintDegree > o.maxMemberConstraintDeg
    if overDeg && !isEntry[i]! then
      pinnedDegChips := pinnedDegChips + 1
    if isEntry[i]! || overDeg then
      isPinned := isPinned.set! i true

  let ctx : Context := {
    chips, isPinned, singletonShapes, workloads, chipTotalRows,
    logBlowup := o.logBlowup,
    extensionDegree := o.extensionDegree,
    maxLookupGroup := o.maxLookupGroup,
    maxMembers := o.maxMembers,
    maxColdMembers := o.maxColdMembers.getD o.maxMembers,
    maxGroupNodes := o.maxGroupNodes,
    maxGroupZeros := o.maxGroupZeros,
    aggrCircOps := o.aggrCircOps,
    aggrColOps := o.aggrColOps,
    aggrStaticOps := o.aggrStaticOps,
    coldMaxWidthPct := o.coldMaxWidthPct,
    coldMaxWidthPad := o.coldMaxWidthPad,
    activeMaxSpanPct := o.activeMaxSpanPct,
    activeMaxSpanPad := o.activeMaxSpanPad }

  -- Build GPU-pure baseline groups from `metrics.groups` (splitting any mixed
  -- `gpu_eligible` groups immediately and excluding pinned chips).
  let mut baselineGroups : Array GroupState := #[]
  let mut used : Array Bool := Array.replicate chips.size false
  for g in ← IO.ofExcept (metrics.getObjValAs? (Array (String × Array String)) "groups") do
    let mut members : Array Nat := #[]
    for n in g.2 do
      if let some i := indices[rep n]? then
        if !isPinned[i]! && !used[i]! && !members.contains i then
          members := members.push i
    let (gpuM, hostM) := partitionByGpuEligible chips members
    if gpuM.size ≥ 2 then
      baselineGroups := baselineGroups.push (ctx.buildGroup gpuM)
      for m in gpuM do used := used.set! m true
    if hostM.size ≥ 2 then
      baselineGroups := baselineGroups.push (ctx.buildGroup hostM)
      for m in hostM do used := used.set! m true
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
      let combB := totalProverCost o curB workloads.size
      let combU := totalProverCost o curU workloads.size
      let pickUngrouped :=
        combU < combB || (combU == combB && score weightsB curU < score weightsB curB)
      let label := if pickUngrouped then "ungrouped" else "baseline"
      IO.println s!"[try-both] selected {label} \
        (baseline: {curB[1]!} circuits, fft0 {curB[3]! / 2} bfly, aggr0 {curB[4]! / 2} bfly vs \
        ungrouped: {curU[1]!} circuits, fft0 {curU[3]! / 2} bfly, aggr0 {curU[4]! / 2} bfly)"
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
  let (policy, multiGroupsEmitted, c2SinglesEmitted) :=
    emitPolicy chips isPinned o.prefix_ (!o.noC2Singles) ordered
  IO.FS.writeFile o.output ((Json.arr policy).pretty ++ "\n")
  let mut circuits : Array Json := #[]
  for g in ordered do
    let (main, auxiliary, quotient) := g.shape
    circuits := circuits.push <| Json.mkObj [
      ("members", toJson (g.members.map (chips[·]!.name))),
      ("shape", toJson #[main, auxiliary, quotient]),
      ("gpu_eligible", toJson g.gpuEligible),
      ("nodes", toJson g.sumNodes),
      ("zeros", toJson g.sumZeros),
      ("total_rows", toJson g.totalRows),
      ("cost", toJson g.cost)]
  let dimensions := #["stage1_columns", "function_circuits"] ++
    (Array.range workloads.size).flatMap fun i => #[s!"cells_{i}", s!"fft_{i}", s!"aggr_{i}"]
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
    ("multi_groups_emitted", toJson multiGroupsEmitted),
    ("c2_singles_emitted", toJson c2SinglesEmitted),
    ("max_member_constraint_deg", toJson o.maxMemberConstraintDeg),
    ("pinned_deg_chips", toJson pinnedDegChips),
    ("sweeps", toJson o.sweeps),
    ("swap_top_groups", toJson o.swapTopGroups),
    ("fft_budget_only", toJson o.fftBudgetOnly),
    ("fft_slack_bps", toJson o.fftSlackBps),
    ("cold_max_width_pct", toJson o.coldMaxWidthPct),
    ("cold_max_width_pad", toJson o.coldMaxWidthPad),
    ("active_max_span_pct", toJson o.activeMaxSpanPct),
    ("active_max_span_pad", toJson o.activeMaxSpanPad),
    ("aggr_circ_ops", toJson o.aggrCircOps),
    ("aggr_col_ops", toJson o.aggrColOps),
    ("aggr_static_ops", toJson o.aggrStaticOps),
    ("init_ungrouped", toJson o.initUngrouped),
    ("try_both", toJson o.tryBoth),
    ("selected_start", toJson selectedLabel),
    ("weights_milli", Json.mkObj [
      ("col", toJson o.colWeightMilli),
      ("circuit", toJson o.circuitWeightMilli),
      ("cell", toJson o.cellWeightMilli),
      ("fft", toJson o.fftWeightMilli),
      ("aggr", toJson o.aggrWeightMilli)]),
    ("dimensions", toJson dimensions),
    ("baseline_groups", toJson baselineTotal),
    ("initial", toJson initial),
    ("optimized", toJson current),
    ("profiles", toJson profileLabels),
    ("circuits", Json.arr circuits)]
  IO.FS.writeFile (o.output.withExtension "report.json") (report.pretty ++ "\n")
  IO.println (Json.mkObj [
    ("selected_start", toJson selectedLabel),
    ("multi_groups_emitted", toJson multiGroupsEmitted),
    ("c2_singles_emitted", toJson c2SinglesEmitted),
    ("pinned_deg_chips", toJson pinnedDegChips),
    ("max_group_nodes_used", toJson maxNodesUsed),
    ("max_group_zeros_used", toJson maxZerosUsed),
    ("max_group_members_used", toJson maxMembersUsed),
    ("dimensions", toJson dimensions),
    ("baseline_groups", toJson baselineTotal),
    ("initial", toJson initial),
    ("optimized", toJson current)]).compress

/-! ### Self-contained `#guard` unit tests -/

private def mkTestCtx (chips : Array Chip) (isEntry : Array Bool)
    (numShards : Nat) (chipShards : Array (Array (Nat × Nat)))
    (maxMemberConstraintDeg : Nat := 5)
    (singletonShapesOpt : Option (Array Shape) := none) : Context :=
  let chipTotalRows := chipShards.map fun arr => arr.foldl (fun acc (_, r) => acc + r) 0
  let isPinned := (Array.range chips.size).map fun i =>
    isEntry[i]! ||
      (maxMemberConstraintDeg > 0 && chips[i]!.constraintDegree > maxMemberConstraintDeg)
  let singletonShapes := singletonShapesOpt.getD <|
    chips.map fun c =>
      shapeFromSummary c.origWidth c.lookups c.constraintDegree 2 3 8
  { chips, isPinned, singletonShapes,
    workloads := #[{ numShards, chipShards }],
    chipTotalRows,
    logBlowup := 2,
    extensionDegree := 3,
    maxLookupGroup := 8,
    maxMembers := 48,
    maxColdMembers := 48,
    maxGroupNodes := 54000,
    maxGroupZeros := 54000,
    aggrCircOps := 8000000,
    aggrColOps := 160000,
    aggrStaticOps := 100000,
    coldMaxWidthPct := 150,
    coldMaxWidthPad := 24,
    activeMaxSpanPct := 200,
    activeMaxSpanPad := 32 }

private def testOpts : Options :=
  { metrics := "", output := "", prefix_ := "T", sweeps := 4, fftBudgetOnly := true }

-- 1. Incremental `evalAddMemberCost` and `evalMergeGroupsCost` match `buildGroup.cost`
--    exactly, including `C7b` (`cap = 5`), `deg > 3` cap-5 fallback, and per-shard `aggr`.
private def testIncrementalExact : Bool :=
  let lk16 := Array.replicate 16 (2, 1)
  let c0 : Chip := {
    name := "c0", privateColumns := 6, lifted := 0, shared := 20, lookups := lk16,
    constraintDegree := 3, nodes := 100, zeros := 20,
    privateCap5 := 3, liftedCap5 := 0, sharedCap5 := 23, constraintDegreeCap5 := 4,
    lookupsCap5 := lk16, hasCap5 := true, gpuEligible := true }
  let c1 : Chip := {
    name := "c1", privateColumns := 5, lifted := 0, shared := 18, lookups := lk16,
    constraintDegree := 3, nodes := 90, zeros := 15,
    privateCap5 := 2, liftedCap5 := 0, sharedCap5 := 21, constraintDegreeCap5 := 4,
    lookupsCap5 := lk16, hasCap5 := true, gpuEligible := true }
  let c2 : Chip := {
    name := "c2", privateColumns := 4, lifted := 0, shared := 16, lookups := #[(1, 1), (2, 1)],
    constraintDegree := 2, nodes := 80, zeros := 10, gpuEligible := true }
  let c3 : Chip := {
    name := "c3_deg4", privateColumns := 4, lifted := 0, shared := 20, lookups := lk16,
    constraintDegree := 4, nodes := 110, zeros := 25,
    privateCap5 := 4, liftedCap5 := 0, sharedCap5 := 20, constraintDegreeCap5 := 4,
    lookupsCap5 := lk16, hasCap5 := true, gpuEligible := true }
  let ctx := mkTestCtx #[c0, c1, c2, c3] #[false, false, false, false] 3
    #[#[(0, 500), (2, 300)], #[(1, 400), (2, 200)], #[], #[(0, 100)]]
  let g0 := ctx.buildGroup #[0]
  let g01 := ctx.buildGroup #[0, 1]
  let g2 := ctx.buildGroup #[2]
  let g3 := ctx.buildGroup #[3]
  let g012 := ctx.buildGroup #[0, 1, 2]
  let g013 := ctx.buildGroup #[0, 1, 3]
  ctx.evalAddMemberCost g0 1 == g01.cost &&
    ctx.evalMergeGroupsCost g01 g2 == g012.cost &&
    ctx.evalAddMemberCost g01 3 == g013.cost &&
    ctx.evalMergeGroupsCost g01 g3 == g013.cost &&
    g01.shape.1 == 29 && -- 1 + (3 + 2) + max(23, 21) = 29 via C7b (vs 32 under cap=3)
    g013.shape.1 == 33 -- 1 + (3 + 2 + 4) + max(23, 21, 20) = 33 via deg > 3 cap=5

#guard testIncrementalExact

-- 2. GPU host-hint isolation: identical width-matched GPU chips merge under
--    `aggrCost`, while a host-only (`gpuEligible = false`) chip stays strictly
--    isolated (and mixed baseline groups partition cleanly).
private def testGpuIsolation : Bool :=
  let mk (nm : String) (gpu : Bool) : Chip := {
    name := nm, privateColumns := 3, lifted := 0, shared := 20,
    lookups := #[(1, 1), (1, 1), (1, 1)], constraintDegree := 2,
    nodes := 100, zeros := 20, gpuEligible := gpu }
  let chips := #[mk "g0" true, mk "g1" true, mk "IxVMIO::read_info" false]
  let (gpuPart, hostPart) := partitionByGpuEligible chips #[0, 1, 2]
  let ctx := mkTestCtx chips #[false, false, false] 1
    #[#[(0, 300)], #[(0, 200)], #[(0, 300)]]
  let start := (Array.range 3).map fun i => ctx.buildGroup #[i]
  let cache := start.map (·.cost)
  let (groups, _, cur, _) := searchPure ctx testOpts start cache
  let alive := groups.filter (·.alive)
  let allPure := alive.all fun g =>
    g.members.all fun m => chips[m]!.gpuEligible == g.gpuEligible
  let hostIsolated := alive.any fun g => g.members == #[2] && !g.gpuEligible
  let gpuMerged := alive.any fun g => g.members == #[0, 1] && g.gpuEligible
  gpuPart == #[0, 1] && hostPart == #[2] &&
    alive.size == 2 && cur[1]! == 2 && allPure && hostIsolated && gpuMerged

#guard testGpuIsolation

-- 3. Combined `leaf_fft + aggrCost` objective: small active chips merge to cut
--    circuit count and `ix_aggr` cost, while a super-hot chip stays isolated.
private def testAggrPackingVsHotIsolation : Bool :=
  let mk (nm : String) : Chip := {
    name := nm, privateColumns := 6, lifted := 0, shared := 34,
    lookups := #[(1, 1), (2, 1), (1, 1), (1, 1)], constraintDegree := 2,
    nodes := 200, zeros := 40, gpuEligible := true }
  let chips := #[mk "hot", mk "med0", mk "med1"]
  let ctx := mkTestCtx chips #[false, false, false] 1
    #[#[(0, 500000)], #[(0, 1000)], #[(0, 1000)]]
  let start := (Array.range 3).map fun i => ctx.buildGroup #[i]
  let cache := start.map (·.cost)
  let aggrOpts := { testOpts with aggrWeightMilli := 1000, fftSlackBps := 100 }
  let (groups, init, cur, _) := searchPure ctx aggrOpts start cache
  let alive := groups.filter (·.alive)
  let hotAlone := alive.any fun g => g.members == #[0]
  let medMerged := alive.any fun g => g.members == #[1, 2]
  alive.size == 2 && hotAlone && medMerged &&
    totalProverCost aggrOpts cur 1 < totalProverCost aggrOpts init 1

#guard testAggrPackingVsHotIsolation

-- 4. Cold width & constraint-degree guard prevents incompatible cold chips from
--    merging into bloated mixed-width or mixed-degree buckets while allowing
--    matching cold `deg = 5` peers to merge cleanly.
private def testColdWidthAndDegGuard : Bool :=
  let cNarrow : Chip := {
    name := "cold_narrow", privateColumns := 3, lifted := 0, shared := 13,
    lookups := #[(1, 1), (1, 1)], constraintDegree := 2, nodes := 50, zeros := 10 }
  let cWide : Chip := {
    name := "cold_wide", privateColumns := 10, lifted := 0, shared := 140,
    lookups := #[(1, 1), (1, 1)], constraintDegree := 2, nodes := 50, zeros := 10 }
  let cHighDeg1 : Chip := {
    name := "cold_deg5_a", privateColumns := 3, lifted := 0, shared := 13,
    lookups := #[(1, 1), (1, 1)], constraintDegree := 5, nodes := 50, zeros := 10 }
  let cHighDeg2 : Chip := {
    name := "cold_deg5_b", privateColumns := 3, lifted := 0, shared := 13,
    lookups := #[(1, 1), (1, 1)], constraintDegree := 5, nodes := 50, zeros := 10 }
  let chips := #[cNarrow, cWide, cHighDeg1, cHighDeg2]
  let ctx := mkTestCtx chips #[false, false, false, false] 4 #[#[], #[], #[], #[]]
  let start := (Array.range 4).map fun i => ctx.buildGroup #[i]
  let cache := start.map (·.cost)
  let (groups, _, _, _) := searchPure ctx testOpts start cache
  let alive := groups.filter (·.alive)
  alive.size == 3 &&
    alive.any (·.members == #[0]) &&
    alive.any (·.members == #[1]) &&
    alive.any (·.members == #[2, 3])

#guard testColdWidthAndDegGuard

-- 5. `emitPolicy` preserves eligible 1-member `C2` singletons alongside
--    multi-member groups while excluding entries and `< 2`-send singletons.
private def testEmitPolicyC2Singles : Bool :=
  let mk (nm : String) (numLookups : Nat) : Chip := {
    name := nm, privateColumns := 3, lifted := 0, shared := 17,
    lookups := Array.replicate numLookups (1, 1), constraintDegree := 2 }
  let chips := #[mk "c0" 3, mk "c1" 3, mk "c2_elig" 3, mk "c3_one_send" 2, mk "c4_entry" 4]
  let isEntry := #[false, false, false, false, true]
  let ctx := mkTestCtx chips isEntry 1 #[#[], #[], #[], #[], #[]]
  let ordered := #[ctx.buildGroup #[0, 1], ctx.buildGroup #[2],
                   ctx.buildGroup #[3], ctx.buildGroup #[4]]
  let (pol, multiN, c2N) := emitPolicy chips ctx.isPinned "P" true ordered
  multiN == 1 && c2N == 1 && pol.size == 2 &&
    pol[0]! == Json.arr #[toJson "P_00", toJson #["c0", "c1"]] &&
    pol[1]! == Json.arr #[toJson "P_c2_00", toJson #["c2_elig"]]

#guard testEmitPolicyC2Singles

-- 6. Degree > 5 chips stay strictly ungrouped (neither multi-member nor 1-member
--    `C2`, matching `Grouping.Compile.candidate`'s cap-5 ceiling), compatible
--    degree-4 peers merge under cap=5, wide/high-lookup giants never absorb
--    narrow chips, and narrow peers merge cleanly.
private def testDegOver5AndWideSpanPinned : Bool :=
  let cDeg6 : Chip := {
    name := "Prog::deg6_pinned", privateColumns := 20, lifted := 0, shared := 784,
    lookups := Array.replicate 20 (1, 1), constraintDegree := 6,
    nodes := 3182, zeros := 200, gpuEligible := true }
  let cGiant : Chip := {
    name := "Prog::giant_deg2", privateColumns := 20, lifted := 0, shared := 784,
    lookups := Array.replicate 100 (1, 1), constraintDegree := 2,
    nodes := 2000, zeros := 100, gpuEligible := true }
  let cDeg4a : Chip := {
    name := "Prog::deg4_a", privateColumns := 6, lifted := 0, shared := 214,
    lookups := Array.replicate 16 (1, 1), constraintDegree := 4,
    nodes := 200, zeros := 30, gpuEligible := true }
  let cDeg4b : Chip := {
    name := "Prog::deg4_b", privateColumns := 6, lifted := 0, shared := 218,
    lookups := Array.replicate 16 (1, 1), constraintDegree := 4,
    nodes := 200, zeros := 30, gpuEligible := true }
  let cNarrow1 : Chip := {
    name := "Bytes::address_eq", privateColumns := 4, lifted := 0, shared := 66,
    lookups := Array.replicate 4 (1, 1), constraintDegree := 2,
    nodes := 99, zeros := 20, gpuEligible := true }
  let cNarrow2 : Chip := {
    name := "BytesPrim::hash_leaf", privateColumns := 4, lifted := 0, shared := 72,
    lookups := Array.replicate 13 (1, 1), constraintDegree := 2,
    nodes := 173, zeros := 30, gpuEligible := true }
  let chips := #[cDeg6, cGiant, cDeg4a, cDeg4b, cNarrow1, cNarrow2]
  let ctx := mkTestCtx chips #[false, false, false, false, false, false] 1
    #[#[(0, 200)], #[(0, 200)], #[(0, 150)], #[(0, 100)], #[(0, 150)], #[(0, 100)]]
  let start := (Array.range 6).map fun i => ctx.buildGroup #[i]
  let cache := start.map (·.cost)
  let (groups, _, _, _) := searchPure ctx testOpts start cache
  let ordered := (groups.filter (·.alive)).qsort fun a b => a.members[0]! < b.members[0]!
  let (pol, multiN, c2N) := emitPolicy chips ctx.isPinned "P" true ordered
  let deg6Alone := ordered.any fun g => g.members == #[0]
  let giantAlone := ordered.any fun g => g.members == #[1]
  let deg4Merged := ordered.any fun g => g.members == #[2, 3]
  let narrowMerged := ordered.any fun g => g.members == #[4, 5]
  ordered.size == 4 && deg6Alone && giantAlone && deg4Merged && narrowMerged &&
    multiN == 2 && c2N == 1 && pol.size == 3 &&
    pol[0]! == Json.arr #[toJson "P_c2_00", toJson #["Prog::giant_deg2"]] &&
    pol[1]! == Json.arr #[toJson "P_00", toJson #["Prog::deg4_a", "Prog::deg4_b"]] &&
    pol[2]! == Json.arr #[toJson "P_01", toJson #["Bytes::address_eq", "BytesPrim::hash_leaf"]]

#guard testDegOver5AndWideSpanPinned

-- 7. Explicit `--max-member-constraint-deg 3` continues to pin `deg > 3` chips
--    strictly ungrouped (neither multi-member nor 1-member `C2`).
private def testMaxMemberDegCap3Override : Bool :=
  let cDeg4a : Chip := {
    name := "Prog::deg4_a", privateColumns := 6, lifted := 0, shared := 214,
    lookups := Array.replicate 16 (1, 1), constraintDegree := 4,
    nodes := 200, zeros := 30, gpuEligible := true }
  let cDeg4b : Chip := {
    name := "Prog::deg4_b", privateColumns := 6, lifted := 0, shared := 218,
    lookups := Array.replicate 16 (1, 1), constraintDegree := 4,
    nodes := 200, zeros := 30, gpuEligible := true }
  let chips := #[cDeg4a, cDeg4b]
  let ctx := mkTestCtx chips #[false, false] 1 #[#[(0, 150)], #[(0, 100)]] 3
  let start := (Array.range 2).map fun i => ctx.buildGroup #[i]
  let cache := start.map (·.cost)
  let (groups, _, _, _) := searchPure ctx testOpts start cache
  let ordered := (groups.filter (·.alive)).qsort fun a b => a.members[0]! < b.members[0]!
  let (pol, multiN, c2N) := emitPolicy chips ctx.isPinned "P" true ordered
  ordered.size == 2 && multiN == 0 && c2N == 0 && pol.size == 0

#guard testMaxMemberDegCap3Override

-- 8. Exact measured ungrouped `singletonShapes` prevent merging hot low-W2/q=2
--    singletons into bloated post-activation grouped circuits (even when `aggr`
--    packing is enabled), while keeping incremental `evalAddMemberCost` exact.
private def testSingletonShapesPreventBadHotMerge : Bool :=
  let mkHot (nm : String) : Chip := {
    name := nm, privateColumns := 4, lifted := 20, shared := 20,
    lookups := Array.replicate 16 (2, 1), constraintDegree := 3,
    nodes := 200, zeros := 40, gpuEligible := true }
  let chips := #[mkHot "hot_a", mkHot "hot_b"]
  let ctx := mkTestCtx chips #[false, false] 1
    #[#[(0, 10000)], #[(0, 10000)]] 5 (some #[(24, 6, 2), (24, 6, 2)])
  let g0 := ctx.buildGroup #[0]
  let g01 := ctx.buildGroup #[0, 1]
  let start := #[g0, ctx.buildGroup #[1]]
  let cache := start.map (·.cost)
  let aggrOpts := { testOpts with aggrWeightMilli := 1000, fftSlackBps := 100 }
  let (groups, _, _, _) := searchPure ctx aggrOpts start cache
  let alive := groups.filter (·.alive)
  g0.shape == (24, 6, 2) &&
    ctx.evalAddMemberCost g0 1 == g01.cost &&
    alive.size == 2 &&
    alive.any (·.members == #[0]) &&
    alive.any (·.members == #[1])

#guard testSingletonShapesPreventBadHotMerge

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
        [--aggr-weight-milli N] [--aggr-circ-ops N] \
        [--aggr-col-ops N] [--aggr-static-ops N] \
        [--fft-slack-bps N] [--max-member-constraint-deg N] \
        [--cold-max-width-pct N] [--cold-max-width-pad N] \
        [--active-max-span-pct N] [--active-max-span-pad N] \
        [--no-c2-singles] [--fft-budget-only] [--init-ungrouped] [--try-both] \
        [--report-only]"
      return 2
  match GroupingSearch.parseArgs rest { metrics, output } with
  | .error e =>
    IO.eprintln e
    return 2
  | .ok options =>
    GroupingSearch.run options
    return 0
