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
- an explicit per-shard GPU quotient evaluation cost (`quot`) scaling with
  `padded_rows * nodes * q`, with configurable `q >= 4` penalty and live
  scratch `slot_count` shared-memory occupancy (`> 195`, 1-warp/SM) and
  global-memory spill (`> 440`) cliff multipliers across `pinned`,
  `streamed-zeros`, and `streamed` slot-liveness modes,
- hard GPU host-hint isolation (never merging `gpu_eligible = false` chips with
  `gpu_eligible = true` chips),
- width and constraint-degree guards on cold chips,
- optional horizontal vectorization-aware singleton cost (`--vec-max-lanes >= 2`)
  matching `Aiur.Optimized.Vectorize.selectChipLanes` (`K ∈ {2, 4, 8, 16}` with
  slot-cliff, quotient-degree, and wire bounds) so hot vectorizable chips stay
  ungrouped iff vectorization strictly beats grouping while cold narrow chips
  remain tightly packed, and
- 1-member `C2` lookup-compaction singleton emission for surviving eligible
  non-vectorized chips.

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
  [--quot-weight-milli 0] [--quot-node-scale-milli 2000]
  [--quot-slot-mode pinned|streamed-zeros|streamed]
  [--quot-slots-per-lookup 4] [--quot-slot-warn 195] [--quot-slot-spill 440]
  [--quot-warn-mul-pct 300] [--quot-spill-mul-pct 800] [--quot-q4-mul-pct 125]
  [--max-hot-group-slots 0]
  [--vec-max-lanes 1] [--vec-max-width 30] [--vec-max-total-width 256]
  [--vec-max-slots 194] [--vec-min-rows 0]
  [--vec-slot-mode pinned|streamed-zeros|streamed]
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
  slotCount : Nat := 0
  streamedSlotCount : Nat := 0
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
    let slotCount := (j.getObjValAs? Nat "slot_count").toOption.getD 0
    let streamedSlotCount := (j.getObjValAs? Nat "streamed_slot_count").toOption.getD 0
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
      name, privateColumns, lifted, shared, lookups, constraintDegree,
      nodes, zeros, slotCount, streamedSlotCount,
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

/-- Quotient evaluator scratch-slot liveness regime modeled for GPU shared-memory
occupancy (`> 195` slots -> 1 warp/SM) and global-memory spill (`> 440` slots)
cliffs:
- `pinned`: `zeros` roots and lookup arguments stay pinned live until the end of
  the constraint DAG,
- `streamedZeros`: `zeros` roots are accumulated on the fly while lookup
  arguments remain pinned,
- `streamed`: both `zeros` roots and lookup arguments are streamed on the fly. -/
inductive QuotSlotMode where
  | pinned
  | streamedZeros
  | streamed
  deriving BEq, Repr, Inhabited

def QuotSlotMode.toString : QuotSlotMode → String
  | .pinned => "pinned"
  | .streamedZeros => "streamed-zeros"
  | .streamed => "streamed"

def QuotSlotMode.parse? : String → Option QuotSlotMode
  | "pinned" => some .pinned
  | "streamed-zeros" | "streamed_zeros" => some .streamedZeros
  | "streamed" => some .streamed
  | _ => none

/-- Live-DAG base scratch slot estimate from stage-1 column width and constraint
node count (column loads and expression temporaries independent of pinned
`zeros` roots and lookup arguments). -/
def baseDagLiveSlots (main nodes : Nat) : Nat :=
  let est := (main * 75) / 100 + min 16 (nodes / 256)
  if nodes > 0 then min nodes est else est

/-- Estimate the GPU quotient evaluator's live scratch `slot_count` for a
singleton or multi-member circuit under `slotMode`.

For singletons (`numMembers ≤ 1`), measured `maxPinnedSlots` (under `pinned`) or
`maxStreamedSlots` (under `streamed`) takes precedence when present (`> 0`).
For multi-member groups (`numMembers ≥ 2`), member `zeros` combine additively
plus one selector constraint per member, merged lookup slots share `numLookups`
slots (`slotsPerLookup` pinned slots per lookup), and the result is bounded
below by the heaviest member's measured slot count. -/
def estimateQuotientSlots (slotMode : QuotSlotMode)
    (main sumNodes sumZeros numLookups numMembers
      maxPinnedSlots maxStreamedSlots : Nat)
    (slotsPerLookup : Nat := 4) : Nat :=
  let base := baseDagLiveSlots main sumNodes
  let lookupSlots := slotsPerLookup * numLookups
  let effZeros := if numMembers ≤ 1 then sumZeros else sumZeros + numMembers
  if numMembers ≤ 1 then
    match slotMode with
    | .pinned =>
      if maxPinnedSlots > 0 then maxPinnedSlots else base + effZeros + lookupSlots
    | .streamedZeros =>
      let est := base + lookupSlots
      if maxPinnedSlots > 0 then min maxPinnedSlots est else est
    | .streamed =>
      if maxStreamedSlots > 0 then maxStreamedSlots else base
  else
    match slotMode with
    | .pinned => max maxPinnedSlots (base + effZeros + lookupSlots)
    | .streamedZeros => base + lookupSlots
    | .streamed => max maxStreamedSlots base

/-- Per-workload GPU quotient evaluation cost in base-field FFT element-op
equivalents over summed padded active shard height `sumHeight`:
- base work scales linearly with `sumHeight * nodes * quotient` (scaled by
  `quotNodeScaleMilli / 1000`),
- `quotient ≥ 4` applies `quotQ4MulPct / 100`,
- `estSlots > quotSlotSpill` (global-memory scratch spill cliff) applies
  `quotSpillMulPct / 100`,
- `estSlots > quotSlotWarn` (1-warp/SM shared-memory occupancy cliff) applies
  `quotWarnMulPct / 100`. -/
def quotientCostActive (sumHeight nodes estSlots quotient
    quotNodeScaleMilli quotSlotWarn quotSlotSpill
    quotWarnMulPct quotSpillMulPct quotQ4MulPct : Nat) : Nat :=
  if sumHeight == 0 || nodes == 0 || quotNodeScaleMilli == 0 then 0
  else
    let qMul := if quotient ≥ 4 then quotQ4MulPct else 100
    let slotMul :=
      if quotSlotSpill > 0 && estSlots > quotSlotSpill then quotSpillMulPct
      else if quotSlotWarn > 0 && estSlots > quotSlotWarn then quotWarnMulPct
      else 100
    (sumHeight * nodes * quotient * quotNodeScaleMilli * qMul * slotMul) / 10000000

#guard estimateQuotientSlots .pinned 120 1500 244 16 1 0 0 == 403
#guard estimateQuotientSlots .streamedZeros 120 1500 244 16 1 0 0 == 159
#guard estimateQuotientSlots .streamed 120 1500 244 16 1 0 0 == 95
#guard estimateQuotientSlots .pinned 120 1500 244 16 1 397 89 == 397
#guard estimateQuotientSlots .streamed 120 1500 244 16 1 397 89 == 89
#guard quotientCostActive 1024 1000 120 2 2000 195 440 300 800 125 == 4096000
#guard quotientCostActive 1024 1000 120 4 2000 195 440 300 800 125 == 10240000
#guard quotientCostActive 1024 1000 250 2 2000 195 440 300 800 125 == 12288000
#guard quotientCostActive 1024 1000 500 4 2000 195 440 300 800 125 == 81920000
#guard quotientCostActive 0 1000 500 4 2000 195 440 300 800 125 == 0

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

/-- Default per-byte FRI opening weight matching `lookup_groups::DEFAULT_FRI_OP_WEIGHT`. -/
def defaultFriOpWeight : Nat := 1000

/-- Default MultiSTARK v6 FRI query count (`Parameters::DEFAULT.num_queries`). -/
def defaultNumQueries : Nat := 128

/-- Lookup-group retuning policy matching `crates/aiur/src/trace/stark/lookup_groups.rs`. -/
inductive LookupGroupPolicy where
  | fftDominance
  | friAware
  deriving BEq, Repr, Inhabited

def LookupGroupPolicy.toString : LookupGroupPolicy → String
  | .fftDominance => "fft"
  | .friAware => "fri"

def LookupGroupPolicy.parse? : String → Option LookupGroupPolicy
  | "fft" | "fft-dominance" => some .fftDominance
  | "fri" | "fri-aware" => some .friAware
  | _ => none

def LookupGroupPolicy.friOpWeight : LookupGroupPolicy → Nat
  | .fftDominance => 0
  | .friAware => defaultFriOpWeight

/-- Per-shard FRI query + OOD opening bytes attributable to Stage 2 and quotient
columns, matching `lookup_groups::fri_opening_bytes`. -/
def friOpeningBytes (stage2 quotient extensionDegree numQueries : Nat) : Nat :=
  if numQueries == 0 then 0
  else
    let qCols := quotient * extensionDegree
    let s2ColBytes := (numQueries + 2 * extensionDegree) * 8
    let qColBytes := (numQueries + extensionDegree) * 8
    stage2 * s2ColBytes + qCols * qColBytes

/-- Group-dependent FFT cost dominance tuple matching `lookup_groups::FftCost`
in `crates/aiur/src/trace/stark/lookup_groups.rs`. -/
structure RetuneCost where
  one : Nat
  two : Nat
  slope : Nat
  intercept : Nat
  friBytes : Nat := 0
  deriving BEq, Repr, Inhabited

def RetuneCost.of (stage2 quotient logBlowup extensionDegree : Nat)
    (numQueries : Nat := 0) : RetuneCost :=
  let blowup := 1 <<< logBlowup
  let logQ := Nat.log2 quotient
  let logB := logBlowup
  let qd := quotient * extensionDegree
  let trace := (blowup + 1) * stage2
  let slope := (blowup + 1) * (stage2 + qd)
  let intercept := qd * (logQ + blowup * logB)
  let one := trace + qd * (max logQ 1 + blowup * max logB 1)
  let two := slope + intercept
  let friBytes := friOpeningBytes stage2 quotient extensionDegree numQueries
  { one, two, slope, intercept, friBytes }

def RetuneCost.noWorseThan (a b : RetuneCost) : Bool :=
  a.one ≤ b.one && a.two ≤ b.two && a.slope ≤ b.slope

/-- Exact port of `FftCost::no_worse_than_with_fri` in
`crates/aiur/src/trace/stark/lookup_groups.rs`. When `friOpWeight == 0`, reduces
identically to `RetuneCost.noWorseThan`. -/
def RetuneCost.noWorseThanWithFri (a b : RetuneCost) (friOpWeight : Nat) : Bool := Id.run do
  if friOpWeight == 0 then
    return a.noWorseThan b
  if a.slope > b.slope || (a.slope == b.slope && a.intercept > b.intercept) then
    return false
  let friSelf := a.friBytes * friOpWeight
  let friOther := b.friBytes * friOpWeight
  if a.one + friSelf > b.one + friOther then
    return false
  if a.intercept ≤ b.intercept then
    return 2 * a.two + friSelf ≤ 2 * b.two + friOther
  let ds := b.slope - a.slope
  let di := a.intercept - b.intercept
  let kMax := di / ds
  if kMax ≥ 120 then
    return false
  for k0 in [:kMax] do
    let k := k0 + 1
    let rem := di - ds * k
    let penalty := (1 <<< k) * rem
    if penalty + friSelf > friOther then
      return false
  if friSelf > friOther then
    let kFirst := kMax + 1
    if kFirst < 120 then
      let gainPerRow := ds * kFirst - di
      let leafGain := (1 <<< kFirst) * gainPerRow
      if friSelf - friOther > leafGain then
        return false
  return true

def RetuneCost.scoreLt (a b : RetuneCost) : Bool :=
  a.slope < b.slope ||
    (a.slope == b.slope &&
      (a.intercept < b.intercept || (a.intercept == b.intercept && a.one < b.one)))

def RetuneCost.scoreLtWithFri (a b : RetuneCost) (friOpWeight : Nat) : Bool :=
  if friOpWeight == 0 then
    a.scoreLt b
  else
    a.slope < b.slope ||
      (a.slope == b.slope &&
        (a.friBytes < b.friBytes ||
          (a.friBytes == b.friBytes &&
            (a.intercept < b.intercept || (a.intercept == b.intercept && a.one < b.one)))))

def RetuneCost.scoreEqWithFri (a b : RetuneCost) (friOpWeight : Nat) : Bool :=
  if friOpWeight == 0 then
    a.slope == b.slope && a.intercept == b.intercept && a.one == b.one
  else
    a.slope == b.slope && a.friBytes == b.friBytes && a.intercept == b.intercept && a.one == b.one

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

/-- Exact mirror of Rust `lookup_groups::retune_with_policy` (`q = 2 -> 4`
dominance or FRI-aware dominance check + `balanced_lookup_order` on mixed-degree
lookups). -/
def shapeFromSummary (width : Nat) (lookups : Array (Nat × Nat))
    (maxConstraintDeg logBlowup extensionDegree maxLookupGroup : Nat)
    (friOpWeight : Nat := 0) (numQueries : Nat := defaultNumQueries) : Shape := Id.run do
  let blowup := 1 <<< logBlowup
  let n := max 1 lookups.size
  let constraints := max maxConstraintDeg 2
  let minQ := padded (max 2 constraints - 1)
  let initDeg := max constraints (lookupDegree lookups 1)
  let initQ := padded (max 2 initDeg - 1)
  let initS2 := extensionDegree * n
  let qQueries := if friOpWeight == 0 then 0 else numQueries
  let initCost := RetuneCost.of initS2 initQ logBlowup extensionDegree qQueries
  let maxGroup := max 1 (min maxLookupGroup n)
  let hasMixed := lookups.size > 1 && lookups.any (· != lookups[0]!)
  let mut byQ : Array (Nat × RetuneCost × Nat × Bool) := #[]
  let record (arr : Array (Nat × RetuneCost × Nat × Bool))
      (q : Nat) (cost : RetuneCost) (s2 : Nat) (reordered : Bool) :
      Array (Nat × RetuneCost × Nat × Bool) := Id.run do
    for i in [:arr.size] do
      let (eq, ec, _, er) := arr[i]!
      if eq == q then
        let better := cost.scoreLtWithFri ec friOpWeight ||
          (cost.scoreEqWithFri ec friOpWeight && !reordered && er)
        return if better then arr.set! i (q, cost, s2, reordered) else arr
    return arr.push (q, cost, s2, reordered)
  for g0 in [:maxGroup] do
    let g := g0 + 1
    let deg := max constraints (lookupDegree lookups g)
    let q := padded (max 2 deg - 1)
    if q ≤ blowup then
      let s2 := extensionDegree * ceilDiv n g
      let cost := RetuneCost.of s2 q logBlowup extensionDegree qQueries
      byQ := record byQ q cost s2 false
    if hasMixed && g ≥ 2 && q > minQ then
      let ord := balancedLookupOrder lookups g
      let degB := max constraints (lookupDegree ord g)
      let qB := padded (max 2 degB - 1)
      if qB ≤ blowup then
        let s2 := extensionDegree * ceilDiv n g
        let cost := RetuneCost.of s2 qB logBlowup extensionDegree qQueries
        byQ := record byQ qB cost s2 true
  byQ := byQ.qsort fun a b => a.1 < b.1
  let mut bestCost := initCost
  let mut bestQ := initQ
  let mut bestS2 := initS2
  for (q, cost, s2, _) in byQ do
    if cost.noWorseThanWithFri bestCost friOpWeight && cost.scoreLtWithFri bestCost friOpWeight then
      bestCost := cost
      bestQ := q
      bestS2 := s2
  return (width, bestS2, bestQ)

/-- Model `Grouping.Compile.candidate` including `C7b` and the `deg > 3` cap-5
fallback, followed by backend `lookup_groups::retune_with_policy`. -/
def shapeFromSummaryC7b (width3 : Nat) (slots3 : Array (Nat × Nat)) (deg3 : Nat)
    (width5 : Nat) (slots5 : Array (Nat × Nat)) (deg5 : Nat)
    (logBlowup extensionDegree maxLookupGroup : Nat)
    (friOpWeight : Nat := 0) (numQueries : Nat := defaultNumQueries) : Shape :=
  if deg3 > 3 then
    shapeFromSummary width5 slots5 deg5 logBlowup extensionDegree maxLookupGroup
      friOpWeight numQueries
  else
    let baseFft := shapeFromSummary width3 slots3 deg3 logBlowup extensionDegree maxLookupGroup
    let useCap5 :=
      if baseFft.2.2 ≥ 4 && width5 < width3 then
        let relaxedFft := shapeFromSummary width5 slots5 deg5 logBlowup extensionDegree maxLookupGroup
        relaxedFft.2.2 ≤ baseFft.2.2
      else false
    if useCap5 then
      shapeFromSummary width5 slots5 deg5 logBlowup extensionDegree maxLookupGroup
        friOpWeight numQueries
    else if friOpWeight == 0 then
      baseFft
    else
      shapeFromSummary width3 slots3 deg3 logBlowup extensionDegree maxLookupGroup
        friOpWeight numQueries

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

/-- Power-of-two horizontal vectorization lane candidates up to `maxLanes`
(capped at `16`, descending so largest profitable valid `K` wins ties),
matching `Aiur.Optimized.Vectorize.candidateLanesForMax`. -/
def candidateLanesForMax (maxLanes : Nat) : Array Nat :=
  (#[16, 8, 4, 2] : Array Nat).filter fun k => decide (k ≤ maxLanes)

#guard candidateLanesForMax 16 == #[16, 8, 4, 2]
#guard candidateLanesForMax 8 == #[8, 4, 2]
#guard candidateLanesForMax 4 == #[4, 2]
#guard candidateLanesForMax 2 == #[2]
#guard candidateLanesForMax 1 == #[]
#guard candidateLanesForMax 0 == #[]

/-- Replicate an ungrouped chip's lookup-degree array `k` times for `k`-lane
horizontal vectorization (`lowerVectorizedChip`). -/
def replicateLookups (k : Nat) (lookups : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let mut out := Array.emptyWithCapacity (k * lookups.size)
  for _ in [:k] do
    for p in lookups do
      out := out.push p
  return out

/-- Infer an ungrouped chip's per-lookup `(argDeg, enDeg)` array and constraint
degree consistent with its measured ungrouped `K = 1` shape `(s1, s2, q1)`.
`Chip.lookups` records post-grouping selector-multiplied degrees (`(2, 1)` on
shared variables), whereas ungrouped singletons (`lowerSingleChip` /
`lowerVectorizedChip`) typically have `(1, 1)` lookups; we pick whichever model
reproduces `(s2, q1)` at `K = 1` (falling back conservatively to `c.lookups`
whenever measured `s2` exceeds the `(1, 1)` model). -/
def inferUngroupedLookups (c : Chip) (s1 s2 q1 logBlowup extDeg maxLookupGroup : Nat)
    (friOpWeight : Nat := 0) (numQueries : Nat := defaultNumQueries) :
    Array (Nat × Nat) × Nat :=
  let numLk := max 1 c.lookups.size
  let ungrDeg := max 2 (min (q1 + 1) (max 2 c.constraintDegree))
  let unitLookups := Array.replicate numLk (1, 1)
  let sUnit := shapeFromSummary s1 unitLookups ungrDeg logBlowup extDeg maxLookupGroup
    friOpWeight numQueries
  if sUnit.2 == (s2, q1) then
    (unitLookups, ungrDeg)
  else
    let rawLookups := if c.lookups.isEmpty then unitLookups else c.lookups
    let sRaw := shapeFromSummary s1 rawLookups ungrDeg logBlowup extDeg maxLookupGroup
      friOpWeight numQueries
    if sRaw.2 == (s2, q1) then
      (rawLookups, ungrDeg)
    else if q1 ≤ 1 then
      (unitLookups, 2)
    else if s2 > sUnit.2.1 then
      (rawLookups, ungrDeg)
    else
      (unitLookups, ungrDeg)

/-- Precomputed horizontal vectorization outcome for one ungrouped singleton chip,
mirroring `Aiur.Optimized.Vectorize.selectChipLanes`. -/
structure SingletonVecInfo where
  lanes : Nat := 1
  shape : Shape := (0, 0, 1)
  deriving BEq, Repr, Inhabited

/-- Mirror `Aiur.Optimized.Vectorize.selectChipLanes` analytically for chip `c`
whose measured ungrouped `K = 1` shape is `baseShape = (w1, s2_1, q1)`:
evaluates `K ∈ candidateLanesForMax vecMaxLanes` against the narrow-width cap,
post-vectorization total-width & Protocol v6 `u16` wire caps (`main`, `nodes`,
`zeros`, `lookups < 65536`), quotient-degree cap (`q_K ≤ max q1 2`), GPU
quotient scratch-slot ceiling (`estSlots_K ≤ vecMaxSlots` under `vecSlotMode`),
and strict MultiSTARK v6 FFT reduction at `evalRows` (`totalRows` when
`vecMinRows > 0`, else `65536` matching zero-sidecar compile-time selection). -/
def selectSingletonVec (c : Chip) (isEntry : Bool) (baseShape : Shape) (totalRows : Nat)
    (vecMaxLanes vecMaxWidth vecMaxTotalWidth vecMaxSlots vecMinRows : Nat)
    (vecSlotMode : QuotSlotMode) (slotsPerLookup : Nat)
    (logBlowup extDeg maxLookupGroup : Nat)
    (friOpWeight : Nat := 0) (numQueries : Nat := defaultNumQueries) : SingletonVecInfo := Id.run do
  let candidates := candidateLanesForMax vecMaxLanes
  let (w1, s2_1, q1) := baseShape
  if candidates.isEmpty || isEntry || w1 == 0 || w1 > vecMaxWidth then
    return { lanes := 1, shape := baseShape }
  if vecMinRows > 0 && totalRows < vecMinRows then
    return { lanes := 1, shape := baseShape }
  let numLk := max 1 c.lookups.size
  let (ungrLookups, ungrDeg) :=
    inferUngroupedLookups c w1 s2_1 q1 logBlowup extDeg maxLookupGroup friOpWeight numQueries
  let evalRows := if vecMinRows > 0 then totalRows else 65536
  let origH := padded evalRows
  let origFft := fftCost w1 s2_1 q1 origH logBlowup extDeg
  let mut best : Option (Nat × Shape × Nat) := none
  for k in candidates do
    let vecMain := k * w1
    let vecNodes := k * c.nodes
    let vecZeros := k * c.zeros
    let vecLookups := k * numLk
    if vecMain ≤ vecMaxTotalWidth && vecMain < 65536 &&
        vecNodes < 65536 && vecZeros < 65536 && vecLookups < 65536 then
      let repLk := replicateLookups k ungrLookups
      let shapeK := shapeFromSummary vecMain repLk ungrDeg logBlowup extDeg maxLookupGroup
        friOpWeight numQueries
      let (_, s2K, qK) := shapeK
      let qOk := decide (qK ≤ max q1 2)
      let slotsK := estimateQuotientSlots vecSlotMode vecMain vecNodes vecZeros
        vecLookups 1 0 0 slotsPerLookup
      let slotOk := decide (slotsK ≤ vecMaxSlots)
      let vecH := padded (ceilDiv evalRows k)
      let vecFft := fftCost vecMain s2K qK vecH logBlowup extDeg
      if qOk && slotOk && vecFft < origFft then
        match best with
        | none => best := some (k, shapeK, vecFft)
        | some (bk, _, bFft) =>
            if vecFft < bFft || (vecFft == bFft && k > bk) then
              best := some (k, shapeK, vecFft)
  match best with
  | some (k, shapeK, _) => return { lanes := k, shape := shapeK }
  | none => return { lanes := 1, shape := baseShape }

/-- One workload consists of `S >= 1` shards; each chip `i` stores a sparse
array of `(shardIdx, rawRows)` pairs so cold chips cost O(1). -/
structure Workload where
  numShards : Nat
  chipShards : Array (Array (Nat × Nat))
  deriving Inhabited

/-- Exact multi-workload combined prover cost (`fftW * fft + aggrW * aggr + quotW * quot`)
for one ungrouped singleton chip at horizontal lane count `vecLanes`, matching
`Context.evalRowsCost` and `totalProverCost`. -/
def evalSingletonWorkloadProverCost
    (workloads : Array Workload) (chipIdx : Nat)
    (shape : Shape) (effNodes estSlots vecLanes : Nat)
    (logBlowup extDeg aggrCircOps aggrColOps aggrStaticOps : Nat)
    (quotNodeScaleMilli quotSlotWarn quotSlotSpill quotWarnMulPct quotSpillMulPct quotQ4MulPct : Nat)
    (fftWeightMilli aggrWeightMilli quotWeightMilli : Nat) : Nat := Id.run do
  let (main, aux, quot) := shape
  let aggrAct := aggrCostActive main aux quot extDeg aggrCircOps aggrColOps
  let effLanes := max 1 vecLanes
  let mut total : Nat := 0
  for w in workloads do
    let sparse := w.chipShards[chipIdx]!
    let mut fft : Nat := 0
    let mut sumHeight : Nat := 0
    let mut activeShards : Nat := 0
    for (_, r) in sparse do
      if r > 0 then
        activeShards := activeShards + 1
        let physRows := if effLanes ≤ 1 then r else ceilDiv r effLanes
        let h := padded physRows
        sumHeight := sumHeight + h
        fft := fft + fftCost main aux quot h logBlowup extDeg
    let aggr := w.numShards * aggrStaticOps + activeShards * aggrAct
    let quotOps := quotientCostActive sumHeight effNodes estSlots quot
      quotNodeScaleMilli quotSlotWarn quotSlotSpill quotWarnMulPct quotSpillMulPct quotQ4MulPct
    total := total + fftWeightMilli * fft + aggrWeightMilli * aggr + quotWeightMilli * quotOps
  return total

/-- Aggregation- and quotient-priced horizontal vectorization lane selector over actual
workload shard heights: compares `K = 1` against every valid `K ∈ candidateLanesForMax`
using the exact combined prover objective (`fftW * fft + aggrW * aggr + quotW * quot`),
rejecting any `K` whose extra opened columns in `AGGR-1` outweigh its leaf FFT saving. -/
def selectSingletonVecPriced (c : Chip) (chipIdx : Nat) (isEntry : Bool)
    (baseShape : Shape) (workloads : Array Workload) (totalRows : Nat)
    (vecMaxLanes vecMaxWidth vecMaxTotalWidth vecMaxSlots vecMinRows : Nat)
    (vecSlotMode quotSlotMode : QuotSlotMode) (slotsPerLookup : Nat)
    (logBlowup extDeg maxLookupGroup friOpWeight numQueries : Nat)
    (aggrCircOps aggrColOps aggrStaticOps : Nat)
    (quotNodeScaleMilli quotSlotWarn quotSlotSpill quotWarnMulPct quotSpillMulPct quotQ4MulPct : Nat)
    (fftWeightMilli aggrWeightMilli quotWeightMilli : Nat) : SingletonVecInfo := Id.run do
  let candidates := candidateLanesForMax vecMaxLanes
  let (w1, s2_1, q1) := baseShape
  if candidates.isEmpty || isEntry || w1 == 0 || w1 > vecMaxWidth || totalRows == 0 then
    return { lanes := 1, shape := baseShape }
  if vecMinRows > 0 && totalRows < vecMinRows then
    return { lanes := 1, shape := baseShape }
  let numLk := max 1 c.lookups.size
  let (ungrLookups, ungrDeg) :=
    inferUngroupedLookups c w1 s2_1 q1 logBlowup extDeg maxLookupGroup friOpWeight numQueries
  let slots1 := estimateQuotientSlots quotSlotMode w1 c.nodes c.zeros c.lookups.size 1
    c.slotCount c.streamedSlotCount slotsPerLookup
  let baseCost := evalSingletonWorkloadProverCost workloads chipIdx baseShape c.nodes slots1 1
    logBlowup extDeg aggrCircOps aggrColOps aggrStaticOps
    quotNodeScaleMilli quotSlotWarn quotSlotSpill quotWarnMulPct quotSpillMulPct quotQ4MulPct
    fftWeightMilli aggrWeightMilli quotWeightMilli
  let mut bestLanes := 1
  let mut bestShape := baseShape
  let mut bestCost := baseCost
  for k in candidates do
    let vecMain := k * w1
    let vecNodes := k * c.nodes
    let vecZeros := k * c.zeros
    let vecLookups := k * numLk
    if vecMain ≤ vecMaxTotalWidth && vecMain < 65536 &&
        vecNodes < 65536 && vecZeros < 65536 && vecLookups < 65536 then
      let repLk := replicateLookups k ungrLookups
      let shapeK := shapeFromSummary vecMain repLk ungrDeg logBlowup extDeg maxLookupGroup
        friOpWeight numQueries
      let (_, _, qK) := shapeK
      let qOk := decide (qK ≤ max q1 2)
      let vecSlotsK := estimateQuotientSlots vecSlotMode vecMain vecNodes vecZeros
        vecLookups 1 0 0 slotsPerLookup
      let slotOk := decide (vecSlotsK ≤ vecMaxSlots)
      if qOk && slotOk then
        let quotSlotsK := estimateQuotientSlots quotSlotMode vecMain vecNodes vecZeros
          vecLookups 1 0 0 slotsPerLookup
        let costK := evalSingletonWorkloadProverCost workloads chipIdx shapeK vecNodes quotSlotsK k
          logBlowup extDeg aggrCircOps aggrColOps aggrStaticOps
          quotNodeScaleMilli quotSlotWarn quotSlotSpill quotWarnMulPct quotSpillMulPct quotQ4MulPct
          fftWeightMilli aggrWeightMilli quotWeightMilli
        if costK < bestCost then
          bestLanes := k
          bestShape := shapeK
          bestCost := costK
  return { lanes := bestLanes, shape := bestShape }

/-- Mutable state of one group slot during search. `sumNodes`/`sumZeros` store
raw unvectorized sums across members so incremental merge evaluations remain
exact; use `effNodes`/`effZeros` for post-vectorization circuit sizes. -/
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
  maxPinnedSlots : Nat := 0
  maxStreamedSlots : Nat := 0
  estSlots : Nat := 0
  vecLanes : Nat := 1
  shape : Shape := (0, 0, 1)
  /-- Dense summed raw rows per `(workload, shard)` when `totalRows > 0`. -/
  shardRows : Array (Array Nat) := #[]
  totalRows : Nat := 0
  /-- `#[main, 1, cells_0, fft_0, aggr_0, quot_0, ...]` -/
  cost : Array Int := #[]
  deriving Inhabited

def GroupState.effNodes (g : GroupState) : Nat := max 1 g.vecLanes * g.sumNodes

def GroupState.effZeros (g : GroupState) : Nat := max 1 g.vecLanes * g.sumZeros

structure Context where
  chips : Array Chip
  isEntry : Array Bool
  isPinned : Array Bool
  singletonShapes : Array Shape
  singletonVec : Array SingletonVecInfo
  workloads : Array Workload
  chipTotalRows : Array Nat
  logBlowup : Nat
  extensionDegree : Nat
  maxLookupGroup : Nat
  friOpWeight : Nat := 0
  numQueries : Nat := defaultNumQueries
  maxMembers : Nat
  maxColdMembers : Nat
  maxGroupNodes : Nat
  maxGroupZeros : Nat
  aggrCircOps : Nat
  aggrColOps : Nat
  aggrStaticOps : Nat
  quotSlotMode : QuotSlotMode
  quotNodeScaleMilli : Nat
  quotSlotsPerLookup : Nat
  quotSlotWarn : Nat
  quotSlotSpill : Nat
  quotWarnMulPct : Nat
  quotSpillMulPct : Nat
  quotQ4MulPct : Nat
  maxHotGroupSlots : Nat
  vecMaxLanes : Nat := 1
  coldMaxWidthPct : Nat
  coldMaxWidthPad : Nat
  activeMaxSpanPct : Nat
  activeMaxSpanPad : Nat

def emptyCost (numWorkloads : Nat) : Array Int :=
  Array.replicate (2 + 4 * numWorkloads) 0

def addAll (a b : Array Int) : Array Int :=
  (a.zip b).map fun (x, y) => x + y

def subAll (a b : Array Int) : Array Int :=
  (a.zip b).map fun (x, y) => x - y

def Context.groupShapeAndLookups (ctx : Context)
    (width3 : Nat) (slots3 : Array (Nat × Nat)) (deg3 : Nat)
    (width5 : Nat) (slots5 : Array (Nat × Nat)) (deg5 : Nat) : Shape × Nat :=
  if deg3 > 3 then
    (shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
        ctx.friOpWeight ctx.numQueries,
     slots5.size)
  else
    let baseFft :=
      shapeFromSummary width3 slots3 deg3 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
    let useCap5 :=
      if baseFft.2.2 ≥ 4 && width5 < width3 then
        let relaxedFft :=
          shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
        relaxedFft.2.2 ≤ baseFft.2.2
      else false
    if useCap5 then
      (shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
          ctx.friOpWeight ctx.numQueries,
       slots5.size)
    else if ctx.friOpWeight == 0 then
      (baseFft, slots3.size)
    else
      (shapeFromSummary width3 slots3 deg3 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
          ctx.friOpWeight ctx.numQueries,
       slots3.size)

def Context.evalQuotientSlots (ctx : Context)
    (main sumNodes sumZeros numLookups numMembers
      maxPinnedSlots maxStreamedSlots : Nat) : Nat :=
  estimateQuotientSlots ctx.quotSlotMode main sumNodes sumZeros numLookups numMembers
    maxPinnedSlots maxStreamedSlots ctx.quotSlotsPerLookup

def Context.evalQuotientCost (ctx : Context)
    (sumHeight sumNodes estSlots quotient : Nat) : Nat :=
  quotientCostActive sumHeight sumNodes estSlots quotient
    ctx.quotNodeScaleMilli ctx.quotSlotWarn ctx.quotSlotSpill
    ctx.quotWarnMulPct ctx.quotSpillMulPct ctx.quotQ4MulPct

def Context.evalRowsCost (ctx : Context) (shape : Shape) (sumNodes estSlots : Nat)
    (shardRows : Array (Array Nat)) (totalRows : Nat) (vecLanes : Nat := 1) : Array Int := Id.run do
  let (main, aux, quot) := shape
  let aggrAct := aggrCostActive main aux quot ctx.extensionDegree ctx.aggrCircOps ctx.aggrColOps
  let mut values : Array Int := Array.emptyWithCapacity (2 + 4 * ctx.workloads.size)
  values := values.push (main : Int) |>.push (1 : Int)
  if totalRows == 0 then
    for w in ctx.workloads do
      let staticAggr := w.numShards * ctx.aggrStaticOps
      values := values.push 0 |>.push 0 |>.push (staticAggr : Int) |>.push 0
    return values
  let effLanes := max 1 vecLanes
  let effNodes := effLanes * sumNodes
  for wIdx in [:ctx.workloads.size] do
    let w := ctx.workloads[wIdx]!
    let rows := shardRows[wIdx]!
    let mut cells : Nat := 0
    let mut fft : Nat := 0
    let mut sumHeight : Nat := 0
    let mut activeShards : Nat := 0
    for r in rows do
      if r > 0 then
        activeShards := activeShards + 1
        let physRows := if effLanes ≤ 1 then r else ceilDiv r effLanes
        let h := padded physRows
        sumHeight := sumHeight + h
        cells := cells + h * main
        fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    let aggr := w.numShards * ctx.aggrStaticOps + activeShards * aggrAct
    let quotOps := ctx.evalQuotientCost sumHeight effNodes estSlots quot
    values := values.push (cells : Int) |>.push (fft : Int) |>.push (aggr : Int) |>.push (quotOps : Int)
  return values

/-- Build one group state using measured ungrouped `singletonShapes` (or
post-vectorization `singletonVec` when `--vec-max-lanes >= 2`) for singletons
(`members.size == 1`) and the `retune` + `C7a` + `C7b` shape model for
multi-member groups (`members.size ≥ 2`). -/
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
  let mut maxPinnedSlots := 0
  let mut maxStreamedSlots := 0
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
    maxPinnedSlots := max maxPinnedSlots c.slotCount
    maxStreamedSlots := max maxStreamedSlots c.streamedSlotCount
    totalRows := totalRows + ctx.chipTotalRows[m]!
  let (vecLanes, shape, numLookups) :=
    if members.size == 1 then
      let m0 := members[0]!
      let sv := ctx.singletonVec[m0]!
      let k := max 1 sv.lanes
      let lk := if k ≥ 2 then k * max 1 firstChip.lookups.size else firstChip.lookups.size
      (k, sv.shape, lk)
    else
      let width3 := 1 + sumPrivLifted + maxShared
      let width5 := 1 + sumPrivLifted5 + maxShared5
      let (sh, lk) := ctx.groupShapeAndLookups width3 lookupSlots maxConstraintDeg
        width5 lookupSlots5 maxConstraintDeg5
      (1, sh, lk)
  let estSlots :=
    if members.size == 1 && vecLanes ≥ 2 then
      ctx.evalQuotientSlots shape.1 (vecLanes * sumNodes) (vecLanes * sumZeros) numLookups
        1 0 0
    else
      ctx.evalQuotientSlots shape.1 sumNodes sumZeros numLookups
        members.size maxPinnedSlots maxStreamedSlots
  let mut shardRows : Array (Array Nat) := #[]
  if totalRows > 0 then
    shardRows := Array.emptyWithCapacity ctx.workloads.size
    for w in ctx.workloads do
      let mut arr := Array.replicate w.numShards 0
      for m in members do
        for (s, r) in w.chipShards[m]! do
          arr := arr.modify s (· + r)
      shardRows := shardRows.push arr
  let cost := ctx.evalRowsCost shape sumNodes estSlots shardRows totalRows vecLanes
  return {
    alive := true, members, hasPinned, gpuEligible,
    sumPrivLifted, maxShared, maxConstraintDeg, lookupSlots,
    sumPrivLifted5, maxShared5, maxConstraintDeg5, lookupSlots5,
    minMemberCols, maxMemberCols, minMemberLookups, maxMemberLookups,
    sumNodes, sumZeros, maxPinnedSlots, maxStreamedSlots, estSlots, vecLanes, shape,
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
returning `(cost, estSlots)` without member re-scans and skipping the shard loop
when both are cold. -/
def Context.evalAddMemberCostSlots (ctx : Context) (g : GroupState) (m : Nat) :
    Array Int × Nat := Id.run do
  let c := ctx.chips[m]!
  let deg3 := max g.maxConstraintDeg c.constraintDegree
  let width5 := 1 + g.sumPrivLifted5 + c.privLifted5 + max g.maxShared5 c.shared5
  let (shape, numLookups) :=
    if deg3 > 3 then
      let slots5 := mergeLookupSlots g.lookupSlots5 c.lookups5
      let deg5 := max g.maxConstraintDeg5 c.constraintDeg5
      (shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
          ctx.friOpWeight ctx.numQueries,
       slots5.size)
    else
      let width3 := 1 + g.sumPrivLifted + c.privLifted3 + max g.maxShared c.shared
      let slots3 := mergeLookupSlots g.lookupSlots c.lookups
      let baseFft :=
        shapeFromSummary width3 slots3 deg3 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
      if baseFft.2.2 ≥ 4 && width5 < width3 then
        let slots5 := mergeLookupSlots g.lookupSlots5 c.lookups5
        let deg5 := max g.maxConstraintDeg5 c.constraintDeg5
        let relaxedFft :=
          shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
        if relaxedFft.2.2 ≤ baseFft.2.2 then
          (if ctx.friOpWeight == 0 then relaxedFft
           else shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree
             ctx.maxLookupGroup ctx.friOpWeight ctx.numQueries,
           slots5.size)
        else
          (if ctx.friOpWeight == 0 then baseFft
           else shapeFromSummary width3 slots3 deg3 ctx.logBlowup ctx.extensionDegree
             ctx.maxLookupGroup ctx.friOpWeight ctx.numQueries,
           slots3.size)
      else
        (if ctx.friOpWeight == 0 then baseFft
         else shapeFromSummary width3 slots3 deg3 ctx.logBlowup ctx.extensionDegree
           ctx.maxLookupGroup ctx.friOpWeight ctx.numQueries,
         slots3.size)
  let (main, aux, quot) := shape
  let sumNodes := g.sumNodes + c.nodes
  let sumZeros := g.sumZeros + c.zeros
  let numMembers := g.members.size + 1
  let maxPinnedSlots := max g.maxPinnedSlots c.slotCount
  let maxStreamedSlots := max g.maxStreamedSlots c.streamedSlotCount
  let estSlots := ctx.evalQuotientSlots main sumNodes sumZeros numLookups
    numMembers maxPinnedSlots maxStreamedSlots
  let aggrAct := aggrCostActive main aux quot ctx.extensionDegree ctx.aggrCircOps ctx.aggrColOps
  let mRows := ctx.chipTotalRows[m]!
  let mut values : Array Int := Array.emptyWithCapacity (2 + 4 * ctx.workloads.size)
  values := values.push (main : Int) |>.push (1 : Int)
  if g.totalRows == 0 && mRows == 0 then
    for w in ctx.workloads do
      let staticAggr := w.numShards * ctx.aggrStaticOps
      values := values.push 0 |>.push 0 |>.push (staticAggr : Int) |>.push 0
    return (values, estSlots)
  for wIdx in [:ctx.workloads.size] do
    let w := ctx.workloads[wIdx]!
    let sparseM := w.chipShards[m]!
    let mut cells : Nat := 0
    let mut fft : Nat := 0
    let mut sumHeight : Nat := 0
    let mut activeShards : Nat := 0
    if g.totalRows == 0 then
      for (_, r) in sparseM do
        if r > 0 then
          activeShards := activeShards + 1
          let h := padded r
          sumHeight := sumHeight + h
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    else if mRows == 0 then
      let gRows := g.shardRows[wIdx]!
      for r in gRows do
        if r > 0 then
          activeShards := activeShards + 1
          let h := padded r
          sumHeight := sumHeight + h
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
          sumHeight := sumHeight + h
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    let aggr := w.numShards * ctx.aggrStaticOps + activeShards * aggrAct
    let quotOps := ctx.evalQuotientCost sumHeight sumNodes estSlots quot
    values := values.push (cells : Int) |>.push (fft : Int) |>.push (aggr : Int) |>.push (quotOps : Int)
  return (values, estSlots)

def Context.evalAddMemberCost (ctx : Context) (g : GroupState) (m : Nat) : Array Int :=
  (ctx.evalAddMemberCostSlots g m).1

/-- Fast exact evaluation of merging two existing non-empty groups `a` and `b`,
returning `(cost, estSlots)`. -/
def Context.evalMergeGroupsCostSlots (ctx : Context) (a b : GroupState) :
    Array Int × Nat := Id.run do
  let deg3 := max a.maxConstraintDeg b.maxConstraintDeg
  let width5 := 1 + a.sumPrivLifted5 + b.sumPrivLifted5 + max a.maxShared5 b.maxShared5
  let (shape, numLookups) :=
    if deg3 > 3 then
      let slots5 := mergeLookupSlots a.lookupSlots5 b.lookupSlots5
      let deg5 := max a.maxConstraintDeg5 b.maxConstraintDeg5
      (shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
          ctx.friOpWeight ctx.numQueries,
       slots5.size)
    else
      let width3 := 1 + a.sumPrivLifted + b.sumPrivLifted + max a.maxShared b.maxShared
      let slots3 := mergeLookupSlots a.lookupSlots b.lookupSlots
      let baseFft :=
        shapeFromSummary width3 slots3 deg3 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
      if baseFft.2.2 ≥ 4 && width5 < width3 then
        let slots5 := mergeLookupSlots a.lookupSlots5 b.lookupSlots5
        let deg5 := max a.maxConstraintDeg5 b.maxConstraintDeg5
        let relaxedFft :=
          shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree ctx.maxLookupGroup
        if relaxedFft.2.2 ≤ baseFft.2.2 then
          (if ctx.friOpWeight == 0 then relaxedFft
           else shapeFromSummary width5 slots5 deg5 ctx.logBlowup ctx.extensionDegree
             ctx.maxLookupGroup ctx.friOpWeight ctx.numQueries,
           slots5.size)
        else
          (if ctx.friOpWeight == 0 then baseFft
           else shapeFromSummary width3 slots3 deg3 ctx.logBlowup ctx.extensionDegree
             ctx.maxLookupGroup ctx.friOpWeight ctx.numQueries,
           slots3.size)
      else
        (if ctx.friOpWeight == 0 then baseFft
         else shapeFromSummary width3 slots3 deg3 ctx.logBlowup ctx.extensionDegree
           ctx.maxLookupGroup ctx.friOpWeight ctx.numQueries,
         slots3.size)
  let (main, aux, quot) := shape
  let sumNodes := a.sumNodes + b.sumNodes
  let sumZeros := a.sumZeros + b.sumZeros
  let numMembers := a.members.size + b.members.size
  let maxPinnedSlots := max a.maxPinnedSlots b.maxPinnedSlots
  let maxStreamedSlots := max a.maxStreamedSlots b.maxStreamedSlots
  let estSlots := ctx.evalQuotientSlots main sumNodes sumZeros numLookups
    numMembers maxPinnedSlots maxStreamedSlots
  let aggrAct := aggrCostActive main aux quot ctx.extensionDegree ctx.aggrCircOps ctx.aggrColOps
  let mut values : Array Int := Array.emptyWithCapacity (2 + 4 * ctx.workloads.size)
  values := values.push (main : Int) |>.push (1 : Int)
  if a.totalRows == 0 && b.totalRows == 0 then
    for w in ctx.workloads do
      let staticAggr := w.numShards * ctx.aggrStaticOps
      values := values.push 0 |>.push 0 |>.push (staticAggr : Int) |>.push 0
    return (values, estSlots)
  for wIdx in [:ctx.workloads.size] do
    let w := ctx.workloads[wIdx]!
    let mut cells : Nat := 0
    let mut fft : Nat := 0
    let mut sumHeight : Nat := 0
    let mut activeShards : Nat := 0
    if a.totalRows == 0 then
      for r in b.shardRows[wIdx]! do
        if r > 0 then
          activeShards := activeShards + 1
          let h := padded r
          sumHeight := sumHeight + h
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    else if b.totalRows == 0 then
      for r in a.shardRows[wIdx]! do
        if r > 0 then
          activeShards := activeShards + 1
          let h := padded r
          sumHeight := sumHeight + h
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
          sumHeight := sumHeight + h
          cells := cells + h * main
          fft := fft + fftCost main aux quot h ctx.logBlowup ctx.extensionDegree
    let aggr := w.numShards * ctx.aggrStaticOps + activeShards * aggrAct
    let quotOps := ctx.evalQuotientCost sumHeight sumNodes estSlots quot
    values := values.push (cells : Int) |>.push (fft : Int) |>.push (aggr : Int) |>.push (quotOps : Int)
  return (values, estSlots)

def Context.evalMergeGroupsCost (ctx : Context) (a b : GroupState) : Array Int :=
  (ctx.evalMergeGroupsCostSlots a b).1

def totalCost (groups : Array GroupState) (numWorkloads : Nat) : Array Int := Id.run do
  let mut sum := emptyCost numWorkloads
  for g in groups do
    if g.alive then
      sum := addAll sum g.cost
  return sum

def score (weights : Array Float) (delta : Array Int) : Float :=
  (delta.zip weights).foldl (fun acc (d, w) => acc + Float.ofInt d * w) 0

/-- Enforce both per-workload leaf-FFT slack (`fftSlackBps` basis points) and
non-increasing combined prover budget (`fftW * fft + aggrW * aggr + quotW * quot`). -/
def fits (fftBudgetOnly : Bool)
    (fftSlackBps fftWeightMilli aggrWeightMilli quotWeightMilli : Nat)
    (budget current delta : Array Int) : Bool := Id.run do
  let numWorkloads := (current.size - 2) / 4
  let slack : Int := fftSlackBps
  let fftW : Int := fftWeightMilli
  let aggrW : Int := aggrWeightMilli
  let quotW : Int := quotWeightMilli
  for k in [:numWorkloads] do
    let ci := 2 + 4 * k
    let fi := 3 + 4 * k
    let ai := 4 + 4 * k
    let qi := 5 + 4 * k
    let newCells := current[ci]! + delta[ci]!
    let newFft := current[fi]! + delta[fi]!
    let newAggr := current[ai]! + delta[ai]!
    let newQuot := current[qi]! + delta[qi]!
    let maxFft := budget[fi]! + (budget[fi]! * slack) / 10000
    if newFft > maxFft then
      return false
    let newCombined := fftW * newFft + aggrW * newAggr + quotW * newQuot
    let budgetCombined := fftW * budget[fi]! + aggrW * budget[ai]! + quotW * budget[qi]!
    if newCombined > budgetCombined then
      return false
    if !fftBudgetOnly then
      let maxCells := budget[ci]! + (budget[ci]! * slack) / 10000
      if newCells > maxCells then
        return false
  return true

#guard fits false 0 1000 0 0 #[0, 0, 100, 1000, 500, 200] #[0, 0, 100, 1000, 500, 200] #[0, 0, 1, -10, 0, 0] == false
#guard fits true 0 1000 0 0 #[0, 0, 100, 1000, 500, 200] #[0, 0, 100, 1000, 500, 200] #[0, 0, 1, -10, 0, 0] == true
#guard fits true 0 1000 0 0 #[0, 0, 100, 1000, 500, 200] #[0, 0, 100, 1000, 500, 200] #[0, 0, -50, 1, 0, 0] == false
#guard fits true 100 1000 1000 0 #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 10, 500, -10000, 999999] == true
#guard fits true 100 1000 1000 0 #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 10, 1500, -10000, 0] == false
#guard fits true 100 1000 1000 0 #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 10, 500, -100, 0] == false
#guard fits true 100 1000 1000 1000 #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 10, 500, -10000, 5000] == true
#guard fits true 100 1000 1000 1000 #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 10, 500, -10000, 15000] == false
#guard fits true 100 1000 1000 1000 #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 100, 100000, 50000, 40000] #[0, 0, 10, 500, 10000, -20000] == true

def totalFftOps (cost : Array Int) (numWorkloads : Nat) : Int := Id.run do
  let mut acc : Int := 0
  for k in [:numWorkloads] do
    acc := acc + cost[3 + 4 * k]!
  return acc

def totalAggrOps (cost : Array Int) (numWorkloads : Nat) : Int := Id.run do
  let mut acc : Int := 0
  for k in [:numWorkloads] do
    acc := acc + cost[4 + 4 * k]!
  return acc

def totalQuotOps (cost : Array Int) (numWorkloads : Nat) : Int := Id.run do
  let mut acc : Int := 0
  for k in [:numWorkloads] do
    acc := acc + cost[5 + 4 * k]!
  return acc

def maxGroupStats (groups : Array GroupState) : Nat × Nat × Nat :=
  groups.foldl (fun (mn, mz, mm) g =>
    if g.alive then (max mn g.effNodes, max mz g.effZeros, max mm g.members.size)
    else (mn, mz, mm)) (0, 0, 0)

/-- Vectorized-singleton histogram across alive groups:
`(vecTotal, k16, k8, k4, k2)`. -/
def vecGroupStats (groups : Array GroupState) : Nat × Nat × Nat × Nat × Nat :=
  groups.foldl (fun (tot, k16, k8, k4, k2) g =>
    if !g.alive || g.vecLanes < 2 then (tot, k16, k8, k4, k2)
    else
      (tot + 1,
       k16 + (if g.vecLanes == 16 then 1 else 0),
       k8 + (if g.vecLanes == 8 then 1 else 0),
       k4 + (if g.vecLanes == 4 then 1 else 0),
       k2 + (if g.vecLanes == 2 then 1 else 0))) (0, 0, 0, 0, 0)

/-- Quotient-cliff summary across alive groups:
`(maxSlotsAll, maxHotSlots, hot1WarpCount, hotSpillCount, hotQ4Count)`. -/
def quotGroupStats (groups : Array GroupState) (slotWarn slotSpill : Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  groups.foldl (fun (msAll, msHot, nWarn, nSpill, nQ4) g =>
    if !g.alive then (msAll, msHot, nWarn, nSpill, nQ4)
    else
      let msAll' := max msAll g.estSlots
      if g.totalRows == 0 then (msAll', msHot, nWarn, nSpill, nQ4)
      else
        let isSpill := slotSpill > 0 && g.estSlots > slotSpill
        let isWarn := !isSpill && slotWarn > 0 && g.estSlots > slotWarn
        let isQ4 := g.shape.2.2 ≥ 4
        (msAll', max msHot g.estSlots,
         nWarn + (if isWarn then 1 else 0),
         nSpill + (if isSpill then 1 else 0),
         nQ4 + (if isQ4 then 1 else 0))) (0, 0, 0, 0, 0)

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
  lookupGroupPolicy : LookupGroupPolicy := .fftDominance
  numQueries : Nat := defaultNumQueries
  rowScale : Nat := 1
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
  aggrCircOps : Nat := 6000000
  aggrColOps : Nat := 800000
  aggrStaticOps : Nat := 20000
  quotWeightMilli : Nat := 0
  quotSlotMode : QuotSlotMode := .pinned
  quotNodeScaleMilli : Nat := 2000
  quotSlotsPerLookup : Nat := 4
  quotSlotWarn : Nat := 195
  quotSlotSpill : Nat := 440
  quotWarnMulPct : Nat := 300
  quotSpillMulPct : Nat := 800
  quotQ4MulPct : Nat := 125
  maxHotGroupSlots : Nat := 0
  vecMaxLanes : Nat := 1
  vecMaxWidth : Nat := 30
  vecMaxTotalWidth : Nat := 256
  vecMaxSlots : Nat := 194
  vecMinRows : Nat := 0
  vecSlotMode : Option QuotSlotMode := none
  vecPriceAggr : Bool := true
  vecOut : Option System.FilePath := none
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
    (o.aggrWeightMilli : Int) * totalAggrOps cost numWorkloads +
    (o.quotWeightMilli : Int) * totalQuotOps cost numWorkloads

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
  | "--lookup-group-policy" :: mode :: rest, o => match LookupGroupPolicy.parse? mode with
    | some p => parseArgs rest { o with lookupGroupPolicy := p }
    | none => .error "--lookup-group-policy expects fft or fri"
  | "--num-queries" :: n :: rest, o => match n.toNat? with
    | some n => if n > 0 then parseArgs rest { o with numQueries := n }
      else .error "--num-queries must be positive"
    | none => .error "--num-queries expects a number"
  | "--row-scale" :: n :: rest, o => match n.toNat? with
    | some n => if n > 0 then parseArgs rest { o with rowScale := n }
      else .error "--row-scale must be positive"
    | none => .error "--row-scale expects a number"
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
  | "--quot-weight-milli" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with quotWeightMilli := n }
    | none => .error "--quot-weight-milli expects a number"
  | "--quot-slot-mode" :: mode :: rest, o => match QuotSlotMode.parse? mode with
    | some m => parseArgs rest { o with quotSlotMode := m }
    | none => .error "--quot-slot-mode expects pinned, streamed-zeros, or streamed"
  | "--quot-node-scale-milli" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with quotNodeScaleMilli := n }
    | none => .error "--quot-node-scale-milli expects a number"
  | "--quot-slots-per-lookup" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with quotSlotsPerLookup := n }
    | none => .error "--quot-slots-per-lookup expects a number"
  | "--quot-slot-warn" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with quotSlotWarn := n }
    | none => .error "--quot-slot-warn expects a number"
  | "--quot-slot-spill" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with quotSlotSpill := n }
    | none => .error "--quot-slot-spill expects a number"
  | "--quot-warn-mul-pct" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with quotWarnMulPct := n }
    | none => .error "--quot-warn-mul-pct expects a number"
  | "--quot-spill-mul-pct" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with quotSpillMulPct := n }
    | none => .error "--quot-spill-mul-pct expects a number"
  | "--quot-q4-mul-pct" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with quotQ4MulPct := n }
    | none => .error "--quot-q4-mul-pct expects a number"
  | "--max-hot-group-slots" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with maxHotGroupSlots := n }
    | none => .error "--max-hot-group-slots expects a number"
  | "--vec-max-lanes" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with vecMaxLanes := n }
    | none => .error "--vec-max-lanes expects a number"
  | "--vec-max-width" :: n :: rest, o => match n.toNat? with
    | some n => if n ≥ 3 then parseArgs rest { o with vecMaxWidth := n }
      else .error "--vec-max-width must be >= 3"
    | none => .error "--vec-max-width expects a number"
  | "--vec-max-total-width" :: n :: rest, o => match n.toNat? with
    | some n => if n ≥ 8 then parseArgs rest { o with vecMaxTotalWidth := n }
      else .error "--vec-max-total-width must be >= 8"
    | none => .error "--vec-max-total-width expects a number"
  | "--vec-max-slots" :: n :: rest, o => match n.toNat? with
    | some n => if n > 0 then parseArgs rest { o with vecMaxSlots := n }
      else .error "--vec-max-slots must be positive"
    | none => .error "--vec-max-slots expects a number"
  | "--vec-min-rows" :: n :: rest, o => match n.toNat? with
    | some n => parseArgs rest { o with vecMinRows := n }
    | none => .error "--vec-min-rows expects a number"
  | "--vec-slot-mode" :: mode :: rest, o => match QuotSlotMode.parse? mode with
    | some m => parseArgs rest { o with vecSlotMode := some m }
    | none => .error "--vec-slot-mode expects pinned, streamed-zeros, or streamed"
  | "--vec-no-aggr-price" :: rest, o => parseArgs rest { o with vecPriceAggr := false }
  | "--vec-out" :: path :: rest, o => parseArgs rest { o with vecOut := some (System.FilePath.mk path) }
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
  let quotW := o.quotWeightMilli.toFloat / 1000.0
  let mut weights : Array Float :=
    #[colW / (Float.ofInt (max 1 ref[0]!)), circW / (Float.ofInt (max 1 ref[1]!))]
  for k in [:numWorkloads] do
    let refCells := max 1 ref[2 + 4 * k]!
    let refProver := max 1 (
      ref[3 + 4 * k]! +
      (if o.aggrWeightMilli == 0 then 0 else ref[4 + 4 * k]!) +
      (if o.quotWeightMilli == 0 then 0 else ref[5 + 4 * k]!))
    weights := weights
      |>.push (cellW / n / Float.ofInt refCells)
      |>.push (fftW / n / Float.ofInt refProver)
      |>.push (aggrW / n / Float.ofInt refProver)
      |>.push (quotW / n / Float.ofInt refProver)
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
            o.quotWeightMilli initial current delta then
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
      let (combCost, combSlots) := ctx.evalAddMemberCostSlots dst member
      if ctx.maxHotGroupSlots > 0 && dst.totalRows + mRows > 0 &&
          combSlots > ctx.maxHotGroupSlots then
        continue
      let delta := addAll baseDelta (subAll combCost dst.cost)
      let gain := score weights delta
      if gain < bestGain &&
          fits o.fftBudgetOnly o.fftSlackBps o.fftWeightMilli o.aggrWeightMilli
            o.quotWeightMilli initial current delta then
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
      let (combCost, combSlots) := ctx.evalMergeGroupsCostSlots src dst
      if ctx.maxHotGroupSlots > 0 && src.totalRows + dst.totalRows > 0 &&
          combSlots > ctx.maxHotGroupSlots then
        continue
      let delta := subAll combCost (addAll src.cost dst.cost)
      let gain := score weights delta
      if gain < bestGain &&
          fits o.fftBudgetOnly o.fftSlackBps o.fftWeightMilli o.aggrWeightMilli
            o.quotWeightMilli initial current delta then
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

  -- Phase B2: when horizontal vectorization is enabled, test jointly splitting out
  -- all active vectorizable members (`vecLanes ≥ 2` and `totalRows > 0`) from a
  -- multi-member group to escape power-of-two height / co-vectorization local minima.
  if ctx.vecMaxLanes ≥ 2 then
    let numSlotsVec := groups.size
    for srcGid in [:numSlotsVec] do
      let src := groups[srcGid]!
      if !src.alive || src.hasPinned || src.members.size < 2 || src.totalRows == 0 then
        continue
      let vecMembers := src.members.filter fun m =>
        decide (ctx.singletonVec[m]!.lanes ≥ 2) && decide (ctx.chipTotalRows[m]! > 0)
      if vecMembers.size < 2 then continue
      let restMembers := src.members.filter fun m =>
        !(decide (ctx.singletonVec[m]!.lanes ≥ 2) && decide (ctx.chipTotalRows[m]! > 0))
      let remState := ctx.buildGroup restMembers
      let mut splitCost := remState.cost
      for m in vecMembers do
        splitCost := addAll splitCost singletonCache[m]!
      let delta := subAll splitCost src.cost
      let gain := score weights delta
      if gain < -1e-10 &&
          fits o.fftBudgetOnly o.fftSlackBps o.fftWeightMilli o.aggrWeightMilli
            o.quotWeightMilli initial current delta then
        if restMembers.isEmpty then
          groups := groups.set! srcGid { alive := false }
          aliveCount := aliveCount - 1
        else
          groups := groups.set! srcGid remState
        for m in vecMembers do
          let newGid := groups.size
          groups := groups.push (ctx.buildGroup #[m])
          owner := owner.set! m newGid
          aliveCount := aliveCount + 1
        current := addAll current delta
        movesA := movesA + 1

  -- Phase C: targeted member swaps among top-K hottest groups by weighted FFT + quotient.
  if o.swapTopGroups ≥ 2 then
    let mut hotGids : Array (Nat × Int) := #[]
    for gid in [:groups.size] do
      let g := groups[gid]!
      if g.alive && !g.hasPinned && g.totalRows > 0 then
        let hotScore :=
          (o.fftWeightMilli : Int) * totalFftOps g.cost ctx.workloads.size +
          (o.quotWeightMilli : Int) * totalQuotOps g.cost ctx.workloads.size
        hotGids := hotGids.push (gid, hotScore)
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
            let (cost1, slots1) :=
              if rem1.alive then ctx.evalAddMemberCostSlots rem1 b
              else (singletonCache[b]!, 0)
            if rem1.alive && ctx.maxHotGroupSlots > 0 &&
                rem1.totalRows + bRows > 0 && slots1 > ctx.maxHotGroupSlots then
              continue
            let (cost2, slots2) :=
              if rem2.alive then ctx.evalAddMemberCostSlots rem2 a
              else (singletonCache[a]!, 0)
            if rem2.alive && ctx.maxHotGroupSlots > 0 &&
                rem2.totalRows + aRows > 0 && slots2 > ctx.maxHotGroupSlots then
              continue
            let delta := subAll (addAll cost1 cost2) pairBaseCost
            let gain := score weights delta
            if gain < bestGain &&
                fits o.fftBudgetOnly o.fftSlackBps o.fftWeightMilli o.aggrWeightMilli
                  o.quotWeightMilli initial current delta then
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
      let (_maxSlotsAll, maxHotSlots, hotWarn, hotSpill, hotQ4) :=
        quotGroupStats groups o.quotSlotWarn o.quotSlotSpill
      let (vecTot, v16, v8, v4, v2) := vecGroupStats groups
      let vecSuffix :=
        if o.vecMaxLanes ≥ 2 then
          s!", vec={vecTot}[K16={v16},K8={v8},K4={v4},K2={v2}]"
        else ""
      let fft0Init := initial[3]!
      let fft0Cur := current[3]!
      let aggr0Init := initial[4]!
      let aggr0Cur := current[4]!
      let quot0Init := initial[5]!
      let quot0Cur := current[5]!
      IO.println s!"[{label}] sweep {sweep}: {moves} moves ({movesA}A/{movesB}B/{movesC}C), \
        {aliveCount} function circuits, {current[0]!} columns, \
        maxNodes {maxNodes}/{o.maxGroupNodes}, maxMembers {maxMem}/{o.maxMembers}, \
        fft0 {fft0Cur / 2} vs {fft0Init / 2} bfly, \
        aggr0 {aggr0Cur / 2} vs {aggr0Init / 2} bfly, \
        quot0 {quot0Cur / 2} vs {quot0Init / 2} bfly, \
        hotSlots max={maxHotSlots} (1w={hotWarn}, glob={hotSpill}, q4={hotQ4}){vecSuffix}, \
        objective {score weights current}"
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
`emitC2Singles` is enabled, eligible non-vectorized (`vecLanes < 2`) 1-member
`C2` lookup-compaction singletons. -/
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
    else if emitC2Singles && g.members.size == 1 && g.vecLanes < 2 then
      let m := g.members[0]!
      if isC2SingleEligible chips isPinned m then
        out := out.push <|
          Json.arr #[toJson s!"{prefix_}_c2_{pad2 c2Idx}", toJson #[chips[m]!.name]]
        c2Idx := c2Idx + 1
  return (out, multiIdx, c2Idx)

/-- Emit JSON vectorization plan entries `[["chip", K], ...]` for all surviving
vectorized singletons (`members.size == 1 && vecLanes ≥ 2`), compatible with
`ixcc-aiur --vectorize-plan`. When `≥ 2` `ixvm_ptreq_fast` members remain
ungrouped singletons, excludes them from the emitted overlay because
`IxCCAiur.Driver.sanitizeGroupPlan` re-groups leftover `ptreq_fast` singletons
into `"ixvm_ptreq_fast"`. -/
def emitVecPlan (chips : Array Chip) (ordered : Array GroupState)
    (isPtreqFast : Array Bool := #[]) : Array Json := Id.run do
  let mut ungroupedPtreq := 0
  for g in ordered do
    if g.members.size == 1 && isPtreqFast[g.members[0]!]?.getD false then
      ungroupedPtreq := ungroupedPtreq + 1
  let excludePtreq := ungroupedPtreq ≥ 2
  let mut out : Array Json := #[]
  for g in ordered do
    if g.members.size == 1 && g.vecLanes ≥ 2 then
      let m := g.members[0]!
      if !excludePtreq || !(isPtreqFast[m]?.getD false) then
        out := out.push <| Json.arr #[toJson chips[m]!.name, toJson g.vecLanes]
  return out

private def loadShapesMap (j : Json) :
    IO (Std.HashMap String Shape × Std.HashMap String (Nat × Nat × Nat × Nat) × Option String) := do
  let mut shapes : Std.HashMap String Shape := {}
  let mut vkSizes : Std.HashMap String (Nat × Nat × Nat × Nat) := {}
  let policyOpt := (j.getObjValAs? String "lookup_group_policy").toOption
  for c in ← IO.ofExcept (j.getObjValAs? (Array Json) "circuits") do
    let name ← IO.ofExcept (c.getObjValAs? String "name")
    let stage1 ← IO.ofExcept (c.getObjValAs? Nat "stage1_width")
    let stage2 ← IO.ofExcept (c.getObjValAs? Nat "stage2_width")
    let quotient ← IO.ofExcept (c.getObjValAs? Nat "quotient_degree")
    shapes := shapes.insert name (stage1, stage2, quotient)
    let nodes := (c.getObjValAs? Nat "nodes").toOption.getD 0
    let zeros := (c.getObjValAs? Nat "zeros").toOption.getD 0
    let slotCount := (c.getObjValAs? Nat "slot_count").toOption.getD 0
    let streamedSlotCount := (c.getObjValAs? Nat "streamed_slot_count").toOption.getD 0
    if nodes > 0 || zeros > 0 || slotCount > 0 || streamedSlotCount > 0 then
      vkSizes := vkSizes.insert name (nodes, zeros, slotCount, streamedSlotCount)
  return (shapes, vkSizes, policyOpt)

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
  let mut vkSizeMap : Std.HashMap String (Nat × Nat × Nat × Nat) := {}
  let mut profileLookupPolicy : Option String := none

  -- Load legacy single-shard `--profile COUNTS SHAPES` workloads.
  for (countPath, shapePath) in o.profiles do
    let mut rows := Array.replicate chips.size 0
    for f in ← IO.ofExcept ((← readJson countPath).getObjValAs? (Array Json) "function_rows") do
      let i ← index (← IO.ofExcept (f.getObjValAs? String "chip"))
      let raw := (f.getObjValAs? Nat "rows").toOption.getD 0
      rows := rows.modify i (· + raw * o.rowScale)
    let sparse : Array (Array (Nat × Nat)) :=
      rows.map fun r => if r > 0 then #[(0, r)] else #[]
    workloads := workloads.push { numShards := 1, chipShards := sparse }
    profileLabels := profileLabels.push (toJson #[countPath.toString, shapePath.toString])
    if singletonMap.isEmpty then
      let (sm, vm, lp) ← loadShapesMap (← readJson shapePath)
      singletonMap := sm
      vkSizeMap := vm
      profileLookupPolicy := lp

  -- Load multi-shard `--shard-profile PROFILE.json` workloads.
  for spPath in o.shardProfiles do
    let pj ← readJson spPath
    if singletonMap.isEmpty then
      let (sm, vm, lp) ← loadShapesMap pj
      singletonMap := sm
      vkSizeMap := vm
      profileLookupPolicy := lp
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
        let r := pair[1]! * o.rowScale
        if r > 0 then
          if let some (some ci) := profToChip[pIdx]? then
            shardAcc := shardAcc.insert ci (shardAcc.getD ci 0 + r)
      for (ci, r) in shardAcc.toList do
        chipShards := chipShards.modify ci (·.push (sIdx, r))
    -- Ensure each chip's sparse shard list is sorted ascending by shard index.
    chipShards := chipShards.map fun arr => arr.qsort fun a b => a.1 < b.1
    workloads := workloads.push { numShards, chipShards }
    profileLabels := profileLabels.push (toJson #[spPath.toString, s!"{numShards}_shards"])

  -- Fill chip `nodes`/`zeros`/`slot_count` from profile `circuits` if absent in `metrics`.
  for i in [:chips.size] do
    let c := chips[i]!
    if let some (n, z, sc, ssc) := vkSizeMap[c.name]? then
      let nodes := if c.nodes == 0 then n else c.nodes
      let zeros := if c.zeros == 0 then z else c.zeros
      let slotCount := if c.slotCount == 0 then sc else c.slotCount
      let streamedSlotCount := if c.streamedSlotCount == 0 then ssc else c.streamedSlotCount
      chips := chips.set! i { c with nodes, zeros, slotCount, streamedSlotCount }

  let friWeight := o.lookupGroupPolicy.friOpWeight
  let profileAlreadyFri := profileLookupPolicy == some "fri"
  let mut singletonShapes : Array Shape := Array.emptyWithCapacity chips.size
  for c in chips do
    let some shape0 := singletonMap[c.name]?
      | throw (IO.userError s!"no singleton shape for {c.name}")
    let shape :=
      if friWeight > 0 && !profileAlreadyFri then
        let (w1, s2, q1) := shape0
        let (ul, ud) :=
          inferUngroupedLookups c w1 s2 q1 o.logBlowup o.extensionDegree o.maxLookupGroup
        shapeFromSummary w1 ul ud o.logBlowup o.extensionDegree o.maxLookupGroup
          friWeight o.numQueries
      else
        shape0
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

  let effectiveVecSlotMode := o.vecSlotMode.getD o.quotSlotMode
  let useAggrPricedVec :=
    o.vecPriceAggr && (o.aggrWeightMilli > 0 || o.quotWeightMilli > 0)
  let singletonVec : Array SingletonVecInfo :=
    (Array.range chips.size).map fun i =>
      if useAggrPricedVec then
        selectSingletonVecPriced chips[i]! i isEntry[i]! singletonShapes[i]! workloads
          chipTotalRows[i]! o.vecMaxLanes o.vecMaxWidth o.vecMaxTotalWidth o.vecMaxSlots
          o.vecMinRows effectiveVecSlotMode o.quotSlotMode o.quotSlotsPerLookup
          o.logBlowup o.extensionDegree o.maxLookupGroup friWeight o.numQueries
          o.aggrCircOps o.aggrColOps o.aggrStaticOps
          o.quotNodeScaleMilli o.quotSlotWarn o.quotSlotSpill
          o.quotWarnMulPct o.quotSpillMulPct o.quotQ4MulPct
          o.fftWeightMilli o.aggrWeightMilli o.quotWeightMilli
      else
        selectSingletonVec chips[i]! isEntry[i]! singletonShapes[i]! chipTotalRows[i]!
          o.vecMaxLanes o.vecMaxWidth o.vecMaxTotalWidth o.vecMaxSlots o.vecMinRows
          effectiveVecSlotMode o.quotSlotsPerLookup
          o.logBlowup o.extensionDegree o.maxLookupGroup friWeight o.numQueries

  let ctx : Context := {
    chips, isEntry, isPinned, singletonShapes, singletonVec, workloads, chipTotalRows,
    logBlowup := o.logBlowup,
    extensionDegree := o.extensionDegree,
    maxLookupGroup := o.maxLookupGroup,
    friOpWeight := friWeight,
    numQueries := o.numQueries,
    maxMembers := o.maxMembers,
    maxColdMembers := o.maxColdMembers.getD o.maxMembers,
    maxGroupNodes := o.maxGroupNodes,
    maxGroupZeros := o.maxGroupZeros,
    aggrCircOps := o.aggrCircOps,
    aggrColOps := o.aggrColOps,
    aggrStaticOps := o.aggrStaticOps,
    quotSlotMode := o.quotSlotMode,
    quotNodeScaleMilli := o.quotNodeScaleMilli,
    quotSlotsPerLookup := o.quotSlotsPerLookup,
    quotSlotWarn := o.quotSlotWarn,
    quotSlotSpill := o.quotSlotSpill,
    quotWarnMulPct := o.quotWarnMulPct,
    quotSpillMulPct := o.quotSpillMulPct,
    quotQ4MulPct := o.quotQ4MulPct,
    maxHotGroupSlots := o.maxHotGroupSlots,
    vecMaxLanes := o.vecMaxLanes,
    coldMaxWidthPct := o.coldMaxWidthPct,
    coldMaxWidthPad := o.coldMaxWidthPad,
    activeMaxSpanPct := o.activeMaxSpanPct,
    activeMaxSpanPad := o.activeMaxSpanPad }

  -- Build GPU-pure baseline groups from `metrics.groups` (splitting any mixed
  -- `gpu_eligible` groups immediately and excluding pinned chips), and record
  -- `ixvm_ptreq_fast*` members so `emitVecPlan` stays compatible with
  -- `Driver.sanitizeGroupPlan`.
  let mut baselineGroups : Array GroupState := #[]
  let mut used : Array Bool := Array.replicate chips.size false
  let mut isPtreqFast : Array Bool := Array.replicate chips.size false
  for g in ← IO.ofExcept (metrics.getObjValAs? (Array (String × Array String)) "groups") do
    let isPtreqGrp := g.1.startsWith "ixvm_ptreq_fast"
    let mut members : Array Nat := #[]
    for n in g.2 do
      if let some i := indices[rep n]? then
        if isPtreqGrp then
          isPtreqFast := isPtreqFast.set! i true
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
        (baseline: {curB[1]!} circuits, fft0 {curB[3]! / 2} bfly, aggr0 {curB[4]! / 2} bfly, \
        quot0 {curB[5]! / 2} bfly vs \
        ungrouped: {curU[1]!} circuits, fft0 {curU[3]! / 2} bfly, aggr0 {curU[4]! / 2} bfly, \
        quot0 {curU[5]! / 2} bfly)"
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
  let (maxSlotsUsed, maxHotSlotsUsed, hotWarnUsed, hotSpillUsed, hotQ4Used) :=
    quotGroupStats ordered o.quotSlotWarn o.quotSlotSpill
  let (vecTotUsed, vecK16Used, vecK8Used, vecK4Used, vecK2Used) := vecGroupStats ordered
  let (policy, multiGroupsEmitted, c2SinglesEmitted) :=
    emitPolicy chips isPinned o.prefix_ (!o.noC2Singles) ordered
  IO.FS.writeFile o.output ((Json.arr policy).pretty ++ "\n")
  if let some vp := o.vecOut then
    let vecPlan := emitVecPlan chips ordered isPtreqFast
    IO.FS.writeFile vp ((Json.arr vecPlan).pretty ++ "\n")
  let mut circuits : Array Json := #[]
  for g in ordered do
    let (main, auxiliary, quotient) := g.shape
    circuits := circuits.push <| Json.mkObj [
      ("members", toJson (g.members.map (chips[·]!.name))),
      ("shape", toJson #[main, auxiliary, quotient]),
      ("vec_lanes", toJson g.vecLanes),
      ("gpu_eligible", toJson g.gpuEligible),
      ("nodes", toJson g.effNodes),
      ("zeros", toJson g.effZeros),
      ("est_slots", toJson g.estSlots),
      ("total_rows", toJson g.totalRows),
      ("cost", toJson g.cost)]
  let dimensions := #["stage1_columns", "function_circuits"] ++
    (Array.range workloads.size).flatMap fun i =>
      #[s!"cells_{i}", s!"fft_{i}", s!"aggr_{i}", s!"quot_{i}"]
  let report := Json.mkObj [
    ("log_blowup", toJson o.logBlowup),
    ("extension_degree", toJson o.extensionDegree),
    ("lookup_group_policy", toJson o.lookupGroupPolicy.toString),
    ("num_queries", toJson o.numQueries),
    ("row_scale", toJson o.rowScale),
    ("max_members", toJson o.maxMembers),
    ("max_cold_members", toJson (o.maxColdMembers.getD o.maxMembers)),
    ("max_group_nodes", toJson o.maxGroupNodes),
    ("max_group_zeros", toJson o.maxGroupZeros),
    ("max_group_nodes_used", toJson maxNodesUsed),
    ("max_group_zeros_used", toJson maxZerosUsed),
    ("max_group_members_used", toJson maxMembersUsed),
    ("max_group_slots_used", toJson maxSlotsUsed),
    ("max_hot_slots_used", toJson maxHotSlotsUsed),
    ("hot_1warp_circuits", toJson hotWarnUsed),
    ("hot_spill_circuits", toJson hotSpillUsed),
    ("hot_q4_circuits", toJson hotQ4Used),
    ("multi_groups_emitted", toJson multiGroupsEmitted),
    ("c2_singles_emitted", toJson c2SinglesEmitted),
    ("vec_singles_predicted", toJson vecTotUsed),
    ("vec_lanes_hist", Json.mkObj [
      ("k16", toJson vecK16Used),
      ("k8", toJson vecK8Used),
      ("k4", toJson vecK4Used),
      ("k2", toJson vecK2Used)]),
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
    ("quot_slot_mode", toJson o.quotSlotMode.toString),
    ("quot_node_scale_milli", toJson o.quotNodeScaleMilli),
    ("quot_slots_per_lookup", toJson o.quotSlotsPerLookup),
    ("quot_slot_warn", toJson o.quotSlotWarn),
    ("quot_slot_spill", toJson o.quotSlotSpill),
    ("quot_warn_mul_pct", toJson o.quotWarnMulPct),
    ("quot_spill_mul_pct", toJson o.quotSpillMulPct),
    ("quot_q4_mul_pct", toJson o.quotQ4MulPct),
    ("max_hot_group_slots", toJson o.maxHotGroupSlots),
    ("vec_max_lanes", toJson o.vecMaxLanes),
    ("vec_max_width", toJson o.vecMaxWidth),
    ("vec_max_total_width", toJson o.vecMaxTotalWidth),
    ("vec_max_slots", toJson o.vecMaxSlots),
    ("vec_min_rows", toJson o.vecMinRows),
    ("vec_slot_mode", toJson effectiveVecSlotMode.toString),
    ("vec_price_aggr", toJson useAggrPricedVec),
    ("init_ungrouped", toJson o.initUngrouped),
    ("try_both", toJson o.tryBoth),
    ("selected_start", toJson selectedLabel),
    ("weights_milli", Json.mkObj [
      ("col", toJson o.colWeightMilli),
      ("circuit", toJson o.circuitWeightMilli),
      ("cell", toJson o.cellWeightMilli),
      ("fft", toJson o.fftWeightMilli),
      ("aggr", toJson o.aggrWeightMilli),
      ("quot", toJson o.quotWeightMilli)]),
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
    ("vec_singles_predicted", toJson vecTotUsed),
    ("vec_k16", toJson vecK16Used),
    ("vec_k8", toJson vecK8Used),
    ("vec_k4", toJson vecK4Used),
    ("vec_k2", toJson vecK2Used),
    ("pinned_deg_chips", toJson pinnedDegChips),
    ("max_group_nodes_used", toJson maxNodesUsed),
    ("max_group_zeros_used", toJson maxZerosUsed),
    ("max_group_members_used", toJson maxMembersUsed),
    ("max_group_slots_used", toJson maxSlotsUsed),
    ("max_hot_slots_used", toJson maxHotSlotsUsed),
    ("hot_1warp_circuits", toJson hotWarnUsed),
    ("hot_spill_circuits", toJson hotSpillUsed),
    ("hot_q4_circuits", toJson hotQ4Used),
    ("dimensions", toJson dimensions),
    ("baseline_groups", toJson baselineTotal),
    ("initial", toJson initial),
    ("optimized", toJson current)]).compress

/-! ### Self-contained `#guard` unit tests -/

private def mkTestCtx (chips : Array Chip) (isEntry : Array Bool)
    (numShards : Nat) (chipShards : Array (Array (Nat × Nat)))
    (maxMemberConstraintDeg : Nat := 5)
    (singletonShapesOpt : Option (Array Shape) := none)
    (quotSlotMode : QuotSlotMode := .pinned)
    (maxHotGroupSlots : Nat := 0)
    (vecMaxLanes : Nat := 1)
    (vecMaxWidth : Nat := 30)
    (vecMaxTotalWidth : Nat := 256)
    (vecMaxSlots : Nat := 194)
    (vecMinRows : Nat := 0)
    (vecSlotModeOpt : Option QuotSlotMode := none) : Context :=
  let chipTotalRows := chipShards.map fun arr => arr.foldl (fun acc (_, r) => acc + r) 0
  let isPinned := (Array.range chips.size).map fun i =>
    isEntry[i]! ||
      (maxMemberConstraintDeg > 0 && chips[i]!.constraintDegree > maxMemberConstraintDeg)
  let singletonShapes := singletonShapesOpt.getD <|
    chips.map fun c =>
      shapeFromSummary c.origWidth c.lookups c.constraintDegree 2 3 8
  let effVecSlotMode := vecSlotModeOpt.getD quotSlotMode
  let singletonVec := (Array.range chips.size).map fun i =>
    selectSingletonVec chips[i]! isEntry[i]! singletonShapes[i]! chipTotalRows[i]!
      vecMaxLanes vecMaxWidth vecMaxTotalWidth vecMaxSlots vecMinRows
      effVecSlotMode 4 2 3 8
  { chips, isEntry, isPinned, singletonShapes, singletonVec,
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
    quotSlotMode,
    quotNodeScaleMilli := 2000,
    quotSlotsPerLookup := 4,
    quotSlotWarn := 195,
    quotSlotSpill := 440,
    quotWarnMulPct := 300,
    quotSpillMulPct := 800,
    quotQ4MulPct := 125,
    maxHotGroupSlots,
    vecMaxLanes,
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
  ctx.evalAddMemberCostSlots g0 1 == (g01.cost, g01.estSlots) &&
    ctx.evalMergeGroupsCostSlots g01 g2 == (g012.cost, g012.estSlots) &&
    ctx.evalAddMemberCostSlots g01 3 == (g013.cost, g013.estSlots) &&
    ctx.evalMergeGroupsCostSlots g01 g3 == (g013.cost, g013.estSlots) &&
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

-- 9. Incremental `(cost, estSlots)` exactness across all three quotient slot
--    regimes (`pinned`, `streamed-zeros`, `streamed`), measured singleton slot
--    overrides, `1-warp (>195)` and `GLOB (>440)` cliffs, and `q = 4`.
private def testQuotientIncrementalAllModes : Bool :=
  let lk16 := Array.replicate 16 (2, 1)
  let c0 : Chip := {
    name := "q0", privateColumns := 6, lifted := 0, shared := 50, lookups := lk16,
    constraintDegree := 3, nodes := 1200, zeros := 110, slotCount := 210, streamedSlotCount := 52,
    privateCap5 := 3, liftedCap5 := 0, sharedCap5 := 53, constraintDegreeCap5 := 4,
    lookupsCap5 := lk16, hasCap5 := true, gpuEligible := true }
  let c1 : Chip := {
    name := "q1", privateColumns := 5, lifted := 0, shared := 48, lookups := lk16,
    constraintDegree := 3, nodes := 1100, zeros := 120, slotCount := 205, streamedSlotCount := 48,
    privateCap5 := 2, liftedCap5 := 0, sharedCap5 := 51, constraintDegreeCap5 := 4,
    lookupsCap5 := lk16, hasCap5 := true, gpuEligible := true }
  let c2 : Chip := {
    name := "q2_cold", privateColumns := 4, lifted := 0, shared := 44,
    lookups := Array.replicate 4 (1, 1), constraintDegree := 2,
    nodes := 2500, zeros := 260, gpuEligible := true }
  let shards := #[#[(0, 600), (2, 300)], #[(1, 500), (2, 200)], #[]]
  let checkMode (m : QuotSlotMode) : Bool :=
    let ctx := mkTestCtx #[c0, c1, c2] #[false, false, false] 3 shards 5 none m 0
    let g0 := ctx.buildGroup #[0]
    let g01 := ctx.buildGroup #[0, 1]
    let g2 := ctx.buildGroup #[2]
    let g02 := ctx.buildGroup #[0, 2]
    let g012 := ctx.buildGroup #[0, 1, 2]
    ctx.evalAddMemberCostSlots g0 1 == (g01.cost, g01.estSlots) &&
      ctx.evalMergeGroupsCostSlots g01 g2 == (g012.cost, g012.estSlots) &&
      ctx.evalAddMemberCostSlots g0 2 == (g02.cost, g02.estSlots) &&
      ctx.evalMergeGroupsCostSlots g0 g2 == (g02.cost, g02.estSlots)
  let ctxPin := mkTestCtx #[c0, c1, c2] #[false, false, false] 3 shards 5 none .pinned 0
  let ctxStr := mkTestCtx #[c0, c1, c2] #[false, false, false] 3 shards 5 none .streamed 0
  let g0Pin := ctxPin.buildGroup #[0]
  let g012Pin := ctxPin.buildGroup #[0, 1, 2]
  let g0Str := ctxStr.buildGroup #[0]
  let g012Str := ctxStr.buildGroup #[0, 1, 2]
  checkMode .pinned && checkMode .streamedZeros && checkMode .streamed &&
    g0Pin.estSlots == 210 && g0Str.estSlots == 52 &&
    g012Pin.estSlots > 440 && g012Str.estSlots < 195 &&
    g012Pin.cost[5]! > g012Str.cost[5]!

#guard testQuotientIncrementalAllModes

-- 10. Quotient cost + `> 195` 1-warp cliff prevents packing hot chips across the
--     shared-memory occupancy cliff while still letting identical cold chips
--     pack cleanly.
private def testQuotientBlocksHotCliffAllowsCold : Bool :=
  let mk (nm : String) : Chip := {
    name := nm, privateColumns := 6, lifted := 0, shared := 50,
    lookups := Array.replicate 6 (1, 1), constraintDegree := 2,
    nodes := 2000, zeros := 90, gpuEligible := true }
  let chips := #[mk "hot_a", mk "hot_b", mk "cold_a", mk "cold_b"]
  let ctx := mkTestCtx chips #[false, false, false, false] 1
    #[#[(0, 2200)], #[(0, 1800)], #[], #[]] 5 none .pinned 0
  let start := (Array.range 4).map fun i => ctx.buildGroup #[i]
  let cache := start.map (·.cost)
  let baseOpts := { testOpts with aggrWeightMilli := 1000, fftSlackBps := 100, quotWeightMilli := 0 }
  let quotOpts := { baseOpts with quotWeightMilli := 1000 }
  let (gBase, _, _, _) := searchPure ctx baseOpts start cache
  let (gQuot, _, _, _) := searchPure ctx quotOpts start cache
  let aliveBase := gBase.filter (·.alive)
  let aliveQuot := gQuot.filter (·.alive)
  let (_, _, baseWarn, _, _) := quotGroupStats aliveBase 195 440
  let (_, _, quotWarn, quotSpill, _) := quotGroupStats aliveQuot 195 440
  -- Without quotient penalty, hot_a + hot_b merge into a 268-slot 1-warp cliff.
  aliveBase.size == 2 && aliveBase.any (·.members == #[0, 1]) && baseWarn == 1 &&
  -- With quotient penalty, hot_a & hot_b stay isolated while cold_a + cold_b still merge.
    aliveQuot.size == 3 &&
    aliveQuot.any (·.members == #[0]) &&
    aliveQuot.any (·.members == #[1]) &&
    aliveQuot.any (·.members == #[2, 3]) &&
    quotWarn == 0 && quotSpill == 0

#guard testQuotientBlocksHotCliffAllowsCold

-- 11. Switching `--quot-slot-mode streamed` (post-streaming zeros + lookups)
--     drops the merged group's `estSlots` below `195` and unlocks the exact
--     hot merge that `pinned` mode blocked.
private def testStreamedModeUnlocksPreStreamingBlockedMerge : Bool :=
  let mk (nm : String) : Chip := {
    name := nm, privateColumns := 6, lifted := 0, shared := 50,
    lookups := Array.replicate 6 (1, 1), constraintDegree := 2,
    nodes := 2000, zeros := 90, gpuEligible := true }
  let chips := #[mk "hot_a", mk "hot_b"]
  let shards := #[#[(0, 2200)], #[(0, 1800)]]
  let ctxPin := mkTestCtx chips #[false, false] 1 shards 5 none .pinned 0
  let ctxStr := mkTestCtx chips #[false, false] 1 shards 5 none .streamed 0
  let startPin := (Array.range 2).map fun i => ctxPin.buildGroup #[i]
  let startStr := (Array.range 2).map fun i => ctxStr.buildGroup #[i]
  let quotOpts := { testOpts with
    aggrWeightMilli := 1000, fftSlackBps := 100, quotWeightMilli := 1000 }
  let (gPin, _, _, _) := searchPure ctxPin quotOpts startPin (startPin.map (·.cost))
  let (gStr, _, _, _) := searchPure ctxStr quotOpts startStr (startStr.map (·.cost))
  let alivePin := gPin.filter (·.alive)
  let aliveStr := gStr.filter (·.alive)
  alivePin.size == 2 &&
    aliveStr.size == 1 &&
    aliveStr[0]!.members == #[0, 1] &&
    aliveStr[0]!.estSlots ≤ 195

#guard testStreamedModeUnlocksPreStreamingBlockedMerge

-- 12. Quotient `q >= 4` penalty blocks merging hot `q = 2` singletons into a
--     `q = 4` group even when `estSlots` stays well below `195`.
private def testQuotientQ4PenaltyBlocksHotUpgrade : Bool :=
  let mk (nm : String) : Chip := {
    name := nm, privateColumns := 4, lifted := 0, shared := 36,
    lookups := Array.replicate 16 (2, 1), constraintDegree := 2,
    nodes := 1500, zeros := 20, gpuEligible := true }
  let chips := #[mk "hot_q2_a", mk "hot_q2_b"]
  let ctx := mkTestCtx chips #[false, false] 1
    #[#[(0, 2200)], #[(0, 1800)]] 5 (some #[(40, 12, 2), (40, 12, 2)]) .streamed 0
  let start := (Array.range 2).map fun i => ctx.buildGroup #[i]
  let cache := start.map (·.cost)
  let baseOpts := { testOpts with aggrWeightMilli := 1000, fftSlackBps := 100, quotWeightMilli := 0 }
  let quotOpts := { baseOpts with quotWeightMilli := 1000 }
  let (gBase, _, _, _) := searchPure ctx baseOpts start cache
  let (gQuot, _, _, _) := searchPure ctx quotOpts start cache
  let aliveBase := gBase.filter (·.alive)
  let aliveQuot := gQuot.filter (·.alive)
  let (_, _, _, _, baseQ4) := quotGroupStats aliveBase 195 440
  let (_, _, _, _, quotQ4) := quotGroupStats aliveQuot 195 440
  aliveBase.size == 1 && baseQ4 == 1 &&
    aliveQuot.size == 2 && quotQ4 == 0

#guard testQuotientQ4PenaltyBlocksHotUpgrade

-- 13. Hard `--max-hot-group-slots` cap blocks active merges exceeding the slot
--     ceiling while leaving cold groups (`totalRows == 0`) free to pack.
private def testMaxHotGroupSlotsHardCap : Bool :=
  let mk (nm : String) : Chip := {
    name := nm, privateColumns := 4, lifted := 0, shared := 36,
    lookups := Array.replicate 4 (1, 1), constraintDegree := 2,
    nodes := 400, zeros := 100, gpuEligible := true }
  let chips := #[mk "hot_a", mk "hot_b", mk "cold_a", mk "cold_b"]
  let ctx := mkTestCtx chips #[false, false, false, false] 1
    #[#[(0, 2200)], #[(0, 1800)], #[], #[]] 5 none .pinned 195
  let start := (Array.range 4).map fun i => ctx.buildGroup #[i]
  let cache := start.map (·.cost)
  let opts := { testOpts with aggrWeightMilli := 1000, fftSlackBps := 100, quotWeightMilli := 0 }
  let (groups, _, _, _) := searchPure ctx opts start cache
  let alive := groups.filter (·.alive)
  let (_, maxHotSlots, _, _, _) := quotGroupStats alive 195 440
  alive.size == 3 && maxHotSlots ≤ 195 &&
    alive.any (·.members == #[0]) &&
    alive.any (·.members == #[1]) &&
    alive.any (·.members == #[2, 3])

#guard testMaxHotGroupSlotsHardCap

-- 14. Starting from a pre-packed `GLOB` (`> 440` slots) baseline mega-group,
--     quotient-weighted search actively splits out hot members to escape the
--     global-memory spill cliff.
private def testBaselineSplitEscapesGlobCliff : Bool :=
  let mk (nm : String) : Chip := {
    name := nm, privateColumns := 5, lifted := 0, shared := 45,
    lookups := Array.replicate 6 (1, 1), constraintDegree := 2,
    nodes := 2000, zeros := 160, gpuEligible := true }
  let chips := #[mk "mega_0", mk "mega_1", mk "mega_2"]
  let ctx := mkTestCtx chips #[false, false, false] 1
    #[#[(0, 2000)], #[(0, 2000)], #[(0, 2000)]] 5 none .pinned 0
  let start := #[ctx.buildGroup #[0, 1, 2]]
  let singletonCache := (Array.range 3).map fun i => (ctx.buildGroup #[i]).cost
  let quotOpts := { testOpts with
    aggrWeightMilli := 1000, fftSlackBps := 100, quotWeightMilli := 1000 }
  let (_, _, _, initSpill, _) := quotGroupStats start 195 440
  let (groups, initCost, curCost, _) := searchPure ctx quotOpts start singletonCache
  let alive := groups.filter (·.alive)
  let (_, _, _, curSpill, _) := quotGroupStats alive 195 440
  initSpill == 1 && curSpill == 0 &&
    alive.size ≥ 2 &&
    totalProverCost quotOpts curCost 1 < totalProverCost quotOpts initCost 1

#guard testBaselineSplitEscapesGlobCliff

-- 15. `selectSingletonVec` matches `Aiur.Optimized.Vectorize.selectChipLanes`:
--     disabled when `vecMaxLanes <= 1`, rejects entry/wide/cold-below-min-rows,
--     unlocks `K = 16` with `q = 1 -> 2` retune on narrow leaves, rejects `K = 8`
--     when `K * L >= 28` bumps `q = 2 -> 4`, and distinguishes `.pinned` vs
--     `.streamed` slot ceilings (`K = 2` vs `K = 4`).
private def testVecSelectMatchesPlanAndSlots : Bool :=
  let cLeaf : Chip := {
    name := "leaf10", privateColumns := 2, lifted := 0, shared := 8,
    lookups := #[(1, 1)], constraintDegree := 2, nodes := 60, zeros := 7, gpuEligible := true }
  let cMed : Chip := {
    name := "med24", privateColumns := 4, lifted := 0, shared := 20,
    lookups := Array.replicate 4 (1, 1), constraintDegree := 3,
    nodes := 400, zeros := 30, gpuEligible := true }
  let sLeafOff := selectSingletonVec cLeaf false (10, 3, 1) 65536 1 30 256 194 0 .streamed 4 2 3 8
  let sLeafEntry := selectSingletonVec cLeaf true (10, 3, 1) 65536 16 30 256 194 0 .streamed 4 2 3 8
  let sLeaf16 := selectSingletonVec cLeaf false (10, 3, 1) 65536 16 30 256 194 0 .streamed 4 2 3 8
  let sMedPin := selectSingletonVec cMed false (24, 6, 2) 65536 8 30 256 194 0 .pinned 4 2 3 8
  let sMedStr := selectSingletonVec cMed false (24, 6, 2) 65536 8 30 256 194 0 .streamed 4 2 3 8
  let sMedWideCap := selectSingletonVec cMed false (24, 6, 2) 65536 8 20 256 194 0 .streamed 4 2 3 8
  let sMedColdMin := selectSingletonVec cMed false (24, 6, 2) 200 8 30 256 194 1024 .streamed 4 2 3 8
  let sMedHotMin := selectSingletonVec cMed false (24, 6, 2) 5000 8 30 256 194 1024 .streamed 4 2 3 8
  sLeafOff == { lanes := 1, shape := (10, 3, 1) } &&
    sLeafEntry.lanes == 1 &&
    sLeaf16 == { lanes := 16, shape := (160, 24, 2) } &&
    sMedPin == { lanes := 2, shape := (48, 12, 2) } &&
    sMedStr == { lanes := 4, shape := (96, 24, 2) } &&
    sMedWideCap.lanes == 1 &&
    sMedColdMin.lanes == 1 &&
    sMedHotMin == { lanes := 4, shape := (96, 24, 2) }

#guard testVecSelectMatchesPlanAndSlots

-- 16. Incremental `evalAddMemberCostSlots` / `evalMergeGroupsCostSlots` and
--     running `current` cost stay 100% exact when singletons are vectorized
--     (and multi-member groups never inherit `K * nodes` from vectorized singletons).
private def testVecIncrementalExact : Bool :=
  let mk (nm : String) : Chip := {
    name := nm, privateColumns := 4, lifted := 0, shared := 16,
    lookups := #[(1, 1), (1, 1)], constraintDegree := 2,
    nodes := 120, zeros := 15, gpuEligible := true }
  let chips := #[mk "v0", mk "v1"]
  let ctx := mkTestCtx chips #[false, false] 1
    #[#[(0, 4000)], #[(0, 3000)]] 5 none .streamed 0 8 60 256 194 0 (some .streamed)
  let g0 := ctx.buildGroup #[0]
  let g1 := ctx.buildGroup #[1]
  let g01 := ctx.buildGroup #[0, 1]
  let start := #[g0, g1]
  let cache := start.map (·.cost)
  let opts := { testOpts with
    aggrWeightMilli := 1000, fftSlackBps := 100, quotWeightMilli := 1000,
    quotSlotMode := .streamed, vecMaxLanes := 8, vecMaxWidth := 60 }
  let (groups, _, cur, _) := searchPure ctx opts start cache
  g0.vecLanes == 8 && g1.vecLanes == 8 && g01.vecLanes == 1 &&
    g0.sumNodes == 120 && g0.effNodes == 960 &&
    g01.sumNodes == 240 && g01.effNodes == 240 &&
    ctx.evalAddMemberCostSlots g0 1 == (g01.cost, g01.estSlots) &&
    ctx.evalMergeGroupsCostSlots g0 g1 == (g01.cost, g01.estSlots) &&
    totalCost groups 1 == cur

#guard testVecIncrementalExact

-- 17. Vec-aware search keeps hot narrow chips ungrouped as `K = 8` vectorized
--     singletons while packing identical cold narrow chips into a multi-member
--     group; `emitPolicy` skips 1-member `C2` wrappers on vectorized singletons.
private def testVecKeepsHotUngroupedPacksCold : Bool :=
  let mk (nm : String) : Chip := {
    name := nm, privateColumns := 4, lifted := 0, shared := 16,
    lookups := #[(1, 1), (1, 1), (1, 1)], constraintDegree := 2,
    nodes := 120, zeros := 15, gpuEligible := true }
  let chips := #[mk "hot_a", mk "hot_b", mk "cold_a", mk "cold_b"]
  let ctx := mkTestCtx chips #[false, false, false, false] 1
    #[#[(0, 20000)], #[(0, 20000)], #[], #[]] 5 none .streamed 0 8 60 256 194 0 (some .streamed)
  let start := (Array.range 4).map fun i => ctx.buildGroup #[i]
  let cache := start.map (·.cost)
  let opts := { testOpts with
    aggrWeightMilli := 1000, fftSlackBps := 100, quotWeightMilli := 1000,
    quotSlotMode := .streamed, vecMaxLanes := 8, vecMaxWidth := 60 }
  let (groups, _, cur, _) := searchPure ctx opts start cache
  let ordered := (groups.filter (·.alive)).qsort fun a b => a.members[0]! < b.members[0]!
  let (pol, multiN, c2N) := emitPolicy chips ctx.isPinned "P" true ordered
  let (vecTot, v16, v8, v4, v2) := vecGroupStats ordered
  ordered.size == 3 &&
    ordered.any (fun g => g.members == #[0] && g.vecLanes == 8) &&
    ordered.any (fun g => g.members == #[1] && g.vecLanes == 8) &&
    ordered.any (fun g => g.members == #[2, 3] && g.vecLanes == 1) &&
    vecTot == 2 && v16 == 0 && v8 == 2 && v4 == 0 && v2 == 0 &&
    multiN == 1 && c2N == 0 && pol.size == 1 &&
    pol[0]! == Json.arr #[toJson "P_00", toJson #["cold_a", "cold_b"]] &&
    totalCost groups 1 == cur

#guard testVecKeepsHotUngroupedPacksCold

-- 18. Starting from a pre-grouped baseline mega-group `[hot_0, hot_1, hot_2, cold_0, cold_1]`
--     where single-member Phase A splits are trapped in a power-of-two height local minimum
--     (`3 * 160k` and `2 * 160k` both pad to `524,288`), Phase B2 jointly splits out
--     `[hot_0, hot_1, hot_2]` as `K = 8` vectorized singletons while keeping `[cold_0, cold_1]`
--     packed together.
private def testVecBaselineJointSplitEscapesLocalMin : Bool :=
  let mk (nm : String) : Chip := {
    name := nm, privateColumns := 4, lifted := 0, shared := 16,
    lookups := #[(1, 1), (1, 1)], constraintDegree := 2,
    nodes := 100, zeros := 12, gpuEligible := true }
  let chips := #[mk "hot_0", mk "hot_1", mk "hot_2", mk "cold_0", mk "cold_1"]
  let ctx := mkTestCtx chips #[false, false, false, false, false] 1
    #[#[(0, 160000)], #[(0, 160000)], #[(0, 160000)], #[], #[]]
    5 none .streamed 0 8 60 256 194 0 (some .streamed)
  let start := #[ctx.buildGroup #[0, 1, 2, 3, 4]]
  let cache := (Array.range 5).map fun i => (ctx.buildGroup #[i]).cost
  let opts := { testOpts with
    colWeightMilli := 1, circuitWeightMilli := 1,
    aggrWeightMilli := 1000, fftSlackBps := 100, quotWeightMilli := 1000,
    quotSlotMode := .streamed, vecMaxLanes := 8, vecMaxWidth := 60 }
  let (groups, initCost, curCost, _) := searchPure ctx opts start cache
  let ordered := (groups.filter (·.alive)).qsort fun a b => a.members[0]! < b.members[0]!
  let (vecTot, _, v8, _, _) := vecGroupStats ordered
  ordered.size == 4 &&
    vecTot == 3 && v8 == 3 &&
    ordered.any (fun g => g.members == #[0] && g.vecLanes == 8) &&
    ordered.any (fun g => g.members == #[1] && g.vecLanes == 8) &&
    ordered.any (fun g => g.members == #[2] && g.vecLanes == 8) &&
    ordered.any (fun g => g.members == #[3, 4] && g.vecLanes == 1) &&
    totalProverCost opts curCost 1 < totalProverCost opts initCost 1 &&
    totalCost groups 1 == curCost

#guard testVecBaselineJointSplitEscapesLocalMin

-- 19. Default `--vec-max-lanes <= 1` stays 100% backwards-compatible: `vecLanes == 1`
--     everywhere, eligible 1-member `C2` singletons are still emitted, and enabling
--     `vecMaxLanes = 8` strictly reduces FFT vs `vecMaxLanes = 1`.
private def testVecDisabledBackwardsCompat : Bool :=
  let mk (nm : String) : Chip := {
    name := nm, privateColumns := 4, lifted := 0, shared := 16,
    lookups := #[(1, 1), (1, 1), (1, 1)], constraintDegree := 2,
    nodes := 120, zeros := 15, gpuEligible := true }
  let chips := #[mk "hot_a", mk "hot_b", mk "cold_a", mk "cold_b"]
  let shards := #[#[(0, 20000)], #[(0, 20000)], #[], #[]]
  let ctxOff := mkTestCtx chips #[false, false, false, false] 1 shards 5 none .streamed 0 1 60
  let ctxZero := mkTestCtx chips #[false, false, false, false] 1 shards 5 none .streamed 0 0 60
  let ctxVec := mkTestCtx chips #[false, false, false, false] 1 shards 5 none .streamed 0 8 60
  let optsOff := { testOpts with
    aggrWeightMilli := 1000, fftSlackBps := 100, quotWeightMilli := 1000,
    quotSlotMode := .streamed }
  let optsVec := { optsOff with vecMaxLanes := 8, vecMaxWidth := 60 }
  let startOff := (Array.range 4).map fun i => ctxOff.buildGroup #[i]
  let startZero := (Array.range 4).map fun i => ctxZero.buildGroup #[i]
  let startVec := (Array.range 4).map fun i => ctxVec.buildGroup #[i]
  let (gOff, _, curOff, _) := searchPure ctxOff optsOff startOff (startOff.map (·.cost))
  let (_, _, curZero, _) := searchPure ctxZero optsOff startZero (startZero.map (·.cost))
  let (_, _, curVec, _) := searchPure ctxVec optsVec startVec (startVec.map (·.cost))
  let ordOff := (gOff.filter (·.alive)).qsort fun a b => a.members[0]! < b.members[0]!
  let (_, multiN, c2N) := emitPolicy chips ctxOff.isPinned "P" true ordOff
  curOff == curZero &&
    vecGroupStats ordOff == (0, 0, 0, 0, 0) &&
    multiN == 1 && c2N == 2 &&
    curVec[3]! < curOff[3]!

#guard testVecDisabledBackwardsCompat

-- 20. CLI argument parser accepts valid `--vec-*` flags and rejects invalid bounds.
private def testVecParseArgs : Bool :=
  let base : Options := { metrics := "m.json", output := "o.json" }
  let okRes := parseArgs
    ["--prefix", "P", "--shard-profile", "p.json",
     "--vec-max-lanes", "8", "--vec-max-width", "120",
     "--vec-max-total-width", "256", "--vec-max-slots", "194",
     "--vec-min-rows", "1024", "--vec-slot-mode", "streamed"] base
  let okMatch := match okRes with
    | .ok o =>
      o.vecMaxLanes == 8 && o.vecMaxWidth == 120 && o.vecMaxTotalWidth == 256 &&
        o.vecMaxSlots == 194 && o.vecMinRows == 1024 &&
        o.vecSlotMode == some .streamed
    | .error _ => false
  let badWidth := match parseArgs ["--prefix", "P", "--shard-profile", "p.json",
      "--vec-max-width", "2"] base with | .error _ => true | .ok _ => false
  let badTotal := match parseArgs ["--prefix", "P", "--shard-profile", "p.json",
      "--vec-max-total-width", "4"] base with | .error _ => true | .ok _ => false
  let badSlots := match parseArgs ["--prefix", "P", "--shard-profile", "p.json",
      "--vec-max-slots", "0"] base with | .error _ => true | .ok _ => false
  let badMode := match parseArgs ["--prefix", "P", "--shard-profile", "p.json",
      "--vec-slot-mode", "bogus"] base with | .error _ => true | .ok _ => false
  okMatch && badWidth && badTotal && badSlots && badMode

#guard testVecParseArgs

-- 21. `FriAware` retune parity with `crates/aiur/src/trace/stark/lookup_groups.rs`:
--     upgrades L=11/20 linear and L=6/7/8 quadratic circuits to `q = 4`, while
--     strictly preserving equal-slope ties (`L = 10` linear, matching `<ROM:3>`).
private def testFriAwareRetuneParity : Bool :=
  shapeFromSummary 20 (Array.replicate 11 (1, 1)) 2 2 3 8 0 128 == (20, 18, 2) &&
    shapeFromSummary 20 (Array.replicate 11 (1, 1)) 2 2 3 8 defaultFriOpWeight 128 == (20, 9, 4) &&
    shapeFromSummary 20 (Array.replicate 20 (1, 1)) 2 2 3 8 0 128 == (20, 30, 2) &&
    shapeFromSummary 20 (Array.replicate 20 (1, 1)) 2 2 3 8 defaultFriOpWeight 128 == (20, 15, 4) &&
    shapeFromSummary 41 (Array.replicate 10 (1, 1)) 2 2 3 8 0 128 == (41, 15, 2) &&
    shapeFromSummary 41 (Array.replicate 10 (1, 1)) 2 2 3 8 defaultFriOpWeight 128 == (41, 15, 2) &&
    shapeFromSummary 39 (Array.replicate 7 (2, 1)) 2 2 3 8 0 128 == (39, 21, 2) &&
    shapeFromSummary 39 (Array.replicate 7 (2, 1)) 2 2 3 8 defaultFriOpWeight 128 == (39, 12, 4) &&
    shapeFromSummary 55 (Array.replicate 8 (2, 1)) 2 2 3 8 defaultFriOpWeight 128 == (55, 12, 4)

#guard testFriAwareRetuneParity

-- 22. Incremental `evalAddMemberCostSlots` and `evalMergeGroupsCostSlots` stay
--     100% exact under `LookupGroupPolicy.friAware`.
private def testFriAwareIncrementalExact : Bool :=
  let lk7 := Array.replicate 7 (2, 1)
  let c0 : Chip := {
    name := "f0", privateColumns := 5, lifted := 0, shared := 34, lookups := lk7,
    constraintDegree := 3, nodes := 300, zeros := 40, gpuEligible := true }
  let c1 : Chip := {
    name := "f1", privateColumns := 4, lifted := 0, shared := 30, lookups := lk7,
    constraintDegree := 3, nodes := 280, zeros := 35, gpuEligible := true }
  let ctx0 := mkTestCtx #[c0, c1] #[false, false] 2
    #[#[(0, 4000), (1, 2000)], #[(0, 3000)]] 5 (some #[(39, 12, 4), (34, 12, 4)])
  let ctx : Context := { ctx0 with friOpWeight := defaultFriOpWeight }
  let g0 := ctx.buildGroup #[0]
  let g1 := ctx.buildGroup #[1]
  let g01 := ctx.buildGroup #[0, 1]
  g01.shape == (44, 12, 4) &&
    ctx.evalAddMemberCostSlots g0 1 == (g01.cost, g01.estSlots) &&
    ctx.evalMergeGroupsCostSlots g0 g1 == (g01.cost, g01.estSlots)

#guard testFriAwareIncrementalExact

-- 23. Aggregation-priced vectorization (`selectSingletonVecPriced`) rejects `K >= 2`
--     at low claim height (`65536`), picks `K = 2` at medium height (`524288`),
--     picks `K = 4` at high height (`2097152`), keeps cold chips at `K = 1`, and
--     `emitVecPlan` emits `[["chip", K], ...]` JSON compatible with `--vectorize-plan`.
private def testVecAggrPricedSelection : Bool :=
  let c : Chip := {
    name := "hot_narrow", privateColumns := 2, lifted := 0, shared := 8,
    lookups := #[(1, 1)], constraintDegree := 3, nodes := 60, zeros := 7, gpuEligible := true }
  let mkSel (rows : Nat) : SingletonVecInfo :=
    let sparse : Array (Nat × Nat) := if rows > 0 then #[(0, rows)] else #[]
    let ws : Array Workload := #[{ numShards := 1, chipShards := #[sparse] }]
    selectSingletonVecPriced c 0 false (10, 3, 2) ws rows
      4 30 256 194 0 .pinned .pinned 4 2 3 8 0 128
      80000000 12000000 20000 2000 195 440 300 800 125 1000 1000 0
  let sCold := mkSel 0
  let sLow := mkSel 65536
  let sMid := mkSel 524288
  let sHigh := mkSel 2097152
  let dummyGroups : Array GroupState := #[
    { alive := true, members := #[0], vecLanes := 4 },
    { alive := true, members := #[0, 0], vecLanes := 1 }]
  let vp := emitVecPlan #[c] dummyGroups
  sCold.lanes == 1 && sLow.lanes == 1 && sMid.lanes == 2 && sHigh.lanes == 4 &&
    vp == #[Json.arr #[toJson "hot_narrow", toJson 4]]

#guard testVecAggrPricedSelection

-- 24. CLI parser accepts `--row-scale`, `--lookup-group-policy`, `--num-queries`,
--     `--vec-no-aggr-price`, `--vec-out` and rejects invalid bounds.
private def testNewPolicyAndAggrParseArgs : Bool :=
  let base : Options := { metrics := "m.json", output := "o.json" }
  let okRes := parseArgs
    ["--prefix", "P", "--shard-profile", "p.json",
     "--row-scale", "16", "--lookup-group-policy", "fri", "--num-queries", "128",
     "--vec-no-aggr-price", "--vec-out", "v.json"] base
  let okMatch := match okRes with
    | .ok o =>
      o.rowScale == 16 && o.lookupGroupPolicy == .friAware && o.numQueries == 128 &&
        !o.vecPriceAggr && o.vecOut == some (System.FilePath.mk "v.json")
    | .error _ => false
  let badScale := match parseArgs ["--prefix", "P", "--shard-profile", "p.json",
      "--row-scale", "0"] base with | .error _ => true | .ok _ => false
  let badPol := match parseArgs ["--prefix", "P", "--shard-profile", "p.json",
      "--lookup-group-policy", "bogus"] base with | .error _ => true | .ok _ => false
  let badQ := match parseArgs ["--prefix", "P", "--shard-profile", "p.json",
      "--num-queries", "0"] base with | .error _ => true | .ok _ => false
  okMatch && badScale && badPol && badQ

#guard testNewPolicyAndAggrParseArgs

-- 25. `emitVecPlan` omits `ixvm_ptreq_fast` members when `≥ 2` of them remain
--     ungrouped singletons (matching `Driver.sanitizeGroupPlan`), while keeping
--     all other vectorized singletons intact.
private def testEmitVecPlanExcludesPtreqPair : Bool :=
  let mk (nm : String) : Chip := {
    name := nm, privateColumns := 2, lifted := 0, shared := 8,
    lookups := #[(1, 1)], constraintDegree := 2 }
  let chips := #[mk "Prog::f40", mk "Prog::f106", mk "Prog::hot"]
  let ordered : Array GroupState := #[
    { alive := true, members := #[0], vecLanes := 4 },
    { alive := true, members := #[1], vecLanes := 2 },
    { alive := true, members := #[2], vecLanes := 4 }]
  let orderedGrouped : Array GroupState := #[
    { alive := true, members := #[0], vecLanes := 4 },
    { alive := true, members := #[1, 2], vecLanes := 1 }]
  let vpPair := emitVecPlan chips ordered #[true, true, false]
  let vpSingle := emitVecPlan chips ordered #[true, false, false]
  let vpGrouped := emitVecPlan chips orderedGrouped #[true, true, false]
  vpPair == #[Json.arr #[toJson "Prog::hot", toJson 4]] &&
    vpSingle == #[Json.arr #[toJson "Prog::f40", toJson 4],
                  Json.arr #[toJson "Prog::f106", toJson 2],
                  Json.arr #[toJson "Prog::hot", toJson 4]] &&
    vpGrouped == #[Json.arr #[toJson "Prog::f40", toJson 4]]

#guard testEmitVecPlanExcludesPtreqPair

end GroupingSearch

def main (args : List String) : IO UInt32 := do
  let metrics :: output :: rest := args
    | IO.eprintln "usage: grouping_search METRICS OUTPUT --prefix P \
        (--profile COUNTS SHAPES | --shard-profile PROFILE.json)... \
        [--log-blowup N] [--extension-degree N] [--max-lookup-group N] \
        [--lookup-group-policy fft|fri] [--num-queries N] [--row-scale N] \
        [--max-members N] [--max-cold-members N] \
        [--max-group-nodes N] [--max-group-zeros N] \
        [--sweeps N] [--swap-top-groups N] \
        [--col-weight-milli N] [--circuit-weight-milli N] \
        [--cell-weight-milli N] [--fft-weight-milli N] \
        [--aggr-weight-milli N] [--aggr-circ-ops N] \
        [--aggr-col-ops N] [--aggr-static-ops N] \
        [--quot-weight-milli N] [--quot-slot-mode pinned|streamed-zeros|streamed] \
        [--quot-node-scale-milli N] [--quot-slots-per-lookup N] \
        [--quot-slot-warn N] [--quot-slot-spill N] \
        [--quot-warn-mul-pct N] [--quot-spill-mul-pct N] \
        [--quot-q4-mul-pct N] [--max-hot-group-slots N] \
        [--vec-max-lanes N] [--vec-max-width N] [--vec-max-total-width N] \
        [--vec-max-slots N] [--vec-min-rows N] \
        [--vec-slot-mode pinned|streamed-zeros|streamed] \
        [--vec-no-aggr-price] [--vec-out FILE] \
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
