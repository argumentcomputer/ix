import Aiur.Optimized.LookupCalls
import Aiur.Optimized.LookupMemory
import Aiur.Optimized.BranchOutputs

namespace Aiur.Optimized.LookupMerging

variable {F : Type} [Field F] [DecidableEq F]

def Context.CallsBounded (ctx : Context F) : Prop :=
  ∀ call ∈ ctx.logical.calls.toList, call.scope < ctx.logical.scopes.size

def Context.CellsBounded (ctx : Context F) : Prop :=
  ∀ cell ∈ ctx.logical.cells.toList, cell.scope < ctx.logical.scopes.size

instance (ctx : Context F) : Decidable ctx.CallsBounded := by unfold Context.CallsBounded; infer_instance
instance (ctx : Context F) : Decidable ctx.CellsBounded := by unfold Context.CellsBounded; infer_instance

def Context.calls (ctx : Context F) (bounded : ctx.CallsBounded) : List (CallSlot ctx) :=
  ctx.logical.calls.toList.attach.map fun call =>
    ⟨call.val.channel, call.val.result.map ctx.layout.column,
      .single (.ofScope ctx call.val.scope (bounded call.val call.property))
        (call.val.args.map (WireValue.map ctx.layout.expression))⟩

def Context.cells (ctx : Context F) (bounded : ctx.CellsBounded) : List (Payload ctx) :=
  ctx.logical.cells.toList.attach.map fun cell =>
    .single (.ofScope ctx cell.val.scope (bounded cell.val cell.property))
      (memoryWords (ctx.layout.expression cell.val.address) (cell.val.value.map ctx.layout.expression))

theorem Context.calls_emit (ctx : Context F) (bounded : ctx.CallsBounded) :
    (ctx.calls bounded).map CallSlot.emit = (emitChip ctx.logical ctx.layout).sends := by
  simp [Context.calls, CallSlot.emit, Payload.single, Guard.ofScope, Context.guard,
    emitChip, List.map_map, Function.comp_def]

theorem Context.cells_emit (ctx : Context F) (bounded : ctx.CellsBounded) :
    (ctx.cells bounded).map Payload.emitMemory = (emitChip ctx.logical ctx.layout).memory := by
  simp [Context.cells, Payload.emitMemory, Payload.single, Guard.ofScope, Context.guard,
    memoryWords, unpackMemory, WireValue.field, WireValue.map,
    emitChip, List.map_map, Function.comp_def]

def mergedChip (ctx : Context F) (calls : ctx.CallsBounded) (cells : ctx.CellsBounded) : Circuit.Chip F :=
  { emitChip ctx.logical ctx.layout with
    sends := (mergeCalls (ctx.calls calls)).map CallSlot.emit
    memory := (mergeMemory (ctx.cells cells)).map Payload.emitMemory }

theorem mergedChip_valid (ctx : Context F) (calls : ctx.CallsBounded) (cells : ctx.CellsBounded)
    (rom : WireROM F) (a : Witness → F) :
    (mergedChip ctx calls cells).ValidAssignment rom a ↔
      (emitChip ctx.logical ctx.layout).ValidAssignment rom a := by
  unfold Circuit.Chip.ValidAssignment
  apply and_congr_right
  intro valid
  change ctx.Valid a at valid
  simp only [mergedChip, List.forall_mem_map]
  change memoryValid rom a (mergeMemory (ctx.cells cells)) ↔ _
  rw [mergeMemory_valid _ valid]
  rw [← ctx.cells_emit cells]
  simp only [memoryValid, List.forall_mem_map]

theorem mergedChip_claims (ctx : Context F) (calls : ctx.CallsBounded) (cells : ctx.CellsBounded)
    {a : Witness → F} (valid : ctx.Valid a) :
    ((mergedChip ctx calls cells).requirements a).Perm ((emitChip ctx.logical ctx.layout).requirements a) := by
  unfold Circuit.Chip.requirements
  change ((List.map CallSlot.emit (mergeCalls (ctx.calls calls))).filterMap _).Perm _
  rw [emitCalls_claims, ← ctx.calls_emit calls, emitCalls_claims]
  exact mergeCalls_claims _ valid

def merge (ctx : Context F) (calls : ctx.CallsBounded) (cells : ctx.CellsBounded) :
    Propagation.Checked (emitChip ctx.logical ctx.layout) where
  chip := mergedChip ctx calls cells
  equivalent := by
    constructor
    · intro rom a valid
      exact ⟨a, (mergedChip_valid ctx calls cells rom a).mpr valid, rfl,
        mergedChip_claims ctx calls cells valid.1⟩
    · intro rom a valid
      have original := (mergedChip_valid ctx calls cells rom a).mp valid
      exact ⟨a, original, rfl, (mergedChip_claims ctx calls cells original.1).symm⟩
  name_eq := rfl
  inputTypes := rfl
  outputType := rfl

def mergedChipMin (minSize : Nat) (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) : Circuit.Chip F :=
  { emitChip ctx.logical ctx.layout with
    sends := (mergeCallsMin minSize (ctx.calls calls)).map CallSlot.emit
    memory := (mergeMemoryMin minSize (ctx.cells cells)).map Payload.emitMemory }

theorem mergedChipMin_valid (minSize : Nat) (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) (rom : WireROM F) (a : Witness → F) :
    (mergedChipMin minSize ctx calls cells).ValidAssignment rom a ↔
      (emitChip ctx.logical ctx.layout).ValidAssignment rom a := by
  unfold Circuit.Chip.ValidAssignment
  apply and_congr_right
  intro valid
  change ctx.Valid a at valid
  simp only [mergedChipMin, List.forall_mem_map]
  change memoryValid rom a (mergeMemoryMin minSize (ctx.cells cells)) ↔ _
  rw [mergeMemoryMin_valid minSize _ valid]
  rw [← ctx.cells_emit cells]
  simp only [memoryValid, List.forall_mem_map]

theorem mergedChipMin_claims (minSize : Nat) (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) {a : Witness → F} (valid : ctx.Valid a) :
    ((mergedChipMin minSize ctx calls cells).requirements a).Perm
      ((emitChip ctx.logical ctx.layout).requirements a) := by
  unfold Circuit.Chip.requirements
  change ((List.map CallSlot.emit (mergeCallsMin minSize (ctx.calls calls))).filterMap _).Perm _
  rw [emitCalls_claims, ← ctx.calls_emit calls, emitCalls_claims]
  exact mergeCallsMin_claims minSize _ valid

def mergeMin (minSize : Nat) (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) : Propagation.Checked (emitChip ctx.logical ctx.layout) where
  chip := mergedChipMin minSize ctx calls cells
  equivalent := by
    constructor
    · intro rom a valid
      exact ⟨a, (mergedChipMin_valid minSize ctx calls cells rom a).mpr valid, rfl,
        mergedChipMin_claims minSize ctx calls cells valid.1⟩
    · intro rom a valid
      have original := (mergedChipMin_valid minSize ctx calls cells rom a).mp valid
      exact ⟨a, original, rfl, (mergedChipMin_claims minSize ctx calls cells original.1).symm⟩
  name_eq := rfl
  inputTypes := rfl
  outputType := rfl

def mergedChipDeg1 (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) : Circuit.Chip F :=
  { emitChip ctx.logical ctx.layout with
    sends := (mergeCallsDeg1 (ctx.calls calls)).map CallSlot.emit
    memory := (mergeMemoryDeg1 (ctx.cells cells)).map Payload.emitMemory }

theorem mergedChipDeg1_valid (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) (rom : WireROM F) (a : Witness → F) :
    (mergedChipDeg1 ctx calls cells).ValidAssignment rom a ↔
      (emitChip ctx.logical ctx.layout).ValidAssignment rom a := by
  unfold Circuit.Chip.ValidAssignment
  apply and_congr_right
  intro valid
  change ctx.Valid a at valid
  simp only [mergedChipDeg1, List.forall_mem_map]
  change memoryValid rom a (mergeMemoryDeg1 (ctx.cells cells)) ↔ _
  rw [mergeMemoryDeg1_valid _ valid]
  rw [← ctx.cells_emit cells]
  simp only [memoryValid, List.forall_mem_map]

theorem mergedChipDeg1_claims (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) {a : Witness → F} (valid : ctx.Valid a) :
    ((mergedChipDeg1 ctx calls cells).requirements a).Perm
      ((emitChip ctx.logical ctx.layout).requirements a) := by
  unfold Circuit.Chip.requirements
  change ((List.map CallSlot.emit (mergeCallsDeg1 (ctx.calls calls))).filterMap _).Perm _
  rw [emitCalls_claims, ← ctx.calls_emit calls, emitCalls_claims]
  exact mergeCallsDeg1_claims _ valid

def mergeDeg1 (ctx : Context F) (calls : ctx.CallsBounded)
    (cells : ctx.CellsBounded) : Propagation.Checked (emitChip ctx.logical ctx.layout) where
  chip := mergedChipDeg1 ctx calls cells
  equivalent := by
    constructor
    · intro rom a valid
      exact ⟨a, (mergedChipDeg1_valid ctx calls cells rom a).mpr valid, rfl,
        mergedChipDeg1_claims ctx calls cells valid.1⟩
    · intro rom a valid
      have original := (mergedChipDeg1_valid ctx calls cells rom a).mp valid
      exact ⟨a, original, rfl, (mergedChipDeg1_claims ctx calls cells original.1).symm⟩
  name_eq := rfl
  inputTypes := rfl
  outputType := rfl

set_option synthInstance.maxSize 4096 in
private def decidableAllBoolean (logical : ScopedChip F) :
    Decidable (∀ scope ∈ List.range logical.scopes.size,
      Control.ZeroEquation logical
        (.mul (logical.activation scope) (.sub (logical.activation scope) (.const 1)))) := by
  letI : BEq (Polynomial F) := instBEqOfDecidableEq
  let index := Index.build EquationIndex.expressionKey (Control.globalNormalForms logical)
  letI (polynomial : Polynomial F) : Decidable (Control.ZeroEquation logical polynomial) :=
    decidable_of_iff
      (polynomial.normalForm = (.const 0 : Polynomial F) ∨
        polynomial.normalForm ∈ index.getD (EquationIndex.expressionKey polynomial.normalForm) [])
      (Control.zeroEquation_iff_indexed logical polynomial).symm
  infer_instance

private def divCeilNat (a b : Nat) : Nat :=
  let b' := max b 1
  (a + b' - 1) / b'

private def nextPow2Nat (n : Nat) : Nat :=
  if n = 0 then 0
  else if n ≤ 1 then 1
  else 2 ^ (Nat.log2 (n - 1) + 1)

private def chunkLogupDeg (degs : List (Nat × Nat)) : Nat :=
  let sumP := (degs.map Prod.snd).sum
  let prod := sumP + 1
  let mult := degs.foldl (fun acc (md, pd) => max acc (md + sumP - pd)) 0
  max prod mult

private def minHeapPushAux (a : Array Nat) (idx : Nat) : Array Nat :=
  if h : idx > 0 then
    let parent := (idx - 1) / 2
    if a[idx]?.getD 0 < a[parent]?.getD 0 then
      minHeapPushAux (a.swapIfInBounds idx parent) parent
    else a
  else a
termination_by idx
decreasing_by omega

private def minHeapPush (a : Array Nat) (v : Nat) : Array Nat :=
  let a' := a.push v
  minHeapPushAux a' (a'.size - 1)

private def minHeapSiftDown (a : Array Nat) (idx : Nat) : Array Nat :=
  let n := a.size
  let l := 2 * idx + 1
  if hl : l < n then
    let r := l + 1
    let vl := a[l]!
    let best := if r < n && a[r]! < vl then r else l
    if a[best]! < a[idx]?.getD 0 then
      minHeapSiftDown (a.swapIfInBounds idx best) best
    else a
  else a
termination_by a.size - idx
decreasing_by
  simp only [Array.size_swapIfInBounds]
  have h1 : idx < best := by dsimp [best, r, l]; split <;> omega
  have h2 : idx < a.size := by omega
  exact Nat.sub_lt_sub_left h2 h1

private def minHeapPop (a : Array Nat) : Array Nat :=
  if a.size ≤ 1 then #[]
  else
    let last := a.back!
    minHeapSiftDown (a.pop.set! 0 last) 0

private def allDegsUniform : List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | d0 :: rest => if rest.all (· == d0) then some d0 else none

/-- Exact `O(N · K · log N)` state-grouped balanced lookup chunking matching
`crates/aiur/src/trace/stark/lookup_groups.rs` (`balanced_lookup_order`) and
`Aiur.MultiStarkSpec.balancedLookupOrder`, where `K` is the small number of distinct
active `(isEmpty, sumP, worstMult, cap, remCap)` bucket states. -/
private def balancedLogupMaxDeg (degs : List (Nat × Nat)) (groupSize : Nat) : Nat := Id.run do
  let n := degs.length
  if n == 0 then return 1
  let g := max groupSize 1
  if n ≤ 1 || g ≤ 1 then
    return degs.foldl (fun acc d => max acc (chunkLogupDeg [d])) 1
  if let some d0 := allDegsUniform degs then
    return chunkLogupDeg (List.replicate (min n g) d0)
  let numChunks := divCeilNat n g
  let rem := n % g
  let indexed := (degs.zipIdx).mergeSort fun a b =>
    if a.1.2 != b.1.2 then a.1.2 > b.1.2
    else if a.1.1 != b.1.1 then a.1.1 > b.1.1
    else a.2 ≤ b.2
  -- State key: `(isEmpty, sumP, worstW, cap, remCap)`.
  -- Initial buckets `0 .. fullCount - 1` have `(true, 0, 0, g, g)` in sorted heap order;
  -- if `rem != 0`, bucket `numChunks - 1` has `(true, 0, 0, rem, rem)`.
  let mut stateHeaps : Std.HashMap (Bool × Nat × Nat × Nat × Nat) (Array Nat) := {}
  if rem == 0 then
    stateHeaps := stateHeaps.insert (true, 0, 0, g, g) (Array.range numChunks)
  else
    if numChunks > 1 then
      stateHeaps := stateHeaps.insert (true, 0, 0, g, g) (Array.range (numChunks - 1))
    stateHeaps := stateHeaps.insert (true, 0, 0, rem, rem) #[numChunks - 1]
  let mut worst := 1
  for (d, _) in indexed do
    let (md, pd) := d
    let mut found := false
    let mut bestKey : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
    let mut bestSt : Bool × Nat × Nat × Nat × Nat := (true, 0, 0, 0, 0)
    let mut bestB : Nat := 0
    let mut bestNewSum : Nat := 0
    let mut bestNewW : Nat := 0
    for (st, heap) in stateHeaps.toList do
      if !heap.isEmpty then
        let (isEmp, sP, w, cap, _) := st
        let b := heap[0]!
        let newSum := sP + pd
        let prod := newSum + 1
        let newW := if isEmp then md else max (md + sP) (w + pd)
        let key := (max prod newW, newSum, cap, b)
        if !found ||
            key.1 < bestKey.1 ||
            (key.1 == bestKey.1 &&
              (key.2.1 < bestKey.2.1 ||
                (key.2.1 == bestKey.2.1 &&
                  (key.2.2.1 < bestKey.2.2.1 ||
                    (key.2.2.1 == bestKey.2.2.1 && key.2.2.2 < bestKey.2.2.2))))) then
          found := true
          bestKey := key
          bestSt := st
          bestB := b
          bestNewSum := newSum
          bestNewW := newW
    let popped := minHeapPop (stateHeaps.getD bestSt #[])
    if popped.isEmpty then
      stateHeaps := stateHeaps.erase bestSt
    else
      stateHeaps := stateHeaps.insert bestSt popped
    worst := max worst (max (bestNewSum + 1) bestNewW)
    let (_, _, _, cap, remCap) := bestSt
    if remCap > 1 then
      let nextSt := (false, bestNewSum, bestNewW, cap, remCap - 1)
      let nextHeap := minHeapPush (stateHeaps.getD nextSt #[]) bestB
      stateHeaps := stateHeaps.insert nextSt nextHeap
  return worst

private def fftCostFor (stage2 quotient : Nat) (blowup : Nat := 4) (extDeg : Nat := 3) :
    Nat × Nat × Nat × Nat :=
  let logQ := Nat.log2 quotient
  let logB := Nat.log2 blowup
  let qd := quotient * extDeg
  let trace := (blowup + 1) * stage2
  let slope := (blowup + 1) * (stage2 + qd)
  let intercept := qd * (logQ + blowup * logB)
  let one := trace + qd * (max logQ 1 + blowup * max logB 1)
  let two := slope + intercept
  (one, two, slope, intercept)

private def costNoWorse (a b : Nat × Nat × Nat × Nat) : Bool :=
  a.1 ≤ b.1 && a.2.1 ≤ b.2.1 && a.2.2.1 ≤ b.2.2.1

private def costScoreLt (a b : Nat × Nat × Nat × Nat) : Bool :=
  a.2.2.1 < b.2.2.1 ||
    (a.2.2.1 == b.2.2.1 &&
      (a.2.2.2 < b.2.2.2 || (a.2.2.2 == b.2.2.2 && a.1 < b.1)))

private def retuneShape (userMax : Nat) (degs : List (Nat × Nat))
    (blowup : Nat := 4) (extDeg : Nat := 3) : Nat × Nat :=
  let n := degs.length
  let initMaxDeg := max userMax (balancedLogupMaxDeg degs 1)
  let initQ := nextPow2Nat (max initMaxDeg 2 - 1)
  let initS2 := max (divCeilNat n 1) 1 * extDeg
  let initCost := fftCostFor initS2 initQ blowup extDeg
  let maxGroup := max 1 (min n 8)
  let (_, bestS2, bestQ) := (List.range maxGroup).foldl (fun (bestCost, bestS2, bestQ) g0 =>
    let g := g0 + 1
    let maxD := max userMax (balancedLogupMaxDeg degs g)
    let q := nextPow2Nat (max maxD 2 - 1)
    if q > blowup then (bestCost, bestS2, bestQ)
    else
      let s2 := max (divCeilNat n g) 1 * extDeg
      let c := fftCostFor s2 q blowup extDeg
      if costNoWorse c bestCost && costScoreLt c bestCost then (c, s2, q)
      else (bestCost, bestS2, bestQ)) (initCost, initS2, initQ)
  (bestS2, bestQ)

/-- Predict MultiSTARK v7 (`blowup = 4`, `extDeg = 5`) `(stage2Width, quotientDeg)`
under `lookup_groups::retune` (`FftDominance`) for `k` lanes of `Activation.compile c`.
Using `k = 12` (`lcm(1, 2, 3, 4)`) removes single-lane remainder-bucket masking so
degree-2 lookup poisoning that would drop `g = 4 → 3` or `3 → 2` on vectorized chips
is visible immediately during lookup-merging selection. -/
private def chipRetuneShapeK (c : Circuit.Chip F) (k : Nat := 1)
    (blowup : Nat := 4) (extDeg : Nat := 5) : Nat × Nat :=
  let userMax := max 2 (c.constraints.foldl (fun acc p => max acc p.degree) 0)
  let recvArgDeg :=
    let inDeg := if c.inputs.any (fun w => !w.words.isEmpty) then 1 else 0
    c.output.words.foldl (fun acc p => max acc p.degree) inDeg
  let sendDegs := c.sends.map fun s =>
    let resDeg := if s.result.words.isEmpty then 0 else 1
    let argDeg := s.args.foldl (fun acc w => w.words.foldl (fun d p => max d p.degree) acc) resDeg
    let enDeg := if s.enable == .const 0 then 0 else max 1 s.enable.degree
    (enDeg, argDeg)
  let memDegs := c.memory.map fun m =>
    let argDeg := m.value.words.foldl (fun d p => max d p.degree) m.address.degree
    let enDeg := if m.enable == .const 0 then 0 else max 1 m.enable.degree
    (enDeg, argDeg)
  let baseDegs := (1, recvArgDeg) :: sendDegs ++ memDegs
  let degs := if k ≤ 1 then baseDegs else (List.replicate k baseDegs).flatten
  retuneShape userMax degs blowup extDeg

/-- Per-row MultiSTARK v7 FFT cost key combining `K = 1` scalar and `K = 12`
asymptotic multi-lane retune shapes (`extDeg = 5`, `blowup = 4`), so deg-2 lookup
poisoning cannot hide in a `K = 1` remainder bucket and degrade vectorized chips. -/
private def candidateCostKey (c : Circuit.Chip F) (w1Saved : Nat) :
    Nat × Nat × Nat × Nat × Nat :=
  let (s2_1, q_1) := chipRetuneShapeK c 1 4 5
  let lookups := c.sends.length + c.memory.length
  let (s2_12, q_12) :=
    if c.numVars ≤ 160 && lookups ≤ 64 then chipRetuneShapeK c 12 4 5
    else (12 * s2_1, q_1)
  let w1Eff := c.numVars - w1Saved
  let totalColSlope1 := w1Eff + s2_1 + 5 * q_1
  let totalColSlope12 := 12 * w1Eff + s2_12 + 5 * q_12
  let score := 12 * totalColSlope1 + totalColSlope12
  (score, q_12, s2_12, lookups, w1Eff)

private def costKeyLt (a b : Nat × Nat × Nat × Nat × Nat) : Bool :=
  a.1 < b.1 ||
    (a.1 == b.1 &&
      (a.2.1 < b.2.1 ||
        (a.2.1 == b.2.1 &&
          (a.2.2.1 < b.2.2.1 ||
            (a.2.2.1 == b.2.2.1 &&
              (a.2.2.2.1 < b.2.2.2.1 ||
                (a.2.2.2.1 == b.2.2.2.1 && a.2.2.2.2 < b.2.2.2.2)))))))

/-- Lookup merging reusing an already-certified `Control.Certificate logical`
and hash-indexed `ZeroEquation` checks (`O(E + S)` instead of `O(S · E)`).
Gates accepting merged / branch-output candidates against `.identity original`
using `chipRetuneShape` (`FftDominance`) so deg-2 lookup poisoning never
increases `W2` or per-row FFT cost. -/
def runWithControl (config : Config) (logical : ScopedChip F) (layout : ColumnLayout)
    (control : Control.Certificate logical) :
    Propagation.Checked (emitChip logical layout) :=
  let original := emitChip logical layout
  if !config.mergeLookups || logical.choices.isEmpty then .identity original else
  match decidableAllBoolean logical with
  | isFalse _ => .identity original
  | isTrue boolean =>
      let ctx : Context F := ⟨logical, layout, control, boolean⟩
      if calls : ctx.CallsBounded then
        if cells : ctx.CellsBounded then
          let best0 : Propagation.Checked original × (Nat × Nat × Nat × Nat × Nat) :=
            (.identity original, candidateCostKey original 0)
          let pick (best : Propagation.Checked original × (Nat × Nat × Nat × Nat × Nat))
              (cand : Propagation.Checked original) (w1Saved : Nat) :
              Propagation.Checked original × (Nat × Nat × Nat × Nat × Nat) :=
            let key := candidateCostKey cand.chip w1Saved
            if costKeyLt key best.2 then (cand, key) else best
          let origFacts := outputFacts ctx original rfl
          let best1 :=
            if origFacts.isEmpty then best0
            else
              let origOut := replaceOutputs original origFacts
              if origOut.chip.stats.maxConstraintDegree ≤ config.maxDegree &&
                  origOut.chip.stats.maxLookupDegree ≤ 2 &&
                  origOut.chip.maxLookupGuardDegree ≤ 1 then
                pick best0 origOut (if config.propagateValues then origFacts.length else 0)
              else best0
          let mergedDeg1 := mergeDeg1 ctx calls cells
          let best1a :=
            if mergedDeg1.chip.stats.maxLookupDegree ≤ 2 &&
                mergedDeg1.chip.maxLookupGuardDegree ≤ 1 then
              pick best1 mergedDeg1 0
            else best1
          let mergedDeg1Facts := outputFacts ctx mergedDeg1.chip rfl
          let best1b :=
            if mergedDeg1Facts.isEmpty then best1a
            else
              let outputs := replaceOutputs mergedDeg1.chip mergedDeg1Facts
              if outputs.chip.stats.maxConstraintDegree ≤ config.maxDegree &&
                  outputs.chip.stats.maxLookupDegree ≤ 2 &&
                  outputs.chip.maxLookupGuardDegree ≤ 1 then
                let combined : Propagation.Checked original := {
                  chip := outputs.chip
                  equivalent := mergedDeg1.equivalent.trans outputs.equivalent
                  name_eq := outputs.name_eq.trans mergedDeg1.name_eq
                  inputTypes := outputs.inputTypes.trans mergedDeg1.inputTypes
                  outputType := outputs.outputType.trans mergedDeg1.outputType }
                pick best1a combined (if config.propagateValues then mergedDeg1Facts.length else 0)
              else best1a
          let mergedGe3 := mergeMin 3 ctx calls cells
          let best2a :=
            if mergedGe3.chip.stats.maxLookupDegree ≤ 2 &&
                mergedGe3.chip.maxLookupGuardDegree ≤ 1 then
              pick best1b mergedGe3 0
            else best1b
          let mergedGe3Facts := outputFacts ctx mergedGe3.chip rfl
          let best2b :=
            if mergedGe3Facts.isEmpty then best2a
            else
              let outputs := replaceOutputs mergedGe3.chip mergedGe3Facts
              if outputs.chip.stats.maxConstraintDegree ≤ config.maxDegree &&
                  outputs.chip.stats.maxLookupDegree ≤ 2 &&
                  outputs.chip.maxLookupGuardDegree ≤ 1 then
                let combined : Propagation.Checked original := {
                  chip := outputs.chip
                  equivalent := mergedGe3.equivalent.trans outputs.equivalent
                  name_eq := outputs.name_eq.trans mergedGe3.name_eq
                  inputTypes := outputs.inputTypes.trans mergedGe3.inputTypes
                  outputType := outputs.outputType.trans mergedGe3.outputType }
                pick best2a combined (if config.propagateValues then mergedGe3Facts.length else 0)
              else best2a
          let merged := merge ctx calls cells
          let best2 :=
            if merged.chip.stats.maxLookupDegree ≤ 2 && merged.chip.maxLookupGuardDegree ≤ 1 then
              pick best2b merged 0
            else best2b
          let mergedFacts := outputFacts ctx merged.chip rfl
          let best3 :=
            if mergedFacts.isEmpty then best2
            else
              let outputs := replaceOutputs merged.chip mergedFacts
              if outputs.chip.stats.maxConstraintDegree ≤ config.maxDegree &&
                  outputs.chip.stats.maxLookupDegree ≤ 2 &&
                  outputs.chip.maxLookupGuardDegree ≤ 1 then
                let combined : Propagation.Checked original := {
                  chip := outputs.chip
                  equivalent := merged.equivalent.trans outputs.equivalent
                  name_eq := outputs.name_eq.trans merged.name_eq
                  inputTypes := outputs.inputTypes.trans merged.inputTypes
                  outputType := outputs.outputType.trans merged.outputType }
                pick best2 combined (if config.propagateValues then mergedFacts.length else 0)
              else best2
          best3.1
        else .identity original
      else .identity original

/-- Rejecting an optimization certificate leaves the already certified emitted
chip alone. In particular branchless chips retain affine lookup payloads. -/
def run (config : Config) (logical : ScopedChip F) (layout : ColumnLayout) :
    Propagation.Checked (emitChip logical layout) :=
  let original := emitChip logical layout
  if !config.mergeLookups || logical.choices.isEmpty then .identity original else
  if control : Control.Certificate logical then
    runWithControl config logical layout control
  else .identity original

end Aiur.Optimized.LookupMerging
