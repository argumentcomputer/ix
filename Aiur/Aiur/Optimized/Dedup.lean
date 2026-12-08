import Aiur.Optimized.DedupCertificate
import Std.Data.HashMap
import Std.Data.HashSet

namespace Aiur.Optimized
namespace Dedup

structure Result (F : Type) where
  system : Circuit.System F
  representatives : List (String × String)
  classes : Array Nat
  deriving Repr, BEq

/-- The partitioning heuristic produces data; certification gives the semantic
guarantee, including recursive rules and fixed public entrypoints. -/
structure CheckedResult [Field F] [DecidableEq F] (source : Circuit.System F) (entries : List String)
    extends Result F where
  certificate : Certificate source system representatives entries

def certify [Field F] [DecidableEq F] (source : Circuit.System F) (entries : List String)
    (result : Result F) : Except String (CheckedResult source entries) :=
  if valid : Certificate source result.system result.representatives entries then
    .ok { toResult := result, certificate := valid }
  else .error "chip deduplication certificate failed"

/-- Call slots keep their order, payloads, results, and enables. Only the
destination names of function calls are replaced by candidate class indices. -/
def signatureWithIndex (chipIndex : Std.HashMap String Nat) (classes : Array Nat)
    (chip : Circuit.Chip F) : Circuit.Chip F :=
  { chip with
    name := ""
    sends := chip.sends.map fun send =>
      let destination := match chipIndex[send.channel]? with
        | some index => "function:" ++ toString (classes[index]?.getD index)
        | none => "map:" ++ send.channel
      { send with channel := destination }
  }

def signature (system : Circuit.System F) (classes : Array Nat)
    (chip : Circuit.Chip F) : Circuit.Chip F :=
  let chipIndex := system.chips.zipIdx.foldl (init := ({} : Std.HashMap String Nat)) fun m (c, i) =>
    if m.contains c.name then m else m.insert c.name i
  signatureWithIndex chipIndex classes chip

private def mixHash (h v : UInt64) : UInt64 :=
  h ^^^ (v + (0x9e3779b97f4a7c15 : UInt64) + (h <<< 6) + (h >>> 2))

private def arithStructHash : Circuit.ArithExpr F → UInt64
  | .const _ => 0x517cc1b727220a95
  | .var id => mixHash 0x100000001b3 id.toUInt64
  | .add a b => mixHash (mixHash 0x200000001b3 (arithStructHash a)) (arithStructHash b)
  | .sub a b => mixHash (mixHash 0x300000001b3 (arithStructHash a)) (arithStructHash b)
  | .mul a b => mixHash (mixHash 0x400000001b3 (arithStructHash a)) (arithStructHash b)

private def tyHash : Ty → UInt64
  | .field => 1
  | .ptr t => mixHash 2 (tyHash t)
  | .enum nm => mixHash 3 (hash nm)
  | .tuple ts => ts.foldl (fun acc t => mixHash acc (tyHash t)) 4

private def wireVarHash (w : WireValue Circuit.Var) : UInt64 :=
  w.words.foldl (fun acc v => mixHash acc v.toUInt64) (tyHash w.type)

private def wireExprHash (w : WireValue (Circuit.ArithExpr F)) : UInt64 :=
  w.words.foldl (fun acc e => mixHash acc (arithStructHash e)) (tyHash w.type)

private def chipStructHash (chip : Circuit.Chip F) : UInt64 := Id.run do
  let mut h : UInt64 := mixHash 0xcbf29ce484222325 chip.numVars.toUInt64
  h := mixHash h chip.inputs.length.toUInt64
  for inp in chip.inputs do
    h := mixHash h (wireVarHash inp)
  h := mixHash h (wireExprHash chip.output)
  h := mixHash h chip.constraints.length.toUInt64
  for c in chip.constraints do
    h := mixHash h (arithStructHash c)
  h := mixHash h chip.sends.length.toUInt64
  for s in chip.sends do
    h := mixHash h (hash s.channel)
    h := mixHash h (wireVarHash s.result)
    h := mixHash h (arithStructHash s.enable)
    for a in s.args do
      h := mixHash h (wireExprHash a)
  h := mixHash h chip.memory.length.toUInt64
  for m in chip.memory do
    h := mixHash h (arithStructHash m.address)
    h := mixHash h (wireExprHash m.value)
    h := mixHash h (arithStructHash m.enable)
  return h

private def computeSigBatch (chips : Array (Circuit.Chip F))
    (chipIndex : Std.HashMap String Nat) (classes : Array Nat)
    (active : Array Nat) : Array (Nat × Circuit.Chip F × UInt64) :=
  if active.size < 128 then
    active.filterMap fun i =>
      chips[i]?.map fun chip =>
        let sig := signatureWithIndex chipIndex classes chip
        (i, sig, chipStructHash sig)
  else
    let nChunks := min 64 active.size
    let chunkSz := (active.size + nChunks - 1) / nChunks
    let tasks := (Array.range nChunks).filterMap fun c =>
      let lo := c * chunkSz
      if lo < active.size then
        let hi := min (lo + chunkSz) active.size
        some <| Task.spawn (prio := .default) fun _ => Id.run do
          let mut out : Array (Nat × Circuit.Chip F × UInt64) := Array.emptyWithCapacity (hi - lo)
          for k in [lo:hi] do
            let i := active[k]!
            if let some chip := chips[i]? then
              let sig := signatureWithIndex chipIndex classes chip
              out := out.push (i, sig, chipStructHash sig)
          return out
      else none
    tasks.foldl (init := Array.emptyWithCapacity active.size) fun acc t => acc ++ t.get

private def collectExprConsts : Circuit.ArithExpr F → Array F → Array F
  | .const c, acc => acc.push c
  | .var _, acc => acc
  | .add a b, acc | .sub a b, acc | .mul a b, acc =>
      collectExprConsts b (collectExprConsts a acc)

private def collectChipConsts (chip : Circuit.Chip F) : Array F := Id.run do
  let mut acc : Array F := #[]
  for e in chip.output.words do
    acc := collectExprConsts e acc
  for c in chip.constraints do
    acc := collectExprConsts c acc
  for s in chip.sends do
    acc := collectExprConsts s.enable acc
    for a in s.args do
      for e in a.words do
        acc := collectExprConsts e acc
  for m in chip.memory do
    acc := collectExprConsts m.address acc
    acc := collectExprConsts m.enable acc
    for e in m.value.words do
      acc := collectExprConsts e acc
  return acc

private def dedupBucket [DecidableEq F] (sigs : Array (Option (Circuit.Chip F)))
    (indices : Array Nat) : Array (Nat × Nat) := Id.run do
  let m := indices.size
  if m == 0 then return #[]
  if m == 1 then
    let i := indices[0]!
    return #[(i, i)]
  if m < 4 then
    let mut reps : Array Nat := Array.emptyWithCapacity m
    let mut out : Array (Nat × Nat) := Array.emptyWithCapacity m
    for k in [:m] do
      let i := indices[k]!
      let sigI := sigs[i]!
      let mut found : Option Nat := none
      for j in reps do
        if sigI == sigs[j]! then
          found := some j
          break
      match found with
      | some j => out := out.push (i, j)
      | none =>
          reps := reps.push i
          out := out.push (i, i)
    return out
  let cArr : Array (Array F) := indices.map fun i =>
    match sigs[i]! with
    | some sig => collectChipConsts sig
    | none => #[]
  let sameLocal (a b : Nat) : Bool :=
    let ca := cArr[a]!
    let cb := cArr[b]!
    if ca.size != cb.size then false
    else if ca.size > 0 && ca[0]? != cb[0]? then false
    else if ca != cb then false
    else sigs[indices[a]!]! == sigs[indices[b]!]!
  if m < 64 then
    let mut reps : Array Nat := Array.emptyWithCapacity m
    let mut out : Array (Nat × Nat) := Array.emptyWithCapacity m
    for k in [:m] do
      let mut found : Option Nat := none
      for r in reps do
        if sameLocal k r then
          found := some r
          break
      match found with
      | some r => out := out.push (indices[k]!, indices[r]!)
      | none =>
          reps := reps.push k
          out := out.push (indices[k]!, indices[k]!)
    return out
  -- Large bucket (e.g. many chips with identical skeleton differing only in constants):
  -- deduplicate slices in parallel, then match each slice's uniques against earlier slices in parallel.
  let nSlices := min 32 (m / 16)
  let sliceSz := (m + nSlices - 1) / nSlices
  let sliceTasks := (Array.range nSlices).filterMap fun s =>
    let lo := s * sliceSz
    if lo < m then
      let hi := min (lo + sliceSz) m
      some <| Task.spawn (prio := .max) fun _ => Id.run do
        let mut localReps : Array Nat := Array.emptyWithCapacity (hi - lo)
        let mut uniques : Array Nat := #[]
        for k in [lo:hi] do
          let mut found : Option Nat := none
          for u in uniques do
            if sameLocal k u then
              found := some u
              break
          match found with
          | some u => localReps := localReps.push u
          | none =>
              uniques := uniques.push k
              localReps := localReps.push k
        return (lo, localReps, uniques)
    else none
  let slices := sliceTasks.map (·.get)
  -- For each slice `s`, resolve every unique `u ∈ slices[s].uniques` against all uniques
  -- in earlier slices `0 .. s-1` in parallel.
  let mut prefixUniques : Array (Array Nat) := Array.emptyWithCapacity slices.size
  let mut accUniques : Array Nat := #[]
  for (_, _, uniques) in slices do
    prefixUniques := prefixUniques.push accUniques
    accUniques := accUniques ++ uniques
  let resolveTasks := (Array.range slices.size).map fun s =>
    let (lo, localReps, uniques) := slices[s]!
    let earlier := prefixUniques[s]!
    Task.spawn (prio := .max) fun _ => Id.run do
      let mut uMap : Std.HashMap Nat Nat := {}
      for u in uniques do
        let mut matchIdx := u
        for prev in earlier do
          if sameLocal u prev then
            matchIdx := prev
            break
        uMap := uMap.insert u matchIdx
      let mut out : Array (Nat × Nat) := Array.emptyWithCapacity localReps.size
      for off in [:localReps.size] do
        let k := lo + off
        let lr := localReps[off]!
        let gr := uMap.getD lr lr
        out := out.push (indices[k]!, indices[gr]!)
      return out
  let mut out : Array (Nat × Nat) := Array.emptyWithCapacity m
  for t in resolveTasks do
    out := out ++ t.get
  return out

private def refineFast [DecidableEq F] (chips : Array (Circuit.Chip F))
    (chipIndex : Std.HashMap String Nat) (entrySet : Std.HashSet String)
    (classes : Array Nat) : Array Nat := Id.run do
  let n := chips.size
  -- Count class sizes so permanent singletons skip signature computation & bucketing.
  let mut counts : Array Nat := Array.replicate n 0
  for i in [:n] do
    let c := classes[i]?.getD i
    if c < n then
      counts := counts.modify c (· + 1)
  let mut active : Array Nat := #[]
  for i in [:n] do
    let some chip := chips[i]? | continue
    let c := classes[i]?.getD i
    if !entrySet.contains chip.name && counts.getD c 0 > 1 then
      active := active.push i
  let computed := computeSigBatch chips chipIndex classes active
  let mut sigs : Array (Option (Circuit.Chip F)) := Array.replicate n none
  let mut hashes : Array UInt64 := Array.replicate n 0
  for (i, sig, h) in computed do
    sigs := sigs.set! i (some sig)
    hashes := hashes.set! i h
  let mut result : Array Nat := Array.range n
  -- Group active chips into structural buckets in O(N), then deduplicate non-singleton
  -- buckets in parallel across cores.
  let mut buckets : Std.HashMap (Nat × UInt64 × Nat × Nat × Nat × Nat × Nat) (Array Nat) := {}
  for i in active do
    let some chip := chips[i]? | continue
    let c := classes[i]?.getD i
    let h := hashes[i]!
    let key := (c, h, chip.numVars, chip.inputs.length,
      chip.sends.length, chip.memory.length, chip.constraints.length)
    let prev := buckets.getD key #[]
    buckets := buckets.insert key (prev.push i)
  let mut multiBuckets : Array (Array Nat) := #[]
  for (_, idxs) in buckets do
    if idxs.size > 1 then
      multiBuckets := multiBuckets.push idxs
  if multiBuckets.size ≤ 4 then
    for idxs in multiBuckets do
      for (i, rep) in dedupBucket sigs idxs do
        result := result.set! i rep
  else
    let nChunks := min 64 multiBuckets.size
    let chunkSz := (multiBuckets.size + nChunks - 1) / nChunks
    let tasks := (Array.range nChunks).filterMap fun c =>
      let lo := c * chunkSz
      if lo < multiBuckets.size then
        let hi := min (lo + chunkSz) multiBuckets.size
        some <| Task.spawn (prio := .default) fun _ => Id.run do
          let mut out : Array (Nat × Nat) := #[]
          for k in [lo:hi] do
            out := out ++ dedupBucket sigs multiBuckets[k]!
          return out
      else none
    for t in tasks do
      for (i, rep) in t.get do
        result := result.set! i rep
  return result

def refine [DecidableEq F] (system : Circuit.System F) (entries : List String)
    (classes : Array Nat) : Array Nat :=
  let chips := system.chips.toArray
  let chipIndex := system.chips.zipIdx.foldl (init := ({} : Std.HashMap String Nat)) fun m (c, i) =>
    if m.contains c.name then m else m.insert c.name i
  let entrySet := entries.foldl (init := ({} : Std.HashSet String)) fun s e => s.insert e
  refineFast chips chipIndex entrySet classes

/-- Finite partition refinement compares regular unfoldings, including mutual
recursion. Each strict iteration splits at least one candidate class. -/
private def partitionFast [DecidableEq F] (chips : Array (Circuit.Chip F))
    (chipIndex : Std.HashMap String Nat) (entrySet : Std.HashSet String) :
    Nat → Array Nat → Except String (Array Nat)
  | 0, _ => .error "chip partition refinement failed to stabilize"
  | fuel + 1, classes =>
      let next := refineFast chips chipIndex entrySet classes
      if next == classes then .ok classes else partitionFast chips chipIndex entrySet fuel next

def partition [DecidableEq F] (system : Circuit.System F) (entries : List String)
    (fuel : Nat) (classes : Array Nat) : Except String (Array Nat) :=
  let chips := system.chips.toArray
  let chipIndex := system.chips.zipIdx.foldl (init := ({} : Std.HashMap String Nat)) fun m (c, i) =>
    if m.contains c.name then m else m.insert c.name i
  let entrySet := entries.foldl (init := ({} : Std.HashSet String)) fun s e => s.insert e
  partitionFast chips chipIndex entrySet fuel classes

def identity (system : Circuit.System F) : Result F :=
  ⟨system, [], (List.range system.chips.length).toArray⟩

def compute [DecidableEq F] (system : Circuit.System F) (entries : List String) : Except String (Result F) := do
  let chipsArr := system.chips.toArray
  let count := chipsArr.size
  let chipIndex := system.chips.zipIdx.foldl (init := ({} : Std.HashMap String Nat)) fun m (c, i) =>
    if m.contains c.name then m else m.insert c.name i
  let entrySet := entries.foldl (init := ({} : Std.HashSet String)) fun s e => s.insert e
  let classes ← partitionFast chipsArr chipIndex entrySet (count + 1) (Array.replicate count 0)
  unless classes.size == count do
    throw "invalid chip partition"
  let mut repsArr : Array (String × String) := #[]
  let mut repMap : Std.HashMap String String := {}
  for index in [:count] do
    let some chip := chipsArr[index]? | throw "missing chip"
    let some representative := classes[index]? | throw "missing representative"
    let some target := chipsArr[representative]? | throw "invalid representative"
    unless classes[representative]? == some representative do throw "non-idempotent representative"
    if entrySet.contains chip.name && chip.name != target.name then throw "entrypoint was merged"
    if chip.name != target.name then
      repsArr := repsArr.push (chip.name, target.name)
      unless repMap.contains chip.name do repMap := repMap.insert chip.name target.name
  let rename := fun name => repMap.getD name name
  let chips := system.chips.zipIdx.filterMap fun (chip, index) =>
    if classes[index]? == some index then
      some { chip with sends := chip.sends.map fun send => { send with channel := rename send.channel } }
    else none
  return ⟨{ system with chips }, repsArr.toList, classes⟩

def run [Field F] [DecidableEq F] (system : Circuit.System F) (entries : List String) :
    Except String (CheckedResult system entries) := do
  certify system entries (← compute system entries)

end Dedup
end Aiur.Optimized
