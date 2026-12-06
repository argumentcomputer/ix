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

private def refineFast [DecidableEq F] (chips : Array (Circuit.Chip F))
    (chipIndex : Std.HashMap String Nat) (entrySet : Std.HashSet String)
    (classes : Array Nat) : Array Nat := Id.run do
  let signatures := chips.map (signatureWithIndex chipIndex classes)
  let mut result : Array Nat := Array.emptyWithCapacity chips.size
  -- Pre-bucket by `(class, numVars, inputs, sends, memory, constraints)` so only
  -- structurally compatible chips are compared with full polynomial equality.
  let mut buckets : Std.HashMap (Nat × Nat × Nat × Nat × Nat × Nat) (Array Nat) := {}
  for i in [:chips.size] do
    let some chip := chips[i]? | continue
    if entrySet.contains chip.name then
      result := result.push i
    else
      let key := (classes[i]?.getD i, chip.numVars, chip.inputs.length,
        chip.sends.length, chip.memory.length, chip.constraints.length)
      let cands := buckets.getD key #[]
      let mut found : Option Nat := none
      for j in cands do
        if signatures[i]? == signatures[j]? then
          found := some j
          break
      match found with
      | some j =>
        result := result.push (result[j]?.getD j)
      | none =>
        result := result.push i
        buckets := buckets.insert key (cands.push i)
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
  unless classes.size == count && refineFast chipsArr chipIndex entrySet classes == classes do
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
