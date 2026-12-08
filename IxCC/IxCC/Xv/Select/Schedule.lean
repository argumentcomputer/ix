import IxCC.Xv.Semantics
import IxCC.Xv.WellFormed

/-!
# Translation-Validated Intra-Block DAG Instruction Scheduler (`Xv.Select.Schedule`)

Reorders straight-line instructions inside each basic block to hide load
latency and interleave independent `mulx` / memory-operand loads with
`adcx`/`adox`/`adc` carry chains, gated by a tiny adjacent-commutation
validator (`canSwap` / `applyValidSwaps`).

## Architecture
1. **Trusted commutation checker (`canSwap`, `applyValidSwaps`)**:
   two adjacent schedulable instructions `[i, j]` may swap iff:
   - both are pure non-call, non-div, non-SIMD, stack-free GPR instructions
     (`.op`, `.chain`, `.move`, `.zero`),
   - their register footprints have zero RAW, WAR, or WAW hazards, and
   - either neither writes memory (e.g., two loads, load + `mulx`, load +
     `adcx`/`adox` chain, `mulx` + carry chain) or one does not touch memory
     at all (e.g., store + independent carry chain / register op).
   Because every swap preserves exact register definitions, memory, and XMM
   state without alias assumptions, `applyValidSwaps` fails closed and
   requires zero soundness proofs for the untrusted scheduler heuristic.
2. **Untrusted list scheduler (`planOrder`, `orderToSwaps`)**:
   partitions each block into maximal runs of schedulable instructions,
   builds the conservative dependency DAG, computes critical-path heights,
   prioritizes early loads and interleaves `mulx` multiplies with `.chain`
   carry operations, then converts the target order into an explicit sequence
   of adjacent swap indices verified by `applyValidSwaps`.

Every loop is explicitly fuel-bounded (zero `partial`). -/

set_option autoImplicit false

namespace IxCC.Xv.Select.Schedule

open IxCC.Lir (VReg)
open IxCC.Xv

/-! ## 1. Trusted commutation predicates & swap applicator -/

/-- Disjointness of two virtual-register lists. -/
def regsDisjoint (xs ys : List VReg) : Bool :=
  xs.all fun x => !ys.contains x

/-- Whether an `XArg` contains a memory operand. -/
def xargIsMem : XArg VReg → Bool
  | .m _ => true
  | _ => false

/-- Whether an instruction touches memory (reads or writes). -/
def touchesMem : Inst VReg → Bool
  | .op _ _ args => args.any xargIsMem
  | .chain parts => parts.any fun p => p.2.2.any xargIsMem
  | .move .. | .zero _ => false
  | _ => true

/-- Whether an instruction may write memory (conservatively `true` for
unrecognized or unbound rows). -/
def writesMem : Inst VReg → Bool
  | .op o defs args =>
      match bindRow o defs args with
      | some bs => bs.any fun | .memory .. => true | _ => false
      | none => true
  | .chain parts => parts.any fun p => p.2.2.any xargIsMem
  | .move .. | .zero _ => false
  | _ => true

/-- Whether an instruction is eligible for adjacent-commutation scheduling:
pure non-call, non-div, stack-free, non-SIMD GPR instruction. -/
def isSchedInst : Inst VReg → Bool
  | .op o defs args =>
      o.mn != .div && !o.control && (X86.desc o).stack == .none && (X86.desc o).vecSem.isNone &&
        (bindRow o defs args).isSome
  | .chain parts =>
      !parts.isEmpty &&
      parts.all fun p =>
        p.1.mn != .div && !p.1.control && (X86.desc p.1).stack == .none &&
          (X86.desc p.1).vecSem.isNone && p.2.2.all (fun a => !xargIsMem a) &&
          (bindRow p.1 p.2.1 p.2.2).isSome
  | .move .. | .zero _ => true
  | _ => false

/-- **Trusted adjacent-commutation validator**: `true` only when swapping
`[i, j]` to `[j, i]` preserves every non-stuck execution identically. -/
def canSwap (i j : Inst VReg) : Bool :=
  isSchedInst i && isSchedInst j &&
  regsDisjoint i.defs j.uses &&
  regsDisjoint j.defs i.uses &&
  regsDisjoint i.defs j.defs &&
  ((!writesMem i && !writesMem j) || !touchesMem i || !touchesMem j)

/-- Swap adjacent elements at index `k` and `k + 1` if `canSwap` holds;
otherwise leave the list unchanged (fail-closed). -/
def swapAt (k : Nat) : List (Inst VReg) → List (Inst VReg)
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      match k with
      | 0 => if canSwap x y then y :: x :: rest else x :: y :: rest
      | k' + 1 => x :: swapAt k' (y :: rest)

/-- Apply a sequence of adjacent swaps, validating every swap with `canSwap`. -/
def applyValidSwaps (is : List (Inst VReg)) (swaps : List Nat) : List (Inst VReg) :=
  swaps.foldl (fun acc k => swapAt k acc) is

/-! ## 2. Untrusted DAG list scheduler & swap-plan generator -/

/-- Instruction class used by the interleaving priority heuristic. -/
private inductive SchedClass where
  | load
  | mulx
  | chain
  | store
  | other
  deriving DecidableEq, Repr, Inhabited

private def classify (i : Inst VReg) : SchedClass :=
  match i with
  | .chain _ => .chain
  | .op o _ args =>
      if o.mn == .mulx then .mulx
      else if writesMem i then .store
      else if args.any xargIsMem then .load
      else .other
  | _ => .other

/-- Latency estimate for critical-path height computation. -/
private def instLatency (i : Inst VReg) : Nat :=
  match classify i with
  | .load => 4
  | .mulx => 4
  | .chain => 2
  | .store => 1
  | .other => 1

/-- Whether `i` must precede `j` in the conservative DAG (`i` before `j` in
original program order and `!canSwap i j`). -/
private def mustPrecede (i j : Inst VReg) : Bool :=
  !canSwap i j

/-- Compute a list-scheduled target permutation (list of original indices `0..n-1`)
for a schedulable segment `seg` (capped at `maxSegLen = 48` for compile-time speed). -/
private def planOrder (seg : Array (Inst VReg)) : Array Nat := Id.run do
  let n := seg.size
  if n ≤ 1 || n > 48 then
    return Array.ofFn (n := n) fun i => i.val
  -- Build DAG edges `u → v` (`u < v` and `mustPrecede seg[u] seg[v]`).
  let mut succs : Array (Array Nat) := Array.replicate n #[]
  let mut indeg : Array Nat := Array.replicate n 0
  for u in [:n] do
    for v in [u + 1 : n] do
      if mustPrecede seg[u]! seg[v]! then
        succs := succs.modify u (·.push v)
        indeg := indeg.modify v (· + 1)
  -- Bottom-up critical-path height.
  let mut height : Array Nat := Array.replicate n 0
  for k in [:n] do
    let u := n - 1 - k
    let mut best := 0
    for v in succs[u]! do
      if height[v]! > best then best := height[v]!
    height := height.set! u (instLatency seg[u]! + best)
  -- Greedy list scheduling with `mulx`/load ↔ `chain` interleaving.
  let mut scheduled : Array Bool := Array.replicate n false
  let mut out : Array Nat := #[]
  let mut lastCls : SchedClass := .other
  for _ in [:n] do
    let mut bestIdx : Option Nat := none
    let mut bestScore : Nat := 0
    for u in [:n] do
      if !scheduled[u]! && indeg[u]! == 0 then
        let cls := classify seg[u]!
        let interleaveBonus : Nat :=
          match lastCls, cls with
          | .chain, .mulx => 40
          | .chain, .load => 35
          | .mulx, .chain => 40
          | .load, .chain => 25
          | .load, .mulx => 30
          | _, .load => 20
          | _, .mulx => 18
          | _, .store => 0
          | _, _ => 10
        let score := height[u]! * 16 + interleaveBonus
        match bestIdx with
        | none => bestIdx := some u; bestScore := score
        | some b =>
            if score > bestScore || (score == bestScore && u < b) then
              bestIdx := some u; bestScore := score
    match bestIdx with
    | none => break
    | some u =>
        scheduled := scheduled.set! u true
        out := out.push u
        lastCls := classify seg[u]!
        for v in succs[u]! do
          indeg := indeg.modify v (· - 1)
  if out.size == n then out else Array.ofFn (n := n) fun i => i.val

/-- Convert a target permutation `target` of `[0..n-1]` into a sequence of
adjacent swap indices transforming `[0..n-1]` into `target` (each step bubbles
the next desired original index leftward into its slot). -/
private def orderToSwaps (target : Array Nat) : List Nat := Id.run do
  let n := target.size
  let mut cur : Array Nat := Array.ofFn (n := n) fun i => i.val
  let mut swaps : Array Nat := #[]
  for pos in [:n] do
    let want := target[pos]!
    let mut found := pos
    for j in [pos : n] do
      if cur[j]! == want then
        found := j
        break
    let mut j := found
    for _ in [:n] do
      if j ≤ pos then break
      let k := j - 1
      let a := cur[k]!
      let b := cur[j]!
      cur := (cur.set! k b).set! j a
      swaps := swaps.push k
      j := k
  return swaps.toList

/-- Schedule one contiguous schedulable segment, gated by `applyValidSwaps`. -/
def scheduleSeg (seg : List (Inst VReg)) : List (Inst VReg) :=
  if seg.length ≤ 1 then seg
  else
    let arr := seg.toArray
    -- Fast skip: only schedule segments containing at least one load, `mulx`, or `.chain`.
    let interesting := arr.any fun i =>
      match classify i with | .load | .mulx | .chain => true | _ => false
    if !interesting then seg
    else
      let target := planOrder arr
      let swaps := orderToSwaps target
      if swaps.isEmpty then seg
      else applyValidSwaps seg swaps

/-- Partition a block body into alternating schedulable segments and singleton
barrier instructions, scheduling each schedulable segment with `scheduleSeg`. -/
def scheduleBodyAux : List (Inst VReg) → List (Inst VReg) → List (Inst VReg)
  | accRev, [] =>
      if accRev.isEmpty then [] else scheduleSeg accRev.reverse
  | accRev, i :: rest =>
      if isSchedInst i then
        scheduleBodyAux (i :: accRev) rest
      else
        let pfx := if accRev.isEmpty then [] else scheduleSeg accRev.reverse
        pfx ++ [i] ++ scheduleBodyAux [] rest

/-- Schedule a block body via translation-validated adjacent swaps. -/
def scheduleBody (is : List (Inst VReg)) : List (Inst VReg) :=
  scheduleBodyAux [] is

/-- Schedule every block of a function. -/
def optFunc (f : Func VReg) : Func VReg :=
  { f with blocks := f.blocks.map fun b => { b with body := (scheduleBody b.body.toList).toArray } }

/-- Schedule every function of an Xv program. -/
def optProgram (p : VProgram) : VProgram :=
  { p with funcs := p.funcs.map optFunc }

end IxCC.Xv.Select.Schedule
