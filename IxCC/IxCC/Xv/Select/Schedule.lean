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

private def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: listSet xs i v

private def listModify {α : Type} : List α → Nat → (α → α) → List α
  | [], _, _ => []
  | x :: xs, 0, f => f x :: xs
  | x :: xs, i + 1, f => x :: listModify xs i f

private def interleaveBonus (lastCls cls : SchedClass) : Nat :=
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

/-- Compute a list-scheduled target permutation (list of original indices `0..n-1`)
for a schedulable segment `seg` (capped at `maxSegLen = 192` for compile-time speed).
Uses pure structural list recursion so Lean's kernel reduces it cleanly (`D17`). -/
private def planOrder (seg : List (Inst VReg)) : List Nat :=
  let n := seg.length
  if n ≤ 1 || n > 192 then
    List.range n
  else
    let idxs := List.range n
    -- Build DAG edges `u → v` (`u < v` and `mustPrecede seg[u] seg[v]`).
    let (succs, indeg0) :=
      idxs.foldl (init := (List.replicate n ([] : List Nat), List.replicate n 0))
        fun (succs, indeg) u =>
          match seg[u]? with
          | none => (succs, indeg)
          | some iu =>
              (List.range (n - (u + 1))).foldl (init := (succs, indeg)) fun (s, d) off =>
                let v := u + 1 + off
                match seg[v]? with
                | some iv =>
                    if mustPrecede iu iv then
                      (listModify s u (v :: ·), listModify d v (· + 1))
                    else (s, d)
                | none => (s, d)
    -- Bottom-up critical-path height.
    let height :=
      idxs.foldl (init := List.replicate n 0) fun h k =>
        let u := n - 1 - k
        let best := (succs.getD u []).foldl (init := 0) fun acc v =>
          let hv := h.getD v 0
          if hv > acc then hv else acc
        let lat := match seg[u]? with | some iu => instLatency iu | none => 1
        listSet h u (lat + best)
    -- Greedy list scheduling with `mulx`/load ↔ `chain` interleaving.
    let (_, _, outRev, _) :=
      idxs.foldl (init := (List.replicate n false, indeg0, ([] : List Nat), SchedClass.other))
        fun (scheduled, indeg, outRev, lastCls) _ =>
          let best :=
            idxs.foldl (init := (none : Option (Nat × Nat))) fun cur u =>
              if !(scheduled.getD u false) && indeg.getD u 0 == 0 then
                let cls := match seg[u]? with | some iu => classify iu | none => .other
                let score := height.getD u 0 * 16 + interleaveBonus lastCls cls
                match cur with
                | none => some (u, score)
                | some (b, bScore) =>
                    if score > bScore || (score == bScore && u < b) then some (u, score) else cur
              else cur
          match best with
          | none => (scheduled, indeg, outRev, lastCls)
          | some (u, _) =>
              let scheduled' := listSet scheduled u true
              let indeg' := (succs.getD u []).foldl (init := indeg) fun d v =>
                listModify d v (· - 1)
              let cls := match seg[u]? with | some iu => classify iu | none => .other
              (scheduled', indeg', u :: outRev, cls)
    let out := outRev.reverse
    if out.length == n then out else idxs

private def findIndexFrom : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, dflt => dflt
  | x :: xs, pos, want, dflt =>
      if x == want then pos else findIndexFrom xs (pos + 1) want dflt

private def bubbleLeft : Nat → List Nat → Nat → List Nat → List Nat × List Nat
  | 0, cur, _, swapsRev => (cur, swapsRev)
  | fuel + 1, cur, j, swapsRev =>
      let k := j - 1
      let a := cur.getD k 0
      let b := cur.getD j 0
      let cur' := listSet (listSet cur k b) j a
      bubbleLeft fuel cur' k (k :: swapsRev)

/-- Convert a target permutation `target` of `[0..n-1]` into a sequence of
adjacent swap indices transforming `[0..n-1]` into `target` (each step bubbles
the next desired original index leftward into its slot). -/
private def orderToSwaps (target : List Nat) : List Nat :=
  let n := target.length
  let (_, swapsRev) :=
    (List.range n).foldl (init := (List.range n, ([] : List Nat))) fun (cur, swapsRev) pos =>
      let want := target.getD pos pos
      let found := findIndexFrom (cur.drop pos) pos want pos
      bubbleLeft (found - pos) cur found swapsRev
  swapsRev.reverse

/-- Schedule one contiguous schedulable segment, gated by `applyValidSwaps`. -/
def scheduleSeg (seg : List (Inst VReg)) : List (Inst VReg) :=
  if seg.length ≤ 1 then seg
  else
    -- Fast skip: only schedule segments containing at least one load, `mulx`, or `.chain`.
    let interesting := seg.any fun i =>
      match classify i with | .load | .mulx | .chain => true | _ => false
    if !interesting then seg
    else
      let target := planOrder seg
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
  { f with blocks := (f.blocks.toList.map fun b => { b with body := (scheduleBody b.body.toList).toArray }).toArray }

/-- Schedule every function of an Xv program. -/
def optProgram (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFunc).toArray }

end IxCC.Xv.Select.Schedule
