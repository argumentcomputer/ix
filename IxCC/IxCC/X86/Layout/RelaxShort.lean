import IxCC.X86.Compact
import IxCC.X86.Layout.Linearize

/-!
# Certified short `rel8` relaxation and 16-byte block/loop alignment

Given a linearized x86-64 `Program`, this pass computes an `EncodingPlan`:

1. **Short `rel8` branch/jump relaxation** (`relaxShort`): iteratively shrinks
   eligible `jcc rel32` (6B) → `jcc rel8` (2B, saving 4B) and `jmp rel32` (5B)
   → `jmp rel8` (2B, saving 3B) whenever the target displacement fits in signed
   8-bit range `[-128, 127]`.
2. **Certified 16-byte loop-header and entry alignment** (`computeAlignment`):
   detects back-edge targets (`target ≤ src`) and function/export entries and
   inserts minimal canonical multi-byte NOP padding (`padForAlign`, always `≠ 1`)
   so every aligned block begins at an exact multiple of `alignBytes`.
3. **Opt-in gating** (`LayoutOpts`): defaults to all optimizations disabled
   (`EncodingPlan.default`), preserving 100% golden-fixture compatibility when
   not explicitly enabled.

Because `EncodingPlan` is validated fail-closed by `StreamCompact.encodeWith`
(`StreamCompact.checkWithIndexed` / `checkWithK`), every emitted byte stream
carries a machine-checked `StreamCompact.Valid` certificate.
-/

namespace IxCC.X86.Layout

open IxCC.X86 IxCC.X86.Compact IxCC.X86.Stream IxCC.X86.StreamCompact

/-- Code-layout optimization controls for `Layout.runWith`. All options default
to `false` so baseline `rel32` unaligned codegen is unchanged unless opted in. -/
structure LayoutOpts where
  /-- Shrink in-range `jcc rel32` and `jmp rel32` to 2-byte `rel8` forms. -/
  relaxShort : Bool := false
  /-- Align loop headers (targets of back-edges `target ≤ src`) to `alignBytes`. -/
  alignLoops : Bool := false
  /-- Align function and export entry blocks to `alignBytes`. -/
  alignEntries : Bool := false
  /-- Alignment boundary in bytes (typically 16). -/
  alignBytes : Nat := 16
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Summary statistics of an `EncodingPlan` applied to a program. -/
structure CompactStats where
  baselineBytes : Nat
  compactBytes : Nat
  shortJccCount : Nat
  shortJmpCount : Nat
  alignedBlockCount : Nat
  totalPadBytes : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## Loop-header and function-entry detection -/

/-- Ordered intra-procedural terminator successors of block `b` for DFS loop-header
detection: fallthrough / lower-index hot paths are explored before taken / cold paths
so return edges from cold slow paths (`cold → hot join`) and diamond/peel backward
merges are classified as cross-edges rather than loop back-edges. -/
def layoutDfsSuccs (b : Block) : List Nat :=
  match b.terminator with
  | .jump t | .tailCall t => [t.toNat]
  | .branch _ _ _ yes no .fall => [no.toNat, yes.toNat]
  | .branch _ _ _ yes no .rel32 =>
      if no.toNat ≤ yes.toNat then [no.toNat, yes.toNat] else [yes.toNat, no.toNat]
  | .ret | .externBlob _ => []

private def collectCallEntriesAux (n : Nat) : List Instr → NatSet → NatSet
  | [], acc => acc
  | .call t :: rest, acc =>
      let acc' := if t.toNat < n then acc.insert t.toNat else acc
      collectCallEntriesAux n rest acc'
  | _ :: rest, acc => collectCallEntriesAux n rest acc

private def buildDfsGraphAux (n : Nat) :
    Nat → List Block → NatMap (List Nat) → NatSet → NatMap (List Nat) × NatSet
  | _, [], sm, es => (sm, es)
  | i, b :: rest, sm, es =>
      buildDfsGraphAux n (i + 1) rest (sm.insert i (layoutDfsSuccs b))
        (collectCallEntriesAux n b.instructions.toList es)

/-- Iterative explicit-stack DFS over `succMap` recording true natural-loop headers:
blocks targeted by a DFS back-edge (`t ∈ onPath ∧ t ≤ b`). Pure structural recursion
on fuel (`3 * n + 1` suffices since each block is pushed at most once with ≤ 2 edges)
so both runtime and kernel-recheck paths share the exact same algorithm. -/
private def dfsLoopHeadersAux (n : Nat) (succMap : NatMap (List Nat)) :
    Nat → List (Nat × List Nat) → NatSet → NatSet → NatMap Bool → NatSet × NatMap Bool
  | 0, _, _, seen, headers => (seen, headers)
  | _, [], _, seen, headers => (seen, headers)
  | fuel + 1, (b, []) :: rest, onPath, seen, headers =>
      dfsLoopHeadersAux n succMap fuel rest (onPath.erase b) seen headers
  | fuel + 1, (b, t :: ts) :: rest, onPath, seen, headers =>
      if t < n then
        if onPath.contains t then
          let headers' := if t ≤ b then headers.insert t true else headers
          dfsLoopHeadersAux n succMap fuel ((b, ts) :: rest) onPath seen headers'
        else if seen.contains t then
          dfsLoopHeadersAux n succMap fuel ((b, ts) :: rest) onPath seen headers
        else
          let tSuccs := (succMap.get? t).getD []
          dfsLoopHeadersAux n succMap fuel ((t, tSuccs) :: (b, ts) :: rest)
            (onPath.insert t) (seen.insert t) headers
      else
        dfsLoopHeadersAux n succMap fuel ((b, ts) :: rest) onPath seen headers

private def dfsRootsAux (n fuel : Nat) (succMap : NatMap (List Nat)) :
    List Nat → NatSet → NatMap Bool → NatSet × NatMap Bool
  | [], seen, headers => (seen, headers)
  | r :: rest, seen, headers =>
      if r < n && !seen.contains r then
        let rSuccs := (succMap.get? r).getD []
        let (seen', headers') :=
          dfsLoopHeadersAux n succMap fuel [(r, rSuccs)]
            (({} : NatSet).insert r) (seen.insert r) headers
        dfsRootsAux n fuel succMap rest seen' headers'
      else
        dfsRootsAux n fuel succMap rest seen headers

/-- Kernel-evaluable natural loop-header map: detects true DFS back-edge targets
(`t ∈ onPath ∧ t ≤ src`) exploring function entries first and fallthrough/hot edges
before taken/cold edges, so cold slow-path return edges and diamond joins are never
falsely aligned as loop headers. -/
def loopHeaderMapK (program : Program) : NatMap Bool :=
  let n := program.blocks.size
  let initEntries : NatSet :=
    if program.entry.toNat < n then ({} : NatSet).insert program.entry.toNat else {}
  let (succMap, entrySet) := buildDfsGraphAux n 0 program.blocks.toList ∅ initEntries
  let fuel := 3 * n + 2
  let (seen1, hdrs1) := dfsRootsAux n fuel succMap entrySet.toList {} ∅
  (dfsRootsAux n fuel succMap (List.range n) seen1 hdrs1).2

/-- Identify true loop headers: blocks targeted by a DFS back-edge (`target ≤ src`
with `target` an ancestor on the active hot-first DFS path). -/
def loopHeaderFlags (program : Program) : Array Bool :=
  let m := loopHeaderMapK program
  (List.range program.blocks.size).toArray.map fun i => (m.get? i).getD false

/-- Identify function/call entry blocks directly from a linearized program:
the program's entry block plus every internal `.call` target (and optionally
non-zero `.tailCall` entry targets). -/
def callEntryFlags (program : Program) : Array Bool := Id.run do
  let n := program.blocks.size
  let mut flags := Array.replicate n false
  if program.entry.toNat < n then
    flags := flags.set! program.entry.toNat true
  for i in List.range n do
    for instr in program.blocks[i]!.instructions do
      match instr with
      | .call t =>
          if t.toNat < n then flags := flags.set! t.toNat true
      | _ => pure ()
  return flags

/-- Identify function/export entries from a `Shape` and renumbering map `pos`,
plus `program.entry` and all internal `.call` targets. -/
def entryFlagsForLayout (program : Program) (shape : Shape) (pos : NatMap Nat) :
    Array Bool := Id.run do
  let n := program.blocks.size
  let mut flags := callEntryFlags program
  for r in shape.roots do
    match pos.get? r with
    | some idx => if idx < n then flags := flags.set! idx true
    | none => pure ()
  for g in shape.groups do
    match g.entry with
    | some e =>
        match pos.get? e with
        | some idx => if idx < n then flags := flags.set! idx true
        | none => pure ()
    | none => pure ()
  return flags

/-- Build the per-block alignment predicate array according to `opts`. -/
def alignedFlags (program : Program) (entries : Array Bool) (opts : LayoutOpts) : Array Bool :=
  let n := program.blocks.size
  let loops := if opts.alignLoops then loopHeaderFlags program else Array.replicate n false
  (List.range n).toArray.map fun i =>
    (opts.alignLoops && loops[i]?.getD false) ||
    (opts.alignEntries && entries[i]?.getD false)

/-! ## Single-pass block alignment -/

/-- Forward pass setting `padBefore` on every block `i` where `aligned i = true`
so `blockStartWith program result i % alignBytes = 0`. Preserves `jccShort` and
`jmpShort` flags on every block. -/
def alignLoop (program : Program) (aligned : Nat → Bool) (alignBytes : Nat) (plan : EncodingPlan)
    (i cursor : Nat) (acc : Array BlockEnc) : Array BlockEnc :=
  if h : i < program.blocks.size then
    let enc := plan.at i
    let pad := if aligned i then padForAlign cursor alignBytes else 0
    let enc' : BlockEnc := { enc with padBefore := pad }
    let nextCursor := cursor + blockSlotSizeWith enc' program.blocks[i]
    alignLoop program aligned alignBytes plan (i + 1) nextCursor (acc.push enc')
  else acc
termination_by program.blocks.size - i

def computeAlignment (program : Program) (aligned : Nat → Bool) (alignBytes : Nat)
    (plan : EncodingPlan) : EncodingPlan :=
  { blocks := alignLoop program aligned alignBytes plan 0 0 (Array.mkEmpty program.blocks.size) }

/-! ## Short `rel8` relaxation -/

/-- Check if a displacement from `nextOffset` to `targetOffset` fits in signed 8-bit range. -/
private def fits8At (nextOffset targetOffset : Nat) : Bool :=
  Encode.fitsSigned8 ((targetOffset : Int) - (nextOffset : Int))

def shrinkStepNoAlignGo (program : Program) (plan : EncodingPlan) (idx : CompactIndex)
    (i : Nat) (changed : Bool) (acc : Array BlockEnc) : Array BlockEnc × Bool :=
  if h : i < program.blocks.size then
    let block := program.blocks[i]
    let enc := plan.at i
    let start := idx.starts[i]?.getD 0
    let bodyBytes := (idx.blocks[i]?.getD default).bodyBytes
    let termOff := start + bodyBytes
    let enc' : BlockEnc :=
      match block.terminator with
      | .jump target =>
          let jmpF := !block.instructions.isEmpty && target.toNat == i + 1 &&
            target.toNat < program.blocks.size
          let jmpS :=
            if jmpF then false
            else if enc.jmpShort then true
            else
              match idx.starts[target.toNat]? with
              | some tgt => fits8At (termOff + 2) tgt
              | none => false
          { jccShort := false, jmpShort := jmpS, jmpFall := jmpF, padBefore := 0 }
      | .tailCall target =>
          let jmpS :=
            if enc.jmpShort then true
            else
              match idx.starts[target.toNat]? with
              | some tgt => fits8At (termOff + 2) tgt
              | none => false
          { jccShort := false, jmpShort := jmpS, jmpFall := false, padBefore := 0 }
      | .branch producer args _ yes no .rel32 =>
          let pSize := (Encode.encodeOp producer args).size
          let jccS :=
            if enc.jccShort then true
            else
              match idx.starts[yes.toNat]? with
              | some tgt => fits8At (termOff + pSize + 2) tgt
              | none => false
          let jccLen := if jccS then 2 else 6
          let jmpS :=
            if enc.jmpShort then true
            else
              match idx.starts[no.toNat]? with
              | some tgt => fits8At (termOff + pSize + jccLen + 2) tgt
              | none => false
          { jccShort := jccS, jmpShort := jmpS, padBefore := 0 }
      | .branch producer args _ yes _ .fall =>
          let pSize := (Encode.encodeOp producer args).size
          let jccS :=
            if enc.jccShort then true
            else
              match idx.starts[yes.toNat]? with
              | some tgt => fits8At (termOff + pSize + 2) tgt
              | none => false
          { jccShort := jccS, jmpShort := false, padBefore := 0 }
      | .ret | .externBlob _ => { jccShort := false, jmpShort := false, padBefore := 0 }
    shrinkStepNoAlignGo program plan idx (i + 1) (changed || enc' != enc) (acc.push enc')
  else (acc, changed)
termination_by program.blocks.size - i

/-- One monotonic shrink step (no alignment padding): flips `jccShort` / `jmpShort`
from `false` to `true` whenever the current layout puts the target within
signed 8-bit range `[-128, 127]`. Never flips `true` back to `false` and keeps
`padBefore := 0`. -/
def shrinkStepNoAlign (program : Program) (plan : EncodingPlan) : EncodingPlan × Bool :=
  let idx := buildCompactIndex program plan
  let (blocks, changed) :=
    shrinkStepNoAlignGo program plan idx 0 false (Array.mkEmpty program.blocks.size)
  ({ blocks }, changed)

/-- Iterate monotonic `shrinkStepNoAlign` to fixpoint (bounded by fuel). -/
def relaxShortNoAlignLoop (program : Program) : Nat → EncodingPlan → EncodingPlan
  | 0, plan => plan
  | fuel + 1, plan =>
      let (plan', changed) := shrinkStepNoAlign program plan
      if changed then relaxShortNoAlignLoop program fuel plan' else plan'

/-- Monotonic short `rel8` relaxation without alignment padding.
Guaranteed never to increase code size (`relaxShortNoAlign_size_le`). -/
def relaxShortNoAlign (program : Program) (maxIters : Nat := 16) : EncodingPlan :=
  relaxShortNoAlignLoop program maxIters (EncodingPlan.default program.blocks.size)

/-- Whether eliding `.jump (i + 1)` into fallthrough would execute two or more
alignment NOP instructions (`pad ≥ 10`, since `nopLengths k` has length `≥ 2`
iff `k ≥ 10`) before aligned block `nextBlock`. -/
def skipFallForAlign (aligned : Nat → Bool) (alignBytes nextBlock termOff : Nat) : Bool :=
  aligned nextBlock && decide (10 ≤ padForAlign termOff alignBytes)

/-- General relaxation step under an already-aligned layout: enables `rel8`
where the current offsets fit in `[-128, 127]` and widens back to `rel32`
where alignment padding pushed a target out of `[-128, 127]`. -/
def relaxStepGeneral (program : Program) (plan : EncodingPlan)
    (aligned : Nat → Bool := fun _ => false) (alignBytes : Nat := 0) : EncodingPlan × Bool :=
  let idx := buildCompactIndex program plan
  let rec go (i : Nat) (changed : Bool) (acc : Array BlockEnc) : Array BlockEnc × Bool :=
    if h : i < program.blocks.size then
      let block := program.blocks[i]
      let enc := plan.at i
      let start := idx.starts[i]?.getD 0
      let bodyBytes := (idx.blocks[i]?.getD default).bodyBytes
      let termOff := start + bodyBytes
      let enc' : BlockEnc :=
        match block.terminator with
        | .jump target =>
            let jmpF := !block.instructions.isEmpty && target.toNat == i + 1 &&
              target.toNat < program.blocks.size &&
              !skipFallForAlign aligned alignBytes (i + 1) termOff
            let jmpS :=
              if jmpF then false
              else
                match idx.starts[target.toNat]? with
                | some tgt => fits8At (termOff + 2) tgt
                | none => false
            { enc with jccShort := false, jmpShort := jmpS, jmpFall := jmpF }
        | .tailCall target =>
            let jmpS :=
              match idx.starts[target.toNat]? with
              | some tgt => fits8At (termOff + 2) tgt
              | none => false
            { enc with jccShort := false, jmpShort := jmpS, jmpFall := false }
        | .branch producer args _ yes no .rel32 =>
            let pSize := (Encode.encodeOp producer args).size
            let jccS :=
              match idx.starts[yes.toNat]? with
              | some tgt => fits8At (termOff + pSize + 2) tgt
              | none => false
            let jccLen := if jccS then 2 else 6
            let jmpS :=
              match idx.starts[no.toNat]? with
              | some tgt => fits8At (termOff + pSize + jccLen + 2) tgt
              | none => false
            { enc with jccShort := jccS, jmpShort := jmpS }
        | .branch producer args _ yes _ .fall =>
            let pSize := (Encode.encodeOp producer args).size
            let jccS :=
              match idx.starts[yes.toNat]? with
              | some tgt => fits8At (termOff + pSize + 2) tgt
              | none => false
            { enc with jccShort := jccS, jmpShort := false }
        | .ret | .externBlob _ => { enc with jccShort := false, jmpShort := false }
      go (i + 1) (changed || enc' != enc) (acc.push enc')
    else (acc, changed)
  termination_by program.blocks.size - i
  let (blocks, changed) := go 0 false (Array.mkEmpty program.blocks.size)
  ({ blocks }, changed)

/-- Monotonic widening step: ONLY flips `true → false` for any short `rel8`
jump/branch whose displacement exceeds `[-128, 127]` under the current aligned
offsets. Guarantees convergence after alignment. -/
def widenStep (program : Program) (plan : EncodingPlan) : EncodingPlan × Bool :=
  let idx := buildCompactIndex program plan
  let rec go (i : Nat) (changed : Bool) (acc : Array BlockEnc) : Array BlockEnc × Bool :=
    if h : i < program.blocks.size then
      let block := program.blocks[i]
      let enc := plan.at i
      let start := idx.starts[i]?.getD 0
      let bodyBytes := (idx.blocks[i]?.getD default).bodyBytes
      let termOff := start + bodyBytes
      let enc' : BlockEnc :=
        match block.terminator with
        | .jump target =>
            if enc.jmpFall then enc
            else
              let jmpS := enc.jmpShort &&
                match idx.starts[target.toNat]? with
                | some tgt => fits8At (termOff + 2) tgt
                | none => false
              { enc with jmpShort := jmpS }
        | .tailCall target =>
            let jmpS := enc.jmpShort &&
              match idx.starts[target.toNat]? with
              | some tgt => fits8At (termOff + 2) tgt
              | none => false
            { enc with jmpShort := jmpS }
        | .branch producer args _ yes no .rel32 =>
            let pSize := (Encode.encodeOp producer args).size
            let jccS := enc.jccShort &&
              match idx.starts[yes.toNat]? with
              | some tgt => fits8At (termOff + pSize + 2) tgt
              | none => false
            let jccLen := if jccS then 2 else 6
            let jmpS := enc.jmpShort &&
              match idx.starts[no.toNat]? with
              | some tgt => fits8At (termOff + pSize + jccLen + 2) tgt
              | none => false
            { enc with jccShort := jccS, jmpShort := jmpS }
        | .branch producer args _ yes _ .fall =>
            let pSize := (Encode.encodeOp producer args).size
            let jccS := enc.jccShort &&
              match idx.starts[yes.toNat]? with
              | some tgt => fits8At (termOff + pSize + 2) tgt
              | none => false
            { enc with jccShort := jccS }
        | .ret | .externBlob _ => enc
      go (i + 1) (changed || enc' != enc) (acc.push enc')
    else (acc, changed)
  termination_by program.blocks.size - i
  let (blocks, changed) := go 0 false (Array.mkEmpty program.blocks.size)
  ({ blocks }, changed)

private def relaxAlignPhase1 (program : Program) (aligned : Nat → Bool) (alignBytes : Nat) :
    Nat → EncodingPlan → EncodingPlan
  | 0, plan => plan
  | fuel + 1, plan =>
      let (shrunk, _) := relaxStepGeneral program plan aligned alignBytes
      let next := computeAlignment program aligned alignBytes shrunk
      if next == plan then next
      else relaxAlignPhase1 program aligned alignBytes fuel next

private def relaxAlignPhase2 (program : Program) (aligned : Nat → Bool) (alignBytes : Nat) :
    Nat → EncodingPlan → EncodingPlan
  | 0, plan => plan
  | fuel + 1, plan =>
      let (widened, changed) := widenStep program plan
      if changed then
        let next := computeAlignment program aligned alignBytes widened
        relaxAlignPhase2 program aligned alignBytes fuel next
      else plan

/-- Compute a compact & aligned `EncodingPlan` for `program` given a per-block
alignment predicate `aligned` and options `opts`. -/
def planCompact (program : Program) (aligned : Nat → Bool) (opts : LayoutOpts := {}) :
    EncodingPlan :=
  let wantAlign := (opts.alignLoops || opts.alignEntries) && decide (0 < opts.alignBytes)
  if !opts.relaxShort && !wantAlign then
    EncodingPlan.default program.blocks.size
  else if opts.relaxShort && !wantAlign then
    relaxShortNoAlign program
  else if !opts.relaxShort && wantAlign then
    computeAlignment program aligned opts.alignBytes (EncodingPlan.default program.blocks.size)
  else
    let init := computeAlignment program aligned opts.alignBytes (relaxShortNoAlign program)
    let p1 := relaxAlignPhase1 program aligned opts.alignBytes 8 init
    let p2 := relaxAlignPhase2 program aligned opts.alignBytes (2 * program.blocks.size + 1) p1
    computeAlignment program aligned opts.alignBytes p2

/-- Compute an `EncodingPlan` directly from a linearized program (detecting
loop headers and call/program entries automatically). -/
def planForProgram (program : Program) (opts : LayoutOpts := {}) : EncodingPlan :=
  let entries :=
    if opts.alignEntries then callEntryFlags program
    else Array.replicate program.blocks.size false
  let flags := alignedFlags program entries opts
  planCompact program (fun i => flags[i]?.getD false) opts

/-- Compute an `EncodingPlan` from a linearized program, its `Shape`, and its
renumbering map `pos`. -/
def planForLayout (program : Program) (shape : Shape) (pos : NatMap Nat) (opts : LayoutOpts := {}) :
    EncodingPlan :=
  let entries := if opts.alignEntries then entryFlagsForLayout program shape pos
    else Array.replicate program.blocks.size false
  let flags := alignedFlags program entries opts
  planCompact program (fun i => flags[i]?.getD false) opts

/-- Run checked block layout followed by optional short `rel8` relaxation and
block/loop alignment. When `opts = {}` (the default), produces the exact same
program and `EncodingPlan.default`, preserving all existing golden fixtures. -/
def runWith (p : Program) (s : Shape) (o : Order) (opts : LayoutOpts := {}) :
    Except String (Program × NatMap Nat × EncodingPlan) := do
  let (prog, pos) ← Layout.run p s o
  let plan := planForLayout prog s pos opts
  pure (prog, pos, plan)

/-- Gather code-size, short-branch, and alignment statistics for a plan. -/
def compactStats (program : Program) (plan : EncodingPlan) : CompactStats := Id.run do
  let mut shortJcc := 0
  let mut shortJmp := 0
  let mut alignedCount := 0
  let mut padBytes := 0
  for i in List.range program.blocks.size do
    let enc := plan.at i
    if enc.padBefore > 0 then
      alignedCount := alignedCount + 1
      padBytes := padBytes + enc.padBefore
    match program.blocks[i]!.terminator with
    | .jump _ | .tailCall _ =>
        if enc.jmpShort then shortJmp := shortJmp + 1
    | .branch _ _ _ _ _ .rel32 =>
        if enc.jccShort then shortJcc := shortJcc + 1
        if enc.jmpShort then shortJmp := shortJmp + 1
    | .branch _ _ _ _ _ .fall =>
        if enc.jccShort then shortJcc := shortJcc + 1
    | .ret | .externBlob _ => pure ()
  return {
    baselineBytes := Stream.textSize program
    compactBytes := textSizeWith program plan
    shortJccCount := shortJcc
    shortJmpCount := shortJmp
    alignedBlockCount := alignedCount
    totalPadBytes := padBytes
  }

end IxCC.X86.Layout
