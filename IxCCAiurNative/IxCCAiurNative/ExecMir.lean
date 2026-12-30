import IxCCAiurNative.ArtifactDecode
import Aiur.Execution.TailCall
import Std.Data.HashMap

/-!
# `IxCCAiurNative.ExecMir`: Native Execution MIR, Call Policies, & `NoMemo` TCO Analysis

Transforms a validated `CheckedProgram` into `ExecProgram` (`AiurExecMir`):
1. **Call Policy Classification (`ExecCallPolicy`)**: assigns `.noMemo`, `.memoRetained`,
   `.memoKeep`, `.memoAdaptive`, or `.intercept .b2m16` to every `Aiur` function.
2. **Exact `NoMemo → NoMemo` Tail-Call Detection (`detectTailRetSteps`)**: mirrors
   `Aiur.Execution.TailCall` (`runTco_eq_runNormal_rel`), folding `copy`/`jump`/`ret`
   continuations into exact `tailRetSteps` prepaid instruction counts so `LowerExec`
   emits hardware `Lir.Term.tail` (`jmp rel32`) with `O(1)` stack depth!
3. **Closed-Form `DirectMapKind` (all 13 `UInt8` ops) & `DirectHintKind` Recognition**:
   identifies inline `UInt8::*` maps, `"u64.add2"`, `"u64.add3"`, `"u32.*"`, `"bytes_le"`,
   `"ixcc.divmod"`, `"ixcc.divmod64"`, `"io.read"`/`"io.write"`/`"ixvm.io.read"`/`"stark.io.read*"`,
   and `"b2m16.compress"`/`"blake2b512.compress"`.
4. **Basic-Block CFG Construction & Backward Register Liveness (`liveIn`)**: splits
   linear bytecode into reachable basic blocks with exact live-in `Aiur` register lists
   for clean SSA block-parameter lowering in `LowerExec`.
-/

set_option autoImplicit false

namespace IxCCAiurNative

open Aiur
open Aiur.Execution
open Aiur.Execution.TailCall

/-- Demand intercept kinds recognized by `ExecMir`. -/
inductive InterceptKind where
  /-- RFC 7693 `BLAKE2b-512` / `B2M16` single-block compression intercept. -/
  | b2m16Compress
  deriving Repr, BEq, DecidableEq

/-- Execution policy for one `Aiur` function (extends `TailCall.CallPolicy`). -/
inductive ExecCallPolicy where
  | noMemo
  | memoRetained
  | memoKeep
  | memoAdaptive
  | intercept (kind : InterceptKind)
  deriving Repr, BEq, DecidableEq, Inhabited

def ExecCallPolicy.isNoMemo : ExecCallPolicy → Bool
  | .noMemo => true
  | _ => false

def ExecCallPolicy.isMemo : ExecCallPolicy → Bool
  | .memoRetained | .memoKeep | .memoAdaptive => true
  | _ => false

def ExecCallPolicy.isAdaptive : ExecCallPolicy → Bool
  | .memoAdaptive => true
  | _ => false

/-- All 13 closed-form `UInt8` static map operations (matching `Aiur/Library/U8.lean`
and `crates/aiur/src/execute/dispatch.rs`). -/
inductive DirectMapKind where
  | fromField
  | rangePair
  | rawXor
  | rawAnd
  | rawOr
  | rawLt
  | rawAdd
  | rawSub
  | rawMul
  | rawXorSplit4
  | rawXorSplit7
  | rawSumByte
  | rawBitDecomp
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Inline hint kinds handled without dynamic host closures. -/
inductive DirectHintKind where
  | u64Add2
  | u64Add3
  | u32Bytes
  | u32Add
  | u32Sub
  | u32Sub4
  | u32Add3
  | u32AddBytes
  | u32Add3Bytes
  | u32Lt
  | u32LtBytes
  | bytesLe
  | ixccDivmod
  | ixccDivmod64
  | glInv
  | glExt5Inv
  | ioRead (channelId : UInt64) (count : Nat)
  | ioReadAt (count : Nat)
  | ioWrite (count : Nat)
  | b2m16Compress
  | genericTable (channelHash : UInt64)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether an inline `DirectHintKind` is total/infallible on every canonical field input
(no runtime error branch needed when lowered). -/
def DirectHintKind.isInfallible : DirectHintKind → Bool
  | .u32Bytes | .u32Sub4 | .u32LtBytes | .bytesLe => true
  | _ => false

/-- Configuration for `ExecMir` policy selection and adaptive memo thresholds. -/
structure ExecConfig where
  /-- Default call policy for non-TCO functions (default `.memoRetained`). -/
  defaultMemoPolicy : ExecCallPolicy := .memoRetained
  /-- When `true`, automatically mark tail-recursive functions as `.noMemo` for hardware TCO. -/
  autoNoMemoTailLoops : Bool := true
  /-- Optional per-function policy override (by exact function name). -/
  policyOverride : String → Option ExecCallPolicy := fun _ => none
  /-- Row-count window before `MemoAdaptive` triggers `O(1)` zero-`memset` epoch eviction. -/
  adaptiveEvictRows : Nat := 2048
  /-- Maximum rows per memo table slab (must be `< 2^20` for `(epoch12, row20)` packing). -/
  memoTableCap : Nat := 16384
  /-- Maximum rows per width-bucketed interned `Memory` ROM slab (default `16384`). -/
  romTableCap : Nat := 16384
  /-- Enable `B2M16` native demand intercept recognition. -/
  enableB2M16Intercept : Bool := true
  deriving Inhabited

/-- Recognize standard `UInt8::*` static map names. -/
def classifyDirectMap (name : String) : Option DirectMapKind :=
  let short := (name.splitOn "::").getLastD name
  match short with
  | "from_field" => some .fromField
  | "range_pair" => some .rangePair
  | "raw_xor" => some .rawXor
  | "raw_and" => some .rawAnd
  | "raw_or" => some .rawOr
  | "raw_lt" => some .rawLt
  | "raw_add" => some .rawAdd
  | "raw_sub" => some .rawSub
  | "raw_mul" => some .rawMul
  | "raw_xor_split4" => some .rawXorSplit4
  | "raw_xor_split7" => some .rawXorSplit7
  | "raw_sum_byte" => some .rawSumByte
  | "raw_bit_decomposition" => some .rawBitDecomp
  | _ => none

/-- Parse decimal digits from a string suffix, returning `none` if empty or invalid. -/
private def parseDecNat? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toNat?

/-- Recognize standard `Aiur` / `IxVM` / `B2M16` hint channels. -/
def classifyDirectHint (channel : String) (keyWidth outWidth : Nat) : DirectHintKind :=
  match channel with
  | "u64.add2" => if keyWidth == 16 && outWidth == 8 then .u64Add2 else .genericTable (hashChannelName channel)
  | "u64.add3" => if keyWidth == 24 && outWidth == 8 then .u64Add3 else .genericTable (hashChannelName channel)
  | "u32.bytes" => if keyWidth == 1 && outWidth == 4 then .u32Bytes else .genericTable (hashChannelName channel)
  | "u32.add" =>
      if keyWidth == 2 && outWidth == 2 then .u32Add
      else if keyWidth == 8 && outWidth == 4 then .u32AddBytes
      else .genericTable (hashChannelName channel)
  | "u32.sub" =>
      if keyWidth == 2 && outWidth == 2 then .u32Sub
      else if keyWidth == 2 && outWidth == 4 then .u32Sub4
      else .genericTable (hashChannelName channel)
  | "u32.add3" =>
      if keyWidth == 3 && outWidth == 2 then .u32Add3
      else if keyWidth == 12 && outWidth == 4 then .u32Add3Bytes
      else .genericTable (hashChannelName channel)
  | "u32.lt" =>
      if keyWidth == 2 && outWidth == 1 then .u32Lt
      else if keyWidth == 2 && outWidth == 12 then .u32LtBytes
      else .genericTable (hashChannelName channel)
  | "bytes_le" => .bytesLe
  | "ixcc.divmod" => if keyWidth == 2 && outWidth == 2 then .ixccDivmod else .genericTable (hashChannelName channel)
  | "ixcc.divmod64" => if keyWidth == 3 && outWidth == 2 then .ixccDivmod64 else .genericTable (hashChannelName channel)
  | "goldilocks.inverse" => if keyWidth == 1 && outWidth == 1 then .glInv else .genericTable (hashChannelName channel)
  | "goldilocks.ext5_inverse" => if keyWidth == 5 && outWidth == 5 then .glExt5Inv else .genericTable (hashChannelName channel)
  | "ixvm.io.read" | "io.read" => if keyWidth == 2 then .ioReadAt outWidth else .ioRead 0 outWidth
  | "stark.io.read1" => if keyWidth == 2 then .ioReadAt 1 else .ioRead 1 1
  | "stark.io.read8" => if keyWidth == 2 then .ioReadAt 8 else .ioRead 1 8
  | "stark.io.read64" => if keyWidth == 2 then .ioReadAt 64 else .ioRead 1 64
  | "io.write" => .ioWrite keyWidth
  | "b2m16.compress" | "blake2b512.compress" =>
      if keyWidth == 50 && outWidth == 16 then .b2m16Compress
      else .genericTable (hashChannelName channel)
  | _ =>
      if channel.startsWith "io.read." then
        match parseDecNat? (channel.drop 8).toString with
        | some cid => .ioRead (UInt64.ofNat cid) outWidth
        | none => .genericTable (hashChannelName channel)
      else
        .genericTable (hashChannelName channel)

/-! ## Tail-Return Suffix Folding (`detectTailRetSteps`) -/

/-- Starting at `pc` after a call writing `destRegs`, follow pure `copy`/`jump` chains
until `ret retRegs`. Returns `some retSteps` (`≥ 1`) iff the continuation immediately
returns the exact `destRegs` values in order with zero side effects or errors.
Matches `Aiur.Execution.TailCall.MachineSpec.tailRetSound`. -/
def detectTailRetSteps (code : Array (Instruction UInt64)) (startPc : Nat)
    (destRegs : List Register) : Option Nat :=
  let rec go (fuel pc steps : Nat) (origin : Std.HashMap Register Register) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
        match code[pc]? with
        | some (.copy ds ss) =>
            let origin' := (ds.zip ss).foldl (init := origin) fun acc (d, s) =>
              match acc[s]? with
              | some orig => acc.insert d orig
              | none => acc.erase d
            go fuel' (pc + 1) (steps + 1) origin'
        | some (.jump target) =>
            go fuel' target (steps + 1) origin
        | some (.ret vals) =>
            let resolved := vals.map fun r => origin[r]?
            if resolved == destRegs.map some then some (steps + 1)
            else none
        | _ => none
  let initOrigin : Std.HashMap Register Register :=
    destRegs.foldl (init := {}) fun acc r => acc.insert r r
  go (code.size + 1) startPc 0 initOrigin

/-- Check whether `fn` contains at least one tail-position call (`detectTailRetSteps.isSome`)
to another function (`callee < numFns`), e.g. a self- or mutually-tail-recursive loop. -/
def hasTailFunctionCall (numFns : Nat) (fn : CheckedFunction) : Bool := Id.run do
  for h : pc in [:fn.code.size] do
    match fn.code[pc] with
    | .call callee _ dsts =>
        if callee < numFns then
          if (detectTailRetSteps fn.code (pc + 1) dsts).isSome then
            return true
    | _ => pure ()
  return false

/-- Check whether `fn` has a self-tail-call or calls only functions that also have tail calls
(closed tail-call clique), avoiding marking non-tail recursive DAG functions like `fib` as `noMemo`. -/
def hasNonTailSelfOrRecCall (fn : CheckedFunction) : Bool := Id.run do
  for h : pc in [:fn.code.size] do
    match fn.code[pc] with
    | .call callee _ dsts =>
        if callee == fn.id then
          if (detectTailRetSteps fn.code (pc + 1) dsts).isNone then
            return true
    | _ => pure ()
  return false

/-- Assign `ExecCallPolicy` to every function in `prog`. -/
def assignPolicies (cfg : ExecConfig) (prog : CheckedProgram) : Array ExecCallPolicy := Id.run do
  let n := prog.functions.size
  let mut policies : Array ExecCallPolicy := Array.mkEmpty n
  for fn in prog.functions do
    let pol :=
      match cfg.policyOverride fn.name with
      | some p => p
      | none =>
          let short := (fn.name.splitOn "::").getLastD fn.name
          if cfg.enableB2M16Intercept &&
              (short == "b2m16_compress_intercept" || fn.name == "B2M16::compress") &&
              fn.inWords == 50 && fn.outWords == 16 then
            .intercept .b2m16Compress
          else if cfg.autoNoMemoTailLoops &&
              hasTailFunctionCall n fn && !hasNonTailSelfOrRecCall fn then
            .noMemo
          else
            cfg.defaultMemoPolicy
    policies := policies.push pol
  return policies

/-! ## `ExecMir` Structured Basic-Block IR -/

/-- Non-terminating `ExecMir` operations inside a basic block. -/
inductive ExecOp where
  | literal (dest : Register) (value : UInt64)
  | copy (dest source : List Register)
  | neg (dest source : Register)
  | binary (dest : Register) (op : BinOp) (left right : Register)
  | guard (pc : Nat) (tests : List (Register × UInt64)) (message : String)
  | callFn (pc : Nat) (callee : Nat) (args dest : List Register)
  | directMap (pc : Nat) (kind : DirectMapKind) (args dest : List Register)
  | tableMap (pc : Nat) (mapIdx : Nat) (args dest : List Register)
  | store (pc : Nat) (bucketIdx : Nat) (width : Nat) (vals : List Register) (dest : Register)
  | load (pc : Nat) (bucketIdx : Nat) (width : Nat) (ptr : Register) (dest : List Register)
  | hint (pc : Nat) (kind : DirectHintKind) (key dest : List Register)
  | assertEq (pc : Nat) (left right : List Register) (runtimeCheck : Bool)
  | ptrEq (dest left right : Register)
  deriving Repr, BEq, Inhabited

/-- Block terminator in `ExecMir`. -/
inductive ExecTerm where
  | jump (targetBlock : Nat)
  | branch (tests : List (Register × UInt64)) (trueBlock falseBlock : Nat)
  | ret (vals : List Register)
  /-- Hardware `NoMemo → NoMemo` tail call (`Lir.Term.tail` → `jmp rel32`) with exact
  folded `retSteps` instruction count debt! -/
  | tailCall (callee : Nat) (args : List Register) (retSteps : Nat)
  | fail (pc : Nat) (message : String)
  deriving Repr, BEq, Inhabited

/-- One basic block in `ExecMir`. -/
structure ExecBlock where
  id : Nat
  startPc : Nat
  ops : Array ExecOp
  term : ExecTerm
  /-- Number of original bytecode instructions executed when traversing this block. -/
  instrCount : Nat
  /-- Sorted deduplicated `Aiur` registers live on entry to this block (`[]` for block 0). -/
  liveIn : List Register := []
  deriving Repr, BEq, Inhabited

/-- One lowered function in `ExecMir`. -/
structure ExecFunction where
  id : Nat
  name : String
  inWords : Nat
  outWords : Nat
  registers : Nat
  policy : ExecCallPolicy
  blocks : Array ExecBlock
  deriving Repr, BEq, Inhabited

/-- Complete `AiurExecMir` program ready for `LowerExec`. -/
structure ExecProgram where
  checked : CheckedProgram
  config : ExecConfig
  functions : Array ExecFunction
  /-- Distinct ROM store/load flat widths (bucket `i` stores rows of width `romWidths[i]`). -/
  romWidths : Array Nat

/-! ## Basic-Block Splitting & Backward Liveness Analysis -/

private def insertSortedUnique (xs : List Nat) (x : Nat) : List Nat :=
  match xs with
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertSortedUnique ys x

private def unionSorted (xs ys : List Nat) : List Nat :=
  ys.foldl insertSortedUnique xs

private def diffSorted (xs defs : List Nat) : List Nat :=
  xs.filter fun r => !defs.contains r

private def opUses : ExecOp → List Register
  | .literal _ _ => []
  | .copy _ ss => ss
  | .neg _ s => [s]
  | .binary _ _ l r => [l, r]
  | .guard _ ts _ => ts.map Prod.fst
  | .callFn _ _ args _ => args
  | .directMap _ _ args _ => args
  | .tableMap _ _ args _ => args
  | .store _ _ _ vals _ => vals
  | .load _ _ _ ptr _ => [ptr]
  | .hint _ _ key _ => key
  | .assertEq _ l r rc => if rc then l ++ r else []
  | .ptrEq _ l r => [l, r]

private def opDefs : ExecOp → List Register
  | .literal d _ => [d]
  | .copy ds _ => ds
  | .neg d _ => [d]
  | .binary d _ _ _ => [d]
  | .guard .. => []
  | .callFn _ _ _ ds => ds
  | .directMap _ _ _ ds => ds
  | .tableMap _ _ _ ds => ds
  | .store _ _ _ _ d => [d]
  | .load _ _ _ _ ds => ds
  | .hint _ _ _ ds => ds
  | .assertEq .. => []
  | .ptrEq d _ _ => [d]

private def termUses : ExecTerm → List Register
  | .jump _ => []
  | .branch ts _ _ => ts.map Prod.fst
  | .ret vals => vals
  | .tailCall _ args _ => args
  | .fail .. => []

private def termSuccs : ExecTerm → List Nat
  | .jump t => [t]
  | .branch _ t f => [t, f]
  | .ret _ | .tailCall .. | .fail .. => []

/-- Compute fixed-point backward `liveIn` for every basic block (bounded structural fuel). -/
private def computeLiveIn (blocks : Array ExecBlock) : Array (List Register) := Id.run do
  let n := blocks.size
  -- Precompute per-block (useBeforeDef, defSet)
  let mut blockUse : Array (List Register) := Array.mkEmpty n
  let mut blockDef : Array (List Register) := Array.mkEmpty n
  for b in blocks do
    let mut uses : List Register := termUses b.term |>.foldl insertSortedUnique []
    let mut defs : List Register := []
    for i in [:b.ops.size] do
      let op := b.ops[b.ops.size - 1 - i]!
      let d := opDefs op
      let u := opUses op
      uses := unionSorted (diffSorted uses d) (u.foldl insertSortedUnique [])
      defs := unionSorted defs (d.foldl insertSortedUnique [])
    blockUse := blockUse.push uses
    blockDef := blockDef.push defs
  let mut liveIn : Array (List Register) := Array.replicate n []
  let maxIters := n * 4 + 8
  for _ in [:maxIters] do
    let mut changed := false
    for idx in [:n] do
      let bIdx := n - 1 - idx
      let b := blocks[bIdx]!
      let mut liveOut : List Register := []
      for s in termSuccs b.term do
        if h : s < liveIn.size then
          liveOut := unionSorted liveOut liveIn[s]
      let newIn := unionSorted blockUse[bIdx]! (diffSorted liveOut blockDef[bIdx]!)
      if newIn != liveIn[bIdx]! then
        liveIn := liveIn.set! bIdx newIn
        changed := true
    if !changed then break
  return liveIn

/-- Lower one `CheckedFunction` into basic blocks with tail-call detection, map/hint
classification, unreachable block pruning, and backward liveness. -/
private def buildExecFunction (prog : CheckedProgram) (policies : Array ExecCallPolicy)
    (romWidthMap : Std.HashMap Nat Nat) (fn : CheckedFunction) : Except String ExecFunction := do
  let numFns := prog.functions.size
  let nCode := fn.code.size
  let myPolicy := policies[fn.id]!
  -- 1. Identify leader PCs
  let mut isLeader : Array Bool := Array.replicate nCode false
  isLeader := isLeader.set! 0 true
  for h : pc in [:nCode] do
    match fn.code[pc] with
    | .jump target =>
        if target < nCode then isLeader := isLeader.set! target true
        if pc + 1 < nCode then isLeader := isLeader.set! (pc + 1) true
    | .branch _ target =>
        if target < nCode then isLeader := isLeader.set! target true
        if pc + 1 < nCode then isLeader := isLeader.set! (pc + 1) true
    | .ret _ | .fail _ =>
        if pc + 1 < nCode then isLeader := isLeader.set! (pc + 1) true
    | .call callee _ dsts =>
        if myPolicy.isNoMemo && callee < numFns && policies[callee]!.isNoMemo then
          if (detectTailRetSteps fn.code (pc + 1) dsts).isSome then
            if pc + 1 < nCode then isLeader := isLeader.set! (pc + 1) true
    | _ => pure ()
  -- Assign dense block IDs to leader PCs
  let mut leaderPcs : Array Nat := #[]
  let mut pcToBlock : Std.HashMap Nat Nat := {}
  for pc in [:nCode] do
    if isLeader[pc]! then
      pcToBlock := pcToBlock.insert pc leaderPcs.size
      leaderPcs := leaderPcs.push pc
  -- 2. Build basic blocks
  let mut rawBlocks : Array ExecBlock := Array.mkEmpty leaderPcs.size
  for bi in [:leaderPcs.size] do
    let startPc := leaderPcs[bi]!
    let endPc := if bi + 1 < leaderPcs.size then leaderPcs[bi + 1]! else nCode
    let mut ops : Array ExecOp := #[]
    let mut term : Option ExecTerm := none
    let mut count : Nat := 0
    for pc in [startPc:endPc] do
      if term.isSome then break
      let some ins := fn.code[pc]? | throw s!"pc {pc} out of bounds"
      count := count + 1
      match ins with
      | .literal d v => ops := ops.push (.literal d v)
      | .copy ds ss => ops := ops.push (.copy ds ss)
      | .neg d s => ops := ops.push (.neg d s)
      | .binary d op l r => ops := ops.push (.binary d op l r)
      | .guard ts msg => ops := ops.push (.guard pc ts msg)
      | .branch ts target =>
          let some falseBlk := pcToBlock[target]?
            | throw s!"missing block for branch target pc {target}"
          let some trueBlk := pcToBlock[pc + 1]?
            | throw s!"missing fallthrough block for branch at pc {pc}"
          if ts.isEmpty then
            term := some (.jump trueBlk)
          else
            term := some (.branch ts trueBlk falseBlk)
      | .jump target =>
          let some tgtBlk := pcToBlock[target]?
            | throw s!"missing block for jump target pc {target}"
          term := some (.jump tgtBlk)
      | .call callee args dsts =>
          if callee < numFns then
            let calleePol := policies[callee]!
            let tailSteps? :=
              if myPolicy.isNoMemo && calleePol.isNoMemo then
                detectTailRetSteps fn.code (pc + 1) dsts
              else none
            match tailSteps? with
            | some k =>
                term := some (.tailCall callee args k)
            | none =>
                ops := ops.push (.callFn pc callee args dsts)
          else
            let mapIdx := callee - numFns
            let some m := prog.maps[mapIdx]? | throw s!"map index {mapIdx} out of range"
            match classifyDirectMap m.name with
            | some kind => ops := ops.push (.directMap pc kind args dsts)
            | none => ops := ops.push (.tableMap pc mapIdx args dsts)
      | .store ty vals d =>
          let w ← tyFlatWidth prog.enums ty
          let bucketIdx := romWidthMap[w]?.getD 0
          ops := ops.push (.store pc bucketIdx w vals d)
      | .load ty ptr dsts =>
          let w ← tyFlatWidth prog.enums ty
          let bucketIdx := romWidthMap[w]?.getD 0
          ops := ops.push (.load pc bucketIdx w ptr dsts)
      | .hint _ _ key dsts ch =>
          let kind := classifyDirectHint ch key.length dsts.length
          ops := ops.push (.hint pc kind key dsts)
      | .assertEq l r a =>
          ops := ops.push (.assertEq pc l r a.runtimeCheck)
      | .ret vals =>
          term := some (.ret vals)
      | .fail msg =>
          term := some (.fail pc msg)
      | .ptrEq d l r =>
          ops := ops.push (.ptrEq d l r)
    let finalTerm ← match term with
      | some t => pure t
      | none =>
          if bi + 1 < leaderPcs.size then pure (.jump (bi + 1))
          else throw s!"function {fn.name}: block {bi} falls off end without ret/jump"
    rawBlocks := rawBlocks.push {
      id := bi, startPc, ops, term := finalTerm, instrCount := count
    }
  -- 3. Prune unreachable blocks via BFS from block 0
  let mut visited : Array Bool := Array.replicate rawBlocks.size false
  let mut queue : Array Nat := #[0]
  visited := visited.set! 0 true
  let mut qHead := 0
  for _ in [:rawBlocks.size] do
    if qHead >= queue.size then break
    let cur := queue[qHead]!
    qHead := qHead + 1
    for s in termSuccs rawBlocks[cur]!.term do
      if s < visited.size && !visited[s]! then
        visited := visited.set! s true
        queue := queue.push s
  let mut oldToNew : Std.HashMap Nat Nat := {}
  let mut compactOrder : Array Nat := #[]
  for i in [:rawBlocks.size] do
    if visited[i]! then
      oldToNew := oldToNew.insert i compactOrder.size
      compactOrder := compactOrder.push i
  let remapTerm (t : ExecTerm) : ExecTerm :=
    match t with
    | .jump tgt => .jump (oldToNew[tgt]?.getD 0)
    | .branch ts tb fb => .branch ts (oldToNew[tb]?.getD 0) (oldToNew[fb]?.getD 0)
    | other => other
  let mut pruned : Array ExecBlock := Array.mkEmpty compactOrder.size
  for newId in [:compactOrder.size] do
    let oldB := rawBlocks[compactOrder[newId]!]!
    pruned := pruned.push { oldB with id := newId, term := remapTerm oldB.term }
  -- 4. Compute exact backward liveness (`liveIn`)
  let liveIns := computeLiveIn pruned
  let mut finalBlocks : Array ExecBlock := Array.mkEmpty pruned.size
  for i in [:pruned.size] do
    let b := pruned[i]!
    finalBlocks := finalBlocks.push { b with liveIn := if i == 0 then [] else liveIns[i]! }
  pure {
    id := fn.id
    name := fn.name
    inWords := fn.inWords
    outWords := fn.outWords
    registers := fn.registers
    policy := myPolicy
    blocks := finalBlocks
  }

/-- Build the complete `ExecProgram` (`AiurExecMir`) from a validated `CheckedProgram`. -/
def buildExecProgram (prog : CheckedProgram) (cfg : ExecConfig := {}) : Except String ExecProgram := do
  -- Collect distinct ROM widths across all store/load instructions
  let mut widthSet : Std.HashMap Nat Nat := {}
  let mut romWidths : Array Nat := #[]
  for fn in prog.functions do
    for ins in fn.code do
      match ins with
      | .store ty _ _ | .load ty _ _ =>
          let w ← tyFlatWidth prog.enums ty
          if !widthSet.contains w then
            widthSet := widthSet.insert w romWidths.size
            romWidths := romWidths.push w
      | _ => pure ()
  let policies := assignPolicies cfg prog
  let mut execFns : Array ExecFunction := Array.mkEmpty prog.functions.size
  for fn in prog.functions do
    execFns := execFns.push (← buildExecFunction prog policies widthSet fn)
  pure { checked := prog, config := cfg, functions := execFns, romWidths }

end IxCCAiurNative
