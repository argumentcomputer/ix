import IxCC.Xv.Alloc.Interference

/-!
# Live-range splitting & rematerialization analysis for graph coloring (untrusted)

Two complementary analyses feeding `IxCC.Xv.Alloc.GraphColor`:

1. **Rematerializability & spill-cost refinement (`analyzeRemat`)**:
   identifies single-definition constants (`.zero`, `mov imm`) and address
   computations (`lea`), separating operand-foldable `.any`-only values from
   register-requiring or loop-carried values so `SelectSpill` spills zero-edit
   and low-cost values first instead of hot loop accumulators or base pointers.
2. **Loop-boundary & call-boundary live-range splitting (`buildSplitPlan`)**:
   recovers natural loops from the dominator tree, determines which calls
   execute on every loop iteration versus only on conditional branches, and
   assigns interference-free region-local registers inside hot loops (and
   call-free `.reg`-using join blocks) to globally spilled values. Values that
   were forced onto the stack solely by calls or pressure outside the loop live
   in free caller-saved registers inside the loop body, with at most one reload
   at the loop preheader and zero traffic on the back-edge or call-free fast
   path.

Everything here is untrusted producer code (`Xv.Validate.func` checks the final
`Alloc.Output`) and every loop is explicitly fuel-bounded (zero `partial`). -/

namespace IxCC.Xv.Alloc.GraphColor

open IxCC.Lir (VReg Label Operand Kind Pos Con)

/-- Rematerialization category for a single-definition virtual register. -/
inductive RematKind where
  | none
  /-- Constant materialization (`.zero` or `mov r/m, imm`). -/
  | imm
  /-- Pure address calculation (`lea r, [base + index*scale + disp]`). -/
  | lea
  deriving DecidableEq, Repr, Inhabited

/-- Per-node rematerializability and adjusted spill weights for IRC. -/
structure RematInfo where
  /-- Rematerialization category per graph node (`numNodes`-sized). -/
  kind : Array RematKind := #[]
  /-- True when every non-cold use of node `u` is `.any` (memory-foldable, 0 reload edits). -/
  allAnyUses : Array Bool := #[]
  /-- True when node `u`'s definition accepts `.any` (memory-writable, 0 spill edits). -/
  anyDef : Array Bool := #[]
  /-- True when node `u` is a loop-header block parameter. -/
  isLoopParam : Array Bool := #[]
  /-- Adjusted spill weights for `colorGraph`'s `SelectSpill` heuristic. -/
  effWeight : Array Nat := #[]
  deriving Inhabited

/-- Per-function region splitting and rematerialization plan. -/
structure SplitPlan where
  /-- Per-block region-local target registers for globally spilled vregs. -/
  blockColor : Array (Std.HashMap VReg X86.GPR) := #[]
  /-- Per-block set of vregs known to be invariant (never redefined) inside the
  enclosing loop, safe to keep in both a register and a clean home slot. -/
  loopInvariant : Array (Std.HashSet VReg) := #[]
  /-- Sorted body indices of calls with non-empty clobbers per block. -/
  callPositions : Array (Array Nat) := #[]
  /-- Rematerializability and adjusted spill weights. -/
  remat : RematInfo := {}
  deriving Inhabited

/-- Classify a single-definition instruction as `.imm`, `.lea`, or `.none`. -/
private def classifyInst : Inst VReg → Option (VReg × RematKind)
  | .zero x => some (x, .imm)
  | .op o [x] [.i _] => if o.mn == .mov then some (x, .imm) else none
  | .op o [x] [.m _] => if o.mn == .lea then some (x, .lea) else none
  | _ => none

/-- Analyze rematerializability and compute refined spill weights for `f`. -/
def analyzeRemat (f : Func VReg) (g : Graph) : RematInfo := Id.run do
  let n := g.numNodes
  let numColors := g.numColors
  let mut defCount : Array Nat := Array.replicate n 0
  let mut rawKind : Array RematKind := Array.replicate n .none
  let mut anyDef : Array Bool := Array.replicate n false
  let mut hasRegUse : Array Bool := Array.replicate n false
  let mut isLoopParam : Array Bool := Array.replicate n false
  let mut defDepth : Array Nat := Array.replicate n 0
  let mut maxUseDepth : Array Nat := Array.replicate n 0

  for p in f.params do
    if let some u := g.vregToNode[p]? then
      defCount := defCount.modify u (· + 1)

  for h : b in [:f.blocks.size] do
    let block := f.blocks[b]
    let db := g.depth[b]!
    let isHdr := g.header[b]!
    for p in block.params do
      if let some u := g.vregToNode[p]? then
        defCount := defCount.modify u (· + 1)
        defDepth := defDepth.set! u db
        if isHdr then isLoopParam := isLoopParam.set! u true
    let nb := block.body.size
    for i in [:nb + 1] do
      let ops := opsAt block i
      let tiedUses : List Nat := ops.filterMap fun o => match o.con with | .reuse k => some k | _ => none
      for (o, j) in ops.zipIdx do
        if let some u := g.vregToNode[o.v]? then
          if o.kind == .define then
            defCount := defCount.modify u (· + 1)
            defDepth := defDepth.set! u db
            if o.con == .any then anyDef := anyDef.set! u true
          else
            if !block.cold then
              if db > maxUseDepth[u]! then maxUseDepth := maxUseDepth.set! u db
              let isTied := tiedUses.contains j
              if isTied || o.con == .reg || (match o.con with | .fixed _ => true | _ => false) then
                hasRegUse := hasRegUse.set! u true
      if hi : i < nb then
        if let some (x, k) := classifyInst block.body[i] then
          if let some u := g.vregToNode[x]? then
            rawKind := rawKind.set! u k
    for e in block.term.edges do
      let s := f.blocks[e.target]!
      if !block.cold && !s.cold then
        let ed := min db g.depth[e.target]!
        for (p, a) in s.params.zip e.args do
          if g.liveIn[e.target]!.contains p then
            if let some ua := g.vregToNode[a]? then
              if ed > maxUseDepth[ua]! then maxUseDepth := maxUseDepth.set! ua ed

  let mut kind : Array RematKind := Array.replicate n .none
  let mut allAnyUses : Array Bool := Array.replicate n false
  let mut effWeight : Array Nat := g.weight
  for u in [numColors : n] do
    let k := if defCount[u]! == 1 then rawKind[u]! else .none
    let anyU := !hasRegUse[u]!
    kind := kind.set! u k
    allAnyUses := allAnyUses.set! u anyU
    let mut w := max 1 g.weight[u]!
    if k == .imm && anyDef[u]! && anyU then
      w := max 1 (w / 8)
    else if k != .none && anyU then
      w := max 1 (w / (if defDepth[u]! == 0 then 6 else 4))
    else if k != .none && defDepth[u]! == 0 && maxUseDepth[u]! == 0 then
      w := max 1 (w / 2)
    if isLoopParam[u]! && hasRegUse[u]! then
      w := w * 2
    effWeight := effWeight.set! u w

  return { kind, allAnyUses, anyDef, isLoopParam, effWeight }

/-- Whether block `b` has a clobbering call strictly after instruction `i` and
before the next use of `v` in `b` while `v` remains live across that call. -/
def hasCallBeforeNextUse (plan : SplitPlan) (g : Graph) (b : Label) (i : Nat) (v : VReg) : Bool :=
  match plan.callPositions[b]? with
  | none => false
  | some cpos =>
      match cpos.find? (· > i) with
      | none => false
      | some c =>
          match (g.uses[b]![v]?).bind (·.find? (· > i)) with
          | some u => c < u
          | none => g.liveOut[b]!.contains v

/-- Natural loop descriptor for one header block. -/
private structure LoopInfo where
  header : Label
  depth : Nat
  latches : List Label
  inLoop : Array Bool
  blocks : Array Label
  /-- Blocks inside the loop whose calls execute on every loop iteration. -/
  alwaysCallBlk : Array Bool
  /-- Clobber mask of calls that execute on every iteration of this loop. -/
  alwaysCallClob : UInt16
  /-- VRegs defined (or bound as block parameters) anywhere inside this loop. -/
  redefined : Std.HashSet VReg
  deriving Inhabited

/-- Whether any latch in `latches` is reachable from `header` staying inside
`inLoop` without visiting `avoid`. -/
private def latchReachableAvoiding (f : Func VReg) (inLoop : Array Bool) (header avoid : Label)
    (latches : List Label) : Bool := Id.run do
  if header == avoid then return false
  let n := f.blocks.size
  let mut seen : Array Bool := Array.replicate n false
  seen := seen.set! header true
  let mut stack : Array Label := #[header]
  for _ in [:n * n + n + 1] do
    match stack.back? with
    | none => break
    | some b =>
        stack := stack.pop
        if latches.contains b then return true
        for e in f.blocks[b]!.term.edges do
          let s := e.target
          if s < n && inLoop[s]! && s != avoid && !seen[s]! then
            seen := seen.set! s true
            stack := stack.push s
  return false

/-- Union of call clobber masks for all non-cold calls in `block`. -/
private def blockCallClobMask (env : Xl.Env) (allowRbp : Bool) (block : Block VReg) : UInt16 := Id.run do
  if block.cold then return 0
  let mut mask : UInt16 := 0
  for i in [:block.body.size] do
    let clob? : Option (List X86.GPR) := match block.body[i]! with
      | .call gId .. => some (env.clobbers gId)
      | .externCall .. => some X86.SysV.callerSaved.toList
      | _ => none
    if let some clobList := clob? then
      mask := mask ||| regsMaskIn allowRbp clobList
      for o in block.body[i]!.operands do
        if o.kind == .define then
          if let .fixed r := o.con then
            if let some c := gprToColorIn allowRbp r then
              mask := mask ||| colorBit c
  return mask

/-- Compute natural loops for all headers of `f`, ordered innermost-first. -/
private def computeLoops (env : Xl.Env) (f : Func VReg) (g : Graph) : Array LoopInfo := Id.run do
  let n := f.blocks.size
  let doms := f.skeleton.dominators
  let mut loops : Array LoopInfo := #[]
  for h in [:n] do
    if !g.header[h]! then continue
    let latches := (g.preds[h]!).filter fun b => Lir.Func.dominates doms h b
    if latches.isEmpty then continue
    let mut inLoop := (Array.replicate n false).set! h true
    let mut stack := latches
    for _ in [:n * n + n + 1] do
      match stack with
      | [] => break
      | b :: rest =>
          stack := rest
          if !inLoop[b]! then
            inLoop := inLoop.set! b true
            stack := g.preds[b]! ++ stack
    let mut blocks : Array Label := #[]
    for b in [:n] do
      if inLoop[b]! then blocks := blocks.push b
    let mut alwaysCallBlk := Array.replicate n false
    let mut alwaysCallClob : UInt16 := 0
    for b in blocks do
      let bClob := blockCallClobMask env g.allowRbp f.blocks[b]!
      if bClob != 0 then
        if !latchReachableAvoiding f inLoop h b latches then
          alwaysCallBlk := alwaysCallBlk.set! b true
          alwaysCallClob := alwaysCallClob ||| bClob
    let mut redefined : Std.HashSet VReg := {}
    for b in blocks do
      let blk := f.blocks[b]!
      for p in blk.params do redefined := redefined.insert p
      for i in [:blk.body.size + 1] do
        for x in opDefs (opsAt blk i) do redefined := redefined.insert x
    loops := loops.push {
      header := h, depth := g.depth[h]!, latches, inLoop, blocks
      alwaysCallBlk, alwaysCallClob, redefined
    }
  return loops.qsort fun a b => a.depth > b.depth || (a.depth == b.depth && a.header < b.header)

/-- Pick the best available color from `avail`: prefer an existing inner-loop
color, then a fixed/back-edge hint, then caller-saved registers (0..8) not in
`avoidMask` (e.g. GPRs used by fixed `mulx`/`div`/shift operands in the loop),
then any remaining caller-saved register, and finally callee-saved registers
when `allowFreshCS` permits. -/
private def pickAvailColor (numColors : Nat) (avail : UInt16) (innerHint fixedHint : Option Nat)
    (usedHotCS : UInt16) (allowFreshCS : Bool) (avoidMask : UInt16 := 0) : Option Nat :=
  let ok (c : Nat) : Bool := c < numColors && (avail &&& colorBit c) != 0
  if let some c := innerHint then
    if ok c then some c else fallback ok
  else
    fallback ok
where
  fallback (ok : Nat → Bool) : Option Nat :=
    if let some c := fixedHint then
      if ok c then some c else scan ok
    else
      scan ok
  scan (ok : Nat → Bool) : Option Nat :=
    let callerEnd := min 9 numColors
    let callers := List.range callerEnd
    match callers.find? fun c => ok c && (avoidMask &&& colorBit c) == 0 with
    | some c => some c
    | none =>
        match callers.find? ok with
        | some c => some c
        | none =>
            let cs := (List.range numColors).filter fun c => c ≥ 9
            match cs.find? fun c => ok c && (usedHotCS &&& colorBit c) != 0 with
            | some c => some c
            | none => if allowFreshCS then cs.find? ok else none

/-- Build a loop-boundary and call-boundary live-range splitting plan.
Uses the global interference graph `g` restricted to each loop (and each
call-free `.reg`-using join block) so promoted colors never conflict with
globally colored values, loop-internal fixed constraints, or unconditional
calls. -/
def buildSplitPlan (env : Xl.Env) (f : Func VReg) (g : Graph) (globalColor : Array (Option Nat))
    (remat : RematInfo) (chaos : Chaos) : SplitPlan := Id.run do
  let nBlocks := f.blocks.size
  let numColors := g.numColors
  let allMask := g.allMask
  let numNodes := g.numNodes

  -- Collect clobbering call positions in every block (used even in straight-line code).
  let mut callPositions : Array (Array Nat) := Array.replicate nBlocks #[]
  for h : b in [:nBlocks] do
    let blk := f.blocks[b]
    let mut ps : Array Nat := #[]
    for hi : i in [:blk.body.size] do
      match blk.body[i] with
      | .call gId .. => if !(env.clobbers gId).isEmpty then ps := ps.push i
      | .externCall .. => ps := ps.push i
      | _ => pure ()
    callPositions := callPositions.set! b ps

  if chaos.enabled || numNodes ≤ numColors then
    return {
      blockColor := Array.replicate nBlocks {}
      loopInvariant := Array.replicate nBlocks {}
      callPositions
      remat
    }

  -- Track callee-saved colors already used on hot blocks so splitting avoids
  -- pulling fresh callee-saved saves unless justified.
  let mut usedHotCS : UInt16 := 0
  for h : b in [:nBlocks] do
    if !f.blocks[b].cold then
      for v in g.liveIn[b]! do
        if let some u := g.vregToNode[v]? then
          if let some c := globalColor[u]! then
            if isCalleeSavedColorK numColors c then usedHotCS := usedHotCS ||| colorBit c
      for (v, _) in g.uses[b]! do
        if let some u := g.vregToNode[v]? then
          if let some c := globalColor[u]! then
            if isCalleeSavedColorK numColors c then usedHotCS := usedHotCS ||| colorBit c

  let mut blockColor : Array (Std.HashMap VReg X86.GPR) := Array.replicate nBlocks {}
  let mut loopInvariant : Array (Std.HashSet VReg) := Array.replicate nBlocks {}

  -- 1. Loop-boundary live-range splitting (innermost loops first).
  let loops := computeLoops env f g
  for L in loops do
    let h := L.header
    let hdrBlk := f.blocks[h]!
    let mut inLoopNode : Array Bool := Array.replicate numNodes false
    let mut loopWeight : Array Nat := Array.replicate numNodes 0
    let mut loopRegUses : Array Nat := Array.replicate numNodes 0
    let mut loopFastUses : Array Nat := Array.replicate numNodes 0
    let mut loopFixedMask : Array UInt16 := Array.replicate numNodes 0
    let mut loopFixedHint : Array (Option Nat) := Array.replicate numNodes none
    let mut loopUsedFixedMask : UInt16 := 0

    for b in L.blocks do
      let blk := f.blocks[b]!
      let nb := blk.body.size
      let db := g.depth[b]!
      let isCold := blk.cold
      let blkHasCondCall := !isCold && !callPositions[b]!.isEmpty && !L.alwaysCallBlk[b]!

      for x in g.liveIn[b]! do
        if let some u := g.vregToNode[x]? then inLoopNode := inLoopNode.set! u true
      for x in g.liveOut[b]! do
        if let some u := g.vregToNode[x]? then inLoopNode := inLoopNode.set! u true

      -- Backward liveness walk within `b` for exact loop-local fixed-register conflicts.
      let mut live : Std.HashSet Nat := {}
      for x in g.liveOut[b]! do
        if let some u := g.vregToNode[x]? then live := live.insert u

      for k in [:nb + 1] do
        let i := nb - k
        let ops := opsAt blk i
        let isCallInst : Bool :=
          if hi : i < nb then
            match blk.body[i] with | .call .. | .externCall .. => true | _ => false
          else false
        let ignoreCallClob := isCallInst && (isCold || !L.alwaysCallBlk[b]!)
        let clobMask : UInt16 :=
          if ignoreCallClob then 0
          else if hi : i < nb then
            match blk.body[i] with
            | .call gId .. => regsMaskIn g.allowRbp (env.clobbers gId)
            | .externCall .. => regsMaskIn g.allowRbp X86.SysV.callerSaved.toList
            | _ => 0
          else 0

        let mut defNodes : Array (Operand VReg × Nat) := #[]
        let mut useNodes : Array (Operand VReg × Nat) := #[]
        let tiedUses : List Nat := ops.filterMap fun o => match o.con with | .reuse idx => some idx | _ => none
        for (o, j) in ops.zipIdx do
          if let some u := g.vregToNode[o.v]? then
            inLoopNode := inLoopNode.set! u true
            if o.kind == .define then
              defNodes := defNodes.push (o, u)
            else
              useNodes := useNodes.push (o, u)
            if !isCold then
              let rawW := spillWeight db o
              let effW := if blkHasCondCall then max 1 (rawW / 4) else rawW
              loopWeight := loopWeight.modify u (· + effW)
              if o.kind == .use then
                if !blkHasCondCall then loopFastUses := loopFastUses.modify u (· + 1)
                let isTied := tiedUses.contains j
                if isTied || o.con == .reg || (match o.con with | .fixed _ => true | _ => false) then
                  loopRegUses := loopRegUses.modify u (· + 1)
              if !ignoreCallClob then
                if let .fixed r := o.con then
                  if let some c := gprToColorIn g.allowRbp r then
                    loopUsedFixedMask := loopUsedFixedMask ||| colorBit c
                    if loopFixedHint[u]!.isNone then
                      loopFixedHint := loopFixedHint.set! u (some c)

        let isDefNode (u : Nat) : Bool := defNodes.any fun (_, ud) => ud == u
        let mut liveAcross : Array Nat := #[]
        for u in live do
          if !isDefNode u then liveAcross := liveAcross.push u

        if !isCold then
          if clobMask != 0 then
            for u in liveAcross do
              loopFixedMask := loopFixedMask.modify u (· ||| clobMask)
          for (od, ud) in defNodes do
            if !ignoreCallClob then
              if let .fixed r := od.con then
                if let some c := gprToColorIn g.allowRbp r then
                  for ua in live do
                    if ua != ud then loopFixedMask := loopFixedMask.modify ua (· ||| colorBit c)
          for (ou, uu) in useNodes do
            if !ignoreCallClob then
              if let .fixed r := ou.con then
                if let some c := gprToColorIn g.allowRbp r then
                  for ua in liveAcross do
                    if ua != uu then loopFixedMask := loopFixedMask.modify ua (· ||| colorBit c)
                  for (_, uu2) in useNodes do
                    if uu2 != uu then loopFixedMask := loopFixedMask.modify uu2 (· ||| colorBit c)
                  for (od, ud) in defNodes do
                    if (od.pos == .early || ou.pos == .late) && ud != uu then
                      loopFixedMask := loopFixedMask.modify ud (· ||| colorBit c)

        for (_, ud) in defNodes do live := live.erase ud
        for (_, uu) in useNodes do live := live.insert uu

      -- Back-edge parameter affinity and weight boost.
      if L.latches.contains b && !isCold then
        for e in blk.term.edges do
          if e.target != h then continue
          let ew := 2000 * (4 ^ (min L.depth 6))
          for (p, a) in hdrBlk.params.zip e.args do
            if !g.liveIn[h]!.contains p then continue
            if let (some up, some ua) := (g.vregToNode[p]?, g.vregToNode[a]?) then
              loopWeight := loopWeight.modify up (· + ew)
              loopWeight := loopWeight.modify ua (· + ew)
              if loopFixedHint[up]!.isNone then
                if let some ca := globalColor[ua]! then
                  loopFixedHint := loopFixedHint.set! up (some ca)

    -- Collect colors already taken at the loop header by globally colored live-ins.
    let mut headerUsedColors : UInt16 := 0
    for v in g.liveIn[h]! do
      if let some u := g.vregToNode[v]? then
        if let some c := globalColor[u]! then
          headerUsedColors := headerUsedColors ||| colorBit c

    -- Candidate globally spilled nodes actively used inside `L`.
    let mut cands : Array Nat := #[]
    for u in [numColors : numNodes] do
      if globalColor[u]!.isNone && inLoopNode[u]! && loopWeight[u]! > 0 then
        let v := g.vregs[u - numColors]!
        let isHdrParam := hdrBlk.params.contains v
        if loopFastUses[u]! > 0 || isHdrParam || loopRegUses[u]! > 0 then
          cands := cands.push u

    -- Prioritize loop-header params and `.reg`-using vregs, then descending intra-loop weight
    -- (downweighting `.any`-only rematerializable constants so `.reg` loop vars win first).
    let candScore (u : Nat) : Nat :=
      let v := g.vregs[u - numColors]!
      let base := loopWeight[u]!
      let isHdrParam := hdrBlk.params.contains v
      let tierBoost :=
        if isHdrParam then base * 4
        else if loopRegUses[u]! > 0 then base * 2
        else if remat.kind[u]! != .none && remat.allAnyUses[u]! then max 1 (base / 4)
        else base
      tierBoost
    cands := cands.qsort fun a b =>
      let sa := candScore a
      let sb := candScore b
      sa > sb || (sa == sb && a < b)

    -- Precompute per-node union of already-promoted inner-loop colors across `L.blocks`
    -- for O(1) conflict checks and inner-loop hint reuse at high `maxVRegs`.
    let mut loopBlockColorMask : Array UInt16 := Array.replicate numNodes 0
    let mut loopSelfHint : Array (Option Nat) := Array.replicate numNodes none
    for b in L.blocks do
      for (vw, rw) in blockColor[b]!.toList do
        if let some w := g.vregToNode[vw]? then
          if let some cw := gprToColorIn g.allowRbp rw then
            loopBlockColorMask := loopBlockColorMask.modify w (· ||| colorBit cw)
            if loopSelfHint[w]!.isNone then
              loopSelfHint := loopSelfHint.set! w (some cw)

    let mut promotedColor : Array (Option Nat) := Array.replicate numNodes none
    for u in cands do
      let v := g.vregs[u - numColors]!
      let atHeader := g.liveIn[h]!.contains v
      let mut forbidden : UInt16 := loopFixedMask[u]!
      if atHeader then forbidden := forbidden ||| headerUsedColors
      for w in g.adjList[u]! do
        if inLoopNode[w]! then
          if let some c := globalColor[w]! then
            forbidden := forbidden ||| colorBit c
          if let some c := promotedColor[w]! then
            forbidden := forbidden ||| colorBit c
          forbidden := forbidden ||| loopBlockColorMask[w]!
      let avail := allMask &&& (allMask ^^^ forbidden)
      if avail == 0 then continue
      let innerHint := loopSelfHint[u]!
      let allowFreshCS := hdrBlk.params.contains v || loopRegUses[u]! > 0
      match pickAvailColor numColors avail innerHint loopFixedHint[u]! usedHotCS allowFreshCS loopUsedFixedMask with
      | none => continue
      | some c =>
          let cbit := colorBit c
          promotedColor := promotedColor.set! u (some c)
          loopBlockColorMask := loopBlockColorMask.modify u (· ||| cbit)
          if loopSelfHint[u]!.isNone then
            loopSelfHint := loopSelfHint.set! u (some c)
          if atHeader then headerUsedColors := headerUsedColors ||| cbit
          if isCalleeSavedColorK numColors c then usedHotCS := usedHotCS ||| cbit
          let reg := colorRegs[c]!
          let isInv := atHeader && !L.redefined.contains v
          for b in L.blocks do
            if !blockColor[b]!.contains v then
              blockColor := blockColor.modify b (·.insert v reg)
            if isInv then
              loopInvariant := loopInvariant.modify b (·.insert v)

    -- Coalesce back-edge arguments into the promoted color of their loop-header param.
    for b in L.latches do
      let blk := f.blocks[b]!
      for e in blk.term.edges do
        if e.target != h then continue
        for (p, a) in hdrBlk.params.zip e.args do
          if a == p || !g.liveIn[h]!.contains p then continue
          let (some up, some ua) := (g.vregToNode[p]?, g.vregToNode[a]?) | continue
          let some cp := promotedColor[up]! | continue
          if globalColor[ua]!.isSome || promotedColor[ua]!.isSome then continue
          let cbit := colorBit cp
          if (loopFixedMask[ua]! &&& cbit) != 0 then continue
          let aAtHeader := g.liveIn[h]!.contains a
          if aAtHeader && (headerUsedColors &&& cbit) != 0 then continue
          let mut conflict := false
          for w in g.adjList[ua]! do
            if inLoopNode[w]! then
              if globalColor[w]! == some cp || promotedColor[w]! == some cp ||
                  (loopBlockColorMask[w]! &&& cbit) != 0 then
                conflict := true; break
          if !conflict then
            promotedColor := promotedColor.set! ua (some cp)
            loopBlockColorMask := loopBlockColorMask.modify ua (· ||| cbit)
            if loopSelfHint[ua]!.isNone then
              loopSelfHint := loopSelfHint.set! ua (some cp)
            if aAtHeader then headerUsedColors := headerUsedColors ||| cbit
            let reg := colorRegs[cp]!
            for b2 in L.blocks do
              if !blockColor[b2]!.contains a then
                blockColor := blockColor.modify b2 (·.insert a reg)

  -- 2. Call-free hot join-block splitting for spilled live-ins with `.reg` uses.
  for hb : b in [:nBlocks] do
    let blk := f.blocks[b]
    if blk.cold || g.header[b]! || g.preds[b]!.length ≤ 1 || !callPositions[b]!.isEmpty then continue
    let mut usedAtB : UInt16 := 0
    for v in g.liveIn[b]! do
      if let some u := g.vregToNode[v]? then
        if let some c := globalColor[u]! then usedAtB := usedAtB ||| colorBit c
      if let some r := blockColor[b]![v]? then
        if let some c := gprToColorIn g.allowRbp r then usedAtB := usedAtB ||| colorBit c
    -- Also avoid fixed registers or globally colored defs inside `b`.
    let nb := blk.body.size
    let mut fixedInB : UInt16 := 0
    let mut joinFixedMask : UInt16 := 0
    let mut regUseCount : Std.HashMap VReg Nat := {}
    for i in [:nb + 1] do
      let ops := opsAt blk i
      let tiedUses : List Nat := ops.filterMap fun o => match o.con with | .reuse idx => some idx | _ => none
      for (o, j) in ops.zipIdx do
        if let .fixed r := o.con then
          if let some c := gprToColorIn g.allowRbp r then
            fixedInB := fixedInB ||| colorBit c
            joinFixedMask := joinFixedMask ||| colorBit c
        if o.kind == .define then
          if let some u := g.vregToNode[o.v]? then
            if let some c := globalColor[u]! then fixedInB := fixedInB ||| colorBit c
          if let some r := blockColor[b]![o.v]? then
            if let some c := gprToColorIn g.allowRbp r then fixedInB := fixedInB ||| colorBit c
        else if g.liveIn[b]!.contains o.v then
          let isTied := tiedUses.contains j
          if isTied || o.con == .reg || (match o.con with | .fixed _ => true | _ => false) then
            regUseCount := regUseCount.insert o.v (regUseCount.getD o.v 0 + 1)
    let mut joinCands : Array (VReg × Nat) := #[]
    for (v, cnt) in regUseCount.toList do
      if cnt > 0 && !blockColor[b]!.contains v then
        if let some u := g.vregToNode[v]? then
          if globalColor[u]!.isNone then
            joinCands := joinCands.push (v, cnt)
    joinCands := joinCands.qsort fun x y => x.2 > y.2 || (x.2 == y.2 && x.1 < y.1)
    for (v, _) in joinCands do
      let avail := allMask &&& (allMask ^^^ (usedAtB ||| fixedInB))
      -- Only pick caller-saved registers for non-loop join blocks (zero prologue cost).
      match pickAvailColor numColors avail none none 0 false joinFixedMask with
      | none => break
      | some c =>
          usedAtB := usedAtB ||| colorBit c
          blockColor := blockColor.modify b (·.insert v colorRegs[c]!)

  return { blockColor, loopInvariant, callPositions, remat }

end IxCC.Xv.Alloc.GraphColor
