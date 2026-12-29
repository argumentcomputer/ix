import IxCC.Xv.Operands
import IxCC.Xv.WellFormed
import IxCC.Xv.XlSemantics

/-!
# Analyses for the allocator (untrusted)

Precise liveness, loop depth, spill weights and register hints over an Xv
function. The allocator is `produce` code (D17): it may use hash
maps and arrays, and nothing here needs to be right for soundness, since the
validator re-checks the allocation. It must be right for the allocation to
be accepted.

- **Liveness** is the backward data-flow fixpoint over blocks, accelerated via
  precomputed per-block `gen`/`kill` sets, dense `UInt64` bitsets, and a dirty
  worklist so large functions avoid re-scanning block bodies on every iteration.
- **Loop depth** counts the natural loops containing a block using a reusable
  stamp array and worklist (`O(∑ |E(loop_h)|)`).
- **Spill weight** follows regalloc2 (`liveranges.rs:36-52`): each operand
  adds `1000 · 4^depth`, plus 2000 for a definition, 2000 for a `reg` or
  `fixed` constraint and 1000 for `any`.
- **Hints**: the first fixed register each register is used in, and
  whether a register is live across a call (then callee-saved registers
  are preferred). -/

namespace IxCC.Xv.Alloc

open IxCC.Lir (VReg Label Operand Kind Pos Con)

/-- Operands of instruction `i` of a block (`i = body.size`: the terminator). -/
def opsAt (b : Block VReg) (i : Nat) : List (Operand VReg) :=
  if h : i < b.body.size then b.body[i].operands else b.term.operands

def opUses (ops : List (Operand VReg)) : List VReg := (ops.filter (·.kind == .use)).map (·.v)

def opDefs (ops : List (Operand VReg)) : List VReg := (ops.filter (·.kind == .define)).map (·.v)

/-- Whether a nondecreasing sorted position array contains any position `> i` (`O(1)`). -/
@[inline] def hasPosAfter (ps : Array Nat) (i : Nat) : Bool :=
  !ps.isEmpty && ps[ps.size - 1]! > i

/-- Smallest element `> i` in a nondecreasing sorted position array (`O(log |ps|)`). -/
def firstPosAfter (ps : Array Nat) (i : Nat) : Option Nat := Id.run do
  let n := ps.size
  if n == 0 || ps[n - 1]! ≤ i then return none
  if ps[0]! > i then return some ps[0]!
  let mut lo := 0
  let mut hi := n - 1
  for _ in [:64] do
    if lo + 1 ≥ hi then break
    let mid := (lo + hi) >>> 1
    if ps[mid]! > i then hi := mid else lo := mid
  return some ps[hi]!

structure Info where
  /-- Blocks in reverse postorder. -/
  order : Array Label
  preds : Array (List Label)
  depth : Array Nat
  /-- Live on entry, after parameters are bound (parameters that are used
  included). -/
  liveIn : Array (Std.HashSet VReg)
  /-- Live at the end: successors' live-ins (parameters excluded) and edge
  arguments. -/
  liveOut : Array (Std.HashSet VReg)
  /-- Registers live after some call. -/
  crossCall : Std.HashSet VReg
  /-- For each register live across some call, the registers clobbered or
  overwritten by those calls. -/
  callClobbers : Std.HashMap VReg (List X86.GPR) := {}
  /-- Per-register per-block liveness intervals `(blockId, firstPos, lastPos)`. -/
  spans : Std.HashMap VReg (Array (Nat × Nat × Nat)) := {}
  weight : Std.HashMap VReg Nat
  /-- The register of a register's first fixed use. -/
  fixedHint : Std.HashMap VReg X86.GPR
  /-- Whether a block is a loop header (the target of a back edge). -/
  header : Array Bool
  deriving Inhabited

/-- Whether `u` and `v` have overlapping liveness intervals in any block. -/
def Info.interferes (info : Info) (u v : VReg) : Bool :=
  if u == v then true
  else
    let su := info.spans.getD u #[]
    let sv := info.spans.getD v #[]
    su.any fun (b, l1, r1) =>
      sv.any fun (b', l2, r2) =>
        b == b' && l1 ≤ r2 && l2 ≤ r1

/-- The live set at the top of block `b`, given the live set at its end. -/
def liveTop (b : Block VReg) (out : Std.HashSet VReg) : Std.HashSet VReg := Id.run do
  let mut live := out
  let n := b.body.size
  let tops := b.term.operands
  for x in opDefs tops do live := live.erase x
  for x in opUses tops do live := live.insert x
  for k in [:n] do
    let i := n - 1 - k
    let ops := opsAt b i
    for x in opDefs ops do live := live.erase x
    for x in opUses ops do live := live.insert x
  return live

/-- Loop depth of each block and whether it heads a loop. Uses a reusable stamp
array and worklist so each loop body is walked once (`O(∑ |E(loop_h)|)`). -/
def loopDepth (f : Func VReg) (preds : Array (List Label)) : Array Nat × Array Bool := Id.run do
  let n := f.blocks.size
  let g := f.skeleton
  let doms := g.dominators
  let mut depth := Array.replicate n 0
  let mut header := Array.replicate n false
  let mut stamp := Array.replicate n 0
  let mut stampId := 0
  let mut stack : Array Label := Array.mkEmpty 16
  for h in [:n] do
    let latches := (preds[h]!).filter fun b => Lir.Func.dominates doms h b
    if latches.isEmpty then continue
    header := header.set! h true
    stampId := stampId + 1
    stamp := stamp.set! h stampId
    depth := depth.modify h (· + 1)
    stack := stack.shrink 0
    for b in latches do
      if stamp[b]! != stampId then
        stamp := stamp.set! b stampId
        depth := depth.modify b (· + 1)
        stack := stack.push b
    for _ in [:n] do
      match stack.back? with
      | none => break
      | some b =>
          stack := stack.pop
          for p in preds[b]! do
            if stamp[p]! != stampId then
              stamp := stamp.set! p stampId
              depth := depth.modify p (· + 1)
              stack := stack.push p
  return (depth, header)

def spillWeight (depth : Nat) (o : Operand VReg) : Nat :=
  let hot := 1000 * 4 ^ (min depth 10)
  let def_ := if o.kind == .define then 2000 else 0
  let con := match o.con with
    | .any => 1000
    | .reg | .fixed _ => 2000
    | _ => 0
  hot + def_ + con

private def allGprs16 : Array X86.GPR :=
  #[.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
    .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

@[inline] private def gprBit16 (r : X86.GPR) : UInt16 :=
  (1 : UInt16) <<< UInt16.ofNat (match r with
    | .rax => 0 | .rcx => 1 | .rdx => 2 | .rbx => 3
    | .rsp => 4 | .rbp => 5 | .rsi => 6 | .rdi => 7
    | .r8  => 8 | .r9  => 9 | .r10 => 10 | .r11 => 11
    | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15)

private def gprsMask16 (rs : List X86.GPR) : UInt16 :=
  rs.foldl (fun m r => m ||| gprBit16 r) 0

private def mask16ToGprs (m : UInt16) : List X86.GPR := Id.run do
  let mut out : List X86.GPR := []
  for idx in [:16] do
    if (m &&& ((1 : UInt16) <<< UInt16.ofNat idx)) != 0 then
      out := allGprs16[idx]! :: out
  return out

@[inline] private def bsSet (bs : Array UInt64) (id : Nat) : Array UInt64 :=
  let wi := id >>> 6
  let bit := (1 : UInt64) <<< UInt64.ofNat (id &&& 63)
  bs.set! wi (bs[wi]! ||| bit)

@[inline] private def bsClear (bs : Array UInt64) (id : Nat) : Array UInt64 :=
  let wi := id >>> 6
  let bit := (1 : UInt64) <<< UInt64.ofNat (id &&& 63)
  bs.set! wi (bs[wi]! &&& (bit ^^^ 0xFFFFFFFFFFFFFFFF))

private def bsToHashSet (bs : Array UInt64) (vregs : Array VReg) : Std.HashSet VReg := Id.run do
  let mut s : Std.HashSet VReg := {}
  for wi in [:bs.size] do
    let w := bs[wi]!
    if w != 0 then
      let base := wi <<< 6
      let mut rem := w
      let mut bit := 0
      for _ in [:64] do
        if rem == 0 then break
        if (rem &&& 0xFF) == 0 then
          rem := rem >>> 8
          bit := bit + 8
        else
          if (rem &&& 1) != 0 then
            let id := base + bit
            if h : id < vregs.size then
              s := s.insert vregs[id]
          rem := rem >>> 1
          bit := bit + 1
  return s

private def bsToIds (bs : Array UInt64) (nv : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for wi in [:bs.size] do
    let w := bs[wi]!
    if w != 0 then
      let base := wi <<< 6
      let mut rem := w
      let mut bit := 0
      for _ in [:64] do
        if rem == 0 then break
        if (rem &&& 0xFF) == 0 then
          rem := rem >>> 8
          bit := bit + 8
        else
          if (rem &&& 1) != 0 then
            let id := base + bit
            if id < nv then out := out.push id
          rem := rem >>> 1
          bit := bit + 1
  return out

def analyse (f : Func VReg) (env : Option Xl.Env := none) : Info := Id.run do
  let n := f.blocks.size
  let g := f.skeleton
  let order := g.rpo
  let preds := g.preds
  let (depth, header) := loopDepth f preds

  -- Collect dense IDs for all VRegs appearing anywhere in `f`.
  let mut vregs : Array VReg := #[]
  let mut vregToId : Std.HashMap VReg Nat := {}
  let addV (vregs : Array VReg) (m : Std.HashMap VReg Nat) (x : VReg) :
      Array VReg × Std.HashMap VReg Nat :=
    if m.contains x then (vregs, m)
    else (vregs.push x, m.insert x vregs.size)
  for x in f.params do (vregs, vregToId) := addV vregs vregToId x
  for b in [:n] do
    let block := f.blocks[b]!
    for x in block.params do (vregs, vregToId) := addV vregs vregToId x
    let nb := block.body.size
    for i in [:nb + 1] do
      for o in opsAt block i do (vregs, vregToId) := addV vregs vregToId o.v
    for e in block.term.edges do
      for x in e.args do (vregs, vregToId) := addV vregs vregToId x
  let nv := vregs.size
  let words := (nv + 63) >>> 6

  -- Liveness fixpoint: dense UInt64 bitsets + precomputed gen/kill + dirty flags
  -- when matrix fits comfortably (`n * words ≤ 4_000_000`), else precomputed-gen/kill HashSets.
  let (liveIn, liveOut) : Array (Std.HashSet VReg) × Array (Std.HashSet VReg) := Id.run do
    let post := order.reverse
    if words > 0 && n * words ≤ 4000000 then
      let zeroW : Array UInt64 := Array.replicate words 0
      let mut genBits : Array (Array UInt64) := Array.replicate n zeroW
      let mut killBits : Array (Array UInt64) := Array.replicate n zeroW
      let mut keepMask : Array (Array UInt64) := Array.replicate n (Array.replicate words 0xFFFFFFFFFFFFFFFF)
      let mut edgeGenBits : Array (Array UInt64) := Array.replicate n zeroW
      for b in [:n] do
        let block := f.blocks[b]!
        let nb := block.body.size
        let mut gen := zeroW
        let mut kill := zeroW
        let tops := block.term.operands
        for o in tops do
          if o.kind == .define then
            if let some id := vregToId[o.v]? then
              gen := bsClear gen id
              kill := bsSet kill id
        for o in tops do
          if o.kind == .use then
            if let some id := vregToId[o.v]? then
              gen := bsSet gen id
        for k in [:nb] do
          let i := nb - 1 - k
          let ops := opsAt block i
          for o in ops do
            if o.kind == .define then
              if let some id := vregToId[o.v]? then
                gen := bsClear gen id
                kill := bsSet kill id
          for o in ops do
            if o.kind == .use then
              if let some id := vregToId[o.v]? then
                gen := bsSet gen id
        genBits := genBits.set! b gen
        killBits := killBits.set! b kill
        let mut km := Array.replicate words 0xFFFFFFFFFFFFFFFF
        for p in block.params do
          if let some id := vregToId[p]? then
            km := bsClear km id
        keepMask := keepMask.set! b km
        let mut eg := zeroW
        for e in block.term.edges do
          for x in e.args do
            if let some id := vregToId[x]? then
              eg := bsSet eg id
        edgeGenBits := edgeGenBits.set! b eg

      let mut inBits : Array (Array UInt64) := Array.replicate n zeroW
      let mut outBits : Array (Array UInt64) := Array.replicate n zeroW
      let mut dirty : Array Bool := Array.replicate n true
      let mut anyDirty := true
      for _ in [:n + 2] do
        if !anyDirty then break
        anyDirty := false
        for b in post do
          if !dirty[b]! then continue
          dirty := dirty.set! b false
          let block := f.blocks[b]!
          let mut out := edgeGenBits[b]!
          for e in block.term.edges do
            if e.target < n then
              let sIn := inBits[e.target]!
              let sKeep := keepMask[e.target]!
              for wi in [:words] do
                let nw := out[wi]! ||| (sIn[wi]! &&& sKeep[wi]!)
                if nw != out[wi]! then out := out.set! wi nw
          let gen := genBits[b]!
          let kill := killBits[b]!
          let curIn := inBits[b]!
          let mut top := curIn
          let mut inChanged := false
          for wi in [:words] do
            let nw := gen[wi]! ||| (out[wi]! &&& (kill[wi]! ^^^ 0xFFFFFFFFFFFFFFFF))
            if nw != curIn[wi]! then
              top := top.set! wi nw
              inChanged := true
          outBits := outBits.set! b out
          if inChanged then
            inBits := inBits.set! b top
            for p in preds[b]! do
              if !dirty[p]! then
                dirty := dirty.set! p true
            anyDirty := true
      let mut lIn : Array (Std.HashSet VReg) := Array.mkEmpty n
      let mut lOut : Array (Std.HashSet VReg) := Array.mkEmpty n
      for b in [:n] do
        lIn := lIn.push (bsToHashSet inBits[b]! vregs)
        lOut := lOut.push (bsToHashSet outBits[b]! vregs)
      return (lIn, lOut)
    else
      -- Sparse precomputed gen/kill fallback for extreme block×vreg counts.
      let mut genSets : Array (Array VReg) := Array.replicate n #[]
      let mut killSets : Array (Std.HashSet VReg) := Array.replicate n {}
      let mut paramSets : Array (Std.HashSet VReg) := Array.replicate n {}
      let mut edgeArgsArr : Array (Array VReg) := Array.replicate n #[]
      for b in [:n] do
        let block := f.blocks[b]!
        let nb := block.body.size
        let mut gen : Std.HashSet VReg := {}
        let mut kill : Std.HashSet VReg := {}
        for x in opDefs block.term.operands do gen := gen.erase x; kill := kill.insert x
        for x in opUses block.term.operands do gen := gen.insert x
        for k in [:nb] do
          let i := nb - 1 - k
          let ops := opsAt block i
          for x in opDefs ops do gen := gen.erase x; kill := kill.insert x
          for x in opUses ops do gen := gen.insert x
        genSets := genSets.set! b gen.toList.toArray
        killSets := killSets.set! b kill
        let mut ps : Std.HashSet VReg := {}
        for p in block.params do ps := ps.insert p
        paramSets := paramSets.set! b ps
        let mut ea : Array VReg := #[]
        for e in block.term.edges do
          for x in e.args do ea := ea.push x
        edgeArgsArr := edgeArgsArr.set! b ea
      let mut lIn : Array (Std.HashSet VReg) := Array.replicate n {}
      let mut lOut : Array (Std.HashSet VReg) := Array.replicate n {}
      let mut dirty : Array Bool := Array.replicate n true
      let mut anyDirty := true
      for _ in [:n + 2] do
        if !anyDirty then break
        anyDirty := false
        for b in post do
          if !dirty[b]! then continue
          dirty := dirty.set! b false
          let block := f.blocks[b]!
          let mut out : Std.HashSet VReg := {}
          for x in edgeArgsArr[b]! do out := out.insert x
          for e in block.term.edges do
            if e.target < n then
              let ps := paramSets[e.target]!
              for x in lIn[e.target]! do
                if !ps.contains x then out := out.insert x
          let ks := killSets[b]!
          let mut top : Std.HashSet VReg := {}
          for x in out do
            if !ks.contains x then top := top.insert x
          for x in genSets[b]! do top := top.insert x
          let inChanged := top.size != lIn[b]!.size
          lOut := lOut.set! b out
          if inChanged then
            lIn := lIn.set! b top
            for p in preds[b]! do
              dirty := dirty.set! p true
            anyDirty := true
      return (lIn, lOut)

  -- Registers live across calls; call clobbers; block spans; weights; fixed hints.
  let mut isCrossCall : Array Bool := Array.replicate nv false
  let mut callClobMask : Array UInt16 := Array.replicate nv 0
  let mut spansArr : Array (Array (Nat × Nat × Nat)) := Array.replicate nv #[]
  let mut weightArr : Array Nat := Array.replicate nv 0
  let mut fixedHintArr : Array (Option X86.GPR) := Array.replicate nv none
  -- Reusable per-block span tracker (zero HashMap allocations per block).
  let mut loArr : Array Nat := Array.replicate nv 0
  let mut hiArr : Array Nat := Array.replicate nv 0
  let mut touchStamp : Array Nat := Array.replicate nv 0
  let mut stampId : Nat := 0
  let mut touched : Array Nat := Array.mkEmpty 64
  let sysVCallerMask := gprsMask16 X86.SysV.callerSaved.toList

  for b in order do
    let block := f.blocks[b]!
    let nb := block.body.size
    let hasCall := block.body.any fun
      | .call .. | .externCall .. => true
      | _ => false
    if hasCall then
      let mut live := liveOut[b]!
      for x in opDefs block.term.operands do live := live.erase x
      for x in opUses block.term.operands do live := live.insert x
      for k in [:nb] do
        let i := nb - 1 - k
        let ops := opsAt block i
        for x in opDefs ops do live := live.erase x
        let callMask? : Option UInt16 := match block.body[i]! with
          | .call gId .. =>
              some (match env with | some e => gprsMask16 (e.clobbers gId) | none => sysVCallerMask)
          | .externCall .. => some sysVCallerMask
          | _ => none
        if let some baseMask := callMask? then
          let mut defFixedMask := baseMask
          let mut allUseFixedMask : UInt16 := 0
          let mut useFixedList : Array (VReg × UInt16) := #[]
          for o in ops do
            if let .fixed r := o.con then
              let rb := gprBit16 r
              if o.kind == .define then
                defFixedMask := defFixedMask ||| rb
              else
                allUseFixedMask := allUseFixedMask ||| rb
                useFixedList := useFixedList.push (o.v, rb)
          let fullMask := defFixedMask ||| allUseFixedMask
          for x in live do
            if let some id := vregToId[x]? then
              isCrossCall := isCrossCall.set! id true
              let m :=
                if useFixedList.isEmpty then fullMask
                else
                  let hasSelf := useFixedList.any fun (v, _) => v == x
                  if !hasSelf then fullMask
                  else
                    useFixedList.foldl (init := defFixedMask) fun acc (v, rb) =>
                      if v != x then acc ||| rb else acc
              callClobMask := callClobMask.modify id (· ||| m)
        for x in opUses ops do live := live.insert x

    stampId := stampId + 1
    touched := touched.shrink 0
    let touchId (id pos : Nat) (loArr hiArr touchStamp : Array Nat) (touched : Array Nat) :
        Array Nat × Array Nat × Array Nat × Array Nat :=
      if touchStamp[id]! != stampId then
        (loArr.set! id pos, hiArr.set! id pos, touchStamp.set! id stampId, touched.push id)
      else
        let loArr := if pos < loArr[id]! then loArr.set! id pos else loArr
        let hiArr := if pos > hiArr[id]! then hiArr.set! id pos else hiArr
        (loArr, hiArr, touchStamp, touched)

    for x in liveIn[b]! do
      if let some id := vregToId[x]? then
        (loArr, hiArr, touchStamp, touched) := touchId id 0 loArr hiArr touchStamp touched
    for x in block.params do
      if let some id := vregToId[x]? then
        (loArr, hiArr, touchStamp, touched) := touchId id 0 loArr hiArr touchStamp touched
    let db := depth[b]!
    for i in [:nb + 1] do
      for o in opsAt block i do
        if let some id := vregToId[o.v]? then
          (loArr, hiArr, touchStamp, touched) := touchId id (i + 1) loArr hiArr touchStamp touched
          weightArr := weightArr.modify id (· + spillWeight db o)
          if let .fixed r := o.con then
            if o.kind == .use && fixedHintArr[id]!.isNone then
              fixedHintArr := fixedHintArr.set! id (some r)
    for x in block.term.edgeUses do
      if let some id := vregToId[x]? then
        (loArr, hiArr, touchStamp, touched) := touchId id (nb + 1) loArr hiArr touchStamp touched
    for x in liveOut[b]! do
      if let some id := vregToId[x]? then
        (loArr, hiArr, touchStamp, touched) := touchId id (nb + 1) loArr hiArr touchStamp touched
    for e in block.term.edges do
      if let some succ := f.blocks[e.target]? then
        for p in succ.params do
          if let some id := vregToId[p]? then
            (loArr, hiArr, touchStamp, touched) := touchId id nb loArr hiArr touchStamp touched
            (loArr, hiArr, touchStamp, touched) := touchId id (nb + 1) loArr hiArr touchStamp touched
    for id in touched do
      spansArr := spansArr.modify id (·.push (b, loArr[id]!, hiArr[id]!))

  let mut crossCall : Std.HashSet VReg := {}
  let mut callClobbers : Std.HashMap VReg (List X86.GPR) := {}
  let mut spans : Std.HashMap VReg (Array (Nat × Nat × Nat)) := {}
  let mut weight : Std.HashMap VReg Nat := {}
  let mut fixedHint : Std.HashMap VReg X86.GPR := {}
  for id in [:nv] do
    let x := vregs[id]!
    if isCrossCall[id]! then
      crossCall := crossCall.insert x
      callClobbers := callClobbers.insert x (mask16ToGprs callClobMask[id]!)
    let sp := spansArr[id]!
    if !sp.isEmpty then spans := spans.insert x sp
    let w := weightArr[id]!
    if w != 0 then weight := weight.insert x w
    if let some r := fixedHintArr[id]! then fixedHint := fixedHint.insert x r

  return { order, preds, depth, liveIn, liveOut, crossCall, callClobbers, spans, weight, fixedHint, header }

/-- For each register used in block `b`, the positions of its uses (edge
arguments at the terminator's position), in nondecreasing order. Uses
erase-before-insert so array pushes happen in place (`O(1)` amortized). -/
def usePositions (b : Block VReg) : Std.HashMap VReg (Array Nat) := Id.run do
  let n := b.body.size
  let mut m : Std.HashMap VReg (Array Nat) := {}
  for i in [:n + 1] do
    for x in opUses (opsAt b i) do
      let xs := m.getD x #[]
      m := m.erase x
      m := m.insert x (xs.push i)
  for x in b.term.edgeUses do
    let xs := m.getD x #[]
    m := m.erase x
    m := m.insert x (xs.push n)
  return m

end IxCC.Xv.Alloc
