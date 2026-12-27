import IxCC.Lir.WellFormed
import IxCC.Lir.SplitEdges
import IxCCAiurNative.RuntimeLir

/-!
# `IxCCAiurNative.LowerExec`: `AiurExecMir → IxCC.Lir.Program` Lowering

Lowers a validated `ExecProgram` (`AiurExecMir`) directly into a well-formed `IxCC.Lir.Program`
under the **Hybrid 7-GPR + `r15`-Pinned `AiurThreadCtx` ABI**:
- Every lowered `Aiur` function has `params.length = min(inWords, 7) ≤ 7` (`inArgs = 0` ALWAYS!)
  and `results = 2` (`(status, out0)` + overflow `retBuf[0..M-2]`).
- **`NoMemo → NoMemo` tail calls** emit hardware **`Lir.Term.tail`** (`jmp rel32`, zero stack growth,
  exact `TailCall.lean` `retSteps` instruction-counter accounting!).
- **Memoized functions** (`MemoRetained`, `MemoKeep`, `MemoAdaptive`) emit `O(1)` `(epoch12, row20)`
  `RowIndex` lookup on entry and insert on return with exact multiplicity tracking.
- **`cx_init` & `aiur_entry`** (`.sysvExport` wrappers) bridge cleanly into `IxCC`'s `ProverShell`
  (`OutputMode.rawBytesSlice`, `Lir.Term.trap` fail-closed non-zero exit on `AssertEq`/error!).
-/

set_option autoImplicit false

namespace IxCCAiurNative

open IxCC.Lir
open IxCC.X86.Exe.ThreadShell (ctrlBase)
open IxCC.X86.Exe.Thread.ProverShell (proverSharedArenaBase proverOutPtrOff proverOutLenOff)

/-! ## Reachable-Block Compaction (Preserving Block 0 as Entry) -/

/-- Remove unreachable blocks from a `Lir.Func` via BFS from block `0` and remap all
edge targets densely to `0 .. reachableCount - 1`. Guarantees `Lir.Func.checkSsa`
reachability (condition 4) without altering block `0`. -/
def pruneUnreachableLirBlocks (f : Func) : Func := Id.run do
  let n := f.blocks.size
  if n == 0 then return f
  let mut visited : Array Bool := Array.replicate n false
  let mut queue : Array Nat := #[0]
  visited := visited.set! 0 true
  let mut qHead := 0
  for _ in [:n] do
    if qHead >= queue.size then break
    let cur := queue[qHead]!
    qHead := qHead + 1
    for tgt in f.blocks[cur]!.term.succs do
      if tgt < n && !visited[tgt]! then
        visited := visited.set! tgt true
        queue := queue.push tgt
  let mut remap : Array Nat := Array.replicate n 0
  let mut kept : Array Nat := #[]
  for i in [:n] do
    if visited[i]! then
      remap := remap.set! i kept.size
      kept := kept.push i
  if kept.size == n then return f
  let remapEdge (e : Edge) : Edge :=
    { e with target := remap[e.target]?.getD 0 }
  let remapTerm (t : Term) : Term :=
    t.setEdges (t.edges.map remapEdge)
  let mut newBlocks : Array Block := Array.mkEmpty kept.size
  for oldIdx in kept do
    let b := f.blocks[oldIdx]!
    newBlocks := newBlocks.push { b with term := remapTerm b.term }
  return { f with blocks := newBlocks }

/-! ## Lowering One `ExecFunction` to `IxCC.Lir.Func` -/

/-- Special fast-path lowering for a `B2M16::compress` (`50 → 16` limbs) intercept function:
marshals all 50 Goldilocks limb args into `argBuf`, invokes `fn_b2m16_compress`, and returns
`(0, out0)` + `retBuf[0..14]`. -/
private def lowerB2M16InterceptFunc (fn : ExecFunction) : Func :=
  let nGpr := min fn.inWords 7
  let paramRegs := List.range nGpr
  buildFunc s!"aiur_fn_{fn.id}" paramRegs 2 .internal do
    -- Shift overflow args [7..49] up by 7 slots in argBuf (backwards to avoid overwrite!)
    for k in [:43] do
      let origIdx := 49 - k
      let v ← fbLoadCtx (CtxOff.argBuf + Int.ofNat ((origIdx - 7) * 8))
      fbStoreCtx (CtxOff.argBuf + Int.ofNat (origIdx * 8)) (.v v)
    -- Store GPR args [0..6] into argBuf[0..6]
    for i in [:7] do
      fbStoreCtx (CtxOff.argBuf + Int.ofNat (i * 8)) (.v i)
    let st ← fbCall1 RuntimeIds.b2m16Compress []
    let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := 2 } { target := 1 })
    let _ := bChk
    -- block 1: ok — load out0 and shift retBuf[1..15] down to retBuf[0..14]
    fbBegin
    let out0 ← fbLoadCtx CtxOff.retBuf
    for j in [1:16] do
      let w ← fbLoadCtx (CtxOff.retBuf + Int.ofNat (j * 8))
      fbStoreCtx (CtxOff.retBuf + Int.ofNat ((j - 1) * 8)) (.v w)
    let _ ← fbClose (.ret [.imm 0, .v out0])
    -- block 2: cold err
    fbBegin [] true
    let _ ← fbClose (.ret [.imm 1, .imm 0])

/-- Pending inter-`ExecBlock` edge patch record: `(lirBlockLbl, targetExecBlockId, edgeArgs)`. -/
private structure PendingJump where
  lirLbl : Label
  execTarget : Nat
  args : List Arg

/-- Maximum `liveIn` width passed directly as SSA block parameters on one edge.
Blocks with `liveIn.length > wideEdgeThreshold` (e.g., `Blake2b512::compress`, `MmcsV7::b2_compress_p`,
`BatchVerifierV7::logup_steps_fold_v7`) transfer live-ins via the dead `[r15 + CtxOff.argBuf]`
scratch buffer, keeping per-instruction register-allocator edit runs well within `Xv.Validate.maxEditsAt`! -/
private def wideEdgeThreshold : Nat := 40

private def isWideBlock (eb : ExecBlock) : Bool :=
  eb.liveIn.length > wideEdgeThreshold

/-- Fail-closed static validation that every `CtxOff.argBuf` (`0x100..0x1FFF`, 992 words) and
`CtxOff.retBuf` (`0x2100..0x3FFF`, 992 words) access emitted for `fn` stays strictly within
bounds, preventing silent overwrite of `scratchBuf` (`0x2000`), `retBuf` (`0x2100`), or
`arenaStart` (`0x4000`). -/
def validateExecFunctionBufferBounds (fn : ExecFunction) : Except String Unit := do
  if fn.policy == .intercept .b2m16Compress then
    unless fn.inWords == 50 && fn.outWords == 16 do
      throw s!"function {fn.name} (id={fn.id}): b2m16Compress intercept requires 50->16 words, got {fn.inWords}->{fn.outWords}"
    return ()
  -- Overflow argument marshaling (`[7..inWords-1]` -> `argBuf[0..inWords-8]`) and memo key staging
  unless fn.inWords - 7 ≤ CtxOff.argBufWords do
    throw s!"function {fn.name} (id={fn.id}): overflow input width {fn.inWords - 7} (inWords={fn.inWords}) exceeds argBuf capacity {CtxOff.argBufWords}"
  if fn.policy.isMemo then
    unless fn.inWords ≤ CtxOff.argBufWords do
      throw s!"function {fn.name} (id={fn.id}): memoized input width {fn.inWords} exceeds argBuf capacity {CtxOff.argBufWords}"
    unless fn.outWords ≤ CtxOff.retBufWords do
      throw s!"function {fn.name} (id={fn.id}): memoized output width {fn.outWords} exceeds retBuf capacity {CtxOff.retBufWords}"
  unless fn.outWords - 1 ≤ CtxOff.retBufWords do
    throw s!"function {fn.name} (id={fn.id}): overflow output width {fn.outWords - 1} (outWords={fn.outWords}) exceeds retBuf capacity {CtxOff.retBufWords}"
  for bi in [:fn.blocks.size] do
    let eb := fn.blocks[bi]!
    if isWideBlock eb then
      unless eb.liveIn.length ≤ CtxOff.argBufWords do
        throw s!"function {fn.name} (id={fn.id}) block {bi}: wide-edge liveIn width {eb.liveIn.length} exceeds argBuf capacity {CtxOff.argBufWords}"
    for op in eb.ops do
      match op with
      | .store _ _ width vals _ =>
          unless width ≤ CtxOff.argBufWords && vals.length ≤ CtxOff.argBufWords do
            throw s!"function {fn.name} (id={fn.id}) block {bi}: rom store width {width} / vals {vals.length} exceeds argBuf capacity {CtxOff.argBufWords}"
      | .load _ _ width _ dsts =>
          unless width ≤ CtxOff.retBufWords && dsts.length ≤ CtxOff.retBufWords do
            throw s!"function {fn.name} (id={fn.id}) block {bi}: rom load width {width} / dsts {dsts.length} exceeds retBuf capacity {CtxOff.retBufWords}"
      | .callFn _ _ args dsts =>
          unless args.length - 7 ≤ CtxOff.argBufWords do
            throw s!"function {fn.name} (id={fn.id}) block {bi}: call overflow args {args.length - 7} (args={args.length}) exceeds argBuf capacity {CtxOff.argBufWords}"
          unless dsts.length - 1 ≤ CtxOff.retBufWords do
            throw s!"function {fn.name} (id={fn.id}) block {bi}: call overflow returns {dsts.length - 1} (dsts={dsts.length}) exceeds retBuf capacity {CtxOff.retBufWords}"
      | .hint _ kind key dsts =>
          match kind with
          | .ioRead _ cnt | .ioReadAt cnt =>
              unless cnt ≤ CtxOff.retBufWords && dsts.length ≤ CtxOff.retBufWords do
                throw s!"function {fn.name} (id={fn.id}) block {bi}: ioRead/ioReadAt count {cnt} / dsts {dsts.length} exceeds retBuf capacity {CtxOff.retBufWords}"
          | .ioWrite cnt =>
              unless cnt ≤ CtxOff.argBufWords && key.length ≤ CtxOff.argBufWords do
                throw s!"function {fn.name} (id={fn.id}) block {bi}: ioWrite count {cnt} / key {key.length} exceeds argBuf capacity {CtxOff.argBufWords}"
          | .glExt5Inv | .b2m16Compress | .genericTable _ =>
              unless key.length ≤ CtxOff.argBufWords && dsts.length ≤ CtxOff.retBufWords do
                throw s!"function {fn.name} (id={fn.id}) block {bi}: hint key/dsts ({key.length}/{dsts.length}) exceeds argBuf/retBuf capacity ({CtxOff.argBufWords}/{CtxOff.retBufWords})"
          | _ => pure ()
      | _ => pure ()
    match eb.term with
    | .tailCall _ args _ =>
        unless args.length - 7 ≤ CtxOff.argBufWords do
          throw s!"function {fn.name} (id={fn.id}) block {bi}: tailCall overflow args {args.length - 7} (args={args.length}) exceeds argBuf capacity {CtxOff.argBufWords}"
    | .ret vals =>
        if fn.policy.isMemo then
          unless vals.length ≤ CtxOff.retBufWords do
            throw s!"function {fn.name} (id={fn.id}) block {bi}: memoized ret width {vals.length} exceeds retBuf capacity {CtxOff.retBufWords}"
        else
          unless vals.length - 1 ≤ CtxOff.retBufWords do
            throw s!"function {fn.name} (id={fn.id}) block {bi}: ret overflow width {vals.length - 1} exceeds retBuf capacity {CtxOff.retBufWords}"
    | _ => pure ()

/-- Fail-closed buffer-capacity validator over an entire `ExecProgram`. -/
def validateExecProgramBufferBounds (execProg : ExecProgram) : Except String Unit := do
  for fn in execProg.functions do
    validateExecFunctionBufferBounds fn

/-- Emit `instrCount += delta` in `AiurThreadCtx`. -/
private def emitBumpInstrCount (delta : Nat) : FB Unit := do
  if delta > 0 then
    let c0 ← fbLoadCtx CtxOff.instrCount
    let c1 ← fbAssign (.bin .add .w64 (.v c0) (.imm (UInt64.ofNat delta)))
    fbStoreCtx CtxOff.instrCount (.v c1)

/-- Emit inline static table lookup for a non-`DirectMap` user-defined map `m`. -/
private def emitGenericTableMap (prog : CheckedProgram) (mapIdx : Nat)
    (argVals : List Arg) (dstCount : Nat) (pc : Nat) (errFailLbl : Label) :
    FB (List VReg) := do
  let some m := prog.maps[mapIdx]? | do
    let mut zs : List VReg := []
    for _ in [:dstCount] do zs := zs ++ [← fbAssign (.arg (.imm 0))]
    return zs
  let some inTbl := prog.tables[m.inputTable]? | return []
  let some outTbl := prog.tables[m.outputTable]? | return []
  let numRows := min inTbl.rows.size outTbl.rows.size
  -- Allocate join block param VRegs for outputs
  let mut joinParams : List VReg := []
  for _ in [:dstCount] do joinParams := joinParams ++ [← fbFresh]
  let mut matchJumps : Array (Label × List Arg) := #[]
  for rIdx in [:numRows] do
    let inRow := inTbl.rows[rIdx]!
    let outRow := outTbl.rows[rIdx]!
    let mut mismatchChecks : Array Label := #[]
    for (aVal, expW) in argVals.zip inRow.toList do
      let chkLbl ← fbClose (.br .ne .w64 aVal (.imm expW) { target := 0 } { target := 0 })
      mismatchChecks := mismatchChecks.push chkLbl
      fbBegin
    -- All input words matched row rIdx!
    let outArgs := outRow.toList.map Arg.imm
    let hitLbl ← fbClose (.jump { target := 0, args := outArgs })
    matchJumps := matchJumps.push (hitLbl, outArgs)
    -- Next row starts here
    fbBegin
    let nextRowLbl := (← get).blocks.size
    for k in [:mismatchChecks.size] do
      let cLbl := mismatchChecks[k]!
      let nextStep := if k + 1 < mismatchChecks.size then mismatchChecks[k + 1]! else hitLbl
      let origTerm := (← get).blocks[cLbl]!.term
      match origTerm with
      | .br c w a b _ _ =>
          fbPatchTerm cLbl (.br c w a b { target := nextRowLbl } { target := nextStep })
      | _ => pure ()
  -- No row matched: fail closed with ErrCode.mapRange!
  let _ ← fbClose (.jump { target := errFailLbl, args := [.imm ErrCode.mapRange, .imm (UInt64.ofNat pc)] })
  -- Join block receiving matched outputs
  let joinLbl := (← get).blocks.size
  fbBegin joinParams
  for (hLbl, outArgs) in matchJumps do
    fbPatchTerm hLbl (.jump { target := joinLbl, args := outArgs })
  pure joinParams

/-- Lower a single `ExecFunction` into a complete SSA-valid `IxCC.Lir.Func`.
Fails closed to an immediate `.trap` stub if `validateExecFunctionBufferBounds fn` fails
(defense-in-depth alongside `lowerToLirProgram`'s static rejection). -/
def lowerExecFunction (execProg : ExecProgram) (fn : ExecFunction) : Func :=
  if !(validateExecFunctionBufferBounds fn).isOk then
    let nGpr := min fn.inWords 7
    let paramRegs := List.range nGpr
    buildFunc s!"aiur_fn_{fn.id}" paramRegs 2 .internal do
      let _ ← fbClose .trap
  else if fn.policy == .intercept .b2m16Compress then
    lowerB2M16InterceptFunc fn
  else
    let nGpr := min fn.inWords 7
    let paramRegs := List.range nGpr
    let rawFunc := buildFunc s!"aiur_fn_{fn.id}" paramRegs 2 .internal do
      -- === Lir Block 0: Function Prologue ===
      let vZero ← fbAssign (.arg (.imm 0))
      -- Materialize ALL `inWords` inputs into SSA VRegs dominating the entire function!
      let mut initArgVRegs : Array VReg := Array.mkEmpty fn.inWords
      for i in [:fn.inWords] do
        if i < 7 then
          initArgVRegs := initArgVRegs.push i
        else
          let v ← fbLoadCtx (CtxOff.argBuf + Int.ofNat ((i - 7) * 8))
          initArgVRegs := initArgVRegs.push v
      let mut pendingJumps : Array PendingJump := #[]
      -- Memo lookup on entry when `fn.policy.isMemo`
      if fn.policy.isMemo then
        for i in [:fn.inWords] do
          fbStoreCtx (CtxOff.argBuf + Int.ofNat (i * 8)) (.v initArgVRegs[i]!)
        let (found, rowPtr) ← fbCall2 RuntimeIds.memoLookup
          [.imm (UInt64.ofNat fn.id), .imm (UInt64.ofNat fn.inWords), .imm (UInt64.ofNat fn.outWords)]
        let bMemoChk ← fbClose (.br .ne .w64 (.v found) (.imm 0) { target := 0 } { target := 0 })
        -- Memo HIT block: read outputs from rowPtr + inWords*8 and return immediately!
        let bMemoHit := (← get).blocks.size
        fbBegin
        let outBaseOff : Int := Int.ofNat (fn.inWords * 8)
        let out0 ← if fn.outWords > 0 then fbLoadMem rowPtr outBaseOff else pure vZero
        for j in [1:fn.outWords] do
          let w ← fbLoadMem rowPtr (outBaseOff + Int.ofNat (j * 8))
          fbStoreCtx (CtxOff.retBuf + Int.ofNat ((j - 1) * 8)) (.v w)
        let _ ← fbClose (.ret [.imm 0, .v out0])
        -- Memo MISS block: jump to ExecBlock 0
        let bMemoMiss := (← get).blocks.size
        fbBegin
        let missJmpLbl ← fbClose (.jump { target := 0 })
        pendingJumps := pendingJumps.push { lirLbl := missJmpLbl, execTarget := 0, args := [] }
        fbPatchTerm bMemoChk (.br .ne .w64 (.v found) (.imm 0) { target := bMemoHit } { target := bMemoMiss })
      else
        let entryJmpLbl ← fbClose (.jump { target := 0 })
        pendingJumps := pendingJumps.push { lirLbl := entryJmpLbl, execTarget := 0, args := [] }
      -- === Shared Cold Error Blocks ===
      let vErrCode ← fbFresh
      let vErrPc ← fbFresh
      let errFailLbl := (← get).blocks.size
      fbBegin [vErrCode, vErrPc] true
      fbStoreCtx CtxOff.errCode (.v vErrCode)
      fbStoreCtx CtxOff.errFnId (.imm (UInt64.ofNat fn.id))
      fbStoreCtx CtxOff.errPc (.v vErrPc)
      let _ ← fbClose (.ret [.imm 1, .imm 0])
      let propErrLbl := (← get).blocks.size
      fbBegin [] true
      let _ ← fbClose (.ret [.imm 1, .imm 0])
      -- Pre-allocate block parameter VRegs for every ExecBlock `0 .. fn.blocks.size - 1`
      -- (wide blocks transfer live-ins via `CtxOff.argBuf`, so they take `[]` SSA block params).
      let mut blockParamVRegs : Array (List VReg) := Array.mkEmpty fn.blocks.size
      for b in fn.blocks do
        if isWideBlock b then
          blockParamVRegs := blockParamVRegs.push []
        else
          let mut ps : List VReg := []
          for _ in b.liveIn do
            ps := ps ++ [← fbFresh]
          blockParamVRegs := blockParamVRegs.push ps
      -- === Lower Every ExecBlock `0 .. fn.blocks.size - 1` ===
      let mut execBlockLbl : Array Label := Array.replicate fn.blocks.size 0
      for bi in [:fn.blocks.size] do
        let eb := fn.blocks[bi]!
        let myLbl := (← get).blocks.size
        execBlockLbl := execBlockLbl.set! bi myLbl
        fbBegin blockParamVRegs[bi]!
        -- Build current register environment (`Array Arg` of size `fn.registers`)
        let mut env : Array Arg := Array.replicate fn.registers (.v vZero)
        if bi == 0 then
          for i in [:fn.inWords] do
            env := env.set! i (.v initArgVRegs[i]!)
        if isWideBlock eb then
          for (aiurReg, idx) in eb.liveIn.zipIdx do
            let v ← fbLoadCtx (CtxOff.argBuf + Int.ofNat (idx * 8))
            if aiurReg < env.size then
              env := env.set! aiurReg (.v v)
        else
          for (aiurReg, vreg) in eb.liveIn.zip blockParamVRegs[bi]! do
            if aiurReg < env.size then
              env := env.set! aiurReg (.v vreg)
        -- Charge logical Aiur instruction count for this basic block
        emitBumpInstrCount eb.instrCount
        -- Helper to read register from `env`
        let getReg (e : Array Arg) (r : Nat) : Arg :=
          e[r]?.getD (.v vZero)
        -- Coalesced fail-closed error check accumulator `(okVReg, errCode, errPc)` within this block:
        -- avoids exploding straight-line blocks (e.g., `MmcsV7::b2_round1_m1`) into ~900 tiny CFG blocks
        -- while flushing strictly before any side-effecting call, store/load, division, or terminator!
        let mut pendingChk : Option (VReg × UInt64 × Nat) := none
        let addCheck (cur : Option (VReg × UInt64 × Nat)) (okV : VReg) (code : UInt64) (pc : Nat) :
            FB (Option (VReg × UInt64 × Nat)) := do
          match cur with
          | none => pure (some (okV, code, pc))
          | some (acc, c0, p0) =>
              let acc' ← fbAssign (.bin .and .w64 (.v acc) (.v okV))
              pure (some (acc', c0, p0))
        let flushCheck (cur : Option (VReg × UInt64 × Nat)) : FB (Option (VReg × UInt64 × Nat)) := do
          match cur with
          | none => pure none
          | some (acc, c0, p0) =>
              let bChk ← fbClose (.br .eq .w64 (.v acc) (.imm 0)
                { target := errFailLbl, args := [.imm c0, .imm (UInt64.ofNat p0)] }
                { target := 0 })
              let bCont := (← get).blocks.size
              fbBegin
              fbPatchTerm bChk (.br .eq .w64 (.v acc) (.imm 0)
                { target := errFailLbl, args := [.imm c0, .imm (UInt64.ofNat p0)] }
                { target := bCont })
              pure none
        -- Lower each non-terminating `ExecOp`
        for op in eb.ops do
          match op with
          | .literal d v =>
              if d < env.size then env := env.set! d (.imm v)
          | .copy ds ss =>
              let vals := ss.map (getReg env)
              for (d, a) in ds.zip vals do
                if d < env.size then env := env.set! d a
          | .neg d s =>
              let res ← fbLiftLirB (emitGlNeg (getReg env s))
              if d < env.size then env := env.set! d (.v res)
          | .binary d bop l r =>
              let al := getReg env l
              let ar := getReg env r
              match bop with
              | .add =>
                  let res ← fbLiftLirB (emitGlAdd al ar)
                  if d < env.size then env := env.set! d (.v res)
              | .sub =>
                  let res ← fbLiftLirB (emitGlSub al ar)
                  if d < env.size then env := env.set! d (.v res)
              | .mul =>
                  let res ← fbLiftLirB (emitGlMul al ar)
                  if d < env.size then env := env.set! d (.v res)
              | .div =>
                  pendingChk ← flushCheck pendingChk
                  let (st, invR) ← fbCall2 RuntimeIds.glInv [ar]
                  let bDivChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := 0 })
                  let bDivOk := (← get).blocks.size
                  fbBegin
                  fbPatchTerm bDivChk (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := bDivOk })
                  let res ← fbLiftLirB (emitGlMul al (.v invR))
                  if d < env.size then env := env.set! d (.v res)
          | .ptrEq d l r =>
              let res ← fbAssign (.test .eq .w64 (getReg env l) (getReg env r))
              if d < env.size then env := env.set! d (.v res)
          | .guard pc tests _ =>
              for (r, expVal) in tests do
                let eq ← fbAssign (.test .eq .w64 (getReg env r) (.imm expVal))
                pendingChk ← addCheck pendingChk eq ErrCode.guardFail pc
          | .assertEq pc ls rs rc =>
              if rc then
                for (l, r) in ls.zip rs do
                  let eq ← fbAssign (.test .eq .w64 (getReg env l) (getReg env r))
                  pendingChk ← addCheck pendingChk eq ErrCode.assertEq pc
          | .directMap pc kind args dsts =>
              let (okV, outVs) ← fbLiftLirB (emitDirectMapLir kind (args.map (getReg env)))
              pendingChk ← addCheck pendingChk okV ErrCode.mapRange pc
              for (d, v) in dsts.zip outVs do
                if d < env.size then env := env.set! d (.v v)
          | .tableMap pc mapIdx args dsts =>
              pendingChk ← flushCheck pendingChk
              let outVs ← emitGenericTableMap execProg.checked mapIdx (args.map (getReg env)) dsts.length pc errFailLbl
              for (d, v) in dsts.zip outVs do
                if d < env.size then env := env.set! d (.v v)
          | .store _ bucketIdx width vals dst =>
              pendingChk ← flushCheck pendingChk
              for (vArg, idx) in (vals.map (getReg env)).zipIdx do
                fbStoreCtx (CtxOff.argBuf + Int.ofNat (idx * 8)) vArg
              let ptr ← fbCall1 RuntimeIds.romStore [.imm (UInt64.ofNat bucketIdx), .imm (UInt64.ofNat width)]
              if dst < env.size then env := env.set! dst (.v ptr)
          | .load _ bucketIdx width ptr dsts =>
              pendingChk ← flushCheck pendingChk
              let st ← fbCall1 RuntimeIds.romLoad
                [.imm (UInt64.ofNat bucketIdx), getReg env ptr, .imm (UInt64.ofNat width)]
              let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := 0 })
              let bCont := (← get).blocks.size
              fbBegin
              fbPatchTerm bChk (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := bCont })
              for (d, idx) in dsts.zipIdx do
                let w ← fbLoadCtx (CtxOff.retBuf + Int.ofNat (idx * 8))
                if d < env.size then env := env.set! d (.v w)
          | .hint pc kind key dsts =>
              let keyArgs := key.map (getReg env)
              let inlineRes ← fbLiftLirB (emitInlineHintLir kind keyArgs dsts.length)
              match inlineRes with
              | some (okV, outVs) =>
                  if !kind.isInfallible then
                    pendingChk ← addCheck pendingChk okV ErrCode.ioOrHint pc
                  for (d, v) in dsts.zip outVs do
                    if d < env.size then env := env.set! d (.v v)
              | none =>
                  pendingChk ← flushCheck pendingChk
                  match kind with
                  | .glInv =>
                      match keyArgs, dsts with
                      | [x], [d] =>
                          let inv ← fbCall1 RuntimeIds.glInvZeroSafe [x]
                          if d < env.size then env := env.set! d (.v inv)
                      | _, _ => pure ()
                  | .glExt5Inv =>
                      for (a, idx) in keyArgs.zipIdx do
                        fbStoreCtx (CtxOff.argBuf + Int.ofNat (idx * 8)) a
                      let _ ← fbCall1 RuntimeIds.glExt5Inv []
                      for (d, idx) in dsts.zipIdx do
                        let w ← fbLoadCtx (CtxOff.retBuf + Int.ofNat (idx * 8))
                        if d < env.size then env := env.set! d (.v w)
                  | .ioRead cid cnt =>
                      let st ← fbCall1 RuntimeIds.ioRead [.imm cid, .imm (UInt64.ofNat cnt)]
                      let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := 0 })
                      let bCont := (← get).blocks.size
                      fbBegin
                      fbPatchTerm bChk (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := bCont })
                      for (d, idx) in dsts.zipIdx do
                        let w ← fbLoadCtx (CtxOff.retBuf + Int.ofNat (idx * 8))
                        if d < env.size then env := env.set! d (.v w)
                  | .ioReadAt cnt =>
                      match keyArgs with
                      | [chArg, offArg] =>
                          let st ← fbCall1 RuntimeIds.ioReadAt [chArg, offArg, .imm (UInt64.ofNat cnt)]
                          let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := 0 })
                          let bCont := (← get).blocks.size
                          fbBegin
                          fbPatchTerm bChk (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := bCont })
                          for (d, idx) in dsts.zipIdx do
                            let w ← fbLoadCtx (CtxOff.retBuf + Int.ofNat (idx * 8))
                            if d < env.size then env := env.set! d (.v w)
                      | _ => pure ()
                  | .ioWrite cnt =>
                      for (a, idx) in keyArgs.zipIdx do
                        fbStoreCtx (CtxOff.argBuf + Int.ofNat (idx * 8)) a
                      let st ← fbCall1 RuntimeIds.ioWrite [.imm (UInt64.ofNat cnt)]
                      let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := 0 })
                      let bCont := (← get).blocks.size
                      fbBegin
                      fbPatchTerm bChk (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := bCont })
                      for d in dsts do
                        if d < env.size then env := env.set! d (.imm 0)
                  | .b2m16Compress =>
                      for (a, idx) in keyArgs.zipIdx do
                        fbStoreCtx (CtxOff.argBuf + Int.ofNat (idx * 8)) a
                      let st ← fbCall1 RuntimeIds.b2m16Compress []
                      let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := 0 })
                      let bCont := (← get).blocks.size
                      fbBegin
                      fbPatchTerm bChk (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := bCont })
                      for (d, idx) in dsts.zipIdx do
                        let w ← fbLoadCtx (CtxOff.retBuf + Int.ofNat (idx * 8))
                        if d < env.size then env := env.set! d (.v w)
                  | .genericTable chHash =>
                      for (a, idx) in keyArgs.zipIdx do
                        fbStoreCtx (CtxOff.argBuf + Int.ofNat (idx * 8)) a
                      let st ← fbCall1 RuntimeIds.hintLookup
                        [.imm chHash, .imm (UInt64.ofNat keyArgs.length), .imm (UInt64.ofNat dsts.length)]
                      let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := 0 })
                      let bCont := (← get).blocks.size
                      fbBegin
                      fbPatchTerm bChk (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := bCont })
                      for (d, idx) in dsts.zipIdx do
                        let w ← fbLoadCtx (CtxOff.retBuf + Int.ofNat (idx * 8))
                        if d < env.size then env := env.set! d (.v w)
                  | _ => pure ()
          | .callFn pc callee args dsts =>
              pendingChk ← flushCheck pendingChk
              -- Non-tail call: enforce maxFrameDepth guard (`TailCall.checkFrameDepth_bounded`)
              let fd0 ← fbLoadCtx CtxOff.frameDepth
              let fd1 ← fbAssign (.bin .add .w64 (.v fd0) (.imm 1))
              let maxFd ← fbLoadCtx CtxOff.maxFrameDepth
              let bDepthChk ← fbClose (.br .ugt .w64 (.v fd1) (.v maxFd)
                { target := errFailLbl, args := [.imm ErrCode.stackDepth, .imm (UInt64.ofNat pc)] }
                { target := 0 })
              let bCallBody := (← get).blocks.size
              fbBegin
              fbPatchTerm bDepthChk (.br .ugt .w64 (.v fd1) (.v maxFd)
                { target := errFailLbl, args := [.imm ErrCode.stackDepth, .imm (UInt64.ofNat pc)] }
                { target := bCallBody })
              fbStoreCtx CtxOff.frameDepth (.v fd1)
              -- Marshal overflow args [7..N-1] into argBuf[0..N-8]
              let argVals := args.map (getReg env)
              for (a, idx) in (argVals.drop 7).zipIdx do
                fbStoreCtx (CtxOff.argBuf + Int.ofNat (idx * 8)) a
              let (st, w0) ← fbCall2 (RuntimeIds.userBase + callee) (argVals.take 7)
              -- Decrement frameDepth on return
              fbStoreCtx CtxOff.frameDepth (.v fd0)
              let bRetChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := 0 })
              let bRetOk := (← get).blocks.size
              fbBegin
              fbPatchTerm bRetChk (.br .ne .w64 (.v st) (.imm 0) { target := propErrLbl } { target := bRetOk })
              match dsts with
              | [] => pure ()
              | d0 :: dRest =>
                  if d0 < env.size then env := env.set! d0 (.v w0)
                  for (dj, j) in dRest.zipIdx do
                    let wj ← fbLoadCtx (CtxOff.retBuf + Int.ofNat (j * 8))
                    if dj < env.size then env := env.set! dj (.v wj)
        -- Flush any coalesced checks strictly before the block terminator!
        let _ ← flushCheck pendingChk
        -- Helper to compute live-in edge args for a target ExecBlock
        let liveArgsFor (tgt : Nat) : List Arg :=
          (fn.blocks[tgt]?.map (·.liveIn)).getD [] |>.map (getReg env)
        let emitExecJump (tgt : Nat) (args : List Arg) : FB PendingJump := do
          let wide := (fn.blocks[tgt]?.map isWideBlock).getD false
          if wide then
            for (a, idx) in args.zipIdx do
              fbStoreCtx (CtxOff.argBuf + Int.ofNat (idx * 8)) a
            let jl ← fbClose (.jump { target := 0 })
            pure { lirLbl := jl, execTarget := tgt, args := [] }
          else
            let jl ← fbClose (.jump { target := 0 })
            pure { lirLbl := jl, execTarget := tgt, args }
        -- Lower block terminator
        match eb.term with
        | .jump tgt =>
            let pj ← emitExecJump tgt (liveArgsFor tgt)
            pendingJumps := pendingJumps.push pj
        | .branch tests trueBlk falseBlk =>
            let falseArgs := liveArgsFor falseBlk
            let mut failBranches : Array Label := #[]
            for (r, expVal) in tests do
              let brLbl ← fbClose (.br .ne .w64 (getReg env r) (.imm expVal) { target := 0 } { target := 0 })
              failBranches := failBranches.push brLbl
              fbBegin
            -- All tests matched → jump to trueBlk (handling wide-edge argBuf transfer cleanly!)
            let trueStart := (← get).blocks.size
            let pjTrue ← emitExecJump trueBlk (liveArgsFor trueBlk)
            pendingJumps := pendingJumps.push pjTrue
            -- Shared false trampoline → jump to falseBlk
            let falseTramp := (← get).blocks.size
            fbBegin
            let pjFalse ← emitExecJump falseBlk falseArgs
            pendingJumps := pendingJumps.push pjFalse
            for k in [:failBranches.size] do
              let cLbl := failBranches[k]!
              let nextOk := if k + 1 < failBranches.size then failBranches[k + 1]! else trueStart
              match (← get).blocks[cLbl]!.term with
              | .br c w a b _ _ =>
                  fbPatchTerm cLbl (.br c w a b { target := falseTramp } { target := nextOk })
              | _ => pure ()
        | .tailCall callee args retSteps =>
            -- Exact `TailCall.lean` debt prepaid before hardware `jmp rel32`!
            emitBumpInstrCount retSteps
            let argVals := args.map (getReg env)
            for (a, idx) in (argVals.drop 7).zipIdx do
              fbStoreCtx (CtxOff.argBuf + Int.ofNat (idx * 8)) a
            let _ ← fbClose (.tail (RuntimeIds.userBase + callee) (argVals.take 7))
        | .ret vals =>
            let retVals := vals.map (getReg env)
            if fn.policy.isMemo then
              for i in [:fn.inWords] do
                fbStoreCtx (CtxOff.argBuf + Int.ofNat (i * 8)) (.v initArgVRegs[i]!)
              for (rv, j) in retVals.zipIdx do
                fbStoreCtx (CtxOff.retBuf + Int.ofNat (j * 8)) rv
              let isAdapt : UInt64 := if fn.policy.isAdaptive then 1 else 0
              let _ ← fbCall1 RuntimeIds.memoInsert
                [.imm (UInt64.ofNat fn.id), .imm (UInt64.ofNat fn.inWords),
                 .imm (UInt64.ofNat fn.outWords), .imm isAdapt]
            match retVals with
            | [] =>
                let _ ← fbClose (.ret [.imm 0, .imm 0])
            | r0 :: rRest =>
                for (rj, j) in rRest.zipIdx do
                  fbStoreCtx (CtxOff.retBuf + Int.ofNat (j * 8)) rj
                let _ ← fbClose (.ret [.imm 0, r0])
        | .fail pc _ =>
            let _ ← fbClose (.jump { target := errFailLbl, args := [.imm ErrCode.explicit, .imm (UInt64.ofNat pc)] })
      -- Patch all inter-ExecBlock jumps to their concrete Lir Labels!
      for pj in pendingJumps do
        let tgtLbl := execBlockLbl[pj.execTarget]?.getD 0
        fbPatchTerm pj.lirLbl (.jump { target := tgtLbl, args := pj.args })
    Func.splitCriticalEdges (pruneUnreachableLirBlocks rawFunc)

/-! ## `ProverShell` Entry Wrapper (`aiur_entry`, `FunId 1`) -/

/-- Build `FunId 1`: `aiur_entry(nThreads, tid, cliA0, cliA1, cliA2) -> 1` (`.sysvExport "aiur_entry"`).
- Worker `tid != 0` returns `1` immediately.
- Worker `0` loads entry arguments from `PF_R` `.rodata` (`rodataBase`) when `num_args == entryInWords`
  and `entryInWords > 0`, otherwise from CLI args `(cliA0, cliA1, cliA2)` canonicalized mod `p`.
- Calls `RuntimeIds.userBase + entryFnId`:
  - On non-zero status (`AssertEq`/guard/div0/OOB/etc.): executes **`Lir.Term.trap`** (fail-closed
    non-zero exit + 64B seed zeroization!).
  - On success (`status == 0`): writes the self-describing `AIURNAT1` binary envelope (outputs,
    `instrCount`, `totalQueries`, `memoHits`, `memoEvictions`, `romStores`, `b2m16Calls`,
    `IOBuffer` writes, and per-function `(distinctRows, multSum)` stats!) into
    `proverSharedArenaBase`, publishes `(ptr, len)` to `[ctrlBase + proverOutPtrOff/LenOff]`,
    and returns `1` (odd tagged `Nat` so `ProverShell` streams raw bytes to `stdout`!). -/
def buildAiurEntryFunc (execProg : ExecProgram) (entryFnId : Nat) : Func :=
  let entryFn := execProg.functions[entryFnId]!
  let inW := entryFn.inWords
  let outW := entryFn.outWords
  let numFns := execProg.functions.size
  if inW - 7 > CtxOff.argBufWords || outW - 1 > CtxOff.retBufWords then
    buildFunc "aiur_entry" [0, 1, 2, 3, 4] 1 (.sysvExport "aiur_entry") do
      let _ ← fbClose .trap
  else
  let raw := buildFunc "aiur_entry" [0, 1, 2, 3, 4] 1 (.sysvExport "aiur_entry") do
    -- Worker `tid != 0` exits cleanly with tagged `1`
    let bTid ← fbClose (.br .ne .w64 (.v 1) (.imm 0) { target := 0 } { target := 0 })
    -- Worker 0: check whether PF_R .rodata supplies entry arguments
    let bWork0 := (← get).blocks.size
    fbBegin
    let vZero ← fbAssign (.arg (.imm 0))
    let mut callArgRegs : List VReg := []
    for _ in [:min inW 7] do
      callArgRegs := callArgRegs ++ [← fbFresh]
    if inW == 0 then
      let bSkipArgs ← fbClose (.jump { target := 0, args := [] })
      let bCallEntry := (← get).blocks.size
      fbBegin []
      fbPatchTerm bSkipArgs (.jump { target := bCallEntry, args := [] })
      let (st, out0) ← fbCall2 (RuntimeIds.userBase + entryFnId) []
      let bStChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := 0 } { target := 0 })
      -- Serialize output
      let bOk := (← get).blocks.size
      fbBegin
      let arena ← fbAssign (.arg (.imm (UInt64.ofNat proverSharedArenaBase)))
      let outDataOff : Int := 0x58
      if outW > 0 then
        fbStoreMem arena (.v out0) outDataOff
        for j in [1:outW] do
          let wj ← fbLoadCtx (CtxOff.retBuf + Int.ofNat ((j - 1) * 8))
          fbStoreMem arena (.v wj) (outDataOff + Int.ofNat (j * 8))
      let instrCnt ← fbLoadCtx CtxOff.instrCount
      let totQ ← fbLoadCtx CtxOff.totalQueries
      let mHits ← fbLoadCtx CtxOff.memoHits
      let mEvict ← fbLoadCtx CtxOff.memoEvictions
      let romSt ← fbLoadCtx CtxOff.romStores
      let b2Calls ← fbLoadCtx CtxOff.b2m16Calls
      let ioCnt ← fbLoadCtx CtxOff.ioOutCount
      fbStoreMem arena (.imm nativeOutMagic) 0x00
      fbStoreMem arena (.imm 0) 0x08
      fbStoreMem arena (.imm (UInt64.ofNat outW)) 0x10
      fbStoreMem arena (.v instrCnt) 0x18
      fbStoreMem arena (.v totQ) 0x20
      fbStoreMem arena (.v mHits) 0x28
      fbStoreMem arena (.v mEvict) 0x30
      fbStoreMem arena (.v romSt) 0x38
      fbStoreMem arena (.v b2Calls) 0x40
      fbStoreMem arena (.v ioCnt) 0x48
      fbStoreMem arena (.imm (UInt64.ofNat numFns)) 0x50
      -- Copy ioOutCount words after outW words
      let ioDst ← fbAssign (.bin .add .w64 (.v arena) (.imm (UInt64.ofNat (0x58 + outW * 8))))
      let ioSrc ← fbLoadCtx CtxOff.ioOutBase
      let bIoStart ← fbClose (.jump { target := 0 })
      let vIoi ← fbFresh
      fbBegin [vIoi]
      let bIoHead ← fbClose (.br .uge .w64 (.v vIoi) (.v ioCnt) { target := 0 } { target := 0 })
      fbBegin
      let iow ← fbAssign (.load .w64 .zero { base := some (.v ioSrc), index := some (vIoi, .eight), disp := 0 })
      fbEmit (.store .w64 { base := some (.v ioDst), index := some (vIoi, .eight), disp := 0 } (.v iow))
      let ioi' ← fbAssign (.bin .add .w64 (.v vIoi) (.imm 1))
      let _ ← fbClose (.jump { target := bIoHead, args := [.v ioi'] })
      -- Write per-function (distinctRows, multSum) pairs
      let bStatsInit := (← get).blocks.size
      fbBegin
      let ioBytes ← fbAssign (.bin .shl .w64 (.v ioCnt) (.imm 3))
      let statsBase ← fbAssign (.bin .add .w64 (.v ioDst) (.v ioBytes))
      let qdir ← fbLoadCtx CtxOff.qtableDirPtr
      let bFStart ← fbClose (.jump { target := 0 })
      let vFi ← fbFresh
      fbBegin [vFi]
      let bFHead ← fbClose (.br .uge .w64 (.v vFi) (.imm (UInt64.ofNat numFns)) { target := 0 } { target := 0 })
      fbBegin
      let fOff ← fbAssign (.bin .shl .w64 (.v vFi) (.imm 6))
      let hdr ← fbAssign (.bin .add .w64 (.v qdir) (.v fOff))
      let rPtr ← fbLoadMem hdr QTblOff.rowsPtr
      let mPtr ← fbLoadMem hdr QTblOff.metaPtr
      let fLen ← fbLoadMem hdr QTblOff.len
      let stOff ← fbAssign (.bin .shl .w64 (.v vFi) (.imm 4))
      let stPtr ← fbAssign (.bin .add .w64 (.v statsBase) (.v stOff))
      let bHasRows ← fbClose (.br .eq .w64 (.v rPtr) (.imm 0) { target := 0 } { target := 0 })
      -- Sum multiplicities over 0..fLen-1
      let bSumInit := (← get).blocks.size
      fbBegin
      let bSStart ← fbClose (.jump { target := 0 })
      let vRi ← fbFresh
      let vSum ← fbFresh
      fbBegin [vRi, vSum]
      let bSHead ← fbClose (.br .uge .w64 (.v vRi) (.v fLen) { target := 0 } { target := 0 })
      fbBegin
      let rmOff ← fbAssign (.bin .shl .w64 (.v vRi) (.imm 4))
      let rmPtr ← fbAssign (.bin .add .w64 (.v mPtr) (.v rmOff))
      let mult ← fbLoadMem rmPtr 0
      let sum' ← fbAssign (.bin .add .w64 (.v vSum) (.v mult))
      let ri' ← fbAssign (.bin .add .w64 (.v vRi) (.imm 1))
      let _ ← fbClose (.jump { target := bSHead, args := [.v ri', .v sum'] })
      let vFinLen ← fbFresh
      let vFinSum ← fbFresh
      let bWriteStat := (← get).blocks.size
      fbBegin [vFinLen, vFinSum]
      fbStoreMem stPtr (.v vFinLen) 0
      fbStoreMem stPtr (.v vFinSum) 8
      let fi' ← fbAssign (.bin .add .w64 (.v vFi) (.imm 1))
      let _ ← fbClose (.jump { target := bFHead, args := [.v fi'] })
      -- Publish output slice to ProverShell ctrlBase
      let bPublish := (← get).blocks.size
      fbBegin
      let totalEnd ← fbAssign (.bin .add .w64 (.v statsBase) (.imm (UInt64.ofNat (numFns * 16))))
      let totalBytes ← fbAssign (.bin .sub .w64 (.v totalEnd) (.v arena))
      let ctrl ← fbAssign (.arg (.imm (UInt64.ofNat ctrlBase)))
      fbStoreMem ctrl (.v arena) (Int.ofNat proverOutPtrOff)
      fbStoreMem ctrl (.v totalBytes) (Int.ofNat proverOutLenOff)
      let _ ← fbClose (.ret [.imm 1])
      -- Fail-closed trap block
      let bTrap := (← get).blocks.size
      fbBegin [] true
      let _ ← fbClose .trap
      -- Non-zero tid return block
      let bSkipTid := (← get).blocks.size
      fbBegin
      let _ ← fbClose (.ret [.imm 1])
      fbPatchTerm bTid (.br .ne .w64 (.v 1) (.imm 0) { target := bSkipTid } { target := bWork0 })
      fbPatchTerm bStChk (.br .ne .w64 (.v st) (.imm 0) { target := bTrap } { target := bOk })
      fbPatchTerm bIoStart (.jump { target := bIoHead, args := [.imm 0] })
      fbPatchTerm bIoHead (.br .uge .w64 (.v vIoi) (.v ioCnt) { target := bStatsInit } { target := bIoHead + 1 })
      fbPatchTerm bFStart (.jump { target := bFHead, args := [.imm 0] })
      fbPatchTerm bFHead (.br .uge .w64 (.v vFi) (.imm (UInt64.ofNat numFns)) { target := bPublish } { target := bFHead + 1 })
      fbPatchTerm bHasRows (.br .eq .w64 (.v rPtr) (.imm 0) { target := bWriteStat, args := [.imm 0, .imm 0] } { target := bSumInit })
      fbPatchTerm bSStart (.jump { target := bSHead, args := [.imm 0, .imm 0] })
      fbPatchTerm bSHead (.br .uge .w64 (.v vRi) (.v fLen) { target := bWriteStat, args := [.v fLen, .v vSum] } { target := bSHead + 1 })
    else
      -- inW > 0: check .rodata header for preloaded entryArgs, else fall back to CLI args (if inW <= 3)
      let ro ← fbAssign (.arg (.imm rodataBaseU64))
      let magic ← fbLoadMem ro 0x00
      let bMagic ← fbClose (.br .ne .w64 (.v magic) (.imm ioArenaMagic) { target := 0 } { target := 0 })
      let bChkCnt := (← get).blocks.size
      fbBegin
      let numRoArgs ← fbLoadMem ro 0x08
      let bCnt ← fbClose (.br .ne .w64 (.v numRoArgs) (.imm (UInt64.ofNat inW)) { target := 0 } { target := 0 })
      -- Load `inW` args from .rodata
      let bFromRo := (← get).blocks.size
      fbBegin
      let argsOff ← fbLoadMem ro 0x18
      let argsBase ← fbAssign (.bin .add .w64 (.v ro) (.v argsOff))
      let mut roGprArgs : List Arg := []
      for i in [:min inW 7] do
        let w ← fbLoadMem argsBase (Int.ofNat (i * 8))
        roGprArgs := roGprArgs ++ [.v w]
      for i in [7:inW] do
        let w ← fbLoadMem argsBase (Int.ofNat (i * 8))
        fbStoreCtx (CtxOff.argBuf + Int.ofNat ((i - 7) * 8)) (.v w)
      let bRoDone ← fbClose (.jump { target := 0, args := roGprArgs })
      -- Fallback: load from CLI args [2, 3, 4] (canonicalized mod p), or trap if inW > 3
      let bFromCli := (← get).blocks.size
      fbBegin
      let mut cliDoneLbl : Option Label := none
      let mut cliArgsList : List Arg := []
      if inW ≤ 3 then
        for i in [:inW] do
          let c ← fbLiftLirB (emitGlCanon (.v (2 + i)))
          cliArgsList := cliArgsList ++ [.v c]
        let lbl ← fbClose (.jump { target := 0, args := cliArgsList })
        cliDoneLbl := some lbl
      else
        let _ ← fbClose .trap
      -- Call entry function!
      let bCallEntry := (← get).blocks.size
      fbBegin callArgRegs
      let (st, out0) ← fbCall2 (RuntimeIds.userBase + entryFnId) (callArgRegs.map Arg.v)
      let bStChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := 0 } { target := 0 })
      -- Serialize output into proverSharedArenaBase
      let bOk := (← get).blocks.size
      fbBegin
      let arena ← fbAssign (.arg (.imm (UInt64.ofNat proverSharedArenaBase)))
      let outDataOff : Int := 0x58
      if outW > 0 then
        fbStoreMem arena (.v out0) outDataOff
        for j in [1:outW] do
          let wj ← fbLoadCtx (CtxOff.retBuf + Int.ofNat ((j - 1) * 8))
          fbStoreMem arena (.v wj) (outDataOff + Int.ofNat (j * 8))
      let instrCnt ← fbLoadCtx CtxOff.instrCount
      let totQ ← fbLoadCtx CtxOff.totalQueries
      let mHits ← fbLoadCtx CtxOff.memoHits
      let mEvict ← fbLoadCtx CtxOff.memoEvictions
      let romSt ← fbLoadCtx CtxOff.romStores
      let b2Calls ← fbLoadCtx CtxOff.b2m16Calls
      let ioCnt ← fbLoadCtx CtxOff.ioOutCount
      fbStoreMem arena (.imm nativeOutMagic) 0x00
      fbStoreMem arena (.imm 0) 0x08
      fbStoreMem arena (.imm (UInt64.ofNat outW)) 0x10
      fbStoreMem arena (.v instrCnt) 0x18
      fbStoreMem arena (.v totQ) 0x20
      fbStoreMem arena (.v mHits) 0x28
      fbStoreMem arena (.v mEvict) 0x30
      fbStoreMem arena (.v romSt) 0x38
      fbStoreMem arena (.v b2Calls) 0x40
      fbStoreMem arena (.v ioCnt) 0x48
      fbStoreMem arena (.imm (UInt64.ofNat numFns)) 0x50
      let ioDst ← fbAssign (.bin .add .w64 (.v arena) (.imm (UInt64.ofNat (0x58 + outW * 8))))
      let ioSrc ← fbLoadCtx CtxOff.ioOutBase
      let bIoStart ← fbClose (.jump { target := 0 })
      let vIoi ← fbFresh
      fbBegin [vIoi]
      let bIoHead ← fbClose (.br .uge .w64 (.v vIoi) (.v ioCnt) { target := 0 } { target := 0 })
      fbBegin
      let iow ← fbAssign (.load .w64 .zero { base := some (.v ioSrc), index := some (vIoi, .eight), disp := 0 })
      fbEmit (.store .w64 { base := some (.v ioDst), index := some (vIoi, .eight), disp := 0 } (.v iow))
      let ioi' ← fbAssign (.bin .add .w64 (.v vIoi) (.imm 1))
      let _ ← fbClose (.jump { target := bIoHead, args := [.v ioi'] })
      let bStatsInit := (← get).blocks.size
      fbBegin
      let ioBytes ← fbAssign (.bin .shl .w64 (.v ioCnt) (.imm 3))
      let statsBase ← fbAssign (.bin .add .w64 (.v ioDst) (.v ioBytes))
      let qdir ← fbLoadCtx CtxOff.qtableDirPtr
      let bFStart ← fbClose (.jump { target := 0 })
      let vFi ← fbFresh
      fbBegin [vFi]
      let bFHead ← fbClose (.br .uge .w64 (.v vFi) (.imm (UInt64.ofNat numFns)) { target := 0 } { target := 0 })
      fbBegin
      let fOff ← fbAssign (.bin .shl .w64 (.v vFi) (.imm 6))
      let hdr ← fbAssign (.bin .add .w64 (.v qdir) (.v fOff))
      let rPtr ← fbLoadMem hdr QTblOff.rowsPtr
      let mPtr ← fbLoadMem hdr QTblOff.metaPtr
      let fLen ← fbLoadMem hdr QTblOff.len
      let stOff ← fbAssign (.bin .shl .w64 (.v vFi) (.imm 4))
      let stPtr ← fbAssign (.bin .add .w64 (.v statsBase) (.v stOff))
      let bHasRows ← fbClose (.br .eq .w64 (.v rPtr) (.imm 0) { target := 0 } { target := 0 })
      let bSumInit := (← get).blocks.size
      fbBegin
      let bSStart ← fbClose (.jump { target := 0 })
      let vRi ← fbFresh
      let vSum ← fbFresh
      fbBegin [vRi, vSum]
      let bSHead ← fbClose (.br .uge .w64 (.v vRi) (.v fLen) { target := 0 } { target := 0 })
      fbBegin
      let rmOff ← fbAssign (.bin .shl .w64 (.v vRi) (.imm 4))
      let rmPtr ← fbAssign (.bin .add .w64 (.v mPtr) (.v rmOff))
      let mult ← fbLoadMem rmPtr 0
      let sum' ← fbAssign (.bin .add .w64 (.v vSum) (.v mult))
      let ri' ← fbAssign (.bin .add .w64 (.v vRi) (.imm 1))
      let _ ← fbClose (.jump { target := bSHead, args := [.v ri', .v sum'] })
      let vFinLen ← fbFresh
      let vFinSum ← fbFresh
      let bWriteStat := (← get).blocks.size
      fbBegin [vFinLen, vFinSum]
      fbStoreMem stPtr (.v vFinLen) 0
      fbStoreMem stPtr (.v vFinSum) 8
      let fi' ← fbAssign (.bin .add .w64 (.v vFi) (.imm 1))
      let _ ← fbClose (.jump { target := bFHead, args := [.v fi'] })
      let bPublish := (← get).blocks.size
      fbBegin
      let totalEnd ← fbAssign (.bin .add .w64 (.v statsBase) (.imm (UInt64.ofNat (numFns * 16))))
      let totalBytes ← fbAssign (.bin .sub .w64 (.v totalEnd) (.v arena))
      let ctrl ← fbAssign (.arg (.imm (UInt64.ofNat ctrlBase)))
      fbStoreMem ctrl (.v arena) (Int.ofNat proverOutPtrOff)
      fbStoreMem ctrl (.v totalBytes) (Int.ofNat proverOutLenOff)
      let _ ← fbClose (.ret [.imm 1])
      let bTrap := (← get).blocks.size
      fbBegin [] true
      let _ ← fbClose .trap
      let bSkipTid := (← get).blocks.size
      fbBegin
      let _ ← fbClose (.ret [.imm 1])
      let _ := vZero
      fbPatchTerm bTid (.br .ne .w64 (.v 1) (.imm 0) { target := bSkipTid } { target := bWork0 })
      fbPatchTerm bMagic (.br .ne .w64 (.v magic) (.imm ioArenaMagic) { target := bFromCli } { target := bChkCnt })
      fbPatchTerm bCnt (.br .ne .w64 (.v numRoArgs) (.imm (UInt64.ofNat inW)) { target := bFromCli } { target := bFromRo })
      fbPatchTerm bRoDone (.jump { target := bCallEntry, args := roGprArgs })
      match cliDoneLbl with
      | some lbl => fbPatchTerm lbl (.jump { target := bCallEntry, args := cliArgsList })
      | none => pure ()
      fbPatchTerm bStChk (.br .ne .w64 (.v st) (.imm 0) { target := bTrap } { target := bOk })
      fbPatchTerm bIoStart (.jump { target := bIoHead, args := [.imm 0] })
      fbPatchTerm bIoHead (.br .uge .w64 (.v vIoi) (.v ioCnt) { target := bStatsInit } { target := bIoHead + 1 })
      fbPatchTerm bFStart (.jump { target := bFHead, args := [.imm 0] })
      fbPatchTerm bFHead (.br .uge .w64 (.v vFi) (.imm (UInt64.ofNat numFns)) { target := bPublish } { target := bFHead + 1 })
      fbPatchTerm bHasRows (.br .eq .w64 (.v rPtr) (.imm 0) { target := bWriteStat, args := [.imm 0, .imm 0] } { target := bSumInit })
      fbPatchTerm bSStart (.jump { target := bSHead, args := [.imm 0, .imm 0] })
      fbPatchTerm bSHead (.br .uge .w64 (.v vRi) (.v fLen) { target := bWriteStat, args := [.v fLen, .v vSum] } { target := bSHead + 1 })
  Func.splitCriticalEdges (pruneUnreachableLirBlocks raw)

/-- Resolve entrypoint `entryName` to its function ID inside `execProg`. -/
def resolveEntryFnId (execProg : ExecProgram) (entryName : String) : Except String Nat := do
  match execProg.checked.entries.find? (·.name == entryName) with
  | some e => pure e.fnId
  | none =>
      match execProg.functions.find? (·.name == entryName) with
      | some f => pure f.id
      | none => throw s!"entry function {entryName} not found"

/-- Lower an entire `ExecProgram` + chosen `entryName` to a checked, SSA-valid
`IxCC.Lir.Program` ready for `IxCC.Backend.compileOpt`! -/
def lowerToLirProgram (execProg : ExecProgram) (entryName : String) : Except String Program := do
  validateExecProgramBufferBounds execProg
  let entryFnId ← resolveEntryFnId execProg entryName
  let numFns := execProg.functions.size
  let numRom := max 1 execProg.romWidths.size
  let cxInit := buildCxInitFunc numFns numRom
  let aiurEntry := buildAiurEntryFunc execProg entryFnId
  let helpers := buildRuntimeHelpers execProg.config
  let userFns := execProg.functions.map (lowerExecFunction execProg)
  let funcs := #[cxInit, aiurEntry] ++ helpers ++ userFns
  let prog : Program := Program.splitCriticalEdges { funcs, main := RuntimeIds.aiurEntry }
  match prog.check with
  | .ok () => pure prog
  | .error e => throw s!"lowered Lir failed Program.check: {e}"

end IxCCAiurNative
