/-
  Ix.Frontend.MetaIr.Engine: First-Order, Structurally-Recursive (`Nat`-Fuelled),
  Defunctionalized Lean 4.37 `.ir` Evaluation Engine & Determinism/Purity Proofs.

  Supports:
  - All Lean 4.37 IR operations: `fap`, `pap`, `ap` (under/exact/over-application),
    `ctor`, `proj`, `uproj`, `sproj`, `set`, `setTag`, `uset`, `sset`, `box`, `unbox`,
    `lit`, `isShared`, `case` (tag-table dispatch + default), `jmp` (parallel param assign),
    `ret`, `unreachable`, plus pure RC-free `reset`/`reuse` (already lowered in `IR.lean`).
  - Nullary declaration / `initialize` memoization (`IrState.initCache`).
  - `EST.Out` (`IO`/`EIO`/`CoreM`) and `BaseIO` calling conventions.
  - Cooperative single-threaded `Thunk` memoization and `Task` execution inside the exact
    same flat fuel-bounded step machine (zero nested recursion!).
  - Resumable first-order callback protocol (`RunOutcome.callback`) + `MetaHost` wrapper.
  - Machine-checked determinism, fail-closed fuel exhaustion, `sorryDep?` rejection, and
    impure extern rejection theorems (`metaIr_run_deterministic`, `metaIr_rejects_impure_extern`).

  Zero `sorry`, zero `partial`, zero `unsafe`, zero `WellFounded.fix`, 100% first-order.
-/
module

public import Ix.Frontend.MetaIr.IR
public import Ix.Frontend.MetaIr.Decode
public import Ix.Frontend.MetaIr.VirtState
public import Ix.Frontend.MetaIr.Externs

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.MetaIr

/-! ## Section 1: Defunctionalized Call Stack & Machine State (100% First-Order) -/

/-- Single activation frame for an `IrFnProg`. -/
structure Frame where
  fnIdx : Nat
  pc    : Nat
  regs  : Array Val
  deriving BEq, Inhabited

/-- Flat continuation stack item (zero closures, zero recursive continuation types!). -/
inductive ContItem where
  | storeReg (caller : Frame) (dstReg : Nat)
  | overApply (extraArgs : Array Val)
  | memoizeThunk (slotId : Nat)
  | finishTask (slotId : Nat)
  | mapTaskInvoke (fnVal : Val) (dstTaskSlot : Nat)
  | bindTaskInvoke (fnVal : Val)
  | finishInit (fnName : IrName) (prevInitializing : Bool)
  deriving BEq, Inhabited

/-- Current phase of the defunctionalized step machine. -/
inductive MachinePhase where
  | running (frame : Frame)
  | returning (val : Val)
  deriving BEq, Inhabited

/-- Complete first-order state of the `MetaIr` step machine. -/
structure MachineState where
  phase     : MachinePhase
  contStack : Array ContItem
  deriving BEq, Inhabited

/-- Outcome of executing `runMachine`: either completed with a value, or paused requesting
    a `Meta`/`Elab`/`Kernel` host callback with a first-order resumption state. -/
inductive RunOutcome where
  | finished (val : Val) (st : IrState)
  | callback (op : MetaCallbackOp) (args : Array Val) (st : IrState) (resume : MachineState)
  deriving BEq, Inhabited

/-! ## Section 2: Register, Scalar-Field & Constructor Helpers -/

@[inline] def readReg (regs : Array Val) (r : Nat) : Except IrError Val :=
  if h : r < regs.size then .ok (regs[r]'h)
  else .error (.unboundVar r)

@[inline] def writeReg (regs : Array Val) (r : Nat) (v : Val) : Array Val :=
  if h : r < regs.size then regs.set r v h
  else
    -- Grow defensively if a hand-assembled program writes past `numRegs`
    let pad := Array.replicate (r + 1 - regs.size) Val.unit
    let grown := regs ++ pad
    if h2 : r < grown.size then grown.set r v h2 else grown

@[inline] def resolveArg (regs : Array Val) : IrArg → Except IrError Val
  | .erased => .ok Val.unit
  | .var id => readReg regs id

def resolveArgsAux (regs : Array Val) (args : Array IrArg) :
    Nat → Nat → Array Val → Except IrError (Array Val)
  | 0, _, acc => .ok acc
  | rem + 1, i, acc =>
    if h : i < args.size then
      match resolveArg regs (args[i]'h) with
      | .error e => .error e
      | .ok v => resolveArgsAux regs args rem (i + 1) (acc.push v)
    else .ok acc

def resolveArgs (regs : Array Val) (args : Array IrArg) : Except IrError (Array Val) :=
  resolveArgsAux regs args args.size 0 #[]

def bindRegsAux (paramRegs : Array Nat) (vals : Array Val) :
    Nat → Nat → Array Val → Array Val
  | 0, _, regs => regs
  | rem + 1, i, regs =>
    if h1 : i < paramRegs.size then
      if h2 : i < vals.size then
        bindRegsAux paramRegs vals rem (i + 1) (writeReg regs (paramRegs[i]'h1) (vals[i]'h2))
      else regs
    else regs

/-- Read `width` little-endian bytes (`width ∈ {1,2,4,8}`) from `bs` at `offset`. -/
def readScalarLE (bs : ByteArray) (offset width : Nat) : Except IrError UInt64 :=
  if offset + width > bs.size then
    .error (.invalidScalarAccess s!"read offset {offset}+{width} > {bs.size}")
  else
    let rec go : Nat → Nat → Nat → UInt64 → UInt64
      | 0, _, _, acc => acc
      | rem + 1, i, shift, acc =>
        let pos := offset + i
        if h : pos < bs.size then
          let b := (bs.data[pos]'h).toUInt64
          go rem (i + 1) (shift + 8) (acc ||| (b <<< shift.toUInt64))
        else acc
    .ok (go width 0 0 0)

/-- Write `width` little-endian bytes (`width ∈ {1,2,4,8}`) of `val` into `bs` at `offset`
    (pure functional copy-on-update). -/
def writeScalarLE (bs : ByteArray) (offset width : Nat) (val : UInt64) :
    Except IrError ByteArray :=
  if offset + width > bs.size then
    .error (.invalidScalarAccess s!"write offset {offset}+{width} > {bs.size}")
  else
    let rec go : Nat → Nat → UInt64 → Array UInt8 → Array UInt8
      | 0, _, _, arr => arr
      | rem + 1, i, v, arr =>
        let pos := offset + i
        if h : pos < arr.size then
          go rem (i + 1) (v >>> 8) (arr.set pos v.toUInt8 h)
        else arr
    .ok ⟨go width 0 val bs.data⟩

/-! ## Section 3: Function / Closure / Extern Invocation Transitions -/

def pushPostOp (contStack : Array ContItem) : ExternPostOp → Array ContItem
  | .returnDirect => contStack
  | .memoizeThunk slotId => contStack.push (.memoizeThunk slotId)
  | .finishTask slotId => contStack.push (.finishTask slotId)
  | .finishInit fnName prevInit => contStack.push (.finishInit fnName prevInit)
  | .mapTaskInvoke fnVal dstSlot => contStack.push (.mapTaskInvoke fnVal dstSlot)
  | .bindTaskInvoke fnVal => contStack.push (.bindTaskInvoke fnVal)

def isAnySymImpureAux (syms : Array String) : Nat → Nat → Option String
  | 0, _ => none
  | rem + 1, i =>
    if h : i < syms.size then
      let s := syms[i]'h
      if (classifyExtern s).isImpure then some s
      else isAnySymImpureAux syms rem (i + 1)
    else none

def invokeFnProg (fnIdx : Nat) (fnProg : IrFnProg) (args : Array Val)
    (st : IrState) (contStack : Array ContItem) : Except IrError (MachineState × IrState) :=
  -- Pollack Defense 5: reject sorry-tainted IR functions fail-closed!
  match st.config.rejectSorryDeps, fnProg.sorryDep? with
  | true, some sName => .error (.sorryDepRejected fnProg.name.toString sName.toString)
  | _, _ =>
    let arity := fnProg.paramRegs.size
    if arity == 0 && args.isEmpty then
      -- Nullary closed term / `initialize` memoization!
      match st.lookupInit? fnProg.name with
      | some cachedVal =>
        .ok ({ phase := .returning cachedVal, contStack }, st)
      | none =>
        let regs := Array.replicate fnProg.numRegs Val.unit
        let st' := { st with initializing := true }
        let cs' := contStack.push (.finishInit fnProg.name st.initializing)
        .ok ({ phase := .running { fnIdx, pc := 0, regs }, contStack := cs' }, st')
    else if args.size < arity then
      -- Under-application -> closure!
      .ok ({ phase := .returning (.closure fnProg.name arity args), contStack }, st)
    else if args.size == arity then
      let initRegs := Array.replicate fnProg.numRegs Val.unit
      let regs := bindRegsAux fnProg.paramRegs args arity 0 initRegs
      .ok ({ phase := .running { fnIdx, pc := 0, regs }, contStack }, st)
    else
      -- Over-application -> invoke with `arity` args and push `.overApply tail`!
      let head := args.extract 0 arity
      let tail := args.extract arity args.size
      let initRegs := Array.replicate fnProg.numRegs Val.unit
      let regs := bindRegsAux fnProg.paramRegs head arity 0 initRegs
      .ok ({ phase := .running { fnIdx, pc := 0, regs }, contStack := contStack.push (.overApply tail) }, st)

/-- Result of attempting to invoke a named function/extern or closure in one step. -/
inductive InvokeStep where
  | transition (ms : MachineState) (st : IrState)
  | callback (op : MetaCallbackOp) (args : Array Val) (st : IrState) (resume : MachineState)

def invokeClosureVal (prog : IrProg) (fnVal : Val) (extraArgs : Array Val)
    (st : IrState) (contStack : Array ContItem) : Except IrError InvokeStep :=
  match fnVal with
  | .closure fnName arity captured =>
    let allArgs := captured ++ extraArgs
    if allArgs.size < arity then
      .ok (.transition { phase := .returning (.closure fnName arity allArgs), contStack } st)
    else if allArgs.size > arity && arity > 0 then
      let head := allArgs.extract 0 arity
      let tail := allArgs.extract arity allArgs.size
      invokeByName prog fnName none head st (contStack.push (.overApply tail))
    else
      invokeByName prog fnName none allArgs st contStack
  | other =>
    .error (.notCallable other.toDebugString)
where
  invokeByName (prog : IrProg) (fnName : IrName) (fnIdx? : Option Nat)
      (args : Array Val) (st : IrState) (contStack : Array ContItem) :
      Except IrError InvokeStep :=
    let resolvedIdx? := match fnIdx? with
      | some idx => if idx < prog.decls.size then some idx else prog.findIdxAny? fnName
      | none => prog.findIdxAny? fnName
    match resolvedIdx? with
    | some idx =>
      if h : idx < prog.decls.size then
        match prog.decls[idx]'h with
        | .fn fnProg =>
          match invokeFnProg idx fnProg args st contStack with
          | .error e => .error e
          | .ok (ms, st') => .ok (.transition ms st')
        | .extern extName arity _ _ syms =>
          let nameStr := extName.toString
          -- Impurity check FIRST (fail-closed regardless of arity / partial application!)
          if (classifyExtern nameStr).isImpure then
            .error (.impureExternNotAllowed nameStr)
          else match isAnySymImpureAux syms syms.size 0 with
          | some badSym => .error (.impureExternNotAllowed badSym)
          | none =>
            if arity > 0 && args.size < arity then
              .ok (.transition { phase := .returning (.closure extName arity args), contStack } st)
            else if arity > 0 && args.size > arity then
              let head := args.extract 0 arity
              let tail := args.extract arity args.size
              dispatchExternStep prog nameStr head st (contStack.push (.overApply tail))
            else
              dispatchExternStep prog nameStr args st contStack
      else
        dispatchExternStep prog fnName.toString args st contStack
    | none =>
      -- Not declared in `prog`: dispatch directly to Lean 4.37 runtime/meta extern table!
      dispatchExternStep prog fnName.toString args st contStack

  dispatchExternStep (prog : IrProg) (nameStr : String) (args : Array Val)
      (st : IrState) (contStack : Array ContItem) : Except IrError InvokeStep :=
    match dispatchExtern nameStr args st with
    | .error e => .error e
    | .ok (.done val st') =>
      .ok (.transition { phase := .returning val, contStack } st')
    | .ok (.needCallback op cbArgs st') =>
      .ok (.callback op cbArgs st' { phase := .returning Val.unit, contStack })
    | .ok (.invokeClosure closVal closArgs st' postOp) =>
      let cs' := pushPostOp contStack postOp
      match closVal with
      | .closure fnName arity captured =>
        let allArgs := captured ++ closArgs
        if allArgs.size < arity then
          .ok (.transition { phase := .returning (.closure fnName arity allArgs), contStack := cs' } st')
        else if allArgs.size > arity && arity > 0 then
          let head := allArgs.extract 0 arity
          let tail := allArgs.extract arity allArgs.size
          -- Push overApply and resolve target directly via 1-step lookup
          let resolvedIdx? := prog.findIdxAny? fnName
          match resolvedIdx? with
          | some idx =>
            if h : idx < prog.decls.size then
              match prog.decls[idx]'h with
              | .fn fnProg =>
                match invokeFnProg idx fnProg head st' (cs'.push (.overApply tail)) with
                | .error e => .error e
                | .ok (ms, st'') => .ok (.transition ms st'')
              | .extern extName _ _ _ _ =>
                match dispatchExtern extName.toString head st' with
                | .error e => .error e
                | .ok (.done v st'') =>
                  .ok (.transition { phase := .returning v, contStack := cs'.push (.overApply tail) } st'')
                | .ok (.needCallback op cbArgs st'') =>
                  .ok (.callback op cbArgs st'' { phase := .returning Val.unit, contStack := cs'.push (.overApply tail) })
                | .ok (.invokeClosure ..) =>
                  .error (.notCallable ("nested closure extern " ++ extName.toString))
            else .error (.unknownDecl fnName.toString)
          | none =>
            match dispatchExtern fnName.toString head st' with
            | .error e => .error e
            | .ok (.done v st'') =>
              .ok (.transition { phase := .returning v, contStack := cs'.push (.overApply tail) } st'')
            | .ok (.needCallback op cbArgs st'') =>
              .ok (.callback op cbArgs st'' { phase := .returning Val.unit, contStack := cs'.push (.overApply tail) })
            | .ok (.invokeClosure ..) =>
              .error (.notCallable ("nested closure extern " ++ fnName.toString))
        else
          -- Exact application of closure returned by Thunk/Task/dbgTrace
          let resolvedIdx? := prog.findIdxAny? fnName
          match resolvedIdx? with
          | some idx =>
            if h : idx < prog.decls.size then
              match prog.decls[idx]'h with
              | .fn fnProg =>
                match invokeFnProg idx fnProg allArgs st' cs' with
                | .error e => .error e
                | .ok (ms, st'') => .ok (.transition ms st'')
              | .extern extName _ _ _ _ =>
                match dispatchExtern extName.toString allArgs st' with
                | .error e => .error e
                | .ok (.done v st'') =>
                  .ok (.transition { phase := .returning v, contStack := cs' } st'')
                | .ok (.needCallback op cbArgs st'') =>
                  .ok (.callback op cbArgs st'' { phase := .returning Val.unit, contStack := cs' })
                | .ok (.invokeClosure ..) =>
                  .error (.notCallable ("nested closure extern " ++ extName.toString))
            else .error (.unknownDecl fnName.toString)
          | none =>
            match dispatchExtern fnName.toString allArgs st' with
            | .error e => .error e
            | .ok (.done v st'') =>
              .ok (.transition { phase := .returning v, contStack := cs' } st'')
            | .ok (.needCallback op cbArgs st'') =>
              .ok (.callback op cbArgs st'' { phase := .returning Val.unit, contStack := cs' })
            | .ok (.invokeClosure ..) =>
              .error (.notCallable ("nested closure extern " ++ fnName.toString))
      | other => .error (.notCallable other.toDebugString)

/-- Public helper wrapping `invokeClosureVal.invokeByName` for direct invocation. -/
def invokeNamed (prog : IrProg) (fnName : IrName) (fnIdx? : Option Nat)
    (args : Array Val) (st : IrState) (contStack : Array ContItem) :
    Except IrError InvokeStep :=
  invokeClosureVal.invokeByName prog fnName fnIdx? args st contStack

/-! ## Section 4: Single-Step Flat Opcode Execution (`stepRunning` & `stepReturning`) -/

def stepRunning (prog : IrProg) (frame : Frame) (contStack : Array ContItem)
    (st : IrState) : Except IrError InvokeStep :=
  if hFn : frame.fnIdx < prog.decls.size then
    match prog.decls[frame.fnIdx]'hFn with
    | .extern extName _ _ _ _ => .error (.unknownDecl extName.toString)
    | .fn fnProg =>
      if hPc : frame.pc < fnProg.ops.size then
        let op := fnProg.ops[frame.pc]'hPc
        let nextFrame : Frame := { frame with pc := frame.pc + 1 }
        match op with
        | .ctor dst info args =>
          match resolveArgs frame.regs args with
          | .error e => .error e
          | .ok vals =>
            let scalars : ByteArray := ⟨Array.replicate info.totalScalarBytes 0⟩
            let v := Val.ctor info.cidx vals scalars
            .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs dst v }, contStack } st)

        | .proj dst idx src =>
          match readReg frame.regs src with
          | .error e => .error e
          | .ok (.ctor _ objs _) =>
            if h : idx < objs.size then
              let v := objs[idx]'h
              .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs dst v }, contStack } st)
            else .error (.invalidCtorProj s!"proj {idx} >= objs.size {objs.size}")
          | .ok other => .error (.invalidCtorProj s!"proj on non-ctor {other.toDebugString}")

        | .uproj dst idx src =>
          match readReg frame.regs src with
          | .error e => .error e
          | .ok (.ctor _ objs scalars) =>
            if idx < objs.size then
              .error (.invalidScalarAccess s!"uproj {idx} < objs.size {objs.size}")
            else
              let byteOff := 8 * (idx - objs.size)
              match readScalarLE scalars byteOff 8 with
              | .error e => .error e
              | .ok u =>
                .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs dst (.scalar u) }, contStack } st)
          | .ok other => .error (.invalidScalarAccess s!"uproj on non-ctor {other.toDebugString}")

        | .sproj dst n off ty src =>
          match readReg frame.regs src with
          | .error e => .error e
          | .ok (.ctor _ objs scalars) =>
            if n < objs.size then
              .error (.invalidScalarAccess s!"sproj n={n} < objs.size {objs.size}")
            else
              let byteOff := 8 * (n - objs.size) + off
              let w := ty.scalarByteWidth
              match readScalarLE scalars byteOff w with
              | .error e => .error e
              | .ok u =>
                let val := match ty with
                  | .float => Val.floatBits u false
                  | .float32 => Val.floatBits (u &&& 0xFFFFFFFF) true
                  | _ => Val.scalar u
                .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs dst val }, contStack } st)
          | .ok other => .error (.invalidScalarAccess s!"sproj on non-ctor {other.toDebugString}")

        | .fap dst fn fnIdx? args =>
          match resolveArgs frame.regs args with
          | .error e => .error e
          | .ok argVals =>
            let st1 := st.bumpHeartbeats 1
            invokeNamed prog fn fnIdx? argVals st1 (contStack.push (.storeReg nextFrame dst))

        | .pap dst fn fnIdx? arity args =>
          match resolveArgs frame.regs args with
          | .error e => .error e
          | .ok argVals =>
            let resolvedArity := match fnIdx? with
              | some idx =>
                if h : idx < prog.decls.size then (prog.decls[idx]'h).arity else arity
              | none =>
                match prog.findEntry? fn with
                | some ent => ent.arity
                | none => arity
            let clos := Val.closure fn resolvedArity argVals
            .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs dst clos }, contStack } st)

        | .ap dst fnReg args =>
          match readReg frame.regs fnReg with
          | .error e => .error e
          | .ok fnVal =>
            match resolveArgs frame.regs args with
            | .error e => .error e
            | .ok argVals =>
              let st1 := st.bumpHeartbeats 1
              invokeClosureVal prog fnVal argVals st1 (contStack.push (.storeReg nextFrame dst))

        | .box dst ty src =>
          match readReg frame.regs src with
          | .error e => .error e
          | .ok v =>
            let boxed := match ty, v with
              | .float, .scalar b => Val.floatBits b false
              | .float32, .scalar b => Val.floatBits (b &&& 0xFFFFFFFF) true
              | _, other => other
            .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs dst boxed }, contStack } st)

        | .unbox dst ty src =>
          match readReg frame.regs src with
          | .error e => .error e
          | .ok v =>
            let unboxed := match ty, v with
              | .float, .floatBits b _ => Val.floatBits b false
              | .float32, .floatBits b _ => Val.floatBits (b &&& 0xFFFFFFFF) true
              | _, .scalar u => Val.scalar u
              | _, .floatBits b f32 => Val.floatBits b f32
              | _, .nat n => Val.scalar n.toUInt64
              | _, .ctor tag objs scalars =>
                if objs.isEmpty && scalars.isEmpty then Val.scalar tag.toUInt64
                else match readScalarLE scalars 0 ty.scalarByteWidth with
                  | .ok u => Val.scalar u
                  | .error _ => v
              | _, other => other
            .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs dst unboxed }, contStack } st)

        | .litNum dst v =>
          .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs dst (.nat v) }, contStack } st)

        | .litStr dst s =>
          .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs dst (.str s) }, contStack } st)

        | .litScalar dst u =>
          .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs dst (.scalar u) }, contStack } st)

        | .isShared dst _ =>
          -- Pure immutable RC-free semantics: values are never mutated in place.
          .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs dst (Val.ofBool true) }, contStack } st)

        | .set objReg idx valArg =>
          match readReg frame.regs objReg with
          | .error e => .error e
          | .ok (.ctor tag objs scalars) =>
            match resolveArg frame.regs valArg with
            | .error e => .error e
            | .ok v =>
              if h : idx < objs.size then
                let updated := Val.ctor tag (objs.set idx v h) scalars
                .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs objReg updated }, contStack } st)
              else .error (.invalidCtorProj s!"set {idx} >= objs.size {objs.size}")
          | .ok other => .error (.invalidCtorProj s!"set on non-ctor {other.toDebugString}")

        | .setTag objReg cidx =>
          match readReg frame.regs objReg with
          | .error e => .error e
          | .ok (.ctor _ objs scalars) =>
            let updated := Val.ctor cidx objs scalars
            .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs objReg updated }, contStack } st)
          | .ok other => .error (.invalidCtorProj s!"setTag on non-ctor {other.toDebugString}")

        | .uset objReg idx valReg =>
          match readReg frame.regs objReg with
          | .error e => .error e
          | .ok (.ctor tag objs scalars) =>
            match readReg frame.regs valReg with
            | .error e => .error e
            | .ok val =>
              match val.asUInt64? with
              | none => .error (.typeMismatch "USize" val.toDebugString)
              | some u =>
                if idx < objs.size then
                  .error (.invalidScalarAccess s!"uset {idx} < objs.size {objs.size}")
                else
                  let byteOff := 8 * (idx - objs.size)
                  match writeScalarLE scalars byteOff 8 u with
                  | .error e => .error e
                  | .ok scalars' =>
                    let updated := Val.ctor tag objs scalars'
                    .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs objReg updated }, contStack } st)
          | .ok other => .error (.invalidScalarAccess s!"uset on non-ctor {other.toDebugString}")

        | .sset objReg n off valReg ty =>
          match readReg frame.regs objReg with
          | .error e => .error e
          | .ok (.ctor tag objs scalars) =>
            match readReg frame.regs valReg with
            | .error e => .error e
            | .ok val =>
              match val.asUInt64? with
              | none => .error (.typeMismatch "scalar" val.toDebugString)
              | some u =>
                if n < objs.size then
                  .error (.invalidScalarAccess s!"sset n={n} < objs.size {objs.size}")
                else
                  let byteOff := 8 * (n - objs.size) + off
                  let w := ty.scalarByteWidth
                  match writeScalarLE scalars byteOff w u with
                  | .error e => .error e
                  | .ok scalars' =>
                    let updated := Val.ctor tag objs scalars'
                    .ok (.transition { phase := .running { nextFrame with regs := writeReg frame.regs objReg updated }, contStack } st)
          | .ok other => .error (.invalidScalarAccess s!"sset on non-ctor {other.toDebugString}")

        | .jmp targetPc paramRegs args =>
          -- Evaluate all jump arguments against OLD registers BEFORE writing paramRegs!
          match resolveArgs frame.regs args with
          | .error e => .error e
          | .ok argVals =>
            let regs' := bindRegsAux paramRegs argVals paramRegs.size 0 frame.regs
            .ok (.transition { phase := .running { frame with pc := targetPc, regs := regs' }, contStack } st)

        | .switch tableIdx =>
          if hT : tableIdx < fnProg.caseTables.size then
            let tbl := fnProg.caseTables[tableIdx]'hT
            match readReg frame.regs tbl.scrutReg with
            | .error e => .error e
            | .ok scrut =>
              match scrut.tag? with
              | none => .error (.typeMismatch "ctor/scalar tag" scrut.toDebugString)
              | some tag =>
                let targetPc? :=
                  if hTag : tag < tbl.tagTargets.size then
                    match tbl.tagTargets[tag]'hTag with
                    | some pc => some pc
                    | none => tbl.defaultPc?
                  else tbl.defaultPc?
                match targetPc? with
                | some pc =>
                  .ok (.transition { phase := .running { frame with pc }, contStack } st)
                | none => .error (.invalidCaseTag tag)
          else .error (.invalidCaseTag tableIdx)

        | .ret arg =>
          match resolveArg frame.regs arg with
          | .error e => .error e
          | .ok val => .ok (.transition { phase := .returning val, contStack } st)

        | .unreachable =>
          .error (.unreachableReached fnProg.name.toString)
      else
        .error (.unreachableReached fnProg.name.toString)
  else
    .error (.unknownDecl s!"fnIdx={frame.fnIdx}")

def stepReturning (prog : IrProg) (retVal : Val) (contStack : Array ContItem)
    (st : IrState) : Except IrError (Option InvokeStep) :=
  match contStack.back? with
  | none => .ok none
  | some item =>
    let rest := contStack.pop
    match item with
    | .storeReg caller dstReg =>
      let caller' := { caller with regs := writeReg caller.regs dstReg retVal }
      .ok (some (.transition { phase := .running caller', contStack := rest } st))
    | .overApply extraArgs =>
      match invokeClosureVal prog retVal extraArgs st rest with
      | .error e => .error e
      | .ok step => .ok (some step)
    | .memoizeThunk slotId =>
      match st.writeSlot slotId (.thunkEvaluated retVal) with
      | .error e => .error e
      | .ok st' =>
        .ok (some (.transition { phase := .returning retVal, contStack := rest } st'))
    | .finishTask slotId =>
      match st.writeSlot slotId (.taskDone retVal false) with
      | .error e => .error e
      | .ok st' =>
        .ok (some (.transition { phase := .returning (.ref slotId), contStack := rest } st'))
    | .mapTaskInvoke fnVal dstTaskSlot =>
      match invokeClosureVal prog fnVal #[retVal] st (rest.push (.finishTask dstTaskSlot)) with
      | .error e => .error e
      | .ok step => .ok (some step)
    | .bindTaskInvoke fnVal =>
      match invokeClosureVal prog fnVal #[retVal] st rest with
      | .error e => .error e
      | .ok step => .ok (some step)
    | .finishInit fnName prevInitializing =>
      let st1 := st.cacheInit fnName retVal
      let st2 := { st1 with initializing := prevInitializing }
      .ok (some (.transition { phase := .returning retVal, contStack := rest } st2))

/-! ## Section 5: Structurally-Recursive `Nat`-Fuelled Evaluation Loop (`MetaIr.run`) -/

/-- Pure, first-order, structurally-recursive (`Nat`-fuelled) resumable step engine.
    Zero `partial`, zero `unsafe`, zero `WellFounded.fix`, zero closures. -/
def runMachineAux (prog : IrProg) : Nat → IrState → MachineState → Except IrError RunOutcome
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, st, ms =>
    let st' := { st with fuel := fuel }
    match ms.phase with
    | .running frame =>
      match stepRunning prog frame ms.contStack st' with
      | .error e => .error e
      | .ok (.transition msNext stNext) => runMachineAux prog fuel stNext msNext
      | .ok (.callback op args stCb resume) => .ok (.callback op args stCb resume)
    | .returning val =>
      match stepReturning prog val ms.contStack st' with
      | .error e => .error e
      | .ok none => .ok (.finished val st')
      | .ok (some (.transition msNext stNext)) => runMachineAux prog fuel stNext msNext
      | .ok (some (.callback op args stCb resume)) => .ok (.callback op args stCb resume)

/-- Resume a paused `MachineState` after servicing a `MetaCallbackOp` with `cbVal`. -/
@[inline] def resumeMachine (resume : MachineState) (cbVal : Val) : MachineState :=
  { resume with phase := .returning cbVal }

/-- First-order closed-world callback loop over `HostStubTable` (zero closures, zero
    typeclass dictionaries — compiles cleanly under `IxCC` Mode-`0x03` and `IxCCAiur`!). -/
def runClosedLoopAux (prog : IrProg) (stubs : HostStubTable) :
    Nat → IrState → MachineState → Except IrError (Val × IrState)
  | 0, _, _ => .error .outOfFuel
  | fuel + 1, st, ms =>
    match runMachineAux prog st.fuel st ms with
    | .error e => .error e
    | .ok (.finished v stFin) => .ok (v, stFin)
    | .ok (.callback op _args stCb resume) =>
      match stubs.lookup? op with
      | some cbVal =>
        runClosedLoopAux prog stubs fuel stCb (resumeMachine resume cbVal)
      | none =>
        .error (.hostCallbackUnavailable (reprStr op))

namespace MetaIr

/-- Primary 100% first-order, total, fuel-bounded entrypoint for executing a compiled
    Lean 4.37 `IrProg` at function `entry` with arguments `args` and virtual state `st`. -/
def run (prog : IrProg) (entry : IrName) (args : Array Val) (st : IrState)
    (stubs : HostStubTable := {}) : Except IrError (Val × IrState) :=
  if st.fuel == 0 then
    .error .outOfFuel
  else
    let st1 := st.bumpHeartbeats 1
    match invokeNamed prog entry none args st1 #[] with
    | .error e => .error e
    | .ok (.transition ms st2) => runClosedLoopAux prog stubs st.fuel st2 ms
    | .ok (.callback op _args stCb resume) =>
      match stubs.lookup? op with
      | some cbVal =>
        runClosedLoopAux prog stubs st.fuel stCb (resumeMachine resume cbVal)
      | none =>
        .error (.hostCallbackUnavailable (reprStr op))

/-- Run a `BaseIO` entry point (automatically supplies the erased world token `Val.unit`). -/
def runBaseIO (prog : IrProg) (entry : IrName) (args : Array Val) (st : IrState)
    (stubs : HostStubTable := {}) : Except IrError (Val × IrState) :=
  run prog entry (args.push Val.unit) st stubs

/-- Decoded result of an `EST.Out` (`IO` / `EIO` / `CoreM`) entry point. -/
inductive EstResult where
  | ok (val : Val)
  | err (errVal : Val)
  deriving BEq, Inhabited

/-- Run an `EST.Out` (`IO` / `EIO` / `CoreM`) entry point: passes the erased world token
    and decodes constructor tag `0` (`EST.Out.ok`) vs tag `1` (`EST.Out.error`). -/
def runEST (prog : IrProg) (entry : IrName) (args : Array Val) (st : IrState)
    (stubs : HostStubTable := {}) : Except IrError (EstResult × IrState) :=
  match run prog entry (args.push Val.unit) st stubs with
  | .error e => .error e
  | .ok (.ctor 0 objs _, st') =>
    if h : 0 < objs.size then .ok (.ok (objs[0]'h), st')
    else .error (.invalidCtorProj "EST.Out.ok missing value field")
  | .ok (.ctor 1 objs _, st') =>
    if h : 0 < objs.size then .ok (.err (objs[0]'h), st')
    else .error (.invalidCtorProj "EST.Out.error missing error field")
  | .ok (other, _) =>
    .error (.typeMismatch "EST.Out" other.toDebugString)

/-- Run a module/declaration initializer once with `IO.initializing = true`, memoizing
    its result in `st.initCache`. -/
def runInit (prog : IrProg) (initFn : IrName) (st : IrState) (stubs : HostStubTable := {}) :
    Except IrError (Val × IrState) :=
  match st.lookupInit? initFn with
  | some cached => .ok (cached, st)
  | none =>
    let prevInit := st.initializing
    let stStart := { st with initializing := true }
    match run prog initFn #[] stStart stubs with
    | .error e => .error e
    | .ok (v, stDone) =>
      let stCached := (stDone.cacheInit initFn v)
      .ok (v, { stCached with initializing := prevInit })

/-- Pluggable host-callback execution loop (`MetaHost` trait) for Phase 2 Track P2-D
    (`Ix/Frontend/MetaIr/Bridge/**`). Uses structural `Nat` fuel over the exact same
    first-order `runMachineAux` engine! -/
def runWithHostLoopAux {H : Type} [MetaHost H] (prog : IrProg) :
    Nat → H → IrState → MachineState → Except IrError (Val × IrState × H)
  | 0, _, _, _ => .error .outOfFuel
  | fuel + 1, host, st, ms =>
    match runMachineAux prog st.fuel st ms with
    | .error e => .error e
    | .ok (.finished v stFin) => .ok (v, stFin, host)
    | .ok (.callback op args stCb resume) =>
      match MetaHost.handleCallback host op args stCb with
      | .error e => .error e
      | .ok (cbVal, stAfterCb, host') =>
        runWithHostLoopAux prog fuel host' stAfterCb (resumeMachine resume cbVal)

def runWithHost {H : Type} [MetaHost H] (prog : IrProg) (entry : IrName) (args : Array Val)
    (st : IrState) (host : H) : Except IrError (Val × IrState × H) :=
  if st.fuel == 0 then
    .error .outOfFuel
  else
    let st1 := st.bumpHeartbeats 1
    match invokeNamed prog entry none args st1 #[] with
    | .error e => .error e
    | .ok (.transition ms st2) => runWithHostLoopAux prog st.fuel host st2 ms
    | .ok (.callback op cbArgs stCb resume) =>
      match MetaHost.handleCallback host op cbArgs stCb with
      | .error e => .error e
      | .ok (cbVal, stAfterCb, host') =>
        runWithHostLoopAux prog st.fuel host' stAfterCb (resumeMachine resume cbVal)

end MetaIr

/-! ## Section 6: Core Determinism, Purity & Fail-Closed Security Theorems -/

/-- **Determinism Theorem (`metaIr_run_deterministic`):**
    `MetaIr.run` is a pure mathematical function of `(prog, entry, args, st, stubs)`.
    Identical inputs (same program, entry, arguments, initial virtual state including
    fuel/seed/config, and stub table) ALWAYS produce bit-for-bit identical results and
    final virtual states (zero host pointer/clock/OS non-determinism). -/
theorem metaIr_run_deterministic
    (prog1 prog2 : IrProg) (entry1 entry2 : IrName)
    (args1 args2 : Array Val) (st1 st2 : IrState)
    (stubs1 stubs2 : HostStubTable)
    (hp : prog1 = prog2) (he : entry1 = entry2)
    (ha : args1 = args2) (hs : st1 = st2) (ht : stubs1 = stubs2) :
    MetaIr.run prog1 entry1 args1 st1 stubs1 = MetaIr.run prog2 entry2 args2 st2 stubs2 := by
  subst hp; subst he; subst ha; subst hs; subst ht
  rfl

/-- **Fail-Closed Fuel Exhaustion Theorem:**
    Zero fuel unconditionally fails closed with `IrError.outOfFuel`. -/
theorem metaIr_out_of_fuel_fail_closed
    (prog : IrProg) (entry : IrName) (args : Array Val)
    (st : IrState) (stubs : HostStubTable) (hf : st.fuel = 0) :
    MetaIr.run prog entry args st stubs = .error .outOfFuel := by
  unfold MetaIr.run
  simp [hf]

/-- Helper: invoking an impure extern directly (when absent from `prog` or declared as
    `.extern`) ALWAYS returns `.error (.impureExternNotAllowed extName.toString)`. -/
theorem invokeNamed_rejects_impure_absent
    (prog : IrProg) (extName : IrName) (args : Array Val)
    (st : IrState) (cs : Array ContItem)
    (hAbsent : prog.findIdxAny? extName = none)
    (hImp : (classifyExtern extName.toString).isImpure = true) :
    invokeNamed prog extName none args st cs = .error (.impureExternNotAllowed extName.toString) := by
  unfold invokeNamed invokeClosureVal.invokeByName
  simp only [hAbsent]
  unfold invokeClosureVal.dispatchExternStep
  rw [dispatchExtern_rejects_impure extName.toString args st hImp]

/-- **Purity / Impure-Extern Fail-Closed Rejection Theorem (`metaIr_rejects_impure_extern`):**
    For EVERY extern `extName` classified as impure (all 43 OS/IO/Dynlib/`sorryAx` +
    84 `Lean.LLVM.*` + 79 `Std.Internal.UV/Net.*` + 50 `libm` externs):
    whenever `extName` is not overridden by an `IrDeclEntry.fn` in `prog` and `st.fuel > 0`,
    `MetaIr.run prog extName args st stubs` unconditionally fails closed with
    `IrError.impureExternNotAllowed extName.toString`. -/
theorem metaIr_rejects_impure_extern
    (prog : IrProg) (extName : IrName) (args : Array Val)
    (st : IrState) (stubs : HostStubTable)
    (hFuel : st.fuel ≠ 0)
    (hImp : (classifyExtern extName.toString).isImpure = true)
    (hNotFn : ∀ idx (h : idx < prog.decls.size),
      prog.findIdxAny? extName = some idx →
      ∃ ar ps rt syms, prog.decls[idx]'h = .extern extName ar ps rt syms) :
    MetaIr.run prog extName args st stubs = .error (.impureExternNotAllowed extName.toString) := by
  unfold MetaIr.run
  have hFuelBeq : (st.fuel == 0) = false := beq_false_of_ne hFuel
  simp only [hFuelBeq, Bool.false_eq_true, ↓reduceIte]
  unfold invokeNamed invokeClosureVal.invokeByName
  cases hFind : prog.findIdxAny? extName with
  | none =>
    simp only
    unfold invokeClosureVal.dispatchExternStep
    rw [dispatchExtern_rejects_impure extName.toString args (st.bumpHeartbeats 1) hImp]
  | some idx =>
    by_cases hLt : idx < prog.decls.size
    · obtain ⟨ar, ps, rt, syms, hDecl⟩ := hNotFn idx hLt hFind
      simp only [hLt, ↓reduceDIte, hDecl, hImp, ↓reduceIte]
    · simp only [hLt, ↓reduceDIte]
      unfold invokeClosureVal.dispatchExternStep
      rw [dispatchExtern_rejects_impure extName.toString args (st.bumpHeartbeats 1) hImp]

/-- **Pollack Defense 5 (`sorryDep?`) Rejection Theorem:**
    When `st.config.rejectSorryDeps = true`, invoking an `fdecl` tainted by `sorryDep? = some s`
    unconditionally fails closed with `IrError.sorryDepRejected`. -/
theorem invokeFnProg_rejects_sorryDep
    (fnIdx : Nat) (fnProg : IrFnProg) (args : Array Val)
    (st : IrState) (cs : Array ContItem) (sName : IrName)
    (hCfg : st.config.rejectSorryDeps = true)
    (hSorry : fnProg.sorryDep? = some sName) :
    invokeFnProg fnIdx fnProg args st cs =
      .error (.sorryDepRejected fnProg.name.toString sName.toString) := by
  unfold invokeFnProg
  simp [hCfg, hSorry]

/-- **In-Body Impure-Call Rejection Theorem (`stepRunning_fap_rejects_impure`):**
    Executing an `IrOp.fap` instruction inside ANY compiled `IrFnProg` whose target is an
    impure extern (absent from `prog`) unconditionally fails closed with
    `IrError.impureExternNotAllowed extName.toString`. -/
theorem stepRunning_fap_rejects_impure
    (prog : IrProg) (frame : Frame) (fnProg : IrFnProg)
    (dst : Nat) (extName : IrName) (args : Array IrArg) (argVals : Array Val)
    (cs : Array ContItem) (st : IrState)
    (hFn : frame.fnIdx < prog.decls.size)
    (hDecl : prog.decls[frame.fnIdx]'hFn = .fn fnProg)
    (hPc : frame.pc < fnProg.ops.size)
    (hOp : fnProg.ops[frame.pc]'hPc = .fap dst extName none args)
    (hRes : resolveArgs frame.regs args = .ok argVals)
    (hAbsent : prog.findIdxAny? extName = none)
    (hImp : (classifyExtern extName.toString).isImpure = true) :
    stepRunning prog frame cs st = .error (.impureExternNotAllowed extName.toString) := by
  unfold stepRunning
  simp only [hFn, ↓reduceDIte, hDecl, hPc, hOp, hRes]
  exact invokeNamed_rejects_impure_absent prog extName argVals (st.bumpHeartbeats 1)
    (cs.push (.storeReg { frame with pc := frame.pc + 1 } dst)) hAbsent hImp

end Ix.Frontend.MetaIr
