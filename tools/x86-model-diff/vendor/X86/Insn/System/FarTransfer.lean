-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.Delivery
public import X86.Insn.General.SegmentInstr

/-! Jumps, calls and returns that load CS. The target is code of the present privilege level,
or a call gate: a descriptor that names an entry point, which a call may use to gain privilege. The
new segment selects the mode, which applies to the pushes of a call except under
`farCallPushesFirst`. Outside long mode the target may also be a task. SDM 3A 6.8, APM 2 4.11. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- The offset to jump to, once CS is loaded. It may be checked before it is cut. -/
def farOffset (rip : Bits 64) : Sem (Bits 64) := do
  let r ← regs
  let outward := r.cpl != (← startRegs).cpl
  gpIf (← showsIf (if outward then .outerTargetCanonical else .narrowTargetCanonical)
    (!Segmentation.canonical r rip))
  gpIf (← showsIf .farTargetWhole (r.addressWidth.wrap rip != rip))
  pure (if ← quirk .farTargetTruncated then r.addressWidth.wrap rip else rip)

def enterCode (cs : Segment) (rip : Bits 64) (cpl : Bits 2) : Sem Unit := do
  setCode cs cpl
  jump (← farOffset rip)

/-- SDM 2A checks the shadow stack on direct CALL and JMP, APM 3 on CALL in long mode. -/
def enterSameLevel (cs : Segment) (rip : Bits 64) (calling : Bool) : Sem Unit := do
  enterCode cs rip (← regs).cpl
  let r ← regs
  let checked := r.efer.lma && !(← showsIf .highShadowOnJump (r.sspTooHigh && !calling))
  if checked then gpIf r.sspTooHigh else mayGpIf r.sspTooHigh
  narrowSsp

def directTarget (s : Selector) (d : Descriptor) : Sem Segment := do
  let r ← regs
  admitSegment s false
    (fun x => x.runnable r && x.runsAt r.cpl && (x.conforming || Bits.ule s.rpl r.cpl))
    .segmentNotPresent d

def checkVisible (s : Selector) (d : Descriptor) : Sem Unit := do
  raiseIf (!visibleAt (← regs).cpl s d.dpl) s.refused

def checkPresent (s : Selector) (d : Descriptor) : Sem Unit :=
  raiseIf (!d.present) (.segmentNotPresent ⟨.segment s, false⟩)

/-- The offset a call gate names. -/
def gateOffset (s : Selector) (gate : Descriptor) : Sem (Bits 64) := do
  let r ← regs
  let upperHalf : Sem Descriptor := do
    let upper ← readDescriptor s 1 false
    raiseIf (upper.type != 0#5) s.refused
    pure upper
  raiseIf r.cr4.fred s.refused
  checkVisible s gate
  let (_, upper) ← inTurn .systemChecksReorder (checkPresent s gate)
    (if r.efer.lma then upperHalf else pure ⟨0#64⟩)
  pure (gate.gateTarget r upper)

/-- In long mode a gate leads to 64-bit code. -/
def gateCode (gate : Descriptor) (valid : Segment → Bool) : Sem Segment := do
  let long := (← regs).efer.lma
  loadSegment gate.gateSelector false
    (fun d => d.isCode && (d.codeSize == .code64 || !long) && valid d) .segmentNotPresent

/-- Switch to the task that `s` names, directly or through a gate. -/
def switchTask (how : TaskSwitch) (s : Selector) (d : Descriptor) : Sem Unit := do
  checkVisible s d
  if d.type == Descriptor.taskGate then do
    checkPresent s d
    how.run d.gateSelector
  else how.run s

/-- A jump to code outside 64-bit mode usually clears the upper half of RSP. -/
def jumpProtected (s : Selector) (offset : Sem (Bits 64)) : Sem Unit := do
  let r ← regs
  let d ← readDescriptor s 0 false
  if d.hasType r Descriptor.callGate then do
    let early ← gateOffset s d
    enterSameLevel (← gateCode d (·.runsAt r.cpl)) (← loadLate early (gateOffset s d)) false
  else if d.isSystem && !r.efer.lma then switchTask .jump s d
  else do enterSameLevel (← directTarget s d) (← offset) false
  when (!(← regs).in64BitMode && (← gpr .rsp) >>> 32 != 0#64)
    (unlessShown .upperRspFree clearUpperRsp)
  setTracker .waiting

def farJump (s : Selector) (offset : Sem (Bits 64)) : Sem Unit := do
  if (← regs).in8086Mode then do jumpReal s (← offset) else jumpProtected s offset

def pushCaller (size : Size) (r : Regs) (guard : Sem Unit) : Sem Unit :=
  pushWords [pure (.value (Bits.zext size.bits r.cs.selector.toBits)),
    pure (.value (Bits.zext size.bits r.rip))] guard

/-- A token that is not aligned to 8 is refused, or taken in a way that is not modelled. -/
def enforceCall (size : Size) (old : Regs) : Sem Unit := do
  let r ← regs
  when (r.shadowActive && r.cpl != old.cpl && (r.cet.plSsp.get r.cpl).toNat % 8 != 0)
    (maybe (stuck .system))
  enterShadow old size none
  setTracker .waiting

/-- The frame is pushed before the upper halves become undefined. -/
def callSameLevel (size : Size) (cs : Segment) (rip : Bits 64) (direct : Bool) : Sem Unit := do
  let r ← regs
  let crosses := direct && r.efer.lma && cs.codeSize != r.cs.codeSize
  unlessShownIf .farCallPushesFirst crosses (selectCode cs r.cpl)
  pushCaller size r (scratch (enterSameLevel cs rip true))
  enterSameLevel cs rip true
  widenFrom r
  enforceCall size r

/-- Switch to the stack the task-state segment holds for the new level. -/
def callInnerLevel (cs : Segment) (offset : Sem (Bits 64)) : Sem Unit := do
  let r ← regs
  setCode cs r.cpl
  whenShown .gateTargetCheckedFirst do checkTarget (← offset)
  let sp ← longModeStack (Tss.levelSlot cs.dpl) false
  let rip ← offset
  let top := sp - 32#64
  Delivery.writeWords (framePrivilege false cs.dpl) (raise (.stackFault .zero)) top
    [r.rip, Bits.zext 64 r.cs.selector.toBits, ← gpr .rsp, Bits.zext 64 r.ss.selector.toBits]
    (checkTarget rip)
  enterCode cs rip cs.dpl
  enforceCall .b64 r
  setSegment .ss (Segment.null cs.dpl)
  setGpr .rsp top

/-- Slot `i` of the caller's stack, in a call to level `cpl`. -/
def gateParameter (size : Size) (cpl : Bits 2) (i : Nat) : Sem (MoveSource size.bits) := scratch do
  whenQuirk .gateCopiesAsCallee (unlessShown .gateRightsFree do
    modifyRegs fun r => { r with cpl := cpl }
    unlessShown .gateRightsFree (setSystemFlags fun f => { f with ac := true }))
  let offset ← stackOffset (Bits.ofNat 64 (i * size.bytes))
  copyFrom size.bits (← locate .ss offset size.bytes .read)

/-- The slots may be read before anything is pushed. -/
def gateParameters (size : Size) (cpl : Bits 2) (count : Nat) :
    Sem (List (Prog (MoveSource size.bits))) := do
  let ahead ← showsIf .systemChecksReorder (count != 0)
  Sem.mapM (fun i => do
    let early ← if ahead then do pure (← attempt (gateParameter size cpl i)).getRight?
      else pure none
    detach (orLoad (gateParameter size cpl) (i, early))) (List.range count).reverse

/-- Outside long mode the gate gives a number of parameters to copy to the new stack. -/
def callInnerLegacy (size : Size) (count : Nat) (cs : Segment) (rip : Bits 64) : Sem Unit := do
  let r ← regs
  let far := fun (s : Selector) (offset : Bits 64) =>
    [pure (MoveSource.value (Bits.zext size.bits s.toBits)),
     pure (.value (Bits.zext size.bits offset))]
  let parameters ← gateParameters size cs.dpl count
  setCode cs cs.dpl
  whenShown .gateTargetCheckedFirst (checkTarget rip)
  switchStack false
  let stack := ErrorIndex.segment (← regs).ss.selector
  let free ← showsIf .errorCodeFree (count != 0)
  let code : ErrorCode := ⟨← anyOf stack (if free then [.none] else []), false⟩
  let copied := parameters.map fun p => onFault (lift p) (if free then frameFault code else raise)
  pushGateFrame code count
    (far r.ss.selector (r.gpr.get .rsp) ++ copied ++ far r.cs.selector r.rip) rip
  jump rip
  enforceCall size r

def callThroughGate (s : Selector) (gate : Descriptor) : Sem Unit := do
  let r ← regs
  let offset := loadLate (← gateOffset s gate) (gateOffset s gate)
  let cs ← gateCode gate fun x => Bits.ule x.dpl r.cpl
  if cs.runsAt r.cpl then do callSameLevel (gate.gateSize r) cs (← offset) false
  else if r.efer.lma then callInnerLevel cs offset
  else do callInnerLegacy (gate.gateSize r) (gate.bits.field 32 5) cs (← offset)

def callProtected (size : Size) (s : Selector) (offset : Sem (Bits 64)) : Sem Unit := do
  let r ← regs
  let d ← readDescriptor s 0 false
  if d.hasType r Descriptor.callGate then callThroughGate s d
  else if d.isSystem && !r.efer.lma then switchTask .call s d
  else do callSameLevel size (← directTarget s d) (← offset) true

def farCall (size : Size) (s : Selector) (offset : Sem (Bits 64)) : Sem Unit := do
  let r ← regs
  if r.in8086Mode then do
    let rip ← offset
    pushCaller size r (checkTarget rip)
    jumpReal s rip
  else callProtected size s offset

def returnCode (s : Selector) : Sem Segment := do
  let r ← regs
  loadSegment s false (fun d => d.runnable r && d.runsAt s.rpl) .segmentNotPresent

/-- The code segment to return to, at the level its selector requests. -/
def returnSegment (s : Selector) : Sem Segment := do
  let r ← regs
  when (Bits.ult s.rpl r.cpl || (r.cr4.fred && s.rpl != r.cpl)) do
    whenQuirk .refusedReturnReadsCode (void (readDescriptor s 0 false))
    raise s.refused
  returnCode s

def frameOrder : FarReturn → Choice
  | .ret => .laterFaultFirst
  | .iret => .frameFaultsReorder

def farUnder (loads faults : Choice) (size : Size) (offset : Nat) : Sem FarAddress := do
  let (selector, rip) ←
    inTurnUnder loads faults (stackSelector size (offset + size.bytes)) (stackWord size offset)
  pure ⟨selector, rip⟩

def farOnStack (faults : Choice) (size : Size) (offset : Nat) : Sem FarAddress :=
  farUnder .accessesReorder faults size offset

/-- A segment under a null selector, which the 8086 modes can leave usable, becomes null, becomes
unusable or is kept. -/
def dropIfNull (seg : Seg) : Sem Unit := do
  let s := (← regs).segment seg
  if ← shows .returnDropsNull then dropSegment seg
  else whenShown .returnDisablesNull (setSegment seg { s with kind := .unusable })

/-- A segment the new level may not use becomes null. SDM 2A IRET, APM 3 IRET and 2 4.5.1. -/
def dropIfPrivileged (seg : Seg) : Sem Unit := do
  let r ← regs
  let s := r.segment seg
  if !s.readable then setSegment seg { s with selector := .null ring0 }
  else if Bits.ult s.dpl r.cpl && !s.conforming then dropSegment seg
  else when s.selector.isNull (dropIfNull seg)

/-- On a narrow stack the upper half of RSP may be cleared. -/
def restoreStack (saved : Bits 64) : Sem Unit := do
  let width := stackBits (← regs)
  when (width == 32 || (← showsIf .returnLoadsWideStack (width == 16))) (setGpr .rsp saved)
  whenQuirkIf .narrowReturnClearsRsp (width == 16) clearUpperRsp
  setStack saved

/-- The shadow frame may be read before the target and the stack segment. -/
def returnWithStack (kind : FarReturn) (cs : Segment) (rip : Bits 64) (stack : FarAddress) :
    Sem Unit := do
  let r ← regs
  let shadow := do
    if ← anyBoolIf r.shadowActive then do pure (some (← shadowToResume r)) else pure none
  let arrive := scratch do
    beforeFault (enterCode cs rip cs.selector.rpl) do
      modifyRegs fun x => { x with rip := rip }
      void shadow
    shadow
  setCode cs cs.selector.rpl
  whenQuirk .targetBeforeStackSegment (void arrive)
  let (ss, early) ← inTurnLocking .frameFaultsReorder (loadStack stack.selector) arrive
  setSegment .ss ss
  restoreStack stack.offset
  enterCode cs rip cs.selector.rpl
  returnShadow r kind early
  when (cs.selector.rpl != r.cpl) (Sem.forM dropIfPrivileged [.es, .ds, .fs, .gs])

/-- The frame is released at the stack width of either mode. -/
def returnOnStack (kind : FarReturn) (cs : Segment) (rip : Bits 64) (frame : Nat) : Sem Unit := do
  let r ← regs
  let early ← showsIf .frameFaultsReorder (cs.codeSize != r.cs.codeSize)
  when early (moveStack (Bits.ofNat 64 frame))
  enterCode cs rip r.cpl
  let cut := frame % 2 ^ stackBits r
  let late := if ← showsIf .releasedLengthCut (cut != frame) then cut else frame
  when (!early) (moveStack (Bits.ofNat 64 late))
  returnShadow r kind none

/-- The caller's stack is saved at `offset` if the level changed. -/
def callerStack (kind : FarReturn) (size : Size) (offset : Nat) (cs : Selector) :
    Sem (Option FarAddress) := do
  if cs.rpl == (← regs).cpl then pure none
  else do pure (some (← farOnStack (frameOrder kind) size offset))

def callerOf (kind : FarReturn) (size : Size) (offset : Nat) (s : Selector) :
    Sem (Segment × Option FarAddress) := do
  if ← showsIf .outerStackReadFirst (kind == .ret) then do
    let x ← inTurnLocking (frameOrder kind) (callerStack kind size offset s) (returnSegment s)
    pure (x.2, x.1)
  else inTurnLocking (frameOrder kind) (returnSegment s) (callerStack kind size offset s)

def farReturnFrame (kind : FarReturn) (size : Size) (offset : Nat) :
    Sem (Segment × Option FarAddress) := do
  callerOf kind size offset (← stackSelector size size.bytes)

/-- The offset may be read again while the descriptor is read. -/
def returnProtected (size : Size) (parameters : Bits 16) : Sem Unit := do
  let popped := 2 * size.bytes + parameters.toNat
  let free := parLocking (farReturnFrame .ret size popped) (stackWord size 0)
  let ordered := do
    let target ← farUnder .loadsReorder .laterFaultFirst size 0
    let offset := if ← shows .accessesReorder then stackWord size 0 else pure target.offset
    parLocking (callerOf .ret size popped target.selector) offset
  let ((cs, outer), rip) ← if ← shows .laterFaultFirst then free else faultsInOrder free ordered
  match outer with
  | some stack => do
    returnWithStack .ret cs rip stack
    moveStack (Bits.zext 64 parameters)
  | none => returnOnStack .ret cs rip popped

def returnRealTo (frame : Nat) (target : FarAddress) : Sem Unit := do
  jumpReal target.selector target.offset
  moveStack (Bits.ofNat 64 frame)

def returnReal (size : Size) (frame : Nat) : Sem Unit := do
  returnRealTo frame (← farOnStack .frameFaultsReorder size 0)

/-- The shadow frame and, below level 3, the stack words at `offsets` may be read ahead. -/
def readingFrames (size : Size) (offsets : List Nat) (m : Sem Unit) : Sem Unit := do
  let r ← regs
  let words := offsets.map fun k => void (stackWord size k)
  let shadow := [0#64, 8#64, 16#64].map fun k => do
    void (withRegs (← leavingState r) (loadShadow 64 (r.ssp + k)))
  readingAhead ((if r.inUserMode then [] else words) ++ if r.shadowActive then shadow else []) m

def farReturn (size : Size) (parameters : Bits 16) : Sem Unit := do
  let popped := 2 * size.bytes + parameters.toNat
  if (← regs).in8086Mode then returnReal size popped
  else readingFrames size [popped, popped + size.bytes] (returnProtected size parameters)

end X86.Insn
