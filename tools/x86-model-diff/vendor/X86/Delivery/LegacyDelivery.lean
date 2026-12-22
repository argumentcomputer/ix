-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.TaskSwitch

/-! Delivery outside long mode. SDM 3A 7.12 and 3B 23.3, APM 2 8.6 to 8.8. -/

@[expose] public section
namespace X86
open Sem
namespace Delivery

/-- Virtual-8086 code is left only for level 0, but the stack of another level may fault first.
A refused segment may be treated as present, and as marked accessed already. -/
def handlerCode (e : Interrupt) (s : Selector) : Sem Segment := do
  let r ← regs
  let d ← readDescriptor s 0 e.setsExt
  let refused := r.inV86Mode && ((d.segment s).conforming || (d.segment s).dpl != ring0)
  when (refused && !d.present) (maybe (raise (.generalProtection (e.faultCode (.segment s)))))
  let premarked ← quirkIf .refusedHandlerUnmarked refused
  let cs ← admitSegment s e.setsExt (fun x => x.isCode && Bits.ule x.dpl r.cpl)
    .segmentNotPresent (if premarked then d.setAccessed else d)
  when refused do
    modifyRegs fun x => { x with cpl := cs.dpl }
    whenQuirkIf .refusedHandlerTriesStack (!cs.conforming && cs.dpl != r.cpl)
      (switchStack e.setsExt)
    raise (.generalProtection (e.faultCode (.segment s)))
  pure cs

/-- The segments saved and dropped, in the order they are pushed. -/
def leftBehind (r : Regs) : List Seg := if r.inV86Mode then [.gs, .fs, .ds, .es] else []

/-- AMD loads a null selector. APM 3 INT. -/
def clearSegment (seg : Seg) : Sem Unit := do
  let loads := (← quirk .nullSelectorBaseLoose) || (← shows .leavingV86DropsBase)
  if loads then do setSegment seg (← loadData seg (.null ring0)) else dropSegment seg

def framed (s : Selector) : Sem (Bits 64) := do
  if ← shows .framePaddingFree then padded s else pure (Bits.zext 64 s.toBits)

def enterGate (e : Interrupt) (size : Size) (gate : Gate) : Sem Unit := do
  let r ← regs
  let cs ← handlerCode e gate.selector
  let cpl := cs.handlerLevel r.cpl
  let frame ← savedFrame e r.cs.selector
  let data ← Sem.mapM (fun seg => framed (r.segment seg).selector) (leftBehind r)
  let outer ← if cpl == r.cpl then pure [] else do pure [← framed frame.ss, frame.rsp]
  let inner := [frame.rflags, ← framed frame.cs, frame.rip] ++ (← errorCode e).toList
  setCode cs cpl
  startHandler gate
  when (cpl != r.cpl) (switchStack e.setsExt)
  let stack := (← regs).ss.selector
  saveFrames e (frame.interrupted r) size (pure none) do
    pushGateFrame (e.faultCode (if cpl == r.cpl then .none else .segment stack)) 0
      ((data ++ outer ++ inner).map fun w => pure (.value (Bits.zext size.bits w))) gate.target
  Sem.forM clearSegment (leftBehind r)

/-- The frame is saved in the interrupted task. -/
def enterTask (e : Interrupt) (task : Selector) : Sem Unit := do
  let frame ← savedFrame e (← regs).cs.selector
  setRflags frame.rflags
  modifyRegs frame.interrupted
  (TaskSwitch.interrupt e (← errorCode e)).run task

/-- Entries take 8 bytes. -/
def enterProtected (e : Interrupt) : Sem Unit := do
  let r ← regs
  let code := e.faultCode (.gate e.vector)
  let entry ← r.idtr.table.read 64 (8 * e.vector.toNat) (.generalProtection code)
  let g ← admitGate e code ⟨entry⟩
  if g.isTaskGate r then enterTask e g.gateSelector
  else enterGate e (g.gateSize r) (.ofEntry r g ⟨0#64⟩)

/-- The `entry` is a far address, read before or after the pushes. -/
def enter8086 (frame : ReturnFrame) (entry : Sem (Bits 32)) : Sem Unit := do
  let words := [frame.rflags.slice 0 16, frame.cs.toBits, frame.rip.slice 0 16]
  let early ← entry
  pushAll (words.map fun w => pure (.value w)) (checkTarget (Bits.zext 64 (early.slice 0 16)))
  let handler ← if ← shows .systemChecksReorder then entry else pure early
  jumpReal (.ofBits (handler.slice 16 16)) (Bits.zext 64 (handler.slice 0 16))

def enterReal (e : Interrupt) : Sem Unit := do
  let r ← regs
  enter8086 (← savedFrame e r.cs.selector)
    (r.idtr.table.read 32 (4 * e.vector.toNat) (.generalProtection .zero))
  setSystemFlags fun f => { f with ie := false, tf := false, ac := false, rf := false }

end Delivery
end X86
