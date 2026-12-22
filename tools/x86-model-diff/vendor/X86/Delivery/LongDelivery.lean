-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.Gate
public import X86.Delivery.Tss

/-! Delivery in long mode. SDM 3A 7.14, APM 2 8.9. -/

@[expose] public section
namespace X86
open Sem

namespace Delivery

def gateHalf (e : Interrupt) (k : Nat) : Sem Descriptor := do
  let outside := Exception.generalProtection (e.faultCode (.gate e.vector))
  return ⟨← (← regs).idtr.table.read 64 (16 * e.vector.toNat + 8 * k) outside⟩

/-- The first half may be checked before the second is read. -/
def readGate (e : Interrupt) : Sem (Descriptor × Descriptor) :=
  inTurn .systemChecksReorder
    (do admitGate e (e.faultCode (.gate e.vector)) (← gateHalf e 0)) (gateHalf e 1)

def handlerStack (e : Interrupt) (gate : Gate) (cpl : Bits 2) : Sem (Bits 64) := do
  let r ← regs
  if gate.stack != 0#3 then longModeStack (Tss.dedicatedSlot gate.stack) e.setsExt
  else if cpl == r.cpl then pure (r.gpr.get .rsp)
  else longModeStack (Tss.levelSlot cpl) e.setsExt

/-- The table has eight 8-byte entries, indexed by the number of the dedicated stack. -/
def handlerShadow (gate : Gate) : Sem (Option (Bits 64)) := do
  let r ← regs
  let entry : SystemTable := ⟨r.cet.isstAddr + Bits.zext 64 (gate.stack ++ 0#3), 7#32⟩
  if gate.stack != 0#3 then do pure (some (← entry.read 64 0 (.generalProtection .zero)))
  else pure none

/-- The manuals give different error codes. SDM 2A INT n, APM 3 INT. -/
def badStack (namesStack : Bool) (e : Interrupt) : Sem Unit := do
  let ss := (← regs).ss.selector
  let named := if ← usually .errorCodeFree namesStack then .segment ss else .none
  raise (.stackFault ⟨named, e.setsExt && !(← shows .badStackInternal)⟩)

/-- The mode changes before the frame is built. A non-canonical target faults before the pushes
(SDM) or after them (APM). -/
def enterLong (e : Interrupt) : Sem Unit := do
  let r ← regs
  let (lower, upper) ← readGate e
  let cs ← loadSegment lower.gateSelector e.setsExt
    (fun d => d.codeSize == .code64 && Bits.ule d.dpl r.cpl) .segmentNotPresent
  let targetFault := Exception.generalProtection (e.faultCode .none)
  let cpl := cs.handlerLevel r.cpl
  setCode cs r.cpl
  let frame ← savedFrame e r.cs.selector
  let words := (← errorCode e).toList ++ frame.words
  let sp ← handlerStack e (.ofEntry r lower upper) cpl
  let gate := Gate.ofEntry r lower (← loadLate upper (gateHalf e 1))
  let badTarget := !Segmentation.canonical r gate.target
  -- The handler's stack is aligned down to 16 bytes.
  let top := (sp &&& ~~~15#64) - Bits.ofNat 64 (8 * words.length)
  let refused := badStack (gate.stack != 0#3 && cpl == r.cpl && (← quirk .istFaultNamesSs)) e
  whenShownIf .stackTopChecked (!Segmentation.canonical r sp) refused
  setCode cs cpl
  saveFrames e (frame.interrupted r) .b64 (handlerShadow gate)
    (writeWords (framePrivilege false cpl) refused top words (raiseIf badTarget targetFault))
  when (cpl != r.cpl) (setSegment .ss (Segment.null cpl))
  setGpr .rsp top
  startHandler gate

end Delivery

end X86
