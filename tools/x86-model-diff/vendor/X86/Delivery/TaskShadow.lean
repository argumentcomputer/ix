-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.ShadowFrame
public import X86.Delivery.TaskState

/-! Each task has a shadow stack that starts at a token. A call leaves its frame there, and IRET
takes it back. SDM 3A 10.3, APM 2 12.3.2. -/

@[expose] public section
namespace X86
open Sem
namespace Tss

def resumesInUserMode (t : Tss) : Sem Bool := do
  let (rflags, cs) ← par (t.read (t.slotOf .flags)) (t.readSelector (t.slotOf (.selector .cs)))
  pure ((SystemFlags.ofBits rflags).vm || cs.rpl == ring3)

/-- IRET frees the stack while the old address space is loaded. A return from the kernel to user
code finds no frame. -/
def unwindShadow (new : Tss) : Sem (Option ShadowFrame) := do
  let r ← regs
  if !r.inUserMode && (← new.resumesInUserMode) then do
    freeToken r r.ssp
    pure none
  else do
    let frame ← ShadowFrame.read
    freeToken r (← mayNarrow (r.ssp + 24#64))
    pure (some frame)

/-- A call from user code to the kernel leaves no frame. -/
def leavesFrame : Option Regs → Sem Bool
  | none => pure false
  | some old => do pure ((← hadShadow old) && !(← leavesUser old))

/-- The address of the token follows the slot with the trap bit. -/
def claimShadowStack (new : Tss) (caller : Option Regs) : Sem Unit := do
  when (← regs).shadowActive do
    let framed ← leavesFrame caller
    claimShadow (← new.read (new.afterFields + 1)) framed .taskTokenBlockChecked new.invalidTss
    maybe commit
    when framed (Sem.forM (pushShadowFrame · 0#48 true) caller.toList)
  setTracker .waiting

def restoreShadow (frame : Option ShadowFrame) : Sem Unit := do
  let r ← regs
  raiseIf (!frame.all (·.returnsTo r 0#48)) (.controlProtection .farReturn)
  when r.shadowActive do
    let ssp := (frame.map (·.ssp)).getD (← mayNarrow (r.cet.plSsp.get ring3))
    setSsp ssp
    raiseIf (ssp.toNat % 4 != 0 || (← regs).sspTooHigh) (.controlProtection .farReturn)

end Tss
end X86
