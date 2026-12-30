-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.ControlFlow
public import X86.Sem.Order

/-! Far transfers keep CS, the linear return address and the old stack top on the shadow stack.
A kernel shadow stack starts at a token: its own address, with bit 0 set while it is in use.
Each action runs once CS has changed; `old` is the state before.
SDM 1 18.2.3, APM 2 18.4 to 18.6. -/

@[expose] public section
namespace X86.Sem

/-- Set or clear the busy bit of a valid token; returns whether it was valid. -/
def markToken (ssp : Bits 64) (busy : Bool) : Sem Bool := do
  let expected := ssp.setBit 0 (!busy)
  let loc ← locateShadow ssp 8 .shadowWrite
  pure ((← lockedRmw loc fun t => if t == expected then ssp.setBit 0 busy else t) == expected)

/-- A fault on the token's address may come first. -/
def refuseToken (ssp : Bits 64) (refused : Exception) : Sem Unit := do
  maybe (void (locateShadow ssp 8 .shadowWrite))
  raise refused

/-- Switch to the stack that starts at a free token. -/
def takeToken (ssp : Bits 64) (throughGate : Bool) (refused : Exception) : Sem Unit := do
  setSsp ssp
  let high := (← regs).sspTooHigh
  when (high && !(← showsIf .farShadowWhole (high && throughGate))) (refuseToken ssp refused)
  raiseIf (!(← markToken ssp true)) refused

/-- Clear the busy bit of a valid token at `ssp`. -/
def freeToken (old : Regs) (ssp : Bits 64) : Sem Unit :=
  void (withRegs old (markToken ssp false))

/-- In long mode the address is made canonical. SDM 2A INT n. -/
def saveUserSsp (old : Regs) : Sem Unit := do
  let adjusted := (← cpu).signExtend old.ssp
  let loose := adjusted != old.ssp && !old.efer.lma
  let ssp ← if loose then anyOf adjusted [old.ssp] else pure adjusted
  modifyRegs fun r => { r with cet := r.cet.save ring3 ssp }

/-- Outside long mode SDM 4 Table 2-2 drops the upper half; SDM 2A CALL checks it. -/
def savedSsp (level : Bits 2) : Sem (Bits 64) := do
  let r ← regs
  let ssp := r.cet.plSsp.get level
  if r.efer.lma || (← showsIf .farShadowWhole (!r.efer.lma)) then pure ssp else mayNarrow ssp

/-- `shows d`, but either answer in a task switch. -/
def showsOutsideTask (d : Choice) : Sem Bool := do
  if (← regs).tr.selector.index == (← startRegs).tr.selector.index then shows d else anyBool

/-- The token and a frame should fit in one aligned block of 32 bytes, which not every processor
checks. -/
def claimShadow (ssp : Bits 64) (framed : Bool) (blockChecked : Choice) (refused : Exception) :
    Sem Unit := do
  when (ssp.toNat % 8 != 0) (refuseToken ssp refused)
  raiseIf (← showsIf blockChecked (ssp.toNat % 32 != 24)) refused
  when framed do
    when (← showsOutsideTask .shadowSlotCheckedFirst)
      (void (locateShadow (ssp - 24#64) 8 .shadowWrite))
  takeToken ssp true refused

/-- FRED saves `info` above the selector. Four zero bytes pad a misaligned stack, and may be
written first on an aligned one. One that was just `claimed` need not be padded. -/
def pushShadowFrame (old : Regs) (info : Bits 48) (claimed : Bool) : Sem Unit := do
  let ssp := (← regs).ssp
  let top := (ssp &&& ~~~7#64) - 24#64
  let caller := Segmentation.instructionStart old
  let pad := storeShadow (ssp - 4#64) 0#32
  if ssp.bit 2 then pad else if claimed then maybe pad else whenShown .shadowPaddedAlways pad
  let slot := fun offset (v : Bits 64) => do
    pure (DataMove.mk (.value v) (← locateShadow (top + offset) 8 .shadowWrite))
  storeFrame (← showsOutsideTask .shadowFramePushedInOrder)
    [slot 16#64 (info ++ old.cs.selector.toBits), slot 8#64 caller, slot 0#64 old.ssp] (pure ())
  addSsp (top - ssp)

/-- The return address is saved whole or cut to the `size` of the pushes. -/
def mayCutReturn (old : Regs) (size : Size) : Sem Regs := do
  let cut := Bits.zext 64 (Bits.zext size.bits old.rip)
  pure (if ← showsIf .shadowReturnCut (cut != old.rip) then { old with rip := cut } else old)

/-- The saved pointer may outlast a fault. SDM 2A INT. -/
def mayKeepUserSsp : Sem Unit := do
  let ssp := (← regs).cet.plSsp.get ring3
  maybe (persist fun r => { r with cet := r.cet.save ring3 ssp })

/-- Each step may go by the level of the old stack segment instead (SDM 2A INT n), except where
SYSRET leaves the kernel's segment in place. -/
def leavesUser (old : Regs) : Sem Bool := do
  let leaves := old.inUserMode && !(← regs).inUserMode
  let odd := !old.efer.lma && old.ss.dpl != ring3 && !(← quirk .sysretKeepsStackSegment)
  if leaves && odd then anyBool else pure leaves

/-- In virtual-8086 mode a shadow stack that is enabled may count. -/
def hadShadow (old : Regs) : Sem Bool :=
  if old.shadowEnabled && old.inV86Mode then anyBool else pure old.shadowActive

/-- After a call or interrupt, which may name a `dedicated` stack, and may save the user SSP from
virtual-8086 mode. -/
def enterShadow (old : Regs) (size : Size) (dedicated : Option (Bits 64)) : Sem Unit := do
  let r ← regs
  let saves ← leavesUser old
  when ((← hadShadow old) && saves) (saveUserSsp old)
  when r.shadowActive do
    when saves mayKeepUserSsp
    let framed := !(← leavesUser old)
    let usual ← if r.cpl == old.cpl then pure none else do pure (some (← savedSsp r.cpl))
    let checked := if ← leavesUser old then Choice.bareTokenBlockChecked else .tokenBlockChecked
    Sem.forM (fun ssp => claimShadow ssp framed checked (.generalProtection .zero))
      (dedicated.or usual).toList
    when framed do
      pushShadowFrame (← mayCutReturn old size) 0#48 (dedicated.or usual).isSome

/-- After SYSCALL or SYSENTER, which may leave virtual-8086 mode before saving. -/
def enterShadowFast (old : Regs) : Sem Unit := do
  when old.shadowActive (saveUserSsp old)
  when (old.shadowEnabled && old.inV86Mode) (maybe (saveUserSsp old))
  when (← regs).shadowActive (setSsp 0#64)

structure ShadowFrame where
  (cs caller ssp : Bits 64)

def ShadowFrame.read : Sem ShadowFrame := do
  let ssp := (← regs).ssp
  let word := fun offset => loadShadow 64 (ssp + offset)
  let (cs, caller, ssp) ← par (word 16#64) (par (word 8#64) (word 0#64))
  pure ⟨cs, caller, ssp⟩

def ShadowFrame.returnsTo (f : ShadowFrame) (new : Regs) (info : Bits 48) : Bool :=
  f.cs == info ++ new.cs.selector.toBits && f.caller == Segmentation.instructionStart new

/-- The stack top saved in a frame that must match the return address in `new`. -/
def popShadowFrame (new : Regs) (info : Bits 48) : Sem (Bits 64) := do
  let f ← ShadowFrame.read
  raiseIf (!f.returnsTo new info || f.ssp.toNat % 4 != 0) (.controlProtection .farReturn)
  pure f.ssp

/-- The state in which a far return reaches the stack it leaves. -/
def leavingState (old : Regs) : Sem Regs := do
  let wide ← showsIf .farShadowWhole (old.efer.lma && !old.in64BitMode)
  pure (if wide then { old with cs := .flatCode64 old.cs.selector old.cpl } else old)

def pastFrame (old : Regs) : Sem (Bits 64) := do
  let whole := old.ssp + 24#64
  pure (if ← showsIf .farShadowWhole (!old.in64BitMode) then whole else old.addressWidth.wrap whole)

/-- The stack top to return to, and the one left behind. -/
def shadowToResume (old : Regs) : Sem (Bits 64 × Bits 64) := do
  let r ← regs
  raiseIf (old.shadowActive && old.ssp.toNat % 8 != 0) (.controlProtection .farReturn)
  if r.inUserMode && !old.inUserMode then do pure (← savedSsp ring3, old.ssp)
  else do pure (← withRegs (← leavingState old) (popShadowFrame r 0#48), ← pastFrame old)

inductive FarReturn | ret | iret
  deriving DecidableEq

/-- Free the stack left behind; within a level only IRET in long mode does. APM 3 IRET also
touches the token slot of a stack it stays on. With FRED it may ignore tokens (SDM 3A 8.5.1). -/
def releaseShadow (old : Regs) (kind : FarReturn) (next left : Bits 64) : Sem Unit := do
  let free := freeToken old left
  let touch := void (withRegs old (locateShadow left 8 .shadowWrite))
  if (← regs).cpl != old.cpl then free
  else when (kind == .iret && old.efer.lma) do
    if next == left then maybe touch else if old.cr4.fred then maybe free else free

/-- For a stack that is too high, both manuals give IRET #GP in one place and #CP in another. -/
def resumeShadowAt (kind : FarReturn) (ssp : Bits 64) : Sem Unit := do
  setSsp ssp
  let r ← regs
  let high := r.sspTooHigh
  when (high && kind == .iret) (maybe (raise (.controlProtection .farReturn)))
  gpIf (high && !(← showsIf .highShadowOnReturn (high && !r.efer.lma)))
  gpIf (r.in64BitMode && !Segmentation.canonical r ssp)

/-- After a far return, which may have found the stacks `early`. A pointer above 4 GB may fault even
if only user code has a shadow stack (AMD erratum 1373). -/
def returnShadow (old : Regs) (kind : FarReturn) (early : Option (Bits 64 × Bits 64)) :
    Sem Unit := do
  let r ← regs
  let active := r.shadowActive
  mayGpIf (!active && { r with cpl := ring3 }.sspTooHigh && (← quirk .narrowCetDiffers))
  when (old.shadowActive || active) do
    let x ← orLoad (fun _ => shadowToResume old) (0, early)
    when active (resumeShadowAt kind x.1)
    when old.shadowActive do releaseShadow (← leavingState old) kind x.1 x.2

end X86.Sem
