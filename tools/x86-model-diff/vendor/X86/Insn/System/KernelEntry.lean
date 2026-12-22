-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.System.Virtual8086
public import X86.Insn.System.FlagInstr

/-! Instructions that enter and leave the kernel. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- A fault on the way to the handler is a fault of the instruction itself. -/
def softwareInterrupt (e : Interrupt) : Sem Unit := do
  unlessShown .deliveryKeepsBuffer (fence .drain)
  reportDebug e
  dropHeldCauses
  Delivery.enter e

def execInt (e : Interrupt) : Sem Unit := do
  let r ← regs
  readingAhead (if r.inV86Mode && r.cr4.vme then [void (Vme.entry e.vector)] else []) do
    if ← Vme.takes e.vector then do
      dropHeldCauses
      Vme.deliver e.vector
    else do
      gpIf r.ioplSensitive
      softwareInterrupt e

def checkFastTarget (rip : Bits 64) : Sem Unit := do
  when (← quirk .syscallChecksTarget) (checkTarget rip)

def syscallLongMode : Sem Unit := do
  let r ← regs
  let entry := if r.in64BitMode then r.lstar else r.cstar
  let bad := !Segmentation.canonical r entry
  checkFastTarget entry
  gpIf (bad && !(← showsIf .syscallUnchecked bad))
  when (stackBits r == 32) (unlessShown .upperRspFree clearUpperRsp)
  setCode (.flatCode64 r.star.kernel ring0) ring0
  enterShadowFast r
  setGpr .rcx r.rip
  setGpr .r11 r.rflags
  setSegment .ss (.flatData (r.star.kernel.plus 1#13) ring0)
  setRflags (r.rflags &&& ~~~r.fmask)
  modifyRegs fun s => { s with rip := entry }
  setTracker .waiting

/-- Outside long mode APM 3 SYSCALL leaves the shadow stack alone; APM 2 18.7 does not. -/
def syscall32 : Sem Unit := do
  let r ← regs
  setCode (.flatCode32 r.star.kernel ring0) ring0
  setGpr .rcx r.rip
  setSegment .ss (.flatData (r.star.kernel.plus 1#13) ring0)
  setSystemFlags fun f => { f with vm := false, ie := false }
  when r.cr4.cet (maybe (enterShadowFast r))
  jump (Bits.zext 64 r.star.legacyEntry)

/-- SDM 2 SYSCALL contradicts itself on whether FRED needs EFER.SCE. -/
def execSyscall : Sem Unit := do
  let r ← regs
  when (!r.efer.sce) (if r.cr4.fred then maybe ud else ud)
  dropHeldHits
  if r.cr4.fred then Fred.enter .syscall
  else if r.efer.lma then syscallLongMode
  else syscall32

def sysenterWithoutFred : Sem Unit := do
  let r ← regs
  let cs := { r.sysenter.cs with rpl := ring0 }
  udIf (r.efer.lma && (← quirk .sysenterLegacyOnly))
  gpIf (cs.isNull || r.inRealMode)
  dropHeldHits
  setSystemFlags fun f => { f with vm := false, ie := false }
  setCode (if r.efer.lma then .flatCode64 cs ring0 else .flatCode32 cs ring0) ring0
  enterShadowFast r
  let width := (← regs).addressWidth
  jump (width.wrap r.sysenter.rip)
  whenShownIf .sysenterCopiesTracker r.inV86Mode (modifyRegs (·.withTracker r.cet.user.tracker))
  setTracker .waiting
  setSegment .ss (.flatData (cs.plus 1#13) ring0)
  setGpr .rsp (width.wrap r.sysenter.rsp)

def execSysenter : Sem Unit := do
  if (← regs).cr4.fred then Fred.enter .sysenter else sysenterWithoutFred

def returnTarget (size : Size32Up) : Sem (Bits 64) := do
  let rip := size.wrap (← gpr .rcx)
  checkFastTarget rip
  pure rip

/-- User code of either width; the 64-bit selector is two entries after `first`. -/
def setUserCode (first : Selector) (size : Size32Up) : Sem Unit := do
  dropHeldHits
  setCode (if size == .b64 then .flatCode64 (first.plus 2#13) ring3 else .flatCode32 first ring3)
    ring3
  let r ← regs
  when r.shadowActive (setSsp (r.cet.plSsp.get ring3))
  narrowSsp

def execSysret (size : Size32Up) : Sem Unit := do
  let r ← regs
  let stack := r.star.user.plus 1#13
  gpIf r.inRealMode
  let rip ← returnTarget size
  setUserCode r.star.user size
  setSegment .ss
    (if ← quirk .sysretKeepsStackSegment then { r.ss with selector := stack }
     else .flatData { stack with rpl := ring3 } ring3)
  if r.in64BitMode then setRflags (r.gpr.get .r11)
  else setSystemFlags fun f => { f with ie := true }
  setSystemFlags fun f => { f with rf := false, vm := false }
  modifyRegs fun s => { s with rip := rip }

/-- A return to 32-bit code may check the whole of both registers. -/
def execSysexit (size : Size32Up) : Sem Unit := do
  let r ← regs
  let canonical := [Gpr.rcx, .rdx].all fun g => Segmentation.canonical r (r.gpr.get g)
  gpIf (r.sysenter.cs.isNull || r.inRealMode)
  gpIf (size == .b64 && !canonical)
  gpIf (← showsIf .narrowTargetCanonical (!canonical && r.efer.lma))
  setUserCode (r.sysenter.cs.plus 2#13) size
  setSegment .ss (.flatData ((← regs).cs.selector.plus 1#13) ring3)
  setGpr .rsp (size.wrap (r.gpr.get .rcx))
  jump (size.wrap (r.gpr.get .rdx))

/-- An IRET that then faults may leave NMIs blocked, except with `faultingIretUnblocksNmi`. -/
def unblockNmi : Sem Unit := do
  let evenIfFaulting ←
    if (← regs).nmiBlocked && !(← quirk .faultingIretUnblocksNmi) then anyBool else pure true
  if evenIfFaulting then persist fun r => { r with nmiBlocked := false }
  else modifyRegs fun r => { r with nmiBlocked := false }

/-- The code segment and stack to return to. 64-bit code always restores a stack. -/
def iretFrame (size : Size) : Sem (Segment × Option FarAddress) := do
  if (← regs).in64BitMode then
    parLocking (do returnSegment (← stackSelector size size.bytes))
      (do return some (← farOnStack .frameFaultsReorder size (3 * size.bytes)))
  else farReturnFrame .iret size (3 * size.bytes)

def interruptedStack (size : Size) (cs : Selector) : Sem (Option FarAddress) := do
  if (← regs).in64BitMode then do
    pure (some (← farOnStack .frameFaultsReorder size (3 * size.bytes)))
  else callerStack .iret size (3 * size.bytes) cs

def iretProtected (size : Size) : Sem Unit := do
  let flagsAndRip := par (stackWord size (2 * size.bytes)) (stackWord size 0)
  let free := parLocking flagsAndRip (iretFrame size)
  let ordered := do
    let (popped, target) ← inTurn .frameFaultsReorder (stackWord size (2 * size.bytes))
      (farUnder .loadsReorder .frameFaultsReorder size 0)
    let stack := interruptedStack size target.selector
    let code := returnSegment target.selector
    let rest ← if ← quirk .iretReadsStackFirst then do
        let (outer, cs) ← inTurnLocking .frameFaultsReorder stack code
        pure (cs, outer)
      else inTurnLocking .frameFaultsReorder code stack
    pure ((popped, target.offset), rest)
  let ((rflags, rip), cs, outer) ←
    if ← shows .frameFaultsReorder then free else faultsInOrder free ordered
  restoreFlags size rflags
  match outer with
  | some stack => returnWithStack .iret cs rip stack
  | none => returnOnStack .iret cs rip (3 * size.bytes)

/-- The frame may fault first. In virtual-8086 mode APM 3 IRET clears RF and the SDM loads it. In
that mode a CS limit below FFFFH, which only VMRUN loads, is not modelled under CR4.VME. -/
def iret8086 (size : Size) : Sem Unit := do
  let flags := stackWord size (2 * size.bytes)
  let frame := inTurn .frameFaultsReorder flags (farOnStack .frameFaultsReorder size 0)
  let r ← regs
  whenShown .frameFaultsReorder (void (par flags (scratch (returnReal size 0))))
  beforeFault (checkFlagAccess size)
    (whenQuirkIf .refusedIretReads r.cr4.vme (void frame))
  whenShown .frameFaultsReorder (scratch do popFlags .vifIretKeepsTf size (← flags))
  let (popped, target) ← frame
  popFlags .vifIretKeepsTf size popped
  stuckIf (r.inV86Mode && r.cr4.vme && Bits.ult r.cs.limit 0xFFFF#32)
  whenShownIf .v86IretClearsRf r.inV86Mode clearResumeFlag
  if ← shows .frameFaultsReorder then returnReal size (3 * size.bytes)
  else returnRealTo (3 * size.bytes) target

def iretTask : Sem Unit := do
  gpIf (← regs).efer.lma
  setSystemFlags fun f => { f with nt := false }
  TaskSwitch.resume.run (← (← Tss.current).readSelector 0)

/-- The popped flags may select virtual-8086 mode. After a fault it is a protected-mode frame. -/
def iretFromCpl0 (size : Size) : Sem Unit := do
  let flags ← onFault (stackWord size (2 * size.bytes)) fun e => do
    raiseIf e.isNestedPageFault e
    pure 0#64
  if !(SystemFlags.ofBits flags).vm then iretProtected size else do
    iretToV86 (.ofBits flags)
    setRflags flags

def execIret (size : Size) : Sem Unit := do
  unblockNmi
  let r ← regs
  -- A 64-bit frame is read in any order already.
  let early := readingFrames size (if r.in64BitMode then [] else [1, 3, 4].map (· * size.bytes))
  if r.in8086Mode then iret8086 size
  else if r.systemFlags.nt then iretTask
  else if r.cpl == ring0 && !r.efer.lma then early (iretFromCpl0 size)
  else early (iretProtected size)
  serialize

end X86.Insn
