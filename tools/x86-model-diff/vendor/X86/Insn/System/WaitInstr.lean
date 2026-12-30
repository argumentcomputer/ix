-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Msr
public import X86.Insn.ReadWrite
public import X86.Sem.Breakpoint
public import X86.Sem.Progress
public import X86.Syntax.System

/-! Waiting for a store, an interrupt or a time. -/

@[expose] public section
namespace X86

/-- The aligned line of the smallest size in CPUID leaf 5, or one byte. SDM 3A 11.10.5. -/
def CpuModel.monitorLine (c : CpuModel) (a : PAddr) : Loc :=
  let size := max 1 ((c.cpuid 5 0).eax.field 0 16)
  List.range' (a - a % size) size

namespace Insn
open Sem

def requireMonitor : Sem Unit := do
  udIf (← MsrSwitch.noMonitor.applies)
  when ((← regs).cpl != ring0) do
    udIf (← MsrSwitch.kernelOnlyMonitor.applies)
    udIf (!(← shows .userMonitor))

/-- A hypervisor may skip MONITOR or MWAIT and the checks of its operands. -/
def skippedByHost : Sem Bool := do anyBoolIf ((← cpu).has .hypervisor)

def upperRcxSet : Sem Bool := do return (← regs).in64BitMode && (← gpr .rcx) &&& high32 != 0#64

def monitorOperand (seg : Seg) (addressSize : Size16Up) (address : Gpr) : Sem Loc := do
  let r ← regs
  let offset := Bits.zext 64 (← readGpr addressSize.size address)
  if ← showsIf .monitorWatchesCode (seg == .cs && !r.in64BitMode && !r.cs.readable) then do
    let la ← linearAddress seg offset 1 .execute
    checkLass seg la 1 .read
    locatePages la 1 .read
  else locate seg offset 1 .read

/-- The check may be skipped, since MSR 123H can turn UMONITOR off. SDM 4 Table 2-2. -/
def userMonitorOperand (seg : Seg) (addressSize : Size16Up) (address : Gpr) : Sem Unit :=
  maybe (void (monitorOperand seg addressSize address))

/-- MONITOR and MONITORX. The old watch ends in a step of its own, so that a new watch on the same
line starts afresh. -/
def armMonitor (seg : Seg) (addressSize : Size16Up) : Sem Unit := do
  if ← skippedByHost then do
    orderLoads
    setMonitored []
  else do
    gpIf ((← readGpr .b32 .rcx) != 0#32)
    gpIf ((← upperRcxSet) && (← quirk .monitorChecksRcx))
    let loc ← monitorOperand seg addressSize .rax
    orderLoads
    persist fun r => { r with monitored := [] }
    setMonitored (loc.flatMap (← cpu).monitorLine)

/-- ECX of MWAIT and MWAITX. -/
abbrev WaitOptions := Bits 32

def WaitOptions.breaksWhenMasked (x : WaitOptions) : Bool := x.bit 0
/-- Only MWAITX has a timer. -/
def WaitOptions.timed (x : WaitOptions) : Bool := x.bit 1
def WaitOptions.monitorless (x : WaitOptions) : Bool := x.bit 2

/-- Each option needs a feature. -/
def waitOptions (known : List (Nat × Feature)) : Sem WaitOptions := do
  let options ← readGpr .b32 .rcx
  gpIf (!Bits.subsetOf (Bits.zext 64 options) ((← cpu).bitsFor known))
  when (← upperRcxSet) (unlessShown .mwaitIgnoresUpperRcx gp)
  pure options

/-- A hypervisor that performs the wait need not show `waitSkipsDebug`. -/
def skipsDebug : Sem Bool := do return (← shows .waitSkipsDebug) && !(← skippedByHost)

/-- RF may stay set, and a pending trap may wait as after a load of SS. -/
def maySkipDebug : Sem Unit := do
  when (← startRegs).systemFlags.rf do when (← skipsDebug) setResumeFlag
  when (← regs).trapPending do
    when (← skipsDebug) do
      let shadow ← anyOf InterruptShadow.movSs [.none]
      modifyRegs fun r => { r with interruptShadow := shadow }

/-- No wait begins while a trap is put off. -/
def untimedWait (options : WaitOptions) : Sem Unit := do
  let r ← regs
  let waits := (!r.monitored.isEmpty || options.monitorless) && r.interruptShadow != .movSs
  when options.monitorless (setMonitored [])
  when waits (unlessTrapped (shows .steppedWaitStops) (wait options.breaksWhenMasked))

def userWait (control : Gpr) : Sem Unit := do
  requireTsc
  gpIf ((← readGpr .b32 control) >>> 1 != 0#32)
  setOnlyFlag .cf (← anyBool)

def WaitInstr.run : WaitInstr → Sem Unit
  | .monitor seg addressSize => do
    requireMonitor
    armMonitor seg addressSize
  | .monitorx seg addressSize => armMonitor seg addressSize
  | .umonitor seg addressSize address => do
    userMonitorOperand seg addressSize address
    setMonitored []
  | .mwait => do
    requireMonitor
    when (!(← skippedByHost)) do
      let options ← waitOptions [(0, .maskedWake), (2, .monitorlessWait)]
      gpIf (!options.monitorless && !(← cpu).has .monitor)
      maySkipDebug
      untimedWait options
  | .mwaitx => do
    let options ← waitOptions [(0, .maskedWake), (1, .monitorx)]
    maySkipDebug
    when (!options.timed || (← readGpr .b32 .rbx) == 0#32) (untimedWait options)
  | .tpause control | .umwait control => userWait control

end Insn
end X86
