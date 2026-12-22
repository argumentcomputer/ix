-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Regs
public import X86.State.Translation

/-! An interrupt transfers control to a handler chosen by its vector. Exceptions are raised by the
running instruction; the others come from INT n, INT3, INTO, a system call under FRED, or outside.
SDM 3A 7.15, APM 2 8.2. -/

@[expose] public section
namespace X86

/-! ## What an exception reports -/

inductive ErrorIndex
  | none
  | segment (s : Selector)
  | gate (vector : Bits 8)

/-- What a protection fault reports. SDM 3A 7.13, APM 2 8.4.1. -/
structure ErrorCode where
  index : ErrorIndex
  /-- Raised while delivering anything but a `software` interrupt. -/
  external : Bool

def ErrorCode.zero : ErrorCode := ⟨.none, false⟩

def ErrorCode.toBits (c : ErrorCode) : Bits 64 :=
  Bits.ofBool 64 c.external |||
    match c.index with
    | .none => 0#64
    | .segment s => Bits.zext 64 { s with rpl := 0#2 }.toBits
    | .gate vector => Bits.zext 64 (vector ++ 2#3)

/-- What a control-protection fault reports. -/
inductive ControlFault | nearReturn | farReturn | endbranch | rstorssp | setssbsy

def ControlFault.toBits : ControlFault → Bits 64
  | .nearReturn => 1#64
  | .farReturn => 2#64
  | .endbranch => 3#64
  | .rstorssp => 4#64
  | .setssbsy => 5#64

/-- `memory` is a data or port breakpoint, or a bus lock. -/
inductive DebugCause
  | singleStep | memory | registerAccess | taskSwitch | int1
  | code (hits : Bits 4)

def DebugCause.isTrap : DebugCause → Bool
  | .singleStep | .memory | .taskSwitch => true
  | _ => false

def DebugCause.record (dr6 : Dr6) (others : Bits 4) : DebugCause → Dr6
  | .singleStep => { dr6 with hits := others, bs := true }
  | .registerAccess => { dr6 with hits := others, bd := true }
  | .taskSwitch => { dr6 with hits := others, bt := true }
  | .code hits => { dr6 with hits := others ||| hits }
  | .memory | .int1 => { dr6 with hits := others }

/-! ## Exceptions -/

inductive Exception
  | divideError
  | debug (cause : DebugCause)
  | boundRange
  | invalidOpcode
  | deviceNotAvailable
  /-- The kernel has disabled these register components; delivered as #NM. -/
  | xfd (components : Bits 64)
  | doubleFault
  | invalidTss (code : ErrorCode)
  | segmentNotPresent (code : ErrorCode)
  | stackFault (code : ErrorCode)
  | generalProtection (code : ErrorCode)
  | pageFault (address : Bits 64) (access : Access) (cause : PageFaultCause)
  | x87Error
  | alignmentCheck (external : Bool)
  | simdError
  /-- A refusal by the host's page tables that the guest handles. SDM 3C 28.5.8. -/
  | virtualization
  | controlProtection (cause : ControlFault)

def Exception.vector : Exception → Bits 8
  | .divideError => 0#8
  | .debug _ => 1#8
  | .boundRange => 5#8
  | .invalidOpcode => 6#8
  | .deviceNotAvailable | .xfd _ => 7#8
  | .doubleFault => 8#8
  | .invalidTss _ => 10#8
  | .segmentNotPresent _ => 11#8
  | .stackFault _ => 12#8
  | .generalProtection _ => 13#8
  | .pageFault _ _ _ => 14#8
  | .x87Error => 16#8
  | .alignmentCheck _ => 17#8
  | .simdError => 19#8
  | .virtualization => 20#8
  | .controlProtection _ => 21#8

def Exception.withExternal (external : Bool) : Exception → Exception
  | .invalidTss c => .invalidTss { c with external := external }
  | .segmentNotPresent c => .segmentNotPresent { c with external := external }
  | .stackFault c => .stackFault { c with external := external }
  | .generalProtection c => .generalProtection { c with external := external }
  | .alignmentCheck _ => .alignmentCheck external
  | e => e

/-- An invalid-task or protection fault, as a protection fault that has no index. -/
def Exception.withoutIndex : Exception → Exception
  | .invalidTss c | .generalProtection c => .generalProtection { c with index := .none }
  | e => e

/-- The fault for a segment that a task-state segment names. -/
def Exception.inTask : Exception → Exception
  | .generalProtection c => .invalidTss c
  | e => e

def Exception.protectionIndex : Exception → Option ErrorIndex
  | .generalProtection c => some c.index
  | _ => none

def Exception.isNestedPageFault : Exception → Bool
  | .pageFault _ _ (.nested _) => true
  | _ => false

/-- Two faults leave their cause in a register. -/
def Exception.report (r : Regs) : Exception → Regs
  | .pageFault address _ _ => { r with cr2 := address }
  | .xfd components => { r with xfdErr := components }
  | _ => r

/-- SDM 3A Table 7-4, APM 2 Table 8-2. -/
def ExceptionClass.ofVector (vector : Nat) : ExceptionClass :=
  if [0, 10, 11, 12, 13, 21, 29, 30].contains vector then .contributory
  else if [14, 20].contains vector then .pageFault
  else if vector == 8 then .doubleFault else .benign

def Exception.exceptionClass (e : Exception) : ExceptionClass := .ofVector e.vector.toNat

/-- What to deliver when `e` is raised during a delivery of the given class; `none` shuts the
processor down. SDM 3A 7.15 (vector 8), APM 2 8.2.9. -/
def Exception.escalate (e : Exception) (during : ExceptionClass) : Option Exception :=
  match during, e.exceptionClass with
  | .benign, _ | _, .benign | .contributory, .pageFault => some e
  | .doubleFault, _ => none
  | _, _ => some .doubleFault

/-! ## Interrupts -/

inductive SoftwareKind
  /-- INT n. -/
  | interrupt
  /-- INT3 and INTO. -/
  | trap
  /-- SYSCALL and SYSENTER, with FRED. -/
  | systemCall

/-- `int1` is what Intel calls a privileged software exception. -/
inductive InjectedKind | exception | int1 | nmi | software
  deriving DecidableEq

/-- An event that a host gives its guest. It changes no other register. -/
structure Injected where
  kind : InjectedKind
  vector : Bits 8
  errorCode : Option (Bits 32)
  exceptionClass : ExceptionClass

inductive Interrupt
  | exception (e : Exception)
  | software (kind : SoftwareKind) (vector : Bits 8)
  | external (vector : Bits 8)
  | nmi (sources : Bits 16)
  | injected (x : Injected)

def Interrupt.vector : Interrupt → Bits 8
  | .exception e => e.vector
  | .software _ vector | .external vector => vector
  | .injected x => x.vector
  | .nmi _ => 2#8

def Interrupt.isSoftware : Interrupt → Bool
  | .software _ _ => true
  | .injected x => x.kind == .software
  | _ => false

def Interrupt.isNmi : Interrupt → Bool
  | .nmi _ => true
  | _ => false

def Interrupt.exceptionClass : Interrupt → ExceptionClass
  | .exception e => e.exceptionClass
  | .injected x => x.exceptionClass
  | .software _ _ | .external _ | .nmi _ => .benign

def Regs.notifiedBy (r : Regs) : Interrupt → Bool
  | .external vector => r.cr4.uintr && r.efer.lma && vector == r.uintr.uinv
  | _ => false

end X86
