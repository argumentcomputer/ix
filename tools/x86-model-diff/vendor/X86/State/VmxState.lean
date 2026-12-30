-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address
public import X86.State.VmxExit

/-! What a processor holds in VMX operation. SDM 3C 27. -/

@[expose] public section
namespace X86

structure VmxRoot where
  region : PAddr
  current : Option PAddr
  /-- The structures held on the chip until VMCLEAR. -/
  active : List (PAddr × Vmcs)
  /-- Each of them as its last exit left it. VMRESUME may skip checks of fields unchanged since. -/
  left : List (PAddr × Vmcs)

/-- When a loop of PAUSE instructions began, and when it last paused. -/
structure PauseLoop where
  (first last : Nat)

/-- When a deep wait began, and when the preemption timer was then due. -/
structure DeepWait where
  (since due : Nat)

/-- When the present instruction may time out, when a chain of exceptions is sure to, how long
the chain is, and how many exceptions and restarts there have been since the time started. -/
structure Timeout where
  (earliest latest chained retries : Nat)

def Timeout.retried (t : Timeout) : Timeout :=
  { t with chained := t.chained + 1, retries := t.retries + 1 }

structure VmxGuest where
  root : VmxRoot
  address : PAddr
  vmcs : Vmcs
  /-- STI and MOV SS also delay the events that exit. -/
  delaysExits : Bool
  /-- A hypervisor lets interrupts and NMIs pass open windows, and NMIs exit even if blocked. -/
  exitsEarly : Bool
  /-- The breakpoint and bus-lock bits that the entry loaded, for the next debug exception. -/
  noted : Bits 64
  /-- The event that the entry injects is still to come. -/
  injecting : Bool
  /-- An exit that follows the last instruction. -/
  trapExit : Option VmxExit
  /-- Also owed: exits for a bus lock and for the monitor trap flag, and traps for a step and for
  a breakpoint. -/
  (lockExit mtfExit stepTrap breakTrap : Bool)
  /-- A virtual interrupt is recognized. -/
  recognized : Bool
  /-- The virtual PPR. The page need not show it before the exit. -/
  priority : Bits 8
  /-- The register of the virtual APIC that was written, until the write takes effect. -/
  apicWrite : Option Nat
  /-- A string instruction reached the APIC-access page, and does one element next. -/
  oneElement : Bool
  pauses : Option PauseLoop
  deepWait : Option DeepWait
  timeout : Option Timeout

end X86
