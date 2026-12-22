-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Interrupt

/-! Points inside an instruction or a delivery at which a guest may exit. -/

@[expose] public section
namespace X86

inductive TaskSource | call | iret | jump | gate
  deriving DecidableEq

structure TaskRequest where
  target : Selector
  source : TaskSource
  errorCode : Option (Bits 64)
  /-- The registers that the old task would save. -/
  leaving : Regs

/-- What a guest tells its host, which may take over. -/
inductive GuestNotice
  | delivering (e : Interrupt) (returnTo : Bits 64)
  | delivered
  /-- The delivery of a user interrupt starts. -/
  | userInterrupt
  /-- An instruction faults: where it ends, and whether it would have read the place that the
  host's tables refuse it to write. -/
  | refused (next : Bits 64) (readsFirst : Option Bool)
  /-- A register of the virtual interrupt controller is about to be written. -/
  | writesApic (offset : Nat)
  | lockedBus
  | taskSwitch (x : TaskRequest)
  | exit (x : VmExit)

end X86
