-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! User interrupts (UINTR) call a handler in user code without entering the kernel. A sender
posts one of 64 vectors in the receiver's descriptor in memory, then notifies the receiver's
processor with an ordinary interrupt. SDM 3A 9.3. -/

@[expose] public section
namespace X86

structure Uintr where
  /-- The set of vectors waiting for delivery. -/
  uirr : Bits 64
  /-- User code accepts delivery. -/
  uif : Bool
  handler : Bits 64
  /-- The handler's stack if bit 0 is set, otherwise the bytes to skip on the current stack. -/
  stackAdjust : Bits 64
  /-- The ordinary vector that notifies this processor. -/
  uinv : Bits 8
  /-- Where senders post. -/
  upidAddr : Bits 64
  /-- The table of receivers, with bit 0 set to allow sending. -/
  uittAddr : Bits 64
  /-- The last index of that table. -/
  uittSize : Bits 32

def Uintr.initial : Uintr := ⟨0#64, false, 0#64, 0#64, 0#8, 0#64, 0#64, 0#32⟩

def Uintr.maySend (u : Uintr) : Bool := u.uittAddr.bit 0

def Uintr.pending (u : Uintr) : Bool := u.uirr != 0#64

end X86
