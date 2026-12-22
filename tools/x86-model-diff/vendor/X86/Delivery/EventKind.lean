-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Interrupt

/-! Kinds of events and named vectors. FRED frames, the VMCS and the VMCB use the same numbers for
the kinds. SDM 3A 8.3.2 and 3C Table 27-18, APM 2 15.20. -/

@[expose] public section
namespace X86

inductive EventKind
  | external | reserved | nmi | hardwareException | softwareInterrupt | privilegedException
  | softwareException | other
  deriving DecidableEq

/-- In the order of their numbers. -/
def EventKind.all : List EventKind :=
  [.external, .reserved, .nmi, .hardwareException, .softwareInterrupt, .privilegedException,
   .softwareException, .other]

def EventKind.number : EventKind → Nat
  | .external => 0
  | .reserved => 1
  | .nmi => 2
  | .hardwareException => 3
  | .softwareInterrupt => 4
  | .privilegedException => 5
  | .softwareException => 6
  | .other => 7

def InjectedKind.eventKind : InjectedKind → EventKind
  | .exception => .hardwareException
  | .int1 => .privilegedException
  | .nmi => .nmi
  | .software => .softwareInterrupt

namespace VectorOf
abbrev debug : Bits 8 := 1#8
abbrev nmi : Bits 8 := 2#8
abbrev breakpoint : Bits 8 := 3#8
abbrev overflow : Bits 8 := 4#8
abbrev invalidTss : Bits 8 := 10#8
abbrev pageFault : Bits 8 := 14#8
abbrev x87Error : Bits 8 := 16#8
abbrev machineCheck : Bits 8 := 18#8
abbrev vmmCommunication : Bits 8 := 29#8
end VectorOf

namespace Interrupt

abbrev int1 : Interrupt := .exception (.debug .int1)
abbrev int3 : Interrupt := .software .trap VectorOf.breakpoint
abbrev into : Interrupt := .software .trap VectorOf.overflow
abbrev syscall : Interrupt := .software .systemCall 1#8
abbrev sysenter : Interrupt := .software .systemCall 2#8

def kind : Interrupt → EventKind
  | .external _ => .external
  | .nmi _ => .nmi
  | .exception (.debug .int1) => .privilegedException
  | .exception _ => .hardwareException
  | .injected x => x.kind.eventKind
  | .software .interrupt _ => .softwareInterrupt
  | .software .trap _ => .softwareException
  | .software .systemCall _ => .other

/-- An instruction asked for `e`. Unlike `isSoftware`, this includes INT1. -/
def byInstruction (e : Interrupt) : Bool :=
  [EventKind.softwareInterrupt, .privilegedException, .softwareException, .other].contains e.kind

abbrev isDoubleFault (e : Interrupt) : Bool := e.exceptionClass == .doubleFault

/-- Whether a fault during the delivery of `e` sets the external bit of its error code. -/
abbrev setsExt (e : Interrupt) : Bool := !e.isSoftware

/-- The code of a fault during the delivery. -/
abbrev faultCode (e : Interrupt) (index : ErrorIndex) : ErrorCode := ⟨index, e.setsExt⟩

end Interrupt
end X86
