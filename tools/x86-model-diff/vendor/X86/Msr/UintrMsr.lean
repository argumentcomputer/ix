-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Sem.Registers

/-! The MSRs that set up user interrupts. SDM 3A 9.3.2. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive UintrMsr | uirr | handler | stackAdjust | misc | upid | uitt

namespace UintrMsr

def ofIndex (index : Bits 32) : Option UintrMsr :=
  [(0x985#32, uirr), (0x986#32, .handler), (0x987#32, .stackAdjust), (0x988#32, .misc),
   (0x989#32, .upid), (0x98A#32, .uitt)].lookup index

def read (u : Uintr) : UintrMsr → Bits 64
  | .uirr => u.uirr
  | .handler => u.handler
  | .stackAdjust => u.stackAdjust
  | .misc => Bits.zext 64 (u.uinv ++ u.uittSize)
  | .upid => u.upidAddr
  | .uitt => u.uittAddr

def assign (u : Uintr) (v : Bits 64) : UintrMsr → Uintr
  | .uirr => { u with uirr := v }
  | .handler => { u with handler := v }
  | .stackAdjust => { u with stackAdjust := v }
  | .misc => { u with uinv := v.slice 32 8, uittSize := v.slice 0 32 }
  | .upid => { u with upidAddr := v }
  | .uitt => { u with uittAddr := v }

/-- Only SDM 4 Table 2-2 reserves two bits of the stack adjustment. -/
def admit (c : CpuModel) (v : Bits 64) : UintrMsr → Sem Unit
  | .uirr => pure ()
  | .handler => gpIf (!c.canonical v)
  | .stackAdjust => do
    gpIf (!c.canonical v)
    mayGpIf (v.slice 1 2 != 0#2)
  | .misc => gpIf (v >>> 40 != 0#64)
  | .upid => gpIf (!c.canonical v || v.slice 0 6 != 0#6)
  | .uitt => gpIf (!c.canonical v || v.slice 1 3 != 0#3)

def write (reg : UintrMsr) (v : Bits 64) : Sem Unit := do
  reg.admit (← cpu) v
  setUintr fun u => reg.assign u v

def spec (reg : UintrMsr) : MsrSpec :=
  .serializing (·.has .uintr) (fun r => pure (reg.read r.uintr)) reg.write

end UintrMsr
end X86.Insn
