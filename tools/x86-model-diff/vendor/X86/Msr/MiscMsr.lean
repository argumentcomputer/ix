-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Msr.Masks

/-! The MSRs that set up URDMSR, UWRMSR and ENQCMD. SDM 4 Table 2-2. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive MiscMsr | userMsrCtl | pasid

namespace MiscMsr

def ofIndex (index : Bits 32) : Option MiscMsr :=
  [(0x1C#32, userMsrCtl), (0xD93#32, pasid)].lookup index

def feature : MiscMsr → Feature
  | userMsrCtl => .userMsr
  | pasid => .enqcmd

def read (r : Regs) : MiscMsr → Bits 64
  | userMsrCtl => r.userMsrCtl
  | pasid => r.pasid

def assign (r : Regs) (v : Bits 64) : MiscMsr → Regs
  | userMsrCtl => { r with userMsrCtl := v }
  | pasid => { r with pasid := v }

/-- The identifier and its valid bit. -/
def pasidBits : Bits 64 := bitsBelow 20 ||| bitsAt [31]

def admit (c : CpuModel) (v : Bits 64) : MiscMsr → Sem Unit
  | userMsrCtl => gpIf (!c.canonical v || v.slice 1 11 != 0#11)
  | pasid => gpIf (!Bits.subsetOf v pasidBits)

def write (reg : MiscMsr) (v : Bits 64) : Sem Unit := do
  reg.admit (← cpu) v
  modifyRegs fun r => reg.assign r v

def spec (reg : MiscMsr) : MsrSpec :=
  .serializing (·.has reg.feature) (fun r => pure (reg.read r)) reg.write

end MiscMsr
end X86.Insn
