-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec

/-! The MSRs of control-flow enforcement. SDM 4 Table 2-2, APM 2 18.12. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive CetMsr
  | uCet | sCet | isstAddr
  | plSsp (level : Bits 2)

namespace CetMsr

def ofIndex (index : Bits 32) : Option CetMsr :=
  if index &&& ~~~3#32 == 0x6A4#32 then some (plSsp (index.slice 0 2))
  else [(0x6A0#32, uCet), (0x6A2#32, sCet), (0x6A8#32, isstAddr)].lookup index

def implemented (c : CpuModel) : CetMsr → Bool
  | uCet | sCet => c.has .cetSs || c.has .cetIbt
  | isstAddr => c.has .cetSs
  | plSsp level => c.has .cetSs || (c.has .fred && level == ring0)

def read (x : Cet) : CetMsr → Bits 64
  | uCet => x.user.toBits
  | sCet => x.kernel.toBits
  | isstAddr => x.isstAddr
  | plSsp level => x.plSsp.get level

def assign (x : Cet) (v : Bits 64) : CetMsr → Cet
  | uCet => { x with user := .ofBits v }
  | sCet => { x with kernel := .ofBits v }
  | isstAddr => { x with isstAddr := v }
  | plSsp level => x.save level v

def lacksBits (c : CpuModel) (v : Bits 64) : Bool :=
  (!c.has .cetSs && v.slice 0 2 != 0#2) || (!c.has .cetIbt && v >>> 2 != 0#64)

/-- Reserved bits, and a tracker both waiting and suppressed, do not survive `ofBits`. -/
def admitControl (c : CpuModel) (v : Bits 64) : Sem Unit := do
  gpIf ((CetControl.ofBits v).toBits != v || !c.canonical v)
  gpIf (lacksBits c v)
  mayGpIf (lacksBits c.asReported v)

def admit (c : CpuModel) (v : Bits 64) : CetMsr → Sem Unit
  | uCet | sCet => admitControl c v
  | isstAddr => gpIf (!c.canonical v)
  | plSsp _ => gpIf (v.slice 0 2 != 0#2 || !c.canonical v)

def write (reg : CetMsr) (v : Bits 64) : Sem Unit := do
  reg.admit (← cpu) v
  modifyRegs fun r => { r with cet := reg.assign r.cet v }

def spec (reg : CetMsr) : MsrSpec :=
  .serializing (reg.implemented ·) (fun r => pure (reg.read r.cet)) reg.write

end CetMsr
end X86.Insn
