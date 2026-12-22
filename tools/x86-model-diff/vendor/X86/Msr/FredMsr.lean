-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.FredDelivery
public import X86.Msr.MsrSpec

/-! The MSRs that configure FRED. SDM 3A 8.2.3, APM 2 Appendix A. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive FredMsr
  | config | stklvls
  | rsp (level : StackLevel)
  | ssp1 | ssp2 | ssp3

namespace FredMsr

def ofIndex (index : Bits 32) : Option FredMsr :=
  if index &&& ~~~3#32 == 0x1CC#32 then some (rsp (index.slice 0 2))
  else
    [(0x1D0#32, stklvls), (0x1D1#32, ssp1), (0x1D2#32, ssp2),
     (0x1D3#32, ssp3), (0x1D4#32, config)].lookup index

def read (f : Fred) : FredMsr → Bits 64
  | config => f.config.toBits
  | stklvls => f.stklvls
  | rsp level => f.rsp.get level
  | ssp1 => f.ssp1
  | ssp2 => f.ssp2
  | ssp3 => f.ssp3

def valid (c : CpuModel) (v : Bits 64) : FredMsr → Bool
  | config => c.canonical v && (FredConfig.ofBits v).toBits == v
  | stklvls => true
  | rsp _ => c.canonical v && v.slice 0 6 == 0#6
  | ssp1 | ssp2 | ssp3 => c.canonical v && v.slice 0 3 == 0#3

def assign (v : Bits 64) (f : Fred) : FredMsr → Fred
  | config => { f with config := .ofBits v }
  | stklvls => { f with stklvls := v }
  | rsp level => { f with rsp := f.rsp.set level v }
  | ssp1 => { f with ssp1 := v }
  | ssp2 => { f with ssp2 := v }
  | ssp3 => { f with ssp3 := v }

def write (reg : FredMsr) (v : Bits 64) : Sem Unit := do
  stuckUnless (← quirk .fredDocumented)
  gpIf (!reg.valid (← cpu) v)
  modifyRegs (setFred fun f => reg.assign v f)

def spec (reg : FredMsr) : MsrSpec :=
  .serializing (·.has .fred) (fun r => pure (reg.read r.fred)) reg.write

end FredMsr
end X86.Insn
