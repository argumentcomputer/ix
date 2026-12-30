-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Msr.Masks

/-! The MSRs used on entry to the kernel: system-call targets, segment bases and the processor
number that RDTSCP returns. SDM 4 Table 2-2, APM 2 6.1 and A.2. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive SyscallMsr
  | star | lstar | cstar | fmask | sysenterCs | sysenterEsp | sysenterEip
  | fsBase | gsBase | kernelGsBase | tscAux

namespace SyscallMsr

def ofIndex (index : Bits 32) : Option SyscallMsr :=
  [(0x174#32, sysenterCs), (0x175#32, sysenterEsp), (0x176#32, sysenterEip),
   (0xC0000081#32, star), (0xC0000082#32, lstar), (0xC0000083#32, cstar), (0xC0000084#32, fmask),
   (0xC0000100#32, fsBase), (0xC0000101#32, gsBase), (0xC0000102#32, kernelGsBase),
   (0xC0000103#32, tscAux)].lookup index

def implemented (c : CpuModel) : SyscallMsr → Bool
  | tscAux => c.has .rdtscp || c.has .rdpid
  | _ => true

def read (r : Regs) : SyscallMsr → Bits 64
  | star => r.star.toBits
  | lstar => r.lstar
  | cstar => r.cstar
  | fmask => r.fmask
  | sysenterCs => Bits.zext 64 (r.sysenter.spare ++ r.sysenter.cs.toBits)
  | sysenterEsp => r.sysenter.rsp
  | sysenterEip => r.sysenter.rip
  | fsBase => r.fs.base
  | gsBase => r.gs.base
  | kernelGsBase => r.kernelGsBase
  | tscAux => Bits.zext 64 r.tscAux

/-- The value a register keeps when `v` is written. The SDM is unclear on STAR, CSTAR and FMASK,
and the APM on TSC_AUX. -/
def accept (v : Bits 64) : SyscallMsr → Sem (Bits 64)
  | lstar | fsBase | gsBase | kernelGsBase => requireCanonical v
  | cstar => do
    mayGpIf (!(← cpu).canonical v)
    if ← quirk .msrBitsReserved then pure v else requireCanonical v
  | star => do
    gpIf (← showsIf .syscallMsrHalfCounts (v.slice 0 32 != 0#32))
    pure v
  | fmask => do
    let unusual ← showsIf .syscallMsrHalfCounts (v &&& high32 != 0#64)
    mayGpIf unusual
    pure (if unusual then v else v &&& ~~~high32)
  | tscAux => do
    mayGpIf (v &&& high32 != 0#64)
    dropUnused v high32
  | sysenterCs => do
    pure (if ← showsIf .sysenterCsNarrow (v >>> 16 != 0#64) then v &&& bitsBelow 16 else v)
  | sysenterEsp | sysenterEip => do
    if ← quirk .sysenterLegacyOnly then dropUnused v high32 else requireCanonical v

def assign (v : Bits 64) (r : Regs) : SyscallMsr → Regs
  | star => { r with star := .ofBits v }
  | lstar => { r with lstar := v }
  | cstar => { r with cstar := v }
  | fmask => { r with fmask := v }
  | sysenterCs =>
    { r with sysenter.cs := .ofBits (v.slice 0 16), sysenter.spare := v.slice 16 16 }
  | sysenterEsp => { r with sysenter.rsp := v }
  | sysenterEip => { r with sysenter.rip := v }
  | fsBase => { r with fs.base := v }
  | gsBase => { r with gs.base := v }
  | kernelGsBase => { r with kernelGsBase := v }
  | tscAux => { r with tscAux := Bits.zext 32 v }

def write (reg : SyscallMsr) (v : Bits 64) : Sem Unit := do
  let kept ← reg.accept v
  modifyRegs fun r => reg.assign kept r

def afterWrite : SyscallMsr → Sem Unit
  | .fsBase | .gsBase | .kernelGsBase => unlessShown .segmentBaseWriteKeepsBuffer serialize
  | _ => serialize

def spec (reg : SyscallMsr) : MsrSpec :=
  ⟨(reg.implemented ·), fun r => pure (reg.read r), reg.write, false, reg.afterWrite⟩

end SyscallMsr
end X86.Insn
