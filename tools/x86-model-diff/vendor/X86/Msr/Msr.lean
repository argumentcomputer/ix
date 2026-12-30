-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.ApicMsr
public import X86.Msr.CetMsr
public import X86.Msr.TscMsr
public import X86.Msr.DebugMsr
public import X86.Msr.SyscallMsr
public import X86.Msr.MiscMsr
public import X86.Msr.FredMsr
public import X86.Msr.PagingMsr
public import X86.Msr.PlatformMsr
public import X86.Msr.UintrMsr
public import X86.Msr.XsaveMsr

/-! Model-specific registers (MSRs) are numbered system registers, accessed by RDMSR and WRMSR.
A write serializes only where both manuals promise it.
SDM 3A 11.3 and 4 2.1, APM 2 7.6.4 and Appendix A. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive Msr
  | apic (reg : ApicMsr)
  | cet (reg : CetMsr)
  | tsc (reg : TscMsr)
  | debug (reg : DebugMsr)
  | syscall (reg : SyscallMsr)
  | misc (reg : MiscMsr)
  | fred (reg : FredMsr)
  | paging (reg : PagingMsr)
  | uintr (reg : UintrMsr)
  | xsave (reg : XsaveMsr)
  /-- Described in `PlatformMsr`. -/
  | platform (index : Bits 32)

namespace Msr

def ofIndex (index : Bits 32) : Msr :=
  let named :=
    [(ApicMsr.ofIndex index).map apic, (CetMsr.ofIndex index).map cet,
     (TscMsr.ofIndex index).map tsc, (DebugMsr.ofIndex index).map debug,
     (SyscallMsr.ofIndex index).map syscall, (MiscMsr.ofIndex index).map misc,
     (FredMsr.ofIndex index).map fred, (PagingMsr.ofIndex index).map paging,
     (UintrMsr.ofIndex index).map uintr, (XsaveMsr.ofIndex index).map xsave]
  (named.findSome? fun x => x).getD (platform index)

def platformExists (index : Bits 32) (c : CpuModel) : Bool :=
  if c.describesVmx index then c.has .vmx && c.vmx.hasCapability index.toNat
  else !ApicMsr.reserved c index && !c.lacksMsr index

def spec : Msr → MsrSpec
  | apic reg => reg.spec
  | cet reg => reg.spec
  | tsc reg => reg.spec
  | debug reg => reg.spec
  | syscall reg => reg.spec
  | misc reg => reg.spec
  | fred reg => reg.spec
  | paging reg => reg.spec
  | uintr reg => reg.spec
  | xsave reg => reg.spec
  | platform index =>
    ⟨platformExists index, fun _ => PlatformMsr.read index, PlatformMsr.write index,
     ApicMsr.inRange index, pure ()⟩

def checkPresent (msr : Msr) : Sem Unit := do
  gpIf (!msr.spec.implemented (← cpu))
  mayGpIf (!msr.spec.implemented (← cpu).asReported)
  when msr.spec.needsX2Mode do gpIf (!(← ask .readApic).x2Mode)

def read (msr : Msr) : Sem (Bits 64) := do
  msr.checkPresent
  msr.spec.read (← regs)

def write (msr : Msr) (v : Bits 64) : Sem Unit := do
  msr.checkPresent
  msr.spec.write v

end Msr
end X86.Insn
