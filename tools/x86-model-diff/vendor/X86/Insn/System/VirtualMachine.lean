-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.Instr
public import X86.Msr.VmxSupport

/-! When the instructions for virtual machines may run. `Virt` says what they do then. -/

@[expose] public section
namespace X86.Insn
open Sem

def VmxOp.offered (c : CpuModel) : VmxOp → Bool
  | .invept _ _ => c.vmx.allows .ept && c.vmx.eptVpid.bit EptCapability.invept
  | .invvpid _ _ => c.vmx.allows .enableVpid && c.vmx.eptVpid.bit EptCapability.invvpid
  | .seamcall => c.vmx.allows .seamWidth
  | .enclv => c.has .sgx
  | .vmfunc | .seamops | .seamret => false
  | _ => true

/-- Holds in a guest too, except for VMCALL and VMFUNC. -/
def VmxOp.requireDefined (op : VmxOp) : Sem Unit := do
  let r ← regs
  udIf (r.in8086Mode || r.efer.lma != r.in64BitMode)
  when (!op.offered (← cpu)) (if r.virt.inGuest then udUnlessHidden else udWithoutVm)

/-- A call to a hypervisor below the modelled machine is not modelled. -/
def hypercall : Sem Unit := do
  when ((← cpu).has .hypervisor) (stuck .instruction)
  ud

def VmxOp.requireOutside : VmxOp → Sem Unit
  | .vmxon pointer => do
    requireDefined (.vmxon pointer)
    udIf (!(← regs).cr4.vmxe)
    requireCpl0
  | .vmcall | .vmfunc => hypercall
  | _ => udWithoutVm

def VmxOp.requireInRoot : VmxOp → Sem Unit
  | .enclv => do
    requireDefined .enclv
    when ((← regs).cpl != ring0) (maybe ud)
    requireCpl0
  | .vmcall => do
    when ((← cpu).has .hypervisor) hypercall
    requireDefined .vmcall
    requireCpl0
  | .vmfunc => hypercall
  | op => do
    op.requireDefined
    requireCpl0

def VmxOp.require (op : VmxOp) : Sem Unit := do
  if (← regs).virt.isBare then op.requireOutside else op.requireInRoot

def VmxOp.run (op : VmxOp) : Sem Unit := do
  op.require
  stuck .system

/-- Runs even if EFER.SVME is clear. APM 3 STGI and SKINIT. -/
def SvmOp.alwaysEnabled (c : CpuModel) : SvmOp → Bool
  | .stgi | .skinit => c.has .svmLock || c.has .skinit
  | _ => false

def SvmOp.require : SvmOp → Sem Unit
  | .vmmcall => hypercall
  | op => do
    when (!op.alwaysEnabled (← cpu) && !(← regs).efer.svme) do
      checkHiddenSvm
      udWithoutVm
    udIn8086Mode
    requireCpl0

/-- STGI changes nothing while the global interrupt flag is set. -/
def SvmOp.run (op : SvmOp) : Sem Unit := do
  op.require
  match op with
  | .stgi => do stuckUnless (← regs).virt.gif
  | _ => stuck .system

end X86.Insn
