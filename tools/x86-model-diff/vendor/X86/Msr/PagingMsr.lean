-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Msr.MsrSwitch
public import X86.Msr.XsaveOffsets

/-! The MSRs that control paging and long mode. SDM 3A 2.2.1, 5.6.2 and 14.12, APM 2 3.1.7. -/

@[expose] public section
namespace X86
open Sem

/-- Bits that exist only with a feature. -/
def Efer.optional : List (Nat × Feature) :=
  [(11, .nx), (12, .svm), (14, .fastFxsave), (15, .tce), (17, .mcommit),
   (18, .interruptibleWbinvd), (20, .upperAddressIgnore), (21, .automaticIbrs),
   (24, .enhancedTlbi)]

/-- SCE, LME and LMA. -/
def Efer.basic : Bits 64 := 0x501#64

/-- Bits 1 to 7. -/
def Efer.unused : Bits 64 := 0xFE#64

def Efer.implemented (c : CpuModel) : Bits 64 :=
  let lmsle := c.hasQuirk .extendedEfer && !c.has .noLongModeLimits
  (Efer.basic ||| c.bitsFor Efer.optional).setBit 13 lmsle

inductive Insn.PagingMsr | efer | pat | pkrs

namespace Insn.PagingMsr

def ofIndex (index : Bits 32) : Option PagingMsr :=
  [(0x277#32, pat), (0x6E1#32, pkrs), (0xC0000080#32, efer)].lookup index

def implemented (c : CpuModel) : PagingMsr → Bool
  | pkrs => c.has .pks
  | _ => true

def read (r : Regs) : PagingMsr → Bits 64
  | efer => r.efer.toBits
  | pat => r.pat
  | pkrs => Bits.zext 64 r.pkrs

def validPat (v : Bits 64) : Bool := v.toBytes.all [0#8, 1#8, 4#8, 5#8, 6#8, 7#8].contains

def changeControls (change : Regs → Regs) : Sem Unit := do
  persist change
  ask (.changeTlb .newControls)

/-- LMA cannot be written (SDM 3A 5.1.1), and firmware can lock SVME (APM 2 15.4). On AMD the flush
for NXE waits for older stores. -/
def setEfer (v : Bits 64) : Sem Unit := do
  let r ← regs
  let c ← cpu
  let kept ← dropUnused v Efer.unused
  gpIf (!Bits.subsetOf kept (Efer.implemented c))
  mayGpIf (!Bits.subsetOf kept (Efer.implemented c.asReported))
  let x ← orStuck (Efer.ofBits kept)
  when (x.nxe && !r.efer.nxe) do gpIf (← MsrSwitch.noExecuteOff.applies)
  when x.svme do gpIf (← MsrSwitch.svmDisabled.applies)
  gpIf ((x.lme != r.efer.lme && r.cr0.pg) || (x.lma != r.efer.lma && c.hasQuirk .extendedEfer))
  changeControls fun s => { s with efer := { x with lma := r.efer.lma } }
  when (x.nxe != r.efer.nxe) (unlessShownBare .controlsKeepTlb do
    when (c.hasQuirk .extendedEfer) (fence .drain)
    ask (.changeTlb .dropAll))

def write (reg : PagingMsr) (v : Bits 64) : Sem Unit :=
  match reg with
  | efer => setEfer v
  | pat => do
    gpIf (!validPat v)
    changeControls fun r => { r with pat := v }
  | pkrs => do
    gpIf (v &&& high32 != 0#64)
    modifyRegs fun r => { r with pkrs := Bits.zext 32 v }

def afterWrite : PagingMsr → Sem Unit
  | .pkrs => pure ()
  | _ => serialize

def spec (reg : PagingMsr) : MsrSpec :=
  ⟨(reg.implemented ·), fun r => pure (reg.read r), reg.write, false, reg.afterWrite⟩

end Insn.PagingMsr
end X86
