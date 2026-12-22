-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.AmdMsr
public import X86.Msr.IntelMsr
public import X86.Msr.VmxSupport

/-! MSRs that processors may share, or that have no effect on execution: power, temperature,
counters, error logs, cache partitions, memory types and speculation. -/

@[expose] public section
namespace X86.Insn
open Sem
namespace PlatformMsr
open MsrRule

def mperf : Nat := 0xE7
def aperf : Nat := 0xE8
def mtrrCap : Nat := 0xFE
def flushCmd : Nat := 0x10B
def mcgCap : Nat := 0x179
def mcgStatus : Nat := 0x17A
def mcgCtl : Nat := 0x17B
def lastBranchAndInt : MsrRange := ⟨0x1DB, 0x1DE⟩
def variableMtrrs : MsrRange := ⟨0x200, 0x213⟩
def fixedMtrrs : List MsrRange := [.one 0x250, ⟨0x258, 0x259⟩, ⟨0x268, 0x26F⟩]
def mtrrDefType : Nat := 0x2FF
def mcBanks : MsrRange := ⟨0x400, 0x47F⟩
def qosCfg : MsrRange := ⟨0xC81, 0xC83⟩
def qmEvtSel : Nat := 0xC8D
def pqrAssoc : Nat := 0xC8F
def qosMasks : MsrRange := ⟨0xC90, 0xD8F⟩

/-- The registers that both vendors number alike. Changing a memory type range is not modelled.
Error logs that exist can be read and enabled, and their status cleared. SDM 3B 18.3, APM 2 9.3. -/
def common : MsrTable :=
  [(constant, [.one mtrrCap, .one mcgCap]),
   (partlyKnown 0#64 0#64, variableMtrrs :: .one mtrrDefType :: fixedMtrrs),
   (gauge 0#64, [.one mperf, .one aperf, .one mcgStatus] ++ mcBanks.each 4 1),
   (gauge everyBit, mcBanks.each 4 0),
   (status, [mcBanks]),
   (command 1#64 1#64, [.one flushCmd]),
   (inert, [.one mcgCtl, lastBranchAndInt, qosCfg, .one qmEvtSel, .one pqrAssoc, qosMasks])]

def listed (c : CpuModel) (r : Regs) (index : Nat) : Option MsrRule :=
  let rows := common ++
    if c.hasQuirk .amdRegisters then AmdMsr.table c.asReported r else IntelMsr.table c r
  (rows.find? fun row => row.2.any (·.contains index)).map (·.1)

def held (index : Bits 32) : Sem (Option (Bits 64)) := askPlatform (.readMsr index)

/-- Bit 15 of IA32_PERF_CAPABILITIES lists Intel's metrics. -/
def hasMetrics : Sem Bool := do
  let index := Bits.ofNat 32 IntelMsr.perfCapabilities
  pure (!(← cpu).lacksMsr index && (← constant.observe (← held index)).bit 15)

/-- Bit 48 of the counters' global controls is for metrics. -/
def described (index : Bits 32) : Sem (Option MsrRule) := do
  let global : MsrRange := ⟨IntelMsr.perfGlobalCtrl, IntelMsr.perfGlobalStatusSet⟩
  let metrics ← if global.contains index.toNat then hasMetrics else pure false
  let rule := listed (← cpu) (← regs) index.toNat
  pure (rule.map (·.accepting (Bits.ofFlags 64 [(48, metrics)])))

/-- A register that is not described reads as anything. -/
def read (index : Bits 32) : Sem (Bits 64) := do
  let c ← cpu
  if c.describesVmx index then pure (c.vmx.capability index.toNat)
  else ((← described index).getD inert).read (← held index)

def forgetSaveArea : Sem Unit := do
  when (← regs).virt.isBare
    (modifyRegs fun r => { r with virt.leases := [], virt.saveAreaUnknown := false })

/-- A page outside RAM may be refused as the save area. -/
def checkSaveArea (v : Bits 64) : Sem Unit := do
  mayGpIf (v != 0#64 && !(← ask (.virt (.isRam v.toNat))))

/-- Writing a register that is not described may have any effect. Enabling enclaves and
defining power states are not modelled. -/
def write (index : Bits 32) (v : Bits 64) : Sem Unit := do
  gpIf ((← cpu).describesVmx index)
  match ← described index with
  | some rule => do
    stuckIf (AmdMsr.pStateDef.contains index.toNat)
    when (index.toNat == AmdMsr.vmHsavePa) (checkSaveArea v)
    rule.write index (← held index) v
    stuckUnless (index.toNat != IntelMsr.featureControl || !IntelMsr.enablesEnclaves v)
    when (index.toNat == AmdMsr.vmHsavePa) forgetSaveArea
  | none => stuck .system

/-- What other instructions find in the register, if the processor has it. -/
def setting (reg : Nat) : Sem (Option (Bits 64)) := do
  let index := Bits.ofNat 32 reg
  let c ← cpu
  match (← described index).filter fun _ => !c.lacksMsr index with
  | some rule => do return some (← rule.observe (← held index))
  | none => pure none

def isSet (reg bit : Nat) : Sem Bool := do return (← setting reg).any (·.bit bit)

def freezesInSmm : Sem Bool := isSet IntelMsr.perfCapabilities 12

end PlatformMsr
end X86.Insn
