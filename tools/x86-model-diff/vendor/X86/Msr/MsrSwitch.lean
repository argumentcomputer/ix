-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.PlatformMsr

/-! Bits of platform MSRs that take something away from programs. `CpuModel.cpuid` describes the
processor with none applied. SDM 1 21.1.5 and 4 Tables 2-2 and 2-20, APM 2 3.2.10. -/

@[expose] public section
namespace X86.Insn

/-- Applies when the bit has the given value. -/
structure MsrSwitch where
  reg : Nat
  bit : Nat
  value : Bool

namespace MsrSwitch

def noSpeedStep : MsrSwitch := ⟨IntelMsr.miscEnable, 16, false⟩
def noMonitor : MsrSwitch := ⟨IntelMsr.miscEnable, 18, false⟩
def fewLeaves : MsrSwitch := ⟨IntelMsr.miscEnable, 22, true⟩
def noExecuteOff : MsrSwitch := ⟨IntelMsr.miscEnable, 34, true⟩
def noTurbo : MsrSwitch := ⟨IntelMsr.miscEnable, 38, true⟩
def kernelOnlyMonitor : MsrSwitch := ⟨AmdMsr.hwcr, 10, false⟩
def smmLocked : MsrSwitch := ⟨AmdMsr.hwcr, 0, true⟩
def svmDisabled : MsrSwitch := ⟨AmdMsr.vmCr, 4, true⟩
def hiddenRdseed : MsrSwitch := ⟨AmdMsr.cpuid7Features, 18, false⟩

def transactionControls : List Nat := [IntelMsr.tsxForceAbort, IntelMsr.tsxCtrl]
def transactionsAbort : List MsrSwitch := transactionControls.map fun reg => ⟨reg, 0, true⟩
def hiddenTransactions : List MsrSwitch := transactionControls.map fun reg => ⟨reg, 1, true⟩

/-- Intel's bit is in application note 323850, not the SDM. -/
def kernelOnlyCpuid : List MsrSwitch :=
  [⟨IntelMsr.miscFeatureEnables, 0, true⟩, ⟨AmdMsr.hwcr, 35, true⟩]

/-- The features that CPUID stops reporting. -/
def hidden : List (MsrSwitch × List Feature) :=
  [(noSpeedStep, [.speedStep]), (noMonitor, [.monitor, .mwait]), (noExecuteOff, [.nx]),
   (noTurbo, [.turbo]), (hiddenRdseed, [.rdseed])] ++
  hiddenTransactions.map fun x => (x, [.hle, .rtm])

/-- Chosen again at each check if the platform does not hold the register. -/
def applies (x : MsrSwitch) : Sem Bool := do
  pure ((← PlatformMsr.setting x.reg).any fun v => v.bit x.bit == x.value)

def anyApplies (all : List MsrSwitch) : Sem Bool := do return (← Sem.mapM applies all).contains true

end MsrSwitch
end X86.Insn
