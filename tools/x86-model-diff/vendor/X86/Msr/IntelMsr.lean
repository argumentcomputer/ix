-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrRule
public import X86.Sem.BusLock

/-! Intel's platform MSRs, under the names of SDM 4 Tables 2-2 and 2-20. -/

@[expose] public section
namespace X86

/-- The version, and the number and width of the general and fixed counters. -/
def CpuModel.counterLeaf (c : CpuModel) : CpuidResult := c.cpuid 0xA 0

def CpuModel.counterVersion (c : CpuModel) : Nat := c.counterLeaf.eax.field 0 8

/-- Kind 0 is the general counters and kind 4000H the fixed ones. SDM 2 RDPMC. -/
def CpuModel.listsIntelCounter (c : CpuModel) (kind i : Nat) : Bool :=
  let leaf := c.counterLeaf
  let more := c.cpuid 0x23 1
  if kind == 0 then i <ᵇ leaf.eax.field 8 8 || more.eax.bit i
  else kind == 0x4000 && (i <ᵇ leaf.edx.field 0 5 || (leaf.ecx ||| more.ebx).bit i)

/-- A hypervisor may hide counters, and a chip with two kinds of core may list only those that both
have. SDM 3B 22.2.9.2. -/
def CpuModel.hidesCounters (c : CpuModel) : Bool := c.has .hypervisor || c.has .hybrid

namespace Insn
open Sem

namespace IntelMsr
open MsrRule

def platformId : Nat := 0x17
def barrier : Nat := 0x2F
def biosUpdateTrigger : Nat := 0x79
def biosSignId : Nat := 0x8B
def smmMonitorCtl : Nat := 0x9B
def smbase : Nat := 0x9E
def xapicDisableStatus : Nat := 0xBD
def platformInfo : Nat := 0xCE
def coreCapabilities : Nat := 0xCF
def archCapabilities : Nat := 0x10A
def perfCapabilities : Nat := 0x345

/-- CPUID reloads the microcode revision in BIOS_SIGN_ID. -/
def capabilities : MsrTable :=
  [(constant, [.one platformId, .one barrier, .one smmMonitorCtl, .one xapicDisableStatus,
     .one platformInfo, .one coreCapabilities, .one archCapabilities, .one perfCapabilities]),
   (gauge high32, [.one biosSignId])]

def featureControl : Nat := 0x3A
def ppinCtl : Nat := 0x4E
def miscFeatureEnables : Nat := 0x140
def miscEnable : Nat := 0x1A0
def bndcfgs : Nat := 0xD90
def hresetEnable : Nat := 0x17DA

def featureControlRule (c : CpuModel) : MsrRule :=
  let defined := bitsAt [0, 1, 2, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20]
  let offered := (c.bitsFor [(2, .vmx), (18, .sgxPresent)]).setBit 1 (c.has .vmx && c.has .smx)
  { control (1#64 ||| offered) defined with access := .lockable }

/-- Firmware enabled enclaves (bit 18) and locked the choice (bit 0). SDM 3D 37.7.1. -/
def enablesEnclaves (v : Bits 64) : Bool := v.bit 0 && v.bit 18

/-- Any processor of the package may change the `shared` bits. Bit 34 turns no-execute off. -/
def miscEnableRule (c : CpuModel) (r : Regs) : MsrRule :=
  let shared := c.bitsFor [(3, .thermalMonitor), (16, .speedStep), (23, .xtpr), (38, .turbo)]
  let optional := (bitsAt [7, 11, 12, 18, 22, 23]).setBit 34 (!r.efer.nxe)
  { partlyKnown (1#64 ||| shared ||| c.bitsFor [(18, .monitor)]) optional with volatile := shared }

def switches (c : CpuModel) (r : Regs) : MsrTable :=
  [({ partlyKnown 0#64 (bitsAt [splitLockDisable]) with access := .clearable },
     [.one memoryControl.toNat]),
   (featureControlRule c, [.one featureControl]),
   (inert, [.one ppinCtl]),
   (partlyKnown 0#64 1#64, [.one miscFeatureEnables]),
   (miscEnableRule c r, [.one miscEnable]),
   (inertUnless 1#64, [.one bndcfgs]),
   (control (Bits.zext 64 (c.cpuid 0x20 0).ebx) (bitsBelow 32), [.one hresetEnable])]

def tsxForceAbort : Nat := 0x10F
def tsxCtrl : Nat := 0x122
def mcuOptCtrl : Nat := 0x123
def miscFeatureControl : Nat := 0x1A4
def uarchMiscCtl : Nat := 0x1B01

def specCtrlBits : List (Nat × Feature) :=
  [(0, .ibrs), (1, .stibp), (2, .ssbd), (3, .ipredCtrl), (4, .ipredCtrl), (5, .rrsbaCtrl),
   (6, .rrsbaCtrl), (7, .psfd), (8, .ddpdU), (10, .bhiCtrl)]

/-- The bits that override forced aborts of transactions are not modelled. -/
def speculation (c : CpuModel) : MsrTable :=
  [(control (c.bitsFor specCtrlBits) (bitsAt (specCtrlBits.map (·.1))), [.one specCtrl]),
   (command 1#64 1#64, [.one predCmd]),
   ({ control 0#64 (bitsBelow 3) with unmodelled := bitsAt [2] }, [.one tsxForceAbort]),
   (control (bitsBelow 2) (bitsBelow 2), [.one tsxCtrl]),
   ({ control 0#64 (bitsBelow 8) with volatile := bitsAt [4], unmodelled := bitsAt [1] },
     [.one mcuOptCtrl]),
   (inert, [.one miscFeatureControl]),
   (control 1#64 1#64, [.one uarchMiscCtl])]

def umwaitControl : Nat := 0xE1
def pkgCstConfigControl : Nat := 0xE2
def perfStatus : Nat := 0x198
def perfCtl : Nat := 0x199
def energyPerfBias : Nat := 0x1B0
def powerCtl : Nat := 0x1FC
def pkgPowerLimit : Nat := 0x610
def dramPowerLimit : Nat := 0x618
def uncoreRatioLimit : Nat := 0x620
def pp0PowerLimit : Nat := 0x638
def pp1PowerLimit : Nat := 0x640
def hwp : MsrRange := ⟨0x770, 0x777⟩
def pmCtl1 : Nat := 0xDB1
def hwFeedback : MsrRange := ⟨0x17D0, 0x17D4⟩

/-- The bits that turn some port reads into MWAIT, or give it a timer, are not modelled. -/
def power : MsrTable :=
  let harmless := ~~~bitsAt [10, 31]
  [(control (bitsBelow 32 &&& ~~~bitsAt [1]) everyBit, [.one umwaitControl]),
   ({ partlyKnown 0#64 harmless with access := .guarded, volatile := harmless },
     [.one pkgCstConfigControl]),
   (status, [.one perfStatus, .one powerCtl]),
   (gauge (bitsBelow 16), [.one perfCtl]),
   (control (bitsBelow 4) (bitsBelow 4), [.one energyPerfBias]),
   (inert, [.one pkgPowerLimit, .one dramPowerLimit, .one uncoreRatioLimit, .one pp0PowerLimit,
     .one pp1PowerLimit, hwp, .one pmCtl1, hwFeedback])]

def clockModulation : Nat := 0x19A
def thermInterrupt : Nat := 0x19B
def thermStatus : Nat := 0x19C
def temperatureTarget : Nat := 0x1A2
def packageThermStatus : Nat := 0x1B1
def packageThermInterrupt : Nat := 0x1B2

def thermal : MsrTable :=
  let thresholds := bitsBelow 16 <<< 8
  [({ control (bitsAt [4]) everyBit with volatile := bitsAt [4] }, [.one clockModulation]),
   (control (thresholds ||| bitsAt [0, 1, 2, 4]) everyBit,
     [.one thermInterrupt, .one packageThermInterrupt]),
   (gauge 0#64, [.one thermStatus, .one packageThermStatus]),
   (status, [.one temperatureTarget])]

def pmc : MsrRange := ⟨0xC1, 0xCA⟩
def perfEvtSel : MsrRange := ⟨0x186, 0x18F⟩
def offcoreRsp : MsrRange := ⟨0x1A6, 0x1A7⟩
def fixedCtr : MsrRange := ⟨0x309, 0x30F⟩
def perfMetrics : Nat := 0x329
def fixedCtrCtrl : Nat := 0x38D
def perfGlobalStatus : Nat := 0x38E
def perfGlobalCtrl : Nat := 0x38F
def perfGlobalStatusReset : Nat := 0x390
def perfGlobalStatusSet : Nat := 0x391
def aPmc : MsrRange := ⟨0x4C1, 0x4CA⟩
def pmcGpFx : MsrRange := ⟨0x1900, 0x19FF⟩

/-- One bit for each listed counter, with the fixed ones from bit 32. -/
def counterBits (c : CpuModel) : Bits 64 :=
  let listed := fun kind count => bitsAt ((List.range count).filter (c.listsIntelCounter kind))
  listed 0 32 ||| listed 0x4000 16 <<< 32

/-- Bits above the width are reserved, unless counters may be hidden. SDM 2 RDPMC, 3B 22.2.8. -/
def counterRule (c : CpuModel) (kind : Nat) : MsrRule :=
  let width := if kind == 0 then c.counterLeaf.eax.field 16 8 else c.counterLeaf.edx.field 5 8
  { gauge (bitsBelow width) with reserved := if c.hidesCounters then 0#64 else ~~~bitsBelow width }

/-- Before version 4 a freeze clears the global control.
Bit 63 of a counter's fourth register (CFG_C) stores samples in memory. Status bits 55 and 62
report full buffers of traces and samples. -/
def counters (c : CpuModel) : MsrTable :=
  let fixed := c.counterLeaf.edx.field 0 5
  let fixedFields := (List.range (min fixed 4)).flatMap fun i => [4 * i, 4 * i + 1, 4 * i + 3]
  let freezes := 3 <ᵇ c.counterVersion
  let causes := counterBits c ||| Bits.ofFlags 64 [(58, freezes), (59, freezes), (62, true)]
  let bufferless := fun (rule : MsrRule) => { rule with unmodelled := bitsAt [55, 62] }
  [(gauge everyBit, [pmc]),
   (counterRule c 0, [aPmc]),
   (counterRule c 0x4000, [fixedCtr]),
   (eventSelect, [perfEvtSel]),
   (enables (bitsAt fixedFields), [.one fixedCtrCtrl]),
   (bufferless status, [.one perfGlobalStatus]),
   ((if freezes then enables else gauge) (counterBits c), [.one perfGlobalCtrl]),
   (gauge (causes.setBit 63 true), [.one perfGlobalStatusReset]),
   (bufferless (if freezes then gauge causes else inert), [.one perfGlobalStatusSet]),
   (inertUnless (bitsAt [63]), pmcGpFx.each 4 3),
   (inert, [pmcGpFx, offcoreRsp, .one perfMetrics])]

def lbrSelect : Nat := 0x1C8
def lastBranchTos : Nat := 0x1C9
def lerInfo : Nat := 0x1E0
def lastBranchFromIp : MsrRange := ⟨0x680, 0x69F⟩
def lastBranchToIp : MsrRange := ⟨0x6C0, 0x6DF⟩
def lastBranchInfo : MsrRange := ⟨0xDC0, 0xDDF⟩
def lbrInfo : MsrRange := ⟨0x1200, 0x121F⟩
def lbrCtl : Nat := 0x14CE
def lbrDepth : Nat := 0x14CF
def lbrFromIp : MsrRange := ⟨0x1500, 0x151F⟩
def lbrToIp : MsrRange := ⟨0x1600, 0x161F⟩

/-- The model-specific stack and the architectural one. -/
def branchRecords : MsrTable :=
  [(inert, [.one lbrSelect, .one lastBranchTos, .one lerInfo, lastBranchFromIp, lastBranchToIp,
     lastBranchInfo, lbrInfo, .one lbrCtl, .one lbrDepth, lbrFromIp, lbrToIp])]

def pebsEnable : Nat := 0x3F1
def pebsSettings : MsrRange := ⟨0x3F2, 0x3F7⟩
def rtitOutput : MsrRange := ⟨0x560, 0x561⟩
def rtitCtl : Nat := 0x570
def rtitStatus : Nat := 0x571
def rtitCr3Match : Nat := 0x572
def rtitAddr : MsrRange := ⟨0x580, 0x587⟩
def dsArea : Nat := 0x600

/-- Storing samples or traces in memory is not modelled. -/
def tracing : MsrTable :=
  [(inertUnless everyBit, [.one pebsEnable]),
   (inertUnless 1#64, [.one rtitCtl]),
   (inert, [pebsSettings, rtitOutput, .one rtitStatus, .one rtitCr3Match, rtitAddr, .one dsArea])]

def mcCtl2 : MsrRange := ⟨0x280, 0x29F⟩
def mcgExtCtl : Nat := 0x4D0

def errorLogs : MsrTable := [(inert, [mcCtl2, .one mcgExtCtl])]

/-- Counters may be hidden by a hypervisor that CPUID does not report. -/
def table (c : CpuModel) (r : Regs) : MsrTable :=
  capabilities ++ switches c.asReported r ++ speculation c.asReported ++ power ++ thermal ++
    counters c ++ branchRecords ++ tracing ++ errorLogs

end IntelMsr
end Insn
end X86
