-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrRule

/-! AMD's platform MSRs, under the names of APM 2 Table A-1 or of the guides for each family. -/

@[expose] public section
namespace X86.Insn

namespace AmdMsr
open MsrRule

def patchLevel : Nat := 0x8B
def tscRatio : Nat := 0xC0000104
def syscfg : Nat := 0xC0010010
def hwcr : Nat := 0xC0010015
def nbCfg : Nat := 0xC001001F
def vmCr : Nat := 0xC0010114
def vmHsavePa : Nat := 0xC0010117
def sevStatus : Nat := 0xC0010131
def osvw : MsrRange := ⟨0xC0010140, 0xC0010141⟩
def ppinCtl : Nat := 0xC00102F0
def cpuid7Features : Nat := 0xC0011002

def switches (c : CpuModel) : MsrTable :=
  [(constant, [.one patchLevel, .one sevStatus]),
   (status, [osvw]),
   (inert, [.one ppinCtl]),
   (partlyKnown 0#64 0#64, [.one syscfg]),
   (partlyKnown (c.bitsFor [(30, .retiredCounter), (35, .cpuidFaulting)])
     (bitsAt [0, 10, 18, 25, 27, 30, 33]), [.one hwcr]),
   ({ partlyKnown (bitsAt [46]) 0#64 with volatile := bitsAt [46] }, [.one nbCfg]),
   (partlyKnown 0#64 (c.bitsFor [(18, .rdseed)]), [.one cpuid7Features])]

/-- Redirecting INIT and locking or disabling SVM are not modelled. APM 2 15.30. -/
def virtualMachines (c : CpuModel) (r : Regs) : MsrTable :=
  let page := bitsBelow c.physBits &&& ~~~bitsBelow 12
  let defined := bitsBelow (if r.efer.svme then 4 else 5) ||| high32
  [({ control 0#64 defined with volatile := 2#64, unmodelled := bitsAt [1, 3, 4] }, [.one vmCr]),
   (control (page &&& bitsBelow c.plainBits) page, [.one vmHsavePa]),
   (if c.has .tscRatio then control (bitsBelow 40) (bitsBelow 40) else inert, [.one tscRatio])]

def virtSpecCtrl : Nat := 0xC001011F

def specCtrlBits : List (Nat × Feature) :=
  [(0, .amdIbrs), (1, .amdStibp), (2, .amdSsbd), (7, .amdPsfd)]

def speculation (c : CpuModel) : MsrTable :=
  [(control (c.bitsFor specCtrlBits) (bitsAt (specCtrlBits.map (·.1))), [.one specCtrl]),
   (command (c.bitsFor [(0, .amdIbpb), (7, .sbpb)]) (bitsAt [0, 7]), [.one predCmd]),
   (control (bitsAt [2]) everyBit, [.one virtSpecCtrl])]

def lsCfg : Nat := 0xC0011020
def fpCfg : Nat := 0xC0011028
def deCfg : Nat := 0xC0011029
def lsCfg2 : Nat := 0xC001102D
def bpCfg : Nat := 0xC001102E
def deCfg2 : Nat := 0xC00110E3

/-- The base and extended fields add up on every 64-bit processor. APM 3 E.3.2. -/
def family (c : CpuModel) : Nat := c.modelLeaf.eax.field 8 4 + c.modelLeaf.eax.field 20 8

def optionalBits (reg : Nat) (bits : List Nat) : MsrTable :=
  [(partlyKnown 0#64 (bitsAt bits), [.one reg])]

/-- The extended model field, which tells generations within a family apart. -/
def modelGroup (c : CpuModel) : Nat := c.modelLeaf.eax.field 16 4

/-- Bits that kernels set against speculation and the errata of docs/ERRATA.md. Family 17H is Zen 1
(groups 0 to 2) and Zen 2. 19H starts with Zen 3, and its groups 1 and 10 are Zen 4's servers. -/
def workarounds (c : CpuModel) : MsrTable :=
  if family c == 0x17 then
    (if modelGroup c <ᵇ 3 then
      optionalBits lsCfg [4, 10, 57] ++ optionalBits fpCfg [4, 9] ++
        optionalBits deCfg [1, 9, 13] ++ optionalBits lsCfg2 [34]
    else optionalBits lsCfg [10] ++ optionalBits deCfg [1, 9]) ++
      optionalBits bpCfg [33] ++ optionalBits deCfg2 [1]
  else
    optionalBits deCfg
        (if family c == 0x19 && [1, 10].contains (modelGroup c) then [1, 56] else [1]) ++
      optionalBits bpCfg (if 0x19 ≤ᵇ family c then [4, 5] else [])

def pStateLimit : Nat := 0xC0010061
def pStateControl : Nat := 0xC0010062
def pStateStatus : Nat := 0xC0010063
def pStateDef : MsrRange := ⟨0xC0010064, 0xC001006B⟩
def cppc : MsrRange := ⟨0xC00102B0, 0xC00102B5⟩

def power : MsrTable :=
  [(status, [.one pStateLimit, .one pStateStatus]), (gauge 0#64, [.one pStateControl]),
   (partlyKnown 0#64 0#64, [pStateDef]), (inert, [cppc])]

def irPerfCount : Nat := 0xC00000E9
def perfCntrGlobalStatus : Nat := 0xC0000300
def perfCntrGlobalCtl : Nat := 0xC0000301
def perfCntrGlobalStatusClr : Nat := 0xC0000302
def perfCntrGlobalStatusSet : Nat := 0xC0000303
def legacyPerfEvtSel : MsrRange := ⟨0xC0010000, 0xC0010003⟩
def legacyPerfCtr : MsrRange := ⟨0xC0010004, 0xC0010007⟩
def perfEvtSel (i : Nat) : Nat := 0xC0010200 + 2 * i
def perfCtr (i : Nat) : Nat := 0xC0010201 + 2 * i
def l2iPerf : MsrRange := ⟨0xC0010230, 0xC001023F⟩
def nbPerf : MsrRange := ⟨0xC0010240, 0xC001025F⟩
def ibs : MsrRange := ⟨0xC0011030, 0xC001103F⟩

/-- With more event bits and the host and guest filter. APM 2 13.2.1. -/
def wideEventSelect : MsrRule :=
  gauge (eventSelect.writable ||| bitsAt [32, 33, 34, 35, 40, 41])

/-- Leaf 80000022H gives the number of counters under global control. -/
def counters (leaf : CpuidResult) : MsrTable :=
  [(gauge everyBit, legacyPerfCtr :: (List.range 6).map fun i => .one (perfCtr i)),
   (wideEventSelect, legacyPerfEvtSel :: (List.range 6).map fun i => .one (perfEvtSel i)),
   (status, [.one irPerfCount, .one perfCntrGlobalStatus]),
   (control (bitsBelow (leaf.ebx.field 0 4)) everyBit, [.one perfCntrGlobalCtl]),
   (gauge everyBit, [.one perfCntrGlobalStatusClr, .one perfCntrGlobalStatusSet]),
   (inert, [l2iPerf, nbPerf, ibs])]

def doorbell : Nat := 0xC001011B
def lastBranchStackSelect : Nat := 0xC000010E
def debugExtnCtl : Nat := 0xC000010F
def lastBranchStack : MsrRange := ⟨0xC0010300, 0xC001031F⟩

def branchRecords : MsrTable :=
  [(inert, [.one lastBranchStackSelect, .one debugExtnCtl, lastBranchStack])]

def mc4Misc : MsrRange := ⟨0xC0000408, 0xC000040A⟩
def mcaIntrCfg : Nat := 0xC0000410
def mcaBanks : MsrRange := ⟨0xC0002000, 0xC00023FF⟩

/-- Each bank can be enabled, and two of its status registers cleared. -/
def errorLogs : MsrTable :=
  [(gauge 0#64, mcaBanks.each 16 1 ++ mcaBanks.each 16 8), (gauge everyBit, mcaBanks.each 16 0),
   (status, [mcaBanks]), (inert, [mc4Misc, .one mcaIntrCfg])]

def l3QosBwControl : MsrRange := ⟨0xC0000200, 0xC00002FF⟩
def l3QosSettings : MsrRange := ⟨0xC00003FD, 0xC0000401⟩

def cachePartitions : MsrTable := [(inert, [l3QosBwControl, l3QosSettings])]

def table (c : CpuModel) (r : Regs) : MsrTable :=
  switches c ++ virtualMachines c r ++ speculation c ++ workarounds c ++ power ++
    counters (c.cpuid 0x80000022 0) ++ branchRecords ++ errorLogs ++ cachePartitions

end AmdMsr
end X86.Insn
