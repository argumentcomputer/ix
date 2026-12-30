-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.Msr
public import X86.Insn.General.SegmentInstr
public import X86.Insn.System.Cpuid
public import X86.Syntax.System

/-! System instructions that user code may be allowed to run, and RSM. No modelled state has tracing
or system management mode. -/

@[expose] public section
namespace X86

/-- Six core counters, four northbridge, six cache, then the other northbridge ones. APM 3 RDPMC. -/
def CpuModel.hasAmdCounter (c : CpuModel) (i : Nat) : Bool :=
  if i <ᵇ 6 then i <ᵇ 4 || c.has .perfctrCore
  else if i <ᵇ 16 then c.has (if i <ᵇ 10 then .northbridgeCounters else .cacheCounters)
  else i <ᵇ 12 + min 16 ((c.cpuid 0x80000022 0).ebx.field 10 6)

namespace Insn
open Sem

def readTsc : Sem Unit := do writeEdxEax (← TscMsr.tsc.read)

/-- For user code the MSR that lists Intel's metrics is not consulted. -/
def listsMetrics (index : Bits 32) : Sem Bool := do
  if index != 0x20000000#32 || (← regs).inUserMode then pure false else PlatformMsr.hasMetrics

/-- CPUID does not list Intel's metrics, kind 2000H, or say which of AMD's counters are hidden or
withheld by a hypervisor. -/
def checkCounter (index : Bits 32) : Sem Unit := do
  let c ← cpu
  let amd := c.hasQuirk .amdRegisters
  let kind := index.field 16 16
  let listed ← if amd then pure (c.asReported.hasAmdCounter index.toNat && !c.has .hypervisor)
    else do pure (c.listsIntelCounter kind (index.field 0 16) || (← listsMetrics index))
  let mayExist := if amd then c.hasAmdCounter index.toNat else kind == 0x2000
  if c.hidesCounters || mayExist then mayGpIf (!listed) else gpIf (!listed)

def readCounter (index : Bits 32) : Sem (Bits 64) := do
  checkCounter index
  let c ← cpu
  let kind := index.field 16 16
  if c.hasQuirk .amdRegisters || !c.listsIntelCounter kind (index.field 0 16) then anyBits 64
  else (IntelMsr.counterRule c kind).observe none

def RandomOp.result (n : Nat) : RandomOp → Option (Bits 64) → Sem (Bits n)
  | _, some v => pure (Bits.zext n v)
  | .rdrand, none => do
    if ← quirk .failedRdrandUndefined then do pure ((← undefinedResult .failedRandom n) [])
    else pure 0#n
  | .rdseed, none => pure 0#n

/-- CR4.UMIP hides system registers from user code. -/
def checkUmip : Sem Unit := do when (← regs).cr4.umip requireCpl0

/-- The checks of SLDT and STR. -/
def selectorVisible : Sem Unit := do
  udIn8086Mode
  checkUmip

def machineStatusWord : Sem (Bits 64) := do
  let r ← regs
  if ← showsIf .smswFreesUpperHalf (!r.in64BitMode) then do
    pure (r.cr0.toBits.splice 16 (← anyBits 16))
  else pure r.cr0.toBits

def writeTableRegister (a : Address) (t : TableRegister) : Sem Unit := do
  storeInTwo false a t.limit (Bits.zext (← regs).addressWidth.size.bits t.base)

def userMsrIndex (index : RegImm .b64) : Sem (Bits 64) := do
  udIf (!(← regs).userMsrsEnabled)
  index.read

/-- The bitmap has one bit for reading each of the first 4000H registers, then one for writing.
A fault on the bitmap may become #GP, since the register may be checked first. -/
def grantedMsr (index : Bits 64) (writes : Bool) : Sem (Bits 32) := do
  gpIf (index >>> 14 != 0#64)
  let r ← regs
  let la := (r.userMsrCtl &&& ~~~1#64) + (index.setBit 14 writes >>> 3)
  let loc ← onFault (locateLinear r la 1 ⟨.read, .implicit, .b64⟩ gp) fun e => do
    mayGpIf (!e.isNestedPageFault)
    raise e
  gpIf (!(← load 8 loc).bit (index.field 0 3))
  pure (Bits.zext 32 index)

def userMsr (index : RegImm .b64) (writes : Bool) : Sem (Bits 32) := do
  grantedMsr (← userMsrIndex index) writes

def requireUserWritable (index : Bits 32) : Sem Unit :=
  gpIf (index.toNat != IntelMsr.uarchMiscCtl)

/-- A hypervisor that emulates UMIP cannot stop SMSW. -/
abbrev requireSmsw : Sem Unit := do
  if (← cpu).has .hypervisor then maybe checkUmip else checkUmip

/-- VMware may show user code its clocks as counters from 10000H. -/
def requirePmc : Sem Unit := do
  let clock := (← cpu).has .hypervisor && (← readGpr .b32 .rcx) >>> 2 == 0x4000#32
  when (!(← regs).cr4.pce) (if clock then maybe requireCpl0 else requireCpl0)

def SystemInstr.run : SystemInstr → Sem Unit
  | .cpuid => do
    when ((← regs).cpl != ring0) do gpIf (← MsrSwitch.anyApplies MsrSwitch.kernelOnlyCpuid)
    let x ← cpuidLeaf (← readGpr .b32 .rax).toNat (← readGpr .b32 .rcx).toNat
    serialize
    writeGpr .b32 .rax x.eax
    writeGpr .b32 .rbx x.ebx
    writeGpr .b32 .rcx x.ecx
    writeGpr .b32 .rdx x.edx
  | .rdtsc => do
    requireTsc
    readTsc
  | .rdtscp => do
    requireTsc
    fence .lfence
    readTsc
    writeGpr .b32 .rcx (← regs).tscAux
  | .rdpmc => do
    requirePmc
    writeEdxEax (← readCounter (← readGpr .b32 .rcx))
  | .rdpru => do
    let r ← regs
    udIf (r.cr4.tsd && r.cpl != ring0)
    let c ← cpu
    let beyond := c.reports .rdpru && Bits.ult (c.addressLeaf.edx >>> 16) (← readGpr .b32 .rcx)
    writeEdxEax (← if beyond then pure 0#64 else anyBits 64)
    whenShown .rdpruSetsFlags do setOnlyFlag .cf (← anyBool)
  | .rdpkru => do
    udIf (!(← regs).cr4.pke)
    gpIf ((← readGpr .b32 .rcx) != 0#32)
    writeEdxEax (Bits.zext 64 (← regs).pkru)
  | .wrpkru => do
    udIf (!(← regs).cr4.pke)
    gpIf ((← readGpr .b32 .rcx) != 0#32 || (← readGpr .b32 .rdx) != 0#32)
    let v ← readGpr .b32 .rax
    modifyRegs fun r => { r with pkru := v }
    unlessShown .wrpkruKeepsBuffer (fence .drain)
  | .rdpid dst => do writeGpr .b32 dst (← regs).tscAux
  | .random op size dst => do  -- RDRAND RDSEED
    let draw ← askPlatform .random
    writeGpr size.size dst (← op.result size.bits draw)
    setOnlyFlag .cf draw.isSome
  | .smsw dst => do
    requireSmsw
    dst.write (← machineStatusWord)
  | .sgdt _ a => do
    checkUmip
    writeTableRegister a (← regs).gdtr
  | .sidt _ a => do
    checkUmip
    writeTableRegister a (← regs).idtr
  | .sldt dst => do
    selectorVisible
    dst.writeSelector (← regs).ldtr.selector
  | .str dst => do
    selectorVisible
    dst.writeSelector (← regs).tr.selector
  | .urdmsr dst index => do setGpr dst (← (Msr.ofIndex (← userMsr index false)).read)
  | .uwrmsr index src => do
    let n ← userMsr index true
    requireUserWritable n
    (Msr.ofIndex n).write (← gpr src)
  | .ptwrite _ src => void src.read
  | .rsm => do
    whenShown .rsmChecksLevel requireCpl0
    ud

end Insn
end X86
