-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSpec
public import X86.Msr.PlatformMsr

/-! The MSRs that extend the debug registers. SDM 3B 20.4.1 and 21.4.2, APM 2 13.1.1.6 and
13.1.7. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive DebugMsr
  | debugCtl
  | mask (i : Bits 2)

namespace DebugMsr

def debugCtlIndex : Bits 32 := 0x1D9#32

def ofIndex (index : Bits 32) : Option DebugMsr :=
  [(debugCtlIndex, debugCtl), (0xC0011019#32, mask 1#2), (0xC001101A#32, mask 2#2),
   (0xC001101B#32, mask 3#2), (0xC0011027#32, mask 0#2)].lookup index

def implemented (c : CpuModel) : DebugMsr → Bool
  | debugCtl => true
  | mask _ => c.has .breakpointMasks

/-- Branch recording may be absent, or stopped by a counter's interrupt. -/
def read (d : Debug) : DebugMsr → Sem (Bits 64)
  | debugCtl => disturb (Bits.ofBool 64 d.debugCtl.lbr) d.debugCtl.toBits
  | mask i => pure (Bits.zext 64 (d.mask.get i))

/-- Storing branches in memory (bit 7) is not modelled. AMD's unused bits vary by family. -/
def debugCtlRule (c : CpuModel) : MsrRule :=
  let writable := bitsAt [0, 1] ||| c.bitsFor [(2, .busLockDetect), (15, .rtm)]
  let intelDefined := bitsBelow 16 &&& ~~~bitsAt [3, 4, 5]
  if c.hasQuirk .amdRegisters then .control writable everyBit
  else { MsrRule.control writable intelDefined with unmodelled := bitsAt [7] }

/-- Bit 14 can change if a capability register reports it. SDM 3B 22.8. -/
def debugCtlRuleFor (changed : Bits 64) : Sem MsrRule := do
  let rule := debugCtlRule (← cpu).asReported
  if !changed.bit 14 then pure rule else do
    pure { rule with writable := rule.writable.setBit 14 (← PlatformMsr.freezesInSmm) }

/-- The bits that some kind of breakpoint uses. -/
def maskRule (c : CpuModel) (i : Bits 2) : MsrRule :=
  .control (bitsBelow (if c.has .wideBreakpointMasks || i == 0#2 then 32 else 12)) everyBit

def write (reg : DebugMsr) (v : Bits 64) : Sem Unit := do
  let d := (← regs).debug
  match reg with
  | debugCtl => do
    let old := d.debugCtl.toBits
    let kept ← (← debugCtlRuleFor (old ^^^ v)).accept old v
    modifyRegs fun r => { r with debug := { d with debugCtl := .ofBits kept } }
  | mask i => do
    let kept ← (maskRule (← cpu).asReported i).accept (Bits.zext 64 (d.mask.get i)) v
    modifyRegs fun r => { r with debug := { d with mask := d.mask.set i (Bits.zext 32 kept) } }

def spec (reg : DebugMsr) : MsrSpec :=
  .serializing (reg.implemented ·) (fun r => reg.read r.debug) reg.write

end DebugMsr
end X86.Insn
