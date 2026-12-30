-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Msr.Masks
public import X86.Sem.Access

/-! MOV to and from debug registers. -/

@[expose] public section
namespace X86.Insn
open Sem

inductive DebugReg
  | address (i : Bits 2)
  | dr6 | dr7

namespace DebugReg

/-- Numbers 4 and 5 are old names for 6 and 7. -/
def isAlias (n : Bits 3) : Bool := n.slice 1 2 == 2#2

def checkGuard : Sem Unit := do
  raiseIf (← regs).debug.dr7.gd (.debug .registerAccess)

def named (n : Bits 3) : Sem DebugReg := do
  checkGuard
  pure (if !n.bit 2 then address (n.slice 0 2) else if n.bit 0 then dr7 else dr6)

def read (d : Debug) : DebugReg → Bits 64
  | address i => d.address.get i
  | dr6 => d.dr6.toBits
  | dr7 => d.dr7.toBits

def assign (c : CpuModel) (v : Bits 64) (d : Debug) : DebugReg → Debug
  | address i => { d with address := d.address.set i v }
  | dr6 =>
    let fixed := Bits.ofFlags 64 [(11, !c.has .busLockDetect), (16, !c.has .rtm)]
    { d with dr6 := .ofBits (v ||| fixed) }
  | dr7 => { d with dr7 := .ofBits v }

/-- Bits 32 to 35 of DR7 may turn breakpoints into triggers for tracing. SDM 3C 36.7.2.3. -/
def checkUpperDr7 (v : Bits 64) : Sem Unit := do
  stuckUnless (v.field 32 4 == 0 || !((← cpu).cpuid 0x14 1).ecx.bit 15)
  gpIf (v &&& high32 != 0#64)

/-- Unless transactions are listed, bit 16 of DR6 may stay set and bit 11 of DR7 clear. Bit 11 of
DR6 may stay set while bus locks do not trap. -/
def accept (v : Bits 64) : DebugReg → Sem (Bits 64)
  | address _ => pure v
  | dr6 => do
    gpIf (v &&& high32 != 0#64)
    let off := !v.bit 11 && !(← regs).debug.debugCtl.bld
    let v := v.setBit 11 (v.bit 11 || (← quirkIf .busLockBitStays off))
    if !v.bit 16 && (← cpu).has .rtm && !(← cpu).reports .rtm then do
      pure (v.setBit 16 (!(← quirk .rtmBitsKept)))
    else pure v
  | dr7 => do
    checkUpperDr7 v
    if v.bit 11 && !(← cpu).reports .rtm then do
      pure (v.setBit 11 (← quirk .rtmBitsKept))
    else pure v

def write (reg : DebugReg) (v : Bits 64) : Sem Unit := do
  let c ← cpu
  let kept ← reg.accept v
  modifyRegs fun r => { r with debug := reg.assign c kept r.debug }
  serialize

end DebugReg
end X86.Insn
