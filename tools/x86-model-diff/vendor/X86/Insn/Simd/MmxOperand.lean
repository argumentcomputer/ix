-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.VecOperand
public import X86.Insn.X87.Wait

/-! MMX operands. An MMX instruction marks every x87 register in use and resets the stack top.
SDM 3A 15.2, APM 1 5.12. -/

@[expose] public section
namespace X86.Insn
open Sem

def resetTop (r : Regs) : Regs :=
  { r with x87.status.top := 0#3 }

def enterMmx (r : Regs) : Regs :=
  resetTop { r with x87.inUse := Table.const true }

/-- SSSE3 acts as if CR0.NE were set (SDM 1 12.8.2). Here any MMX instruction may. -/
def beginMmx : Sem Unit := do
  let r ← regs
  udIf r.cr0.em
  nmIf r.cr0.ts
  whenShownIf .errorSignalFree (r.x87.pending && !r.cr0.ne) (raise .x87Error)
  x87Wait
  modifyRegs enterMmx

/-- A load that succeeds may be made again, and then fault with the stack top reset. -/
def loadForMmx {α : Type} (m : Sem α) : Sem α := do
  let moved := (← regs).x87.status.top != (← startRegs).x87.status.top
  whenShownIf .mmxResetsTopFirst moved do
    void m
    persist resetTop
  m

def readMmx (m : MReg) : Sem (Bits 64) := do return Bits.zext 64 ((← regs).x87.reg.get m.number)

def writeMmx (m : MReg) (x : Bits 64) : Sem Unit :=
  modifyRegs fun r =>
    { r with x87.reg := r.x87.reg.set m.number (Bits.allOnes 16 ++ x) }

def MmxMem.read : MmxMem → Sem (Bits 64)
  | .reg m => readMmx m
  | .mem a => loadForMmx (readMem .b64 a)

def OrMmx.run {α : Type} (operands : α → Operands) (source : Shape → Shape) (f : VecFn) :
    OrMmx α → Sem Unit
  | .vec v => (operands v).run source f
  | .mmx dst src => do
    let old ← readMmx dst
    writeMmx dst (f 64 old old (← src.read))

end X86.Insn
