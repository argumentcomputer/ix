-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Arith.Scalar

/-! Exchange, compare-and-exchange and atomic updates. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {size : Size}

/-- A failed compare writes memory back, but usually leaves a register alone. -/
def compareExchange (expected new : Bits size.bits) : RmwDest size → Sem (Bits size.bits)
  | .mem lock a => modifyMem lock a fun old => if old == expected then new else old
  | .reg r => do
    let old ← readReg r
    if old == expected then writeReg r new else do
      whenShownIf .failedCmpxchgWrites (size == .b32) (writeReg r old)
    pure old

/-- Without the feature, APM 3 CMPXCHG16B raises #UD and SDM 2 #GP. -/
def requireCmpxchg16b (a : Address) : Sem Unit := do
  when (!(← cpu).has .cmpxchg16b) do raise (← anyOf .invalidOpcode [.generalProtection .zero])
  requireAligned a 16

/-- Returns the old value. -/
def compareAdd (cond : Cond) (size : Size) (dst : Address) (b addend : Bits size.bits) :
    Sem (Bits size.bits) := do
  let flags := (← regs).flags
  whenShown .cmpccxaddAligned (requireAligned dst size.bytes)
  modifyMem .locked dst fun a => if cond.holds (compareFlags a b flags) then a + addend else a

def Exchange.run : Exchange → Sem Unit
  | .xchg _ left right => do
    let b ← readReg right
    -- XCHG with a memory operand is always locked.
    writeReg right (← (left.rmwDest .locked).modify fun _ => b)
  | .xadd _ (.reg dst) src => do
    let a ← readReg dst
    let b ← readReg src
    writeReg src a
    writeReg dst (a + b)
    setFlags (addFlags a b (a + b))
  | .xadd _ (.mem lock dst) src => do
    let b ← readReg src
    memFlagsFirst dst (fun a => setFlags (addFlags a b (a + b))) lock
    let a ← modifyMem lock dst fun a => a + b
    writeReg src a
    setFlags (addFlags a b (a + b))
  | .cmpxchg size dst src => do
    let expected ← readGpr size .rax
    dst.flagsFirst fun old => setFlags (compareFlags expected old)
    let old ← compareExchange expected (← readReg src) dst
    when (old != expected) (writeGpr size .rax old)
    setFlags (compareFlags expected old)
  | .cmpxchg8b16b size lock dst => do
    let expected ← readGprPair size.size .rdx .rax
    let new ← readGprPair size.size .rcx .rbx
    when (size == .b64) (requireCmpxchg16b dst)
    memFlagsFirst dst (fun old => setFlag .zf (old == expected)) lock
    let old ← modifyMem lock dst fun old => if old == expected then new else old
    when (old != expected) (writeGprPair size.size .rdx .rax old)
    setFlag .zf (old == expected)
  | .cmpccxadd cond size dst compared addend => do
    let b ← readGpr size.size compared
    let a ← compareAdd cond size.size dst b (← readGpr size.size addend)
    writeGpr size.size compared a
    setFlags (compareFlags a b)
  | .rao _ size dst _ => do
    requireAligned dst size.bytes
    void (locateMem dst size.bytes .write)
    stuck .instruction

end X86.Insn
