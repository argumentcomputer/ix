-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.General.FlagChange
public import X86.Arith.Crypto.Galois

/-! Bit tests, scans, counts and fields, SETcc and CRC32. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat} {size : Size}

def setBitTestFlags (bit : Bool) : Sem Unit := do
  setFlag .cf bit
  undefine .bitTest [Bits.ofBool 1 bit] [.pf, .af, .sf, .of]
  whenShown .bitTestFreesZero do setFlag .zf (← anyBool)

/-- A register holds a signed offset into a bit string; a constant stays inside one word. -/
def bitOffset : RegImm size → Sem (Bits 64)
  | .imm v => pure (Bits.ofNat 64 (v.toNat % size.bits))
  | .reg r => do return Bits.sext 64 (← readReg r)

/-- The word of memory that holds bit `k`. It may be just one byte. -/
def bitAddress (size : Size) (k : Bits 64) (a : Address) : Sem (Size × Address) := do
  let accessed := if ← shows .bitTestByteAccess then Size.b8 else size
  let bytes := Bits.sshiftRight k 3 &&& -Bits.ofNat 64 accessed.bytes
  pure (accessed, { a with disp := a.disp + bytes })

def readBit (k : Bits 64) : RegMem size → Sem Bool
  | .reg r => do return (← readReg r).bit (k.toNat % size.bits)
  | .mem a => do
    let (width, word) ← bitAddress size k a
    pure ((← readMem width word).bit (k.toNat % width.bits))

def BtOp.inWord (op : BtOp) (k : Bits 64) (size : Size) (word : RmwDest size) : Sem Bool := do
  let i := k.toNat % size.bits
  word.flagsFirst fun a => setBitTestFlags (a.bit i)
  pure ((← word.modify fun a => op.apply a i).bit i)

def BtOp.run (op : BtOp) (k : Bits 64) : RmwDest size → Sem Bool
  | .reg r => op.inWord k size (.reg r)
  | .mem lock a => do
    let (width, word) ← bitAddress size k a
    op.inWord k width (.mem lock word)

/-- A zero source usually leaves `dst` alone. -/
def writeIndex (start : Half) (size : Size) (dst : Gpr) (x : Bits size.bits) : Sem Unit := do
  let old ← readGpr size dst
  if x.toNat == 0 then do
    whenShownIf .zeroScanClearsUpperHalf (size == .b32) (writeGpr size dst old)
  else writeGpr size dst (Bits.ofNat size.bits (start.firstSet x))

/-- Intel usually clears the flags other than ZF, but chips and SDM 2A BSF differ on PF. -/
def setScanFlags (u : ChipResult) (x : Bits n) : Sem Unit := do
  let empty := x.toNat == 0
  setFlag .zf empty
  if ← quirk .scanFreesFlags then undefine u [x] [.cf, .pf, .af, .sf, .of]
  else unlessShown .scanKeepsFlags do
    setOnlyFlag .zf empty
    undefine u [x] [.pf]

def writeNat (size : Size) (dst : Gpr) (k : Nat) : Sem Unit :=
  writeGpr size dst (Bits.ofNat size.bits k)

def BlsOp.undefined : BlsOp → ChipResult
  | .blsi => .blsi
  | .blsmsk => .blsmsk
  | .blsr => .blsr

/-- PF and AF are undefined, and so are the flags in `more`. -/
def bitFieldFlags (u : ChipResult) (x : Bits n) (carry : Bool) (more : List Flag) : FlagChange :=
  .leaving (fun f => { resultFlags x f with cf := carry, of := false })
    (.pf :: .af :: more) u [x]

def writeWithFlags (effect : FlagEffect) (u : ChipResult) (size : Size) (dst : Gpr)
    (x : Bits size.bits) (carry : Bool) : Sem Unit := do
  writeGpr size dst x
  effect.write (bitFieldFlags u x carry [])

def BitOps.run : BitOps → Sem Unit
  | .bt _ base offset => do setBitTestFlags (← readBit (← bitOffset offset) base)
  | .bitModify op _ base offset => do setBitTestFlags (← op.run (← bitOffset offset) base)
  | .scan start size dst src => do  -- BSF BSR
    let x ← src.read
    writeIndex start size.size dst x
    setScanFlags (start.pick .bsf .bsr) x
  | .countZeros start size dst src effect => do  -- TZCNT LZCNT
    let x ← src.read
    writeNat size.size dst (start.zeros x)
    effect.write (.leaving (fun f => { f with cf := x.toNat == 0, zf := start.zeros x == 0 })
      [.pf, .af, .sf, .of] (start.pick .tzcnt .lzcnt) [x])
  | .popcnt size dst src effect => do
    let x ← src.read
    writeNat size.size dst (Bits.onePositions x).length
    effect.write (.exact (Flags.only .zf (x.toNat == 0)))
  | .bls op size dst src effect => do
    let x ← src.read
    writeWithFlags effect op.undefined size.size dst (op.apply x) (op.carry x)
  | .andn size dst left right effect => do
    let x := ~~~(← readGpr size.size left) &&& (← right.read)
    writeWithFlags effect .andn size.size dst x false
  | .bextr size dst src control effect => do
    let c ← gpr control
    let x := lowBits ((← src.read) >>> c.field 0 8) (c.field 8 8)
    writeGpr size.size dst x
    effect.write (bitFieldFlags .bextr x false [.sf])
  | .bzhi size dst src index effect => do
    let k := (← gpr index).field 0 8
    writeWithFlags effect .bzhi size.size dst (lowBits (← src.read) k) (size.bits ≤ᵇ k)
  | .pdep size dst src mask => do
    writeGpr size.size dst (Bits.pdep (← readGpr size.size src) (← mask.read))
  | .pext size dst src mask => do
    writeGpr size.size dst (Bits.pext (← readGpr size.size src) (← mask.read))
  | .setcc cond dst => do dst.write (Bits.ofBool 8 (cond.holds (← regs).flags))
  | .setzucc cond dst => do setGpr dst (Bits.ofBool 64 (cond.holds (← regs).flags))
  | .crc32 _ dst src => do writeGpr .b32 dst (crc32c (← readGpr .b32 dst) (← src.read))

end X86.Insn
