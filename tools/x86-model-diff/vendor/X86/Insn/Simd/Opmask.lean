-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.SimdCompare
public import X86.Arith.Shuffle

/-! Mask registers. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

def readLowMask (m : Nat) (k : KReg) : Sem (Bits m) := do return Bits.zext m (← readMask k)

def writeLowMask (k : KReg) (x : Bits n) : Sem Unit := writeMask k (Bits.zext 64 x)

def MaskMove.run (size : Size) : MaskMove → Sem Unit
  | .copy dst src => do writeLowMask dst (← readLowMask size.bits src)
  | .fromGpr dst src => do writeLowMask dst (← readGpr size src)
  | .toGpr dst src => do writeGprZx dst (← readLowMask size.bits src)
  | .fromMem dst src => do writeLowMask dst (← readMem size src)
  | .toMem dst src => do writeMem size dst (← readLowMask size.bits src)

def Opmask.run : Opmask → Sem Unit
  | .kmov size operands => operands.run size
  | .binary op size dst left right => do
    writeLowMask dst (op.apply (← readLowMask size.bits left) (← readLowMask size.bits right))
  | .knot size dst src => do writeLowMask dst (~~~(← readLowMask size.bits src))
  | .kshift direction size dst src count => do
    writeLowMask dst (direction.shift (← readLowMask size.bits src) count.toNat)
  | .kunpck half dst high low => do
    writeLowMask dst ((← readLowMask half.size.bits high) ++ (← readLowMask half.size.bits low))
  | .ktest size left right => do
    setTestFlags (← readLowMask size.bits left) (← readLowMask size.bits right)
  | .kortest size left right => do
    let x := (← readLowMask size.bits left) ||| (← readLowMask size.bits right)
    setZeroCarry (x == 0#size.bits) (x == Bits.allOnes size.bits)
  | .signsToMask lane length dst src => do
    writeMask dst (signBits lane.bits (← readVec length.bits src))
  | .maskToLanes lane length dst src => do
    let k ← readMask src
    writeVec .evex dst (Bits.ofLanes length.bits lane.bits fun i => filled lane.bits (k.bit i))
  | .vpbroadcastmb2q length dst src => do
    writeVec .evex dst (replicate length.bits (Bits.zext 64 (← readLowMask 8 src)))
  | .vpbroadcastmw2d length dst src => do
    writeVec .evex dst (replicate length.bits (Bits.zext 32 (← readLowMask 16 src)))

end X86.Insn
