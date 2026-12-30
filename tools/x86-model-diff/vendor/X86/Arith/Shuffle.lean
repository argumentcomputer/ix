-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Packed
public import X86.Syntax.LaneSize
public import X86.Syntax.VecShape

/-! Results of shuffles, blends and packs. -/

@[expose] public section
namespace X86.Insn
variable {n m : Nat}

def packBlock (sign : Sign) (size : PackSize) (a b : Bits n) : Bits n :=
  Bits.ofLanes n size.narrow.bits fun i =>
    sign.saturate size.narrow.bits (Bits.toInt (Bits.lane (b ++ a) size.wide.bits i))

def unpackBlock (half : Half) (w : Nat) (a b : Bits n) : Bits n :=
  Bits.ofLanes n w fun i =>
    Bits.lane (if i % 2 == 0 then a else b) w ((half.index * (n / w) + i) / 2)

/-- In each group of two or four lanes, the low half comes from `a` and the high half from `b`.
Successive fields of `control` number the lanes taken. -/
def shuffleGroups (w group : Nat) (control : Byte) (a b : Bits n) : Bits n :=
  let half := group / 2
  Bits.ofLanes n w fun i =>
    Bits.lane (if i % group <ᵇ half then a else b) w
      (i / group * group + control.field (half * i % 8) half)

def shuffleWords (half : Half) (control : Byte) (x : Bits n) : Bits n :=
  let words := x.lane 64 half.index
  setLanes x [(half.index, shuffleGroups 16 4 control words words)]

def ShuffleOp.apply (control : Byte) (x : Bits n) : ShuffleOp → Bits n
  | .pshuflw => mapLanes (blockBits n) (shuffleWords .low control) x
  | .pshufhw => mapLanes (blockBits n) (shuffleWords .high control) x
  | .pshufd | .vpermilps => shuffleGroups 32 4 control x x
  | .vpermilpd => shuffleGroups 64 2 control x x
  | .vpermq | .vpermpd => shuffleGroups 64 4 control x x

/-- Four bits of `control` per block: a block of either source, or zero. -/
def chooseBlocks (control : Byte) (a b : Bits 256) : Bits 256 :=
  Bits.ofLanes 256 128 fun i =>
    if control.bit (4 * i + 3) then 0#128 else Bits.lane (b ++ a) 128 (control.field (4 * i) 2)

def blendLanes (w : Nat) (takeRight : Nat → Bool) (a b : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => Bits.lane (if takeRight i then b else a) w i

def laneSign (w : Nat) (x : Bits n) (i : Nat) : Bool := Bits.msb (x.lane w i)

/-- Indices wrap at the size of the table. -/
def pickLanes (w : Nat) (table : Bits m) (indices : Bits n) : Bits n :=
  mapLanes w (fun k => table.lane w (k.toNat % (m / w))) indices

def VpermOp.apply (w : Nat) (old a b : Bits n) : VpermOp → Bits n
  | .vperm => pickLanes w b a
  | .vpermi2 => pickLanes w (b ++ a) old
  | .vpermt2 => pickLanes w (b ++ old) a

/-- A negative index gives zero. -/
def shuffleBytes (table indices : Bits n) : Bits n :=
  blendLanes 8 (laneSign 8 indices) (zipLanes (blockBits n) (pickLanes 8) table indices) 0#n

/-- A 64-bit index starts at bit 1. -/
def pickInBlocks (table indices : Bits n) : Size32Up → Bits n
  | .b32 => zipLanes 128 (pickLanes 32) table indices
  | .b64 => zipLanes 128 (pickLanes 64) table (indices >>> 1)

/-- The bytes of `x` that start at the given bit positions, wrapping at the top. -/
def bytesAt (positions x : Bits 64) : Bits 64 :=
  mapLanes 8 (fun k => Bits.slice (x ++ x) (k.toNat % 64) 8) positions

def alignRight (start : Nat) (high low : Bits n) : Bits n := Bits.slice (high ++ low) start n

def Direction.shift (x : Bits n) (k : Nat) : Direction → Bits n
  | .left => x <<< k
  | .right => x >>> k

def replicate (n : Nat) (x : Bits m) : Bits n := Bits.ofLanes n m fun _ => x

/-- The given lanes of `x`, written over the lowest lanes of `rest`. -/
def compressLanes (w : Nat) (lanes : List Nat) (rest x : Bits n) : Bits n :=
  setLanes rest (lanes.zipIdx.map fun l => (l.2, x.lane w l.1))

/-- The lowest lanes of `x`, moved to the given lanes. -/
def expandLanes (w : Nat) (lanes : List Nat) (x : Bits n) : Bits n :=
  setLanes 0#n (lanes.zipIdx.map fun l => (l.1, x.lane w l.2))

/-- One lane of each pair, copied to both. -/
def duplicate (w : Nat) (half : Half) (x : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => x.lane w (i / 2 * 2 + half.index)

/-- In each 128 bits, the even or odd lanes of `x` followed by those of `y`. -/
def alternateLanes (w parity : Nat) (x y : Bits n) : Bits n :=
  Bits.ofLanes n 128 fun b =>
    Bits.ofLanes 128 w fun i => Bits.lane (y.lane 128 b ++ x.lane 128 b) w (2 * i + parity)

/-- Zero the lanes of each 128 bits that are not selected. -/
def keepLanes (w : Nat) (selected : Bits 4) (x : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => if Bits.bit selected (i % (128 / w)) then x.lane w i else 0#w

end X86.Insn
