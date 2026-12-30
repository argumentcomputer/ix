-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! Pure functions on lanes and bits. -/

@[expose] public section
namespace X86.Insn

variable {n w : Nat}

def setLanes (x : Bits n) (lanes : List (Nat × Bits w)) : Bits n :=
  lanes.foldl (fun y l => y.splice (w * l.1) l.2) x

/-- An index counts lanes modulo their number. -/
def laneAt (w i : Nat) (x : Bits n) : Bits w := x.slice (w * i % n) w

def setLaneAt (i : Nat) (x : Bits n) (y : Bits w) : Bits n := x.splice (w * i % n) y

def mapLanes (w : Nat) (f : Bits w → Bits w) (x : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => f (x.lane w i)

def zipLanes (w : Nat) (f : Bits w → Bits w → Bits w) (x y : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => f (x.lane w i) (y.lane w i)

def zipLanes3 (w : Nat) (f : Bits w → Bits w → Bits w → Bits w) (x y z : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => f (x.lane w i) (y.lane w i) (z.lane w i)

def reverseLanes (w : Nat) (x : Bits n) : Bits n :=
  Bits.ofLanes n w fun i => x.lane w (n / w - 1 - i)

/-- The width of the blocks that most shuffles stay inside. -/
abbrev blockBits (n : Nat) : Nat := min n 128

def clamp (low high v : Int) : Int := if v <ᵇ low then low else if high <ᵇ v then high else v

def saturateSigned (w : Nat) (v : Int) : Bits w :=
  Bits.ofInt w (clamp (-Int.ofNat (2 ^ (w - 1))) (Int.ofNat (2 ^ (w - 1) - 1)) v)

def saturateUnsigned (w : Nat) (v : Int) : Bits w :=
  Bits.ofInt w (clamp (Int.ofNat 0) (Int.ofNat (2 ^ w - 1)) v)

def trailingZeros (x : Bits n) : Nat := (Bits.onePositions x).headD n

def leadingZeros (x : Bits n) : Nat := if x == 0#n then n else n - 1 - Nat.log2 x.toNat

end X86.Insn
