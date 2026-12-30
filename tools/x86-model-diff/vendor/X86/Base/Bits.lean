-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Prelude

@[expose] public section
namespace X86

/-- An `n`-bit word. The model uses the functions below, negation, literals such as `5#64`, and
`+ - * / % &&& ||| ^^^ ~~~ <<< >>> ++ == !=`. -/
abbrev Bits (n : Nat) := BitVec n

abbrev Byte := Bits 8

namespace Bits
variable {n m : Nat}

abbrev toNat (x : Bits n) : Nat := BitVec.toNat x

abbrev ofNat (n v : Nat) : Bits n := BitVec.ofNat n v

def ofBool (n : Nat) (b : Bool) : Bits n := ofNat n (if b then 1 else 0)

def allOnes (n : Nat) : Bits n := BitVec.allOnes n

def bit (x : Bits n) (i : Nat) : Bool := BitVec.getLsbD x i

def msb (x : Bits n) : Bool := bit x (n - 1)

/-- The two's-complement value. -/
def toInt (x : Bits n) : Int := BitVec.toInt x

def ofInt (n : Nat) (v : Int) : Bits n := BitVec.ofInt n v

def ult (x y : Bits n) : Bool := toNat x <ᵇ toNat y

def ule (x y : Bits n) : Bool := toNat x ≤ᵇ toNat y

def slt (x y : Bits n) : Bool := toInt x <ᵇ toInt y

def sle (x y : Bits n) : Bool := toInt x ≤ᵇ toInt y

/-- Shift right, filling with the sign bit. -/
def sshiftRight (x : Bits n) (k : Nat) : Bits n := BitVec.sshiftRight x k

/-- Zero-extend or truncate. -/
def zext (m : Nat) (x : Bits n) : Bits m := BitVec.setWidth m x

/-- Sign-extend or truncate. -/
def sext (m : Nat) (x : Bits n) : Bits m := BitVec.signExtend m x

/-- The `len` bits of `x` starting at bit `lo`. -/
def slice (x : Bits n) (lo len : Nat) : Bits len := zext len (x >>> lo)

def field (x : Bits n) (lo len : Nat) : Nat := toNat (slice x lo len)

/-- `x` with `y` written at bit `lo`. -/
def splice (x : Bits n) (lo : Nat) (y : Bits m) : Bits n :=
  x ^^^ (zext n (slice x lo m ^^^ y) <<< lo)

def setBit (x : Bits n) (i : Nat) (b : Bool) : Bits n := splice x i (ofBool 1 b)

/-- The word with the listed bits, and zero elsewhere. -/
def ofFlags (n : Nat) (bits : List (Nat × Bool)) : Bits n :=
  List.foldl (fun x p => setBit x p.1 p.2) (0#n) bits

/-- Element `i` of `x`, seen as a vector of `w`-bit elements. -/
def lane (x : Bits n) (w i : Nat) : Bits w := slice x (w * i) w

/-- The word whose `w`-bit elements are `xs`, lowest first. -/
def ofList (n : Nat) {w : Nat} (xs : List (Bits w)) : Bits n :=
  ofNat n (List.foldr (fun x v => toNat x + 2 ^ w * v) 0 xs)

def ofLanes (n w : Nat) (f : Nat → Bits w) : Bits n := ofList n (List.map f (List.range (n / w)))

/-- Little-endian bytes. -/
def toBytes (x : Bits n) : List Byte := List.map (lane x 8) (List.range (n / 8))

def ofBytes (n : Nat) (bs : List Byte) : Bits n := ofList n bs

def subsetOf (x y : Bits 64) : Bool := x &&& ~~~y == 0#64

def onePositions (x : Bits n) : List Nat := (List.range n).filter (bit x)

/-- Move the low bits of `x` to the positions set in `mask`. -/
def pdep (x mask : Bits n) : Bits n :=
  ofFlags n ((onePositions mask).zipIdx.map fun p => (p.1, x.bit p.2))

def pext (x mask : Bits n) : Bits n := ofList n ((onePositions mask).map (x.lane 1))

end Bits
end X86
