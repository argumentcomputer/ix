-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Crypto.Words
public import X86.Arith.Lanes

/-! Polynomials over the field of two elements. Bit `i` of a word is the coefficient of `x ^ i`,
so addition is exclusive or. A modulus `x ^ d + low` is given by `low`. -/

@[expose] public section
namespace X86.Insn
namespace Polynomial

variable {n d : Nat}

def mul (a b : Bits n) : Bits (2 * n) :=
  xorAll ((Bits.onePositions b).map fun i => Bits.zext (2 * n) a <<< i)

def timesX (low a : Bits d) : Bits d := (a <<< 1) ^^^ (if Bits.msb a then low else 0#d)

/-- The remainder, by Horner's rule. -/
def reduce (low : Bits d) (a : Bits n) : Bits d :=
  (List.range n).foldr (fun i r => timesX low r ^^^ Bits.ofBool d (a.bit i)) 0#d

def mulReduce (low a b : Bits d) : Bits d := reduce low (mul a b)

def square (low a : Bits d) : Bits d := mulReduce low a a

/-- `a ^ (2 ^ d - 2)`: the inverse if the modulus is irreducible, and zero for zero. -/
def inverse (low a : Bits d) : Bits d :=
  (List.range (d - 1)).foldl (fun r _ => square low (mulReduce low r a)) 1#d

end Polynomial
end X86.Insn
