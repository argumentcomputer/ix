import IxMP.Nat.MulFast
import IxMP.Nat.Cmp
import IxMP.Nat.Add
import IxMP.Nat.Sub
import IxMP.Nat.Bits

/-!
# Integers over IxMP's naturals (`IxMP.Int.Basic`)

`IxMP.Integer`: an integer as a sign and a magnitude (`IxMP.Natural`), canonical (zero has one
representation, non-negative), with its value `toInt`. The operations are in `IxMP.Int.Ops`, their
theorems in `IxMP.Int.Proof.*`, the meaning of each in `IxMP.Spec.Int`.

**Representation.** A structure of a `Bool` and a `Natural` (whose one runtime field is the limb
array). Lane S's rule R2 forbids a limb array in a constructor field because one shape entry per
inductive joins every use of a pair type; `Integer` is its own inductive with one signature, so
the array keeps its packed kind (measured: `notes/algs.md`, "IxMP.Int").
-/

set_option autoImplicit false

namespace IxMP

open IxMP.Spec

/-- **An integer**: a sign (`isNeg`) and a magnitude (`mag`); a negative integer has a non-zero
magnitude, so zero has one representation. -/
structure Integer where
  /-- Whether the integer is negative. -/
  isNeg : Bool
  /-- The absolute value. -/
  mag : Natural
  /-- A negative integer has a non-empty (so non-zero) magnitude. -/
  canonical : isNeg = true → mag.limbs.size ≠ 0

namespace Integer

/-- The integer with sign `neg` and absolute value `m`. -/
def signed (neg : Bool) (m : Nat) : Int := if neg then -(m : Int) else (m : Int)

/-- **The value** of an `Integer`. -/
def toInt (x : Integer) : Int :=
  signed x.isNeg x.mag.toNat

/-- **The integer with sign `neg` and magnitude `mag`**, normalized (a zero magnitude gives the
non-negative zero). -/
def mk' (neg : Bool) (mag : Natural) : Integer :=
  if h : mag.limbs.size = 0 then ⟨false, mag, fun e => Bool.noConfusion e⟩
  else ⟨neg, mag, fun _ => h⟩

/-- A natural as an integer. -/
def ofNatural (m : Natural) : Integer := ⟨false, m, fun e => Bool.noConfusion e⟩

end Integer

end IxMP
