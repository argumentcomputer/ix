import IxMP.Field.Bls12381Fq

/-!
# Certified BLS12-381 `Fq6` and `Fq12` Tower Extension Fields (`IxMP.Field.Bls12381Fq12`)

Builds the pairing target-group field tower directly on `IxMP.Field.Bls12381Fq`:
- `Fq6 = Fq2[v] / (v³ - ξ)` with `ξ = 1 + u`: 6-mul Karatsuba `Fq6.mul`, 5-mul/sqr
  Chung-Hasan SQR2 `Fq6.sqr`, sparse `Fq6.mulBy01` (5 `Fq2` muls), `Fq6.mulBy1` (3 `Fq2` muls),
  `Fq6.mulByV`, and norm-based `Fq6.inv`.
- `Fq12 = Fq6[w] / (w² - v)`: 3-`Fq6`-mul Karatsuba `Fq12.mul`, 2-`Fq6`-mul complex `Fq12.sqr`,
  conjugation `Fq12.conj` (`frobP6`), norm-based `Fq12.inv`, and sparse Miller-loop line
  multiplication `Fq12.mulBy014` (13 `Fq2` muls instead of 18).
-/

set_option autoImplicit false

namespace IxMP.Field.Bls12381

open IxMP.Fixed

/-! ## `Fq` and `Fq2` inversion and non-residue `ξ = 1 + u` -/

/-- `p - 2` for BLS12-381 `Fq` Fermat inversion `a^(p - 2) mod p` (381 bits). -/
def fqPMinus2 : U384 :=
  ⟨0xb9feffffffffaaa9, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
   0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩

/-- Extract bit `i` (`0 ≤ i < 384`) of a public `U384` exponent as a `Bool`. -/
@[inline] def u384Bit (e : U384) (i : Nat) : Bool :=
  let limb :=
    if i < 64 then e.l0
    else if i < 128 then e.l1
    else if i < 192 then e.l2
    else if i < 256 then e.l3
    else if i < 320 then e.l4
    else e.l5
  let shift : UInt64 := UInt64.ofNat (i % 64)
  ((limb >>> shift) &&& 1) == 1

/-- Binary square-and-multiply loop over a public `U384` exponent (uses 21-mul `Fq.sqr`). -/
def fqPowConstLoop (base acc exp : U384) : Nat → U384
  | 0 => acc
  | n + 1 =>
    let sq := Fq.sqr acc
    let next := if u384Bit exp n then Fq.mul sq base else sq
    fqPowConstLoop base next exp n

/-- Field inversion in `Fq` via Fermat's Little Theorem `a^(p - 2) mod p` (`inv 0 = 0`). -/
def Fq.inv (a : U384) : U384 :=
  fqPowConstLoop a Fq.one fqPMinus2 381

/-- Quadratic non-residue `ξ = 1 + u ∈ Fq2` defining `Fq6 = Fq2[v] / (v³ - ξ)`. -/
def Fq2.xi : Fq2 := ⟨Fq.one, Fq.one⟩

/-- Zero-multiplication multiplication by `ξ = 1 + u` in `Fq2`:
`(a0 + a1·u)(1 + u) = (a0 - a1) + (a0 + a1)·u`. -/
@[inline] def Fq2.mulByNonResidue (a : Fq2) : Fq2 :=
  ⟨Fq.sub a.c0 a.c1, Fq.add a.c0 a.c1⟩

/-- Field inversion in `Fq2` via `conj(a) / norm(a)` (`inv 0 = 0`). -/
def Fq2.inv (a : Fq2) : Fq2 :=
  let tInv := Fq.inv (Fq2.norm a)
  ⟨Fq.mul a.c0 tInv, Fq.mul (Fq.neg a.c1) tInv⟩

/-! ## Cubic Extension `Fq6 = Fq2[v] / (v³ - ξ)` -/

/-- Element `c0 + c1·v + c2·v²` of `Fq6 = Fq2[v] / (v³ - (1 + u))`. -/
structure Fq6 where
  c0 : Fq2
  c1 : Fq2
  c2 : Fq2
  deriving Repr, DecidableEq, BEq

namespace Fq6

/-- All three `Fq2` coordinates reduced modulo `Fq.p`. -/
def Canonical (a : Fq6) : Prop :=
  Fq2.Canonical a.c0 ∧ Fq2.Canonical a.c1 ∧ Fq2.Canonical a.c2

def zero : Fq6 := ⟨Fq2.zero, Fq2.zero, Fq2.zero⟩
def one : Fq6 := ⟨Fq2.one, Fq2.zero, Fq2.zero⟩

@[inline] def add (a b : Fq6) : Fq6 :=
  ⟨Fq2.add a.c0 b.c0, Fq2.add a.c1 b.c1, Fq2.add a.c2 b.c2⟩

@[inline] def sub (a b : Fq6) : Fq6 :=
  ⟨Fq2.sub a.c0 b.c0, Fq2.sub a.c1 b.c1, Fq2.sub a.c2 b.c2⟩

@[inline] def neg (a : Fq6) : Fq6 :=
  ⟨Fq2.neg a.c0, Fq2.neg a.c1, Fq2.neg a.c2⟩

/-- Multiplication by `v` in `Fq6 = Fq2[v] / (v³ - ξ)`:
`(c0 + c1·v + c2·v²) · v = ξ·c2 + c0·v + c1·v²`. -/
@[inline] def mulByV (a : Fq6) : Fq6 :=
  ⟨Fq2.mulByNonResidue a.c2, a.c0, a.c1⟩

/-- Karatsuba 6-`Fq2`-multiply multiplication in `Fq6 = Fq2[v] / (v³ - ξ)`. -/
def mul (a b : Fq6) : Fq6 :=
  let v0 := Fq2.mul a.c0 b.c0
  let v1 := Fq2.mul a.c1 b.c1
  let v2 := Fq2.mul a.c2 b.c2
  let t0 := Fq2.sub (Fq2.sub (Fq2.mul (Fq2.add a.c1 a.c2) (Fq2.add b.c1 b.c2)) v1) v2
  let r0 := Fq2.add v0 (Fq2.mulByNonResidue t0)
  let t1 := Fq2.sub (Fq2.sub (Fq2.mul (Fq2.add a.c0 a.c1) (Fq2.add b.c0 b.c1)) v0) v1
  let r1 := Fq2.add t1 (Fq2.mulByNonResidue v2)
  let t2 := Fq2.sub (Fq2.sub (Fq2.mul (Fq2.add a.c0 a.c2) (Fq2.add b.c0 b.c2)) v0) v2
  let r2 := Fq2.add t2 v1
  ⟨r0, r1, r2⟩

/-- Chung-Hasan SQR2 5-`Fq2`-mul/sqr squaring in `Fq6 = Fq2[v] / (v³ - ξ)`. -/
def sqr (a : Fq6) : Fq6 :=
  let s0 := Fq2.sqr a.c0
  let ab := Fq2.mul a.c0 a.c1
  let s1 := Fq2.add ab ab
  let d := Fq2.sub (Fq2.add a.c0 a.c2) a.c1
  let s2 := Fq2.sqr d
  let bc := Fq2.mul a.c1 a.c2
  let s3 := Fq2.add bc bc
  let s4 := Fq2.sqr a.c2
  let r0 := Fq2.add s0 (Fq2.mulByNonResidue s3)
  let r1 := Fq2.add s1 (Fq2.mulByNonResidue s4)
  let r2 := Fq2.sub (Fq2.sub (Fq2.add (Fq2.add s1 s2) s3) s0) s4
  ⟨r0, r1, r2⟩

/-- Sparse multiplication by `(b0 + b1·v + 0·v²)` in `Fq6` (5 `Fq2` muls). -/
def mulBy01 (a : Fq6) (b0 b1 : Fq2) : Fq6 :=
  let aa := Fq2.mul a.c0 b0
  let bb := Fq2.mul a.c1 b1
  let r0 := Fq2.add aa (Fq2.mulByNonResidue (Fq2.mul a.c2 b1))
  let r1 := Fq2.sub (Fq2.sub (Fq2.mul (Fq2.add a.c0 a.c1) (Fq2.add b0 b1)) aa) bb
  let r2 := Fq2.add (Fq2.mul a.c2 b0) bb
  ⟨r0, r1, r2⟩

/-- Sparse multiplication by `(0 + b1·v + 0·v²)` in `Fq6` (3 `Fq2` muls). -/
def mulBy1 (a : Fq6) (b1 : Fq2) : Fq6 :=
  ⟨Fq2.mulByNonResidue (Fq2.mul a.c2 b1), Fq2.mul a.c0 b1, Fq2.mul a.c1 b1⟩

/-- Field inversion in `Fq6 = Fq2[v] / (v³ - ξ)` via cubic norm into `Fq2` (`inv 0 = 0`). -/
def inv (a : Fq6) : Fq6 :=
  let t0 := Fq2.sub (Fq2.sqr a.c0) (Fq2.mulByNonResidue (Fq2.mul a.c1 a.c2))
  let t1 := Fq2.sub (Fq2.mulByNonResidue (Fq2.sqr a.c2)) (Fq2.mul a.c0 a.c1)
  let t2 := Fq2.sub (Fq2.sqr a.c1) (Fq2.mul a.c0 a.c2)
  let norm := Fq2.add (Fq2.mul a.c0 t0)
    (Fq2.mulByNonResidue (Fq2.add (Fq2.mul a.c2 t1) (Fq2.mul a.c1 t2)))
  let normInv := Fq2.inv norm
  ⟨Fq2.mul t0 normInv, Fq2.mul t1 normInv, Fq2.mul t2 normInv⟩

end Fq6

/-! ## Quadratic Extension `Fq12 = Fq6[w] / (w² - v)` (Pairing Target Group `G_T`) -/

/-- Element `c0 + c1·w` of `Fq12 = Fq6[w] / (w² - v)` (4,608-bit pairing target field). -/
structure Fq12 where
  c0 : Fq6
  c1 : Fq6
  deriving Repr, DecidableEq, BEq

namespace Fq12

/-- Both `Fq6` coordinates reduced modulo `Fq.p`. -/
def Canonical (a : Fq12) : Prop :=
  Fq6.Canonical a.c0 ∧ Fq6.Canonical a.c1

def zero : Fq12 := ⟨Fq6.zero, Fq6.zero⟩
def one : Fq12 := ⟨Fq6.one, Fq6.zero⟩

@[inline] def add (a b : Fq12) : Fq12 := ⟨Fq6.add a.c0 b.c0, Fq6.add a.c1 b.c1⟩
@[inline] def sub (a b : Fq12) : Fq12 := ⟨Fq6.sub a.c0 b.c0, Fq6.sub a.c1 b.c1⟩
@[inline] def neg (a : Fq12) : Fq12 := ⟨Fq6.neg a.c0, Fq6.neg a.c1⟩

/-- Conjugation `c0 - c1·w` (`Frobenius^{p^6}`, unitary inverse on the cyclotomic subgroup). -/
@[inline] def conj (a : Fq12) : Fq12 := ⟨a.c0, Fq6.neg a.c1⟩

/-- Karatsuba 3-`Fq6`-multiply multiplication in `Fq12 = Fq6[w] / (w² - v)`. -/
def mul (a b : Fq12) : Fq12 :=
  let v0 := Fq6.mul a.c0 b.c0
  let v1 := Fq6.mul a.c1 b.c1
  let r0 := Fq6.add v0 (Fq6.mulByV v1)
  let r1 := Fq6.sub (Fq6.sub (Fq6.mul (Fq6.add a.c0 a.c1) (Fq6.add b.c0 b.c1)) v0) v1
  ⟨r0, r1⟩

/-- Complex 2-`Fq6`-multiply squaring in `Fq12 = Fq6[w] / (w² - v)`. -/
def sqr (a : Fq12) : Fq12 :=
  let ab := Fq6.mul a.c0 a.c1
  let r0 := Fq6.sub
    (Fq6.mul (Fq6.add a.c0 a.c1) (Fq6.add a.c0 (Fq6.mulByV a.c1)))
    (Fq6.add ab (Fq6.mulByV ab))
  let r1 := Fq6.add ab ab
  ⟨r0, r1⟩

/-- Sparse BLS12-381 Miller-loop line-function multiplication by `(c0 + c1·v) + (c4·v)·w`
(13 `Fq2` multiplies instead of 18). -/
def mulBy014 (a : Fq12) (c0 c1 c4 : Fq2) : Fq12 :=
  let aa := Fq6.mulBy01 a.c0 c0 c1
  let bb := Fq6.mulBy1 a.c1 c4
  let r0 := Fq6.add aa (Fq6.mulByV bb)
  let o := Fq2.add c1 c4
  let r1 := Fq6.sub (Fq6.sub (Fq6.mulBy01 (Fq6.add a.c0 a.c1) c0 o) aa) bb
  ⟨r0, r1⟩

/-- Field inversion in `Fq12 = Fq6[w] / (w² - v)` via quadratic norm into `Fq6` (`inv 0 = 0`). -/
def inv (a : Fq12) : Fq12 :=
  let t := Fq6.sub (Fq6.sqr a.c0) (Fq6.mulByV (Fq6.sqr a.c1))
  let tInv := Fq6.inv t
  ⟨Fq6.mul a.c0 tInv, Fq6.mul (Fq6.neg a.c1) tInv⟩

end Fq12

end IxMP.Field.Bls12381
