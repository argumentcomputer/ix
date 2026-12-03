import Aiur.Library.Field.BLS12381.Fq

/-! Deterministic fixed-anchor preparation over the BLS12-381 base field.
The exporter checks compressed anchors, curve/subgroup membership and every
prepared coefficient before embedding a line table in a compiler artifact.
The table follows arkworks' `G2Prepared` for the M-type sextic twist
`y^2 = x^3 + 4(1 + u)` over `Fq2 = Fq[u]/(u^2 + 1)`. -/
namespace Aiur.Library.Field.BLS12381.Pairing.Preparation

private def p : Nat := Fq.modulus

structure C where
  re : Nat
  im : Nat
  deriving DecidableEq, Repr

private def c (re im : Nat) : C := ⟨re % p, im % p⟩
private def zero : C := c 0 0
private def one : C := c 1 0
private def add (a b : C) : C := c (a.re + b.re) (a.im + b.im)
private def sub (a b : C) : C := c (a.re + p - b.re) (a.im + p - b.im)
private def neg (a : C) : C := sub zero a
private def mul (a b : C) : C :=
  c ((a.re * b.re) % p + p - (a.im * b.im) % p) (a.re * b.im + a.im * b.re)
private def scale (n : Nat) (a : C) : C := c (n * a.re) (n * a.im)
private def sq (a : C) : C := mul a a

structure Affine where
  x : C
  y : C
  deriving Repr

private structure Hom where
  x : C
  y : C
  z : C

private def b : C := c 4 4

/-- `|x|` for the BLS12-381 parameter `x = -0xd201000000010000`. -/
private def loopParameter : Nat := 0xd201000000010000

/-- Prime order of G1, G2 and GT: `x^4 - x^2 + 1`. -/
private def order : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

private theorem order_eq : order = loopParameter^4 - loopParameter^2 + 1 := by decide

private def hom (a : Affine) : Hom := ⟨a.x, a.y, one⟩
private def infinity : Hom := ⟨zero, one, zero⟩

/-- Homogeneous doubling with its M-twist line `(i, 3j, -h)`. -/
private def doubleStep (r : Hom) : Hom × List C :=
  let a := scale ((p+1)/2) (mul r.x r.y)
  let bb := sq r.y
  let cc := sq r.z
  let e := mul b (scale 3 cc)
  let f := scale 3 e
  let g := scale ((p+1)/2) (add bb f)
  let h := sub (sq (add r.y r.z)) (add bb cc)
  let i := sub e bb
  let j := sq r.x
  (⟨mul a (sub bb f), sub (sq g) (scale 3 (sq e)), mul bb h⟩,
    [i, scale 3 j, neg h])

/-- Mixed homogeneous addition with its M-twist line `(j, -theta, lambda)`. -/
private def addStep (r : Hom) (q : Affine) : Hom × List C :=
  let theta := sub r.y (mul q.y r.z)
  let lambda := sub r.x (mul q.x r.z)
  let cc := sq theta
  let d := sq lambda
  let e := mul lambda d
  let f := mul r.z cc
  let g := mul r.x d
  let h := sub (add e f) (scale 2 g)
  let j := sub (mul theta q.x) (mul lambda q.y)
  (⟨mul lambda h, sub (mul theta (sub g h)) (mul e r.y), mul r.z e⟩,
    [j, neg theta, lambda])

private def completeAdd (r : Hom) (q : Affine) : Hom :=
  if r.z = zero then hom q
  else if r.x = mul q.x r.z then
    if r.y = mul q.y r.z then (doubleStep r).1 else infinity
  else (addStep r q).1

private def scalarMul (n : Nat) (q : Affine) : Hom := Id.run do
  let mut r := infinity
  for bit in (List.range (n.log2 + 1)).reverse do
    r := if r.z = zero then infinity else (doubleStep r).1
    if n.testBit bit then r := completeAdd r q
  return r

private def inSubgroup (q : Affine) : Bool := (scalarMul order q).z = zero

private def big (n : Nat) : List Nat := (List.range 48).reverse.map fun i => (n / 256^i) % 256

/-- Zcash/arkworks compressed G2 encoding: big-endian `x.c1 || x.c0`, with
byte 0 carrying `0x80` (compressed) and `0x20` when `y` is the larger of
`{y, -y}` ordered by `c1` and then `c0`. Affine anchors are never infinity. -/
def compressed (q : Affine) : List Nat :=
  let other := neg q.y
  let sign := q.y.im > other.im || (q.y.im == other.im && q.y.re > other.re)
  (big q.x.im).modify 0 (· + 128 + if sign then 32 else 0) ++ big q.x.re

def readAnchor (coordinates : List Nat) : Except String Affine := do
  let [x0,x1,y0,y1] := coordinates | throw "G2 anchor requires four Fq coordinates"
  unless coordinates.all (· < p) do throw "noncanonical G2 anchor coordinate"
  let q : Affine := ⟨c x0 x1, c y0 y1⟩
  unless sq q.y = add (mul (sq q.x) q.x) b do throw "G2 anchor is not on curve"
  unless inSubgroup q do throw "G2 anchor is not in the prime-order subgroup"
  return q

/-- One line per doubling and per set bit of `|x|` below its leading bit.
Every doubling except the first squares the accumulator first. The sign of `x`
is applied after the loop, so no line depends on it. -/
private def prepare (q : Affine) : List (Bool × List C) := Id.run do
  let mut r := hom q
  let mut lines := #[]
  for (bit,index) in ((List.range loopParameter.log2).reverse.map loopParameter.testBit).zipIdx do
    let (next,line) := doubleStep r
    r := next
    lines := lines.push (index != 0,line)
    if bit then
      let (next,line) := addStep r q
      r := next
      lines := lines.push (false,line)
  return lines.toList

private def limbs (n : Nat) : List Nat := (List.range 5).map fun i => n / (2^80)^i % 2^80
private def flatten (values : List C) : List Nat := values.flatMap fun value => limbs value.re ++ limbs value.im

def lines (coordinates : List (List Nat)) (anchors : List Nat) : Except String (List (List Nat)) := do
  let [a,b] := coordinates | throw "exactly two G2 anchors are required"
  let a ← readAnchor a
  let b ← readAnchor b
  unless compressed a ++ compressed b == anchors do throw "G2 coordinates differ from compressed anchors"
  let paired := (prepare a).zip (prepare b)
  return paired.map fun ((square,a),(_,b)) =>
    [if square then 1 else 0,1,1] ++ flatten a ++ flatten b

def validate (coordinates : List (List Nat)) (anchors : List Nat)
    (candidate : List (List Nat)) : Except String Unit := do
  let expected ← lines coordinates anchors
  unless candidate == expected do throw "prepared pairing lines differ from the authenticated anchors"

end Aiur.Library.Field.BLS12381.Pairing.Preparation
