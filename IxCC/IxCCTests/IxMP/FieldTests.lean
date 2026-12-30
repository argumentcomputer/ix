import IxMP.Field.Prime
import IxMP.Field.Goldilocks
import IxMP.Field.Fp5
import IxMP.Field.Fp128
import IxMP.Field.Fp128Ext2
import IxCCTests.GuardRunner

/-!
# Certified Field Arithmetic Tests (`IxCCTests.IxMP.FieldTests`)

Compile-time `#guard` algebraic & edge-case tests across `Goldilocks`, `Fp5`, `Fp128`, and
`Fp128Ext2`, plus `#guard_msgs in #print axioms` fences for the top-level primality, soundness,
ring-law, and multiplicative-inverse theorems.
-/

set_option autoImplicit false

open IxMP.Field

set_option compiler.extract_closed false

namespace IxCCTests.IxMP.FieldTests

/-! ## Goldilocks (`𝔽_p`, `p = 2^64 - 2^32 + 1`) -/

private def u64Max : UInt64 := 0 - 1
private def glP : Nat := Goldilocks.modulus

private def glVecs : List Goldilocks :=
  [ Goldilocks.zero
  , Goldilocks.one
  , ⟨2⟩
  , ⟨7⟩
  , ⟨42⟩
  , ⟨0xFFFFFFFF⟩
  , ⟨0x123456789ABCDEF0⟩
  , ⟨0xFEDCBA9876543210⟩
  , ⟨0x8000000000000001⟩
  , ⟨Goldilocks.MOD_U64 - 1⟩
  , ⟨Goldilocks.MOD_U64⟩       -- non-canonical `p ≡ 0`
  , ⟨Goldilocks.MOD_U64 + 1⟩   -- non-canonical `p + 1 ≡ 1`
  , ⟨u64Max⟩                   -- non-canonical `2^64 - 1 ≡ 2^32 - 2`
  ]

private def _guard_1 (_ : Unit) : Bool :=
  glVecs.all fun a =>
    let can := a.canonicalize
    can.val.toNat < glP && can.val.toNat == a.val.toNat % glP

private def _guard_2 (_ : Unit) : Bool :=
  glVecs.all fun a =>
    glVecs.all fun b =>
      let addR := Goldilocks.add a b
      let subR := Goldilocks.sub a b
      let mulR := Goldilocks.mul a b
      addR.val.toNat < glP &&
      addR.val.toNat == (a.toNat + b.toNat) % glP &&
      subR.val.toNat < glP &&
      subR.val.toNat == (a.toNat + glP - b.toNat) % glP &&
      mulR.val.toNat < glP &&
      mulR.val.toNat == (a.toNat * b.toNat) % glP

private def _guard_3 (_ : Unit) : Bool :=
  glVecs.all fun a =>
    let negR := Goldilocks.neg a
    let sqrR := Goldilocks.sqr a
    let m3R := Goldilocks.mul3 a
    negR.val.toNat < glP &&
    Goldilocks.add a negR == Goldilocks.zero &&
    sqrR == Goldilocks.mul a a &&
    m3R.val.toNat < glP &&
    m3R.val.toNat == (3 * a.toNat) % glP &&
    m3R == Goldilocks.mul ⟨3⟩ a &&
    Fp5.mul3 a == m3R

private def _guard_4 (_ : Unit) : Bool :=
  let m : Goldilocks := ⟨u64Max⟩
  let p : Goldilocks := ⟨Goldilocks.MOD_U64⟩
  let z : Goldilocks := Goldilocks.zero
  let a1 := Goldilocks.add m m
  let a2 := Goldilocks.add p p
  let s1 := Goldilocks.sub m z
  let s2 := Goldilocks.sub z m
  let s3 := Goldilocks.sub z p
  let s4 := Goldilocks.sub z ⟨Goldilocks.MOD_U64 + 1⟩
  let m3 := Goldilocks.mul3 m
  a1.val.toNat < glP && a1.val.toNat == (m.toNat + m.toNat) % glP &&
  a2 == z &&
  s1.val.toNat < glP && s1.val.toNat == m.toNat &&
  s2.val.toNat < glP && s2.val.toNat == (glP - m.toNat) % glP &&
  s3 == z &&
  s4.val.toNat == glP - 1 &&
  m3.val.toNat < glP && m3.val.toNat == (3 * m.toNat) % glP

private def _guard_5 (_ : Unit) : Bool :=
  Goldilocks.inv Goldilocks.zero == Goldilocks.zero

private def _guard_6 (_ : Unit) : Bool :=
  glVecs.all fun a =>
    if a.toNat == 0 then
      Goldilocks.inv a == Goldilocks.zero
    else
      let invA := Goldilocks.inv a
      invA.val.toNat < glP &&
      Goldilocks.mul a invA == Goldilocks.one &&
      Goldilocks.mul invA a == Goldilocks.one

private def _guard_7 (_ : Unit) : Bool :=
  Goldilocks.pow ⟨7⟩ (glP - 1) == Goldilocks.one
private def _guard_8 (_ : Unit) : Bool :=
  Goldilocks.pow ⟨7⟩ ((glP - 1) / 2) == ⟨Goldilocks.MOD_U64 - 1⟩
private def _guard_9 (_ : Unit) : Bool :=
  Goldilocks.pow ⟨3⟩ ((glP - 1) / 5) == Fp5.W1

private def red128Pairs : List (UInt64 × UInt64) :=
  [ (0, 0)
  , (u64Max, 0)
  , (0, u64Max)
  , (u64Max, u64Max)
  , (Goldilocks.MOD_U64, Goldilocks.MOD_U64)
  , (Goldilocks.MOD_U64 - 1, Goldilocks.MOD_U64 - 1)
  , (0xDEADBEEFCAFEBABE, 0x0123456789ABCDEF)
  ]

private def _guard_10 (_ : Unit) : Bool :=
  red128Pairs.all fun (lo, hi) =>
    let r := Goldilocks.reduce128 lo hi
    r.val.toNat < glP &&
    r.val.toNat == (lo.toNat + hi.toNat * 2 ^ 64) % glP

private def maxOv160 : UInt64 := 0xFFFFFFFE

private def red160Triples : List (UInt64 × UInt64 × UInt64) :=
  [ (0, 0, 0)
  , (u64Max, u64Max, 0)
  , (0, 0, 1)
  , (0, u64Max, 1)
  , (0, 0, 12)
  , (u64Max, u64Max, 12)
  , (0, 0, maxOv160)
  , (0, u64Max, maxOv160)
  , (u64Max, u64Max, maxOv160)
  , (1, 0xFFFFFFFF00000000, maxOv160)
  , (Goldilocks.MOD_U64 - 1, 0x00000000FFFFFFFF, maxOv160)
  , (Goldilocks.MOD_U64, Goldilocks.MOD_U64, 0x80000000)
  , (0xDEADBEEFCAFEBABE, 0x0123456789ABCDEF, 0x76543210)
  ]

private def _guard_11 (_ : Unit) : Bool :=
  red160Triples.all fun (lo, hi, ov) =>
    let r := Goldilocks.reduce160 lo hi ov
    r.val.toNat < glP &&
    r.val.toNat == (lo.toNat + hi.toNat * 2 ^ 64 + ov.toNat * 2 ^ 128) % glP

/-! ## `Fp5` (`𝔽_p[X] / (X^5 - 3)`) -/

private def fp5X : Fp5 := ⟨⟨0⟩, ⟨1⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩⟩
private def fp5PMinus1 : Goldilocks := ⟨Goldilocks.MOD_U64 - 1⟩

private def fp5Vecs : List Fp5 :=
  [ Fp5.zero
  , Fp5.one
  , fp5X
  , ⟨⟨0⟩, ⟨0⟩, ⟨1⟩, ⟨0⟩, ⟨0⟩⟩
  , ⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨1⟩⟩
  , ⟨⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩⟩
  , ⟨⟨7⟩, ⟨11⟩, ⟨13⟩, ⟨17⟩, ⟨19⟩⟩
  , ⟨fp5PMinus1, fp5PMinus1, fp5PMinus1, fp5PMinus1, fp5PMinus1⟩
  , ⟨⟨u64Max⟩, ⟨Goldilocks.MOD_U64⟩, fp5PMinus1, ⟨0⟩, ⟨1⟩⟩
  , ⟨⟨0x123456789ABCDEF0⟩, ⟨0x0FEDCBA987654321⟩, ⟨0x8000000000000001⟩, ⟨0xCAFEBABE⟩, ⟨0xDEADBEEF⟩⟩
  ]

private def _guard_12 (_ : Unit) : Bool :=
  Fp5.pow fp5X 5 == Fp5.ofBase ⟨3⟩
private def _guard_13 (_ : Unit) : Bool :=
  Fp5.frobenius fp5X == Fp5.mulBase Fp5.W1 fp5X
private def _guard_14 (_ : Unit) : Bool :=
  Goldilocks.pow Fp5.W1 5 == Goldilocks.one
private def _guard_15 (_ : Unit) : Bool :=
  Fp5.inv Fp5.zero == Fp5.zero

private def _guard_16 (_ : Unit) : Bool :=
  fp5Vecs.all fun a =>
    Fp5.sqr a == Fp5.mul a a &&
    Fp5.add a (Fp5.neg a) == Fp5.zero &&
    Fp5.frobenius2 a == Fp5.frobenius (Fp5.frobenius a) &&
    Fp5.frobenius (Fp5.frobenius (Fp5.frobenius (Fp5.frobenius (Fp5.frobenius a)))) ==
      Fp5.canonicalize a &&
    Fp5.mul a (Fp5.frobeniusChain a) == Fp5.ofBase (Fp5.norm a)

private def _guard_17 (_ : Unit) : Bool :=
  fp5Vecs.all fun a =>
    let isZero := a.c0.toNat == 0 && a.c1.toNat == 0 && a.c2.toNat == 0 &&
                  a.c3.toNat == 0 && a.c4.toNat == 0
    if isZero then
      Fp5.inv a == Fp5.zero
    else
      let invA := Fp5.inv a
      Fp5.mul a invA == Fp5.one && Fp5.mul invA a == Fp5.one

private def _guard_18 (_ : Unit) : Bool :=
  fp5Vecs.all fun a =>
    fp5Vecs.all fun b =>
      Fp5.mul a b == Fp5.mul b a &&
      Fp5.frobenius (Fp5.add a b) == Fp5.add (Fp5.frobenius a) (Fp5.frobenius b) &&
      Fp5.frobenius (Fp5.mul a b) == Fp5.mul (Fp5.frobenius a) (Fp5.frobenius b) &&
      Fp5.norm (Fp5.mul a b) == Goldilocks.mul (Fp5.norm a) (Fp5.norm b)

private def fp5A : Fp5 := ⟨⟨0x123456789ABCDEF0⟩, ⟨0x0FEDCBA987654321⟩, ⟨7⟩, ⟨u64Max⟩, ⟨42⟩⟩
private def fp5B : Fp5 := ⟨fp5PMinus1, ⟨3⟩, ⟨0x8000000000000001⟩, ⟨0⟩, ⟨Goldilocks.MOD_U64⟩⟩
private def fp5C : Fp5 := ⟨⟨19⟩, ⟨23⟩, ⟨29⟩, ⟨31⟩, ⟨37⟩⟩

private def _guard_19 (_ : Unit) : Bool :=
  Fp5.mul (Fp5.mul fp5A fp5B) fp5C == Fp5.mul fp5A (Fp5.mul fp5B fp5C)
private def _guard_20 (_ : Unit) : Bool :=
  Fp5.mul fp5A (Fp5.add fp5B fp5C) == Fp5.add (Fp5.mul fp5A fp5B) (Fp5.mul fp5A fp5C)

/-! ## `Fp128` (`𝔽_q`, `q = 2^128 - 1780711455`) -/

private def fp128Q : Nat := Fp128.modulus
private def fp128QMinus1 : Fp128 := ⟨Fp128.Q_LO - 1, Fp128.Q_HI⟩

private def fp128Vecs : List Fp128 :=
  [ Fp128.zero
  , Fp128.one
  , ⟨7, 0⟩
  , ⟨u64Max, 0⟩
  , ⟨0, 1⟩
  , ⟨0x123456789ABCDEF0, 0x0FEDCBA987654321⟩
  , ⟨0xDEADBEEFCAFEBABE, 0x8000000000000001⟩
  , fp128QMinus1
  , ⟨Fp128.Q_LO, Fp128.Q_HI⟩        -- non-canonical `q ≡ 0`
  , ⟨Fp128.Q_LO + 1, Fp128.Q_HI⟩    -- non-canonical `q + 1 ≡ 1`
  , ⟨u64Max, u64Max⟩                -- non-canonical `2^128 - 1 ≡ C - 1`
  ]

private def _guard_21 (_ : Unit) : Bool :=
  fp128Vecs.all fun a =>
    let can := a.canonicalize
    can.rawNat < fp128Q && can.rawNat == a.rawNat % fp128Q

private def _guard_22 (_ : Unit) : Bool :=
  fp128Vecs.all fun a =>
    fp128Vecs.all fun b =>
      let addR := Fp128.add a b
      let subR := Fp128.sub a b
      let mulR := Fp128.mul a b
      addR.rawNat < fp128Q &&
      addR.rawNat == (a.toNat + b.toNat) % fp128Q &&
      subR.rawNat < fp128Q &&
      subR.rawNat == (a.toNat + fp128Q - b.toNat) % fp128Q &&
      mulR.rawNat < fp128Q &&
      mulR.rawNat == (a.toNat * b.toNat) % fp128Q

private def _guard_23 (_ : Unit) : Bool :=
  fp128Vecs.all fun a =>
    let negR := Fp128.neg a
    let sqrR := Fp128.sqr a
    let m7R := Fp128.mul7 a
    negR.rawNat < fp128Q &&
    Fp128.add a negR == Fp128.zero &&
    sqrR.rawNat < fp128Q &&
    sqrR.rawNat == (a.toNat * a.toNat) % fp128Q &&
    sqrR == Fp128.mul a a &&
    m7R.rawNat < fp128Q &&
    m7R.rawNat == (7 * a.toNat) % fp128Q &&
    m7R == Fp128.mul ⟨7, 0⟩ a

private def _guard_24 (_ : Unit) : Bool :=
  let m : Fp128 := ⟨u64Max, u64Max⟩
  let a2 := Fp128.add m m
  let m7 := Fp128.mul7 m
  let sq := Fp128.sqr m
  a2.rawNat < fp128Q && a2.rawNat == (m.toNat + m.toNat) % fp128Q &&
  m7.rawNat < fp128Q && m7.rawNat == (7 * m.toNat) % fp128Q &&
  sq.rawNat < fp128Q && sq.rawNat == (m.toNat * m.toNat) % fp128Q

private def _guard_25 (_ : Unit) : Bool :=
  Fp128.inv Fp128.zero == Fp128.zero

private def _guard_26 (_ : Unit) : Bool :=
  fp128Vecs.all fun a =>
    if a.toNat == 0 then
      Fp128.inv a == Fp128.zero
    else
      let invA := Fp128.inv a
      invA.rawNat < fp128Q &&
      Fp128.mul a invA == Fp128.one &&
      Fp128.mul invA a == Fp128.one

private def _guard_27 (_ : Unit) : Bool :=
  Fp128.pow ⟨7, 0⟩ ((fp128Q - 1) / 2) == fp128QMinus1

private def red256Tuples : List (UInt64 × UInt64 × UInt64 × UInt64) :=
  [ (0, 0, 0, 0)
  , (u64Max, u64Max, u64Max, u64Max)
  , (0, 0, 1, 0)
  , (0, 0, 0, 1)
  , (Fp128.Q_LO, Fp128.Q_HI, Fp128.Q_LO, Fp128.Q_HI)
  , (0x1111111111111111, 0x2222222222222222, 0x3333333333333333, 0x4444444444444444)
  ]

private def _guard_28 (_ : Unit) : Bool :=
  red256Tuples.all fun (r0, r1, r2, r3) =>
    let r := Fp128.reduce256 r0 r1 r2 r3
    let full := r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192
    r.rawNat < fp128Q && r.rawNat == full % fp128Q

/-! ## `Fp128Ext2` (`𝔽_q[u] / (u^2 - 7)`) -/

private def ext2U : Fp128Ext2 := ⟨Fp128.zero, Fp128.one⟩

private def ext2Vecs : List Fp128Ext2 :=
  [ Fp128Ext2.zero
  , Fp128Ext2.one
  , ext2U
  , ⟨Fp128.one, Fp128.one⟩
  , ⟨Fp128.zero, fp128QMinus1⟩
  , ⟨fp128QMinus1, fp128QMinus1⟩
  , ⟨⟨u64Max, u64Max⟩, ⟨Fp128.Q_LO, Fp128.Q_HI⟩⟩
  , ⟨⟨0x123456789ABCDEF0, 0x0FEDCBA987654321⟩, ⟨0xDEADBEEFCAFEBABE, 0x8000000000000001⟩⟩
  ]

private def _guard_29 (_ : Unit) : Bool :=
  Fp128Ext2.sqr ext2U == Fp128Ext2.ofBase ⟨7, 0⟩
private def _guard_30 (_ : Unit) : Bool :=
  Fp128Ext2.inv Fp128Ext2.zero == Fp128Ext2.zero

private def _guard_31 (_ : Unit) : Bool :=
  ext2Vecs.all fun a =>
    let sq := Fp128Ext2.sqr a
    sq.c0.rawNat < fp128Q &&
    sq.c1.rawNat < fp128Q &&
    sq.c0.rawNat == (a.c0.toNat * a.c0.toNat + 7 * (a.c1.toNat * a.c1.toNat)) % fp128Q &&
    sq.c1.rawNat == (2 * (a.c0.toNat * a.c1.toNat)) % fp128Q &&
    sq == Fp128Ext2.mul a a &&
    Fp128Ext2.add a (Fp128Ext2.neg a) == Fp128Ext2.zero &&
    Fp128Ext2.conj (Fp128Ext2.conj a) == Fp128Ext2.canonicalize a &&
    Fp128Ext2.mul a (Fp128Ext2.conj a) == Fp128Ext2.ofBase (Fp128Ext2.norm a) &&
    Fp128Ext2.pow a 3 == Fp128Ext2.mul a sq

private def _guard_32 (_ : Unit) : Bool :=
  let m : Fp128Ext2 := ⟨⟨u64Max, u64Max⟩, ⟨u64Max, u64Max⟩⟩
  let sq := Fp128Ext2.sqr m
  sq.c0.rawNat < fp128Q && sq.c1.rawNat < fp128Q && sq == Fp128Ext2.mul m m

private def _guard_33 (_ : Unit) : Bool :=
  ext2Vecs.all fun a =>
    if a.c0.toNat == 0 && a.c1.toNat == 0 then
      Fp128Ext2.inv a == Fp128Ext2.zero
    else
      let invA := Fp128Ext2.inv a
      Fp128Ext2.mul a invA == Fp128Ext2.one && Fp128Ext2.mul invA a == Fp128Ext2.one

private def _guard_34 (_ : Unit) : Bool :=
  ext2Vecs.all fun a =>
    ext2Vecs.all fun b =>
      Fp128Ext2.mul a b == Fp128Ext2.mul b a &&
      Fp128Ext2.conj (Fp128Ext2.add a b) == Fp128Ext2.add (Fp128Ext2.conj a) (Fp128Ext2.conj b) &&
      Fp128Ext2.conj (Fp128Ext2.mul a b) == Fp128Ext2.mul (Fp128Ext2.conj a) (Fp128Ext2.conj b) &&
      Fp128Ext2.norm (Fp128Ext2.mul a b) == Fp128.mul (Fp128Ext2.norm a) (Fp128Ext2.norm b)

private def ext2A : Fp128Ext2 :=
  ⟨⟨0x123456789ABCDEF0, 0x0FEDCBA987654321⟩, ⟨0xCAFEBABE, 0xDEADBEEF⟩⟩
private def ext2B : Fp128Ext2 :=
  ⟨fp128QMinus1, ⟨u64Max, u64Max⟩⟩
private def ext2C : Fp128Ext2 :=
  ⟨⟨7, 11⟩, ⟨13, 17⟩⟩

private def _guard_35 (_ : Unit) : Bool :=
  Fp128Ext2.mul (Fp128Ext2.mul ext2A ext2B) ext2C ==
         Fp128Ext2.mul ext2A (Fp128Ext2.mul ext2B ext2C)
private def _guard_36 (_ : Unit) : Bool :=
  Fp128Ext2.mul ext2A (Fp128Ext2.add ext2B ext2C) ==
         Fp128Ext2.add (Fp128Ext2.mul ext2A ext2B) (Fp128Ext2.mul ext2A ext2C)

/-! ## Axiom Fences -/

/-- info: 'IxMP.Field.Goldilocks.goldilocks_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Field.Goldilocks.goldilocks_prime

/-- info: 'IxMP.Field.Goldilocks.mul_inv_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Field.Goldilocks.mul_inv_cancel

/-- info: 'IxMP.Field.Fp5.mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Field.Fp5.mul_assoc

/-- info: 'IxMP.Field.Fp5.frobenius_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Field.Fp5.frobenius_mul

/-- info: 'IxMP.Field.Fp5.mul_inv_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Field.Fp5.mul_inv_cancel

/-- info: 'IxMP.Field.Fp128.fp128_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Field.Fp128.fp128_prime

/--
info: 'IxMP.Field.Fp128.mul_inv_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp128.mul_inv_cancel

/-- info: 'IxMP.Field.Fp128Ext2.mul_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Field.Fp128Ext2.mul_assoc

/--
info: 'IxMP.Field.Fp128Ext2.mul_inv_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms IxMP.Field.Fp128Ext2.mul_inv_cancel


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "IxMP.FieldTests"
  r.check "L42" (_guard_1 ())
  r.check "L46" (_guard_2 ())
  r.check "L58" (_guard_3 ())
  r.check "L70" (_guard_4 ())
  r.check "L89" (_guard_5 ())
  r.check "L91" (_guard_6 ())
  r.check "L100" (_guard_7 ())
  r.check "L101" (_guard_8 ())
  r.check "L102" (_guard_9 ())
  r.check "L114" (_guard_10 ())
  r.check "L137" (_guard_11 ())
  r.check "L160" (_guard_12 ())
  r.check "L161" (_guard_13 ())
  r.check "L162" (_guard_14 ())
  r.check "L163" (_guard_15 ())
  r.check "L165" (_guard_16 ())
  r.check "L173" (_guard_17 ())
  r.check "L182" (_guard_18 ())
  r.check "L193" (_guard_19 ())
  r.check "L194" (_guard_20 ())
  r.check "L215" (_guard_21 ())
  r.check "L219" (_guard_22 ())
  r.check "L231" (_guard_23 ())
  r.check "L244" (_guard_24 ())
  r.check "L253" (_guard_25 ())
  r.check "L255" (_guard_26 ())
  r.check "L264" (_guard_27 ())
  r.check "L275" (_guard_28 ())
  r.check "L295" (_guard_29 ())
  r.check "L296" (_guard_30 ())
  r.check "L298" (_guard_31 ())
  r.check "L310" (_guard_32 ())
  r.check "L315" (_guard_33 ())
  r.check "L322" (_guard_34 ())
  r.check "L336" (_guard_35 ())
  r.check "L338" (_guard_36 ())
  r.finish

end IxCCTests.IxMP.FieldTests
