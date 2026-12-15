import IxMP.Fixed.Sqr384
import IxMP.Fixed.ProofSqr384
import IxMP.Field.Bls12381Fq

/-!
# Edge-case KATs and axiom fences for 384-bit squaring and BLS12-381 `Fq` / `Fq2`
(`IxCCTests.IxMP.Bls12381FqTests`)
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.Bls12381FqTests

open IxMP.Fixed
open IxMP.Field.Bls12381

/-! ## Dedicated 21-multiply `U384.sqr` vs 36-multiply `U384.mul` KATs -/

private def nistP384 : U384 :=
  ⟨0x00000000ffffffff, 0xffffffff00000000, 0xfffffffffffffffe,
   0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff⟩

private def blsPMinus1 : U384 :=
  ⟨0xb9feffffffffaaaa, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624,
   0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩

private def nistPMinus1 : U384 :=
  ⟨0x00000000fffffffe, 0xffffffff00000000, 0xfffffffffffffffe,
   0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff⟩

private def edgeU384 : List U384 :=
  [U384.zero,
   U384.one,
   U384.maxVal,
   blsPMinus1,
   nistPMinus1,
   ⟨0xffffffffffffffff, 0, 0xffffffffffffffff, 0, 0xffffffffffffffff, 0⟩,
   ⟨0, 0xffffffffffffffff, 0, 0xffffffffffffffff, 0, 0xffffffffffffffff⟩,
   ⟨0x0123456789abcdef, 0xfedcba9876543210, 0xdeadbeefcafebabe,
    0x1122334455667788, 0x8877665544332211, 0x15f65ec3fa80e493⟩]

#guard edgeU384.all fun a =>
  U384.sqr a == U384.mul a a &&
  (U384.sqr a).toNat == a.toNat * a.toNat

/-! ## Constant-time 384-bit `montSqr384` vs `montMul384` KATs -/

private def oddModuli384 : List U384 :=
  [Fq.p, nistP384, U384.maxVal]

#guard oddModuli384.all fun m =>
  let n0 := montN0 m.l0
  let r2 := U384.ofNat (2 ^ 768 % m.toNat)
  let samples : List U384 :=
    [U384.zero, U384.one, U384.ofNat (m.toNat - 1), U384.ofNat (m.toNat - 2),
     U384.ofNat ((2 ^ 256 + 0x123456789abcdef0) % m.toNat),
     U384.ofNat ((2 ^ 380 + 0xdeadbeefcafebabe) % m.toNat)]
  samples.all fun a =>
    let ma := toMont384 a r2 m n0
    let sq := montSqr384 ma m n0
    sq == montMul384 ma ma m n0 &&
    (fromMont384 sq m n0).toNat == (a.toNat * a.toNat) % m.toNat

/-! ## BLS12-381 `Fq` Montgomery arithmetic KATs -/

private def fqStdSamples : List U384 :=
  [U384.zero,
   U384.one,
   U384.ofNat 2,
   blsPMinus1,
   U384.ofNat (Fq.pNat - 2),
   ⟨0x0123456789abcdef, 0xfedcba9876543210, 0xdeadbeefcafebabe,
    0x1122334455667788, 0x8877665544332211, 0x1000000000000001⟩]

#guard fqStdSamples.all fun x =>
  Fq.fromMont (Fq.toMont x) == x &&
  Fq.mul (Fq.toMont x) Fq.one == Fq.toMont x &&
  Fq.sqr (Fq.toMont x) == Fq.mul (Fq.toMont x) (Fq.toMont x) &&
  Fq.add (Fq.toMont x) (Fq.neg (Fq.toMont x)) == Fq.zero

#guard Fq.fromMont Fq.zero == U384.zero
#guard Fq.fromMont Fq.one == U384.one

/-! ## BLS12-381 `Fq2 = Fq[u] / (u² + 1)` arithmetic KATs -/

private def fq2Samples : List Fq2 :=
  let m0 := Fq.zero
  let m1 := Fq.one
  let m2 := Fq.toMont (U384.ofNat 2)
  let m3 := Fq.toMont blsPMinus1
  let m4 := Fq.toMont ⟨0x123456789abcdef0, 0x0fedcba987654321, 0xdeadbeef01020304,
                        0x5566778899aabbcc, 0x0102030405060708, 0x0f0e0d0c0b0a0908⟩
  [Fq2.zero,
   Fq2.one,
   ⟨m0, m1⟩,
   ⟨m1, m1⟩,
   ⟨m2, m3⟩,
   ⟨m3, m4⟩,
   ⟨m4, m2⟩]

-- `u² = -1` in `Fq2 = Fq[u] / (u² + 1)`
#guard Fq2.sqr ⟨Fq.zero, Fq.one⟩ == Fq2.neg Fq2.one
#guard Fq2.mul ⟨Fq.zero, Fq.one⟩ ⟨Fq.zero, Fq.one⟩ == Fq2.neg Fq2.one

-- 2-mul complex squaring equals 3-mul Karatsuba multiplication; `a * conj(a) = (norm(a), 0)`
#guard fq2Samples.all fun a =>
  Fq2.sqr a == Fq2.mul a a &&
  Fq2.mul a (Fq2.conj a) == Fq2.ofBase (Fq2.norm a) &&
  Fq2.mul a Fq2.one == a &&
  Fq2.add a (Fq2.neg a) == Fq2.zero

-- Commutativity of `Fq2.mul`
#guard fq2Samples.all fun a => fq2Samples.all fun b =>
  Fq2.mul a b == Fq2.mul b a

-- Associativity and distributivity of `Fq2.mul` over `Fq2.add`
private def fq2TripleSamples : List Fq2 := fq2Samples.take 5

#guard fq2TripleSamples.all fun a => fq2TripleSamples.all fun b => fq2TripleSamples.all fun c =>
  Fq2.mul (Fq2.mul a b) c == Fq2.mul a (Fq2.mul b c) &&
  Fq2.mul a (Fq2.add b c) == Fq2.add (Fq2.mul a b) (Fq2.mul a c)

/-! ## Axiom fences (standard axioms only, zero sorry/custom axioms) -/

/--
info: 'IxMP.Fixed.U384.toNat_sqr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxMP.Fixed.U384.toNat_sqr

/--
info: 'IxMP.Fixed.montReduce384_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxMP.Fixed.montReduce384_spec

/--
info: 'IxMP.Fixed.montSqr384_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxMP.Fixed.montSqr384_spec

/--
info: 'IxMP.Field.Bls12381.Fq.toVal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxMP.Field.Bls12381.Fq.toVal_mul

/--
info: 'IxMP.Field.Bls12381.Fq.toVal_sqr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxMP.Field.Bls12381.Fq.toVal_sqr

/--
info: 'IxMP.Field.Bls12381.Fq2.toVal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxMP.Field.Bls12381.Fq2.toVal_mul

/--
info: 'IxMP.Field.Bls12381.Fq2.toVal_sqr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IxMP.Field.Bls12381.Fq2.toVal_sqr

/--
info: 'IxMP.Field.Bls12381.Fq2.sqr_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Bls12381.Fq2.sqr_eq_mul

/--
info: 'IxMP.Field.Bls12381.Fq2.mul_conj_eq_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Field.Bls12381.Fq2.mul_conj_eq_norm

end IxCCTests.IxMP.Bls12381FqTests
