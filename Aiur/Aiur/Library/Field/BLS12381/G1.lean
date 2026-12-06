import Aiur.Library.Field.BLS12381.FqRelation
import Aiur.Library.List

/-! Complete affine BLS12-381 G1 operations over canonical Fq coordinates.
Unlike BN254, BLS12-381 G1 has non-trivial cofactor `h1 = (u + 1)^2 / 3`, so
`from_raw` and `from_bytes` enforce BOTH the curve equation `y^2 = x^3 + 4`
AND the mandatory prime-order G1 subgroup check `[u^2] P = -φ(P)` (via
`assert_subgroup`) using the GLV endomorphism `φ(x, y) = (β·x, y)` and seed
`u = 0xd201000000010000`.

For deferred-subgroup KZG verifiers, `from_raw_on_curve` and
`from_bytes_on_curve` validate canonical coordinates and on-curve membership
in `E(Fq)` without running `assert_subgroup`: because `#E(Fq) = h1 · r` with
`gcd(h1, r) = 1`, `E(Fq) ≅ G1 ⊕ E[h1]`, affine chord/tangent operations
(`add`, `double`, `neg`) are exact on all of `E(Fq)`, and the projection
`π_G1 : E(Fq) → G1` is a group homomorphism, so callers may deserialize
commitments and opening witnesses on `E(Fq)` and enforce `assert_subgroup`
once on the reduced deferred pairing operands (or deduce it by subgroup
closure from a `G1` check of a folded accumulator).

The `decode` hint yields a candidate for honest inputs only; on-curve
membership, canonicality and the encoding are enforced here, independently of
how strictly the hint provider validates its input.

Infinity has the unique internal encoding `(0, 0, 1)`. Scalars are decomposed
canonically below Fr (255 bits) before binary multiplication. Compressed points
use arkworks/Zcash 48-byte big-endian format with flags in byte 0:
bit 7 (`0x80`) = compressed, bit 6 (`0x40`) = infinity, bit 5 (`0x20`) =
lexicographically largest `y` (`y > (q - 1) / 2`). -/
namespace Aiur.Library.Field.BLS12381.G1
open Aiur

theorem scalar_limb_bound : 2^80 < BLS12381.modulus := by decide
theorem scalar_width_bound : BLS12381.modulus < 2^255 := by decide

theorem scalar_minus_one_limbs :
    0x5bfeffffffff00000000 + 0x09a1d80553bda402fffe * Fq.radix +
    0xa753299d7d483339d808 * Fq.radix^2 + 0x73ed * Fq.radix^3 = BLS12381.modulus - 1 := by decide

theorem half_modulus_limbs :
    2 * (0xffffdcff7fffffffd555 + 0x7b587b120f55ffff58a9 * Fq.radix +
      0xa5c279c2895fb3986950 * Fq.radix^2 + 0x258dd3db21a5d66bb23b * Fq.radix^3 +
      0x0d0088f51cbff34d * Fq.radix^4) + 1 = Fq.modulus := by decide

theorem seed_horner :
    ((((((1 * 2 + 1) * 2^2 + 1) * 2^3 + 1) * 2^9 + 1) * 2^32 + 1) * 2^16) =
    0xd201000000010000 := by decide

def dependencies : Modules.Program Nat :=
  FqRelation.dependencies.append FqRelation.declarations |>.append Library.List.declarations

def declarations : Modules.Program Nat := aiur_library% dependencies ⟦
module BLS12381G1 {
  type Fq = BLS12381Fq::Fq;
  opaque type Point = (Fq, Fq, Field);
  const INFINITY: Point = (BLS12381Fq::ZERO, BLS12381Fq::ZERO, 1);

  inline fn fq_equal(a: Fq, b: Fq) -> Field {
    let x = BLS12381Fq::to_limbs(a);
    let y = BLS12381Fq::to_limbs(b);
    Fields::is_zero(x[0] - y[0]) * Fields::is_zero(x[1] - y[1])
      * Fields::is_zero(x[2] - y[2]) * Fields::is_zero(x[3] - y[3])
      * Fields::is_zero(x[4] - y[4])
  }

  inline fn bound4(raw: [Field; 4]) -> () {
    BLS12381Fq::range80(raw[0]); BLS12381Fq::range80(raw[1]); BLS12381Fq::range80(raw[2]); BLS12381Fq::range80(raw[3]); ()
  }

  inline fn coordinates(point: Point) -> (Fq, Fq, Field) { point }

  inline fn neg(point: Point) -> Point { (point.0, BLS12381Fq::neg(point.1), point.2) }

  fn double(point: Point) -> Point {
    match point.2 {
      1 => INFINITY,
      0 => match BLS12381Fq::is_zero(point.1) {
        1 => INFINITY,
        0 => {
          let (raw_slope, raw_x, raw_y) = hint::<([Field; 5], [Field; 5], [Field; 5])>("bls12_381.g1.affine_double", (BLS12381Fq::to_limbs(point.0), BLS12381Fq::to_limbs(point.1)));
          let slope = BLS12381Fq::from_limbs(raw_slope);
          let x = BLS12381Fq::from_limbs(raw_x);
          let y = BLS12381Fq::from_limbs(raw_y);
          let tangent = BLS12381FqRelation::twice(BLS12381FqRelation::product(point.1, slope));
          let numerator = BLS12381FqRelation::thrice(BLS12381FqRelation::product(point.0, point.0));
          BLS12381FqRelation::assert_zero(BLS12381FqRelation::sub(tangent, numerator));
          let x_terms = BLS12381FqRelation::add(BLS12381FqRelation::twice(BLS12381FqRelation::linear(point.0)), BLS12381FqRelation::linear(x));
          BLS12381FqRelation::assert_zero(BLS12381FqRelation::sub(BLS12381FqRelation::product(slope, slope), x_terms));
          let y_products = BLS12381FqRelation::sub(BLS12381FqRelation::product(slope, point.0), BLS12381FqRelation::product(slope, x));
          let y_terms = BLS12381FqRelation::add(BLS12381FqRelation::linear(point.1), BLS12381FqRelation::linear(y));
          BLS12381FqRelation::assert_zero(BLS12381FqRelation::sub(y_products, y_terms));
          (x, y, 0)
        },
      },
    }
  }

  fn add(a: Point, b: Point) -> Point {
    match a.2 {
      1 => b,
      0 => match b.2 {
        1 => a,
        0 => match fq_equal(a.0, b.0) {
          1 => match fq_equal(a.1, b.1) {
            1 => double(a),
            0 => {
              BLS12381FqRelation::assert_zero(BLS12381FqRelation::add(BLS12381FqRelation::linear(a.1), BLS12381FqRelation::linear(b.1)));
              INFINITY
            },
          },
          0 => {
            let (raw_slope, raw_x, raw_y) = hint::<([Field; 5], [Field; 5], [Field; 5])>("bls12_381.g1.affine_add", (BLS12381Fq::to_limbs(a.0), BLS12381Fq::to_limbs(a.1), BLS12381Fq::to_limbs(b.0), BLS12381Fq::to_limbs(b.1)));
            let slope = BLS12381Fq::from_limbs(raw_slope);
            let x = BLS12381Fq::from_limbs(raw_x);
            let y = BLS12381Fq::from_limbs(raw_y);
            let slope_xa = BLS12381FqRelation::product(slope, a.0);
            let slope_products = BLS12381FqRelation::sub(BLS12381FqRelation::product(slope, b.0), slope_xa);
            let slope_terms = BLS12381FqRelation::sub(BLS12381FqRelation::linear(a.1), BLS12381FqRelation::linear(b.1));
            BLS12381FqRelation::assert_zero(BLS12381FqRelation::add(slope_products, slope_terms));
            let x_terms = BLS12381FqRelation::add(BLS12381FqRelation::add(BLS12381FqRelation::linear(a.0), BLS12381FqRelation::linear(b.0)), BLS12381FqRelation::linear(x));
            BLS12381FqRelation::assert_zero(BLS12381FqRelation::sub(BLS12381FqRelation::product(slope, slope), x_terms));
            let y_products = BLS12381FqRelation::sub(slope_xa, BLS12381FqRelation::product(slope, x));
            let y_terms = BLS12381FqRelation::add(BLS12381FqRelation::linear(a.1), BLS12381FqRelation::linear(y));
            BLS12381FqRelation::assert_zero(BLS12381FqRelation::sub(y_products, y_terms));
            (x, y, 0)
          },
        },
      },
    }
  }

  fn double4(point: Point) -> Point {
    double(double(double(double(point))))
  }

  fn double16(point: Point) -> Point {
    double4(double4(double4(double4(point))))
  }

  fn mul_seed(point: Point) -> Point {
    let a = add(double(point), point);
    let a = add(double(double(a)), point);
    let a = add(double(double(double(a))), point);
    let a = add(double(double4(double4(a))), point);
    let a = add(double16(double16(a)), point);
    double16(a)
  }

  fn check_subgroup(point: Point) -> () {
    let x2p = mul_seed(mul_seed(point));
    assert_eq!(x2p.2, 0, "G1 subgroup infinity");
    BLS12381FqRelation::assert_zero(BLS12381FqRelation::sub(
      BLS12381FqRelation::product(BLS12381Fq::ENDO_BETA, point.0),
      BLS12381FqRelation::linear(x2p.0)));
    BLS12381FqRelation::assert_zero(BLS12381FqRelation::add(
      BLS12381FqRelation::linear(x2p.1),
      BLS12381FqRelation::linear(point.1)));
    ()
  }

  fn assert_subgroup(point: Point) -> () {
    match point.2 {
      1 => (),
      0 => check_subgroup(point),
    }
  }

  fn from_raw_on_curve(raw: [Field; 11]) -> Point {
    let x = BLS12381Fq::from_limbs([raw[0], raw[1], raw[2], raw[3], raw[4]]);
    let y = BLS12381Fq::from_limbs([raw[5], raw[6], raw[7], raw[8], raw[9]]);
    match raw[10] {
      1 => {
        assert_eq!(BLS12381Fq::is_zero(x), 1, "G1 infinity x");
        assert_eq!(BLS12381Fq::is_zero(y), 1, "G1 infinity y");
        INFINITY
      },
      0 => {
        let xx = BLS12381Fq::mul(x, x);
        let curve = BLS12381FqRelation::sub(BLS12381FqRelation::product(xx, x), BLS12381FqRelation::product(y, y));
        BLS12381FqRelation::assert_zero(BLS12381FqRelation::add(curve, BLS12381FqRelation::constant(4)));
        (x, y, 0)
      },
    }
  }

  fn from_raw(raw: [Field; 11]) -> Point {
    let point = from_raw_on_curve(raw);
    assert_subgroup(point);
    point
  }

  inline fn to_raw(point: Point) -> [Field; 11] {
    let x = BLS12381Fq::to_limbs(point.0);
    let y = BLS12381Fq::to_limbs(point.1);
    [x[0], x[1], x[2], x[3], x[4], y[0], y[1], y[2], y[3], y[4], point.2]
  }

  fn scalar_limbs(value: Field) -> [Field; 4] {
    let (raw, difference, borrow) = hint::<([Field; 4], [Field; 4], [Field; 4])>("bls12_381.g1.scalar", value);
    bound4(raw);
    bound4(difference);
    assert_eq!(borrow[0] * (borrow[0] - 1), 0, "Fr canonical borrow");
    assert_eq!(0x5bfeffffffff00000000 - raw[0] - 0 + 1208925819614629174706176 * borrow[0], difference[0], "Fr canonical subtraction");
    assert_eq!(borrow[1] * (borrow[1] - 1), 0, "Fr canonical borrow");
    assert_eq!(0x09a1d80553bda402fffe - raw[1] - borrow[0] + 1208925819614629174706176 * borrow[1], difference[1], "Fr canonical subtraction");
    assert_eq!(borrow[2] * (borrow[2] - 1), 0, "Fr canonical borrow");
    assert_eq!(0xa753299d7d483339d808 - raw[2] - borrow[1] + 1208925819614629174706176 * borrow[2], difference[2], "Fr canonical subtraction");
    assert_eq!(borrow[3] * (borrow[3] - 1), 0, "Fr canonical borrow");
    assert_eq!(0x73ed - raw[3] - borrow[2] + 1208925819614629174706176 * borrow[3], difference[3], "Fr canonical subtraction");
    assert_eq!(borrow[3], 0, "noncanonical Fr decomposition");
    assert_eq!(1 * raw[0] + 1208925819614629174706176 * raw[1] + 1461501637330902918203684832716283019655932542976 * raw[2] + 1766847064778384329583297500742918515827483896875618958121606201292619776 * raw[3], value, "Fr scalar recomposition");
    raw
  }

  fn mul_limb(point: Point, limb: Field, count: Field, accumulator: Point) -> Point {
    match count {
      0 => { assert_eq!(limb, 0, "G1 scalar bit endpoint"); accumulator },
      _ => {
        let (quotient, bit) = hint::<(Field, Field)>("bls12_381.g1.halve", limb);
        assert_eq!(bit * (bit - 1), 0, "G1 scalar bit");
        assert_eq!(2 * quotient + bit, limb, "G1 scalar bit recurrence");
        let previous = mul_limb(point, quotient, count - 1, accumulator);
        let doubled = double(previous);
        match bit { 0 => doubled, 1 => add(doubled, point) }
      },
    }
  }

  fn mul(point: Point, scalar: Field) -> Point {
    let limbs = scalar_limbs(scalar);
    let a = mul_limb(point, limbs[3], 15, INFINITY);
    let b = mul_limb(point, limbs[2], 80, a);
    let c = mul_limb(point, limbs[1], 80, b);
    mul_limb(point, limbs[0], 80, c)
  }

  fn msm(terms: Lists::List<(Point, Field)>) -> Point {
    match *terms {
      Lists::Node::Nil => INFINITY,
      Lists::Node::Cons((point, scalar), rest) => add(mul(point, scalar), msm(rest)),
    }
  }

  fn fq_bytes(value: Fq) -> [Field; 48] {
    let limbs = BLS12381Fq::to_limbs(value);
    let b0 = hint::<[Field; 10]>("bls12_381.fq.bytes80", limbs[0]);
    assert_eq!(BLS12381Fq::checked_pack80(b0), limbs[0], "G1 coordinate bytes");
    let b1 = hint::<[Field; 10]>("bls12_381.fq.bytes80", limbs[1]);
    assert_eq!(BLS12381Fq::checked_pack80(b1), limbs[1], "G1 coordinate bytes");
    let b2 = hint::<[Field; 10]>("bls12_381.fq.bytes80", limbs[2]);
    assert_eq!(BLS12381Fq::checked_pack80(b2), limbs[2], "G1 coordinate bytes");
    let b3 = hint::<[Field; 10]>("bls12_381.fq.bytes80", limbs[3]);
    assert_eq!(BLS12381Fq::checked_pack80(b3), limbs[3], "G1 coordinate bytes");
    let b4 = hint::<[Field; 10]>("bls12_381.fq.bytes80", limbs[4]);
    assert_eq!(BLS12381Fq::checked_pack80(b4), limbs[4], "G1 coordinate bytes");
    assert_eq!(b4[8], 0, "G1 unused coordinate byte");
    assert_eq!(b4[9], 0, "G1 unused coordinate byte");
    [b0[0], b0[1], b0[2], b0[3], b0[4], b0[5], b0[6], b0[7], b0[8], b0[9],
     b1[0], b1[1], b1[2], b1[3], b1[4], b1[5], b1[6], b1[7], b1[8], b1[9],
     b2[0], b2[1], b2[2], b2[3], b2[4], b2[5], b2[6], b2[7], b2[8], b2[9],
     b3[0], b3[1], b3[2], b3[3], b3[4], b3[5], b3[6], b3[7], b3[8], b3[9],
     b4[0], b4[1], b4[2], b4[3], b4[4], b4[5], b4[6], b4[7]]
  }

  fn sign(value: Fq) -> Field {
    let raw = BLS12381Fq::to_limbs(value);
    let (difference, borrow) = hint::<([Field; 5], [Field; 5])>("bls12_381.g1.sign", raw);
    BLS12381Fq::bound(difference);
    assert_eq!(borrow[0] * (borrow[0] - 1), 0, "G1 sign borrow");
    assert_eq!(0xffffdcff7fffffffd555 - raw[0] - 0 + 1208925819614629174706176 * borrow[0], difference[0], "G1 sign subtraction");
    assert_eq!(borrow[1] * (borrow[1] - 1), 0, "G1 sign borrow");
    assert_eq!(0x7b587b120f55ffff58a9 - raw[1] - borrow[0] + 1208925819614629174706176 * borrow[1], difference[1], "G1 sign subtraction");
    assert_eq!(borrow[2] * (borrow[2] - 1), 0, "G1 sign borrow");
    assert_eq!(0xa5c279c2895fb3986950 - raw[2] - borrow[1] + 1208925819614629174706176 * borrow[2], difference[2], "G1 sign subtraction");
    assert_eq!(borrow[3] * (borrow[3] - 1), 0, "G1 sign borrow");
    assert_eq!(0x258dd3db21a5d66bb23b - raw[3] - borrow[2] + 1208925819614629174706176 * borrow[3], difference[3], "G1 sign subtraction");
    assert_eq!(borrow[4] * (borrow[4] - 1), 0, "G1 sign borrow");
    assert_eq!(0x0d0088f51cbff34d - raw[4] - borrow[3] + 1208925819614629174706176 * borrow[4], difference[4], "G1 sign subtraction");
    borrow[4]
  }

  fn to_bytes(point: Point) -> [Field; 48] {
    let x = fq_bytes(point.0);
    let first = x[47] + 128 + 64 * point.2 + 32 * sign(point.1);
    BLS12381Fq::byte(first);
    [first, x[46], x[45], x[44], x[43], x[42], x[41], x[40], x[39], x[38], x[37], x[36],
     x[35], x[34], x[33], x[32], x[31], x[30], x[29], x[28], x[27], x[26], x[25], x[24],
     x[23], x[22], x[21], x[20], x[19], x[18], x[17], x[16], x[15], x[14], x[13], x[12],
     x[11], x[10], x[9], x[8], x[7], x[6], x[5], x[4], x[3], x[2], x[1], x[0]]
  }

  fn from_bytes_on_curve(raw: [Field; 48]) -> Point {
    BLS12381Fq::byte(raw[0]); BLS12381Fq::byte(raw[1]); BLS12381Fq::byte(raw[2]); BLS12381Fq::byte(raw[3]);
    BLS12381Fq::byte(raw[4]); BLS12381Fq::byte(raw[5]); BLS12381Fq::byte(raw[6]); BLS12381Fq::byte(raw[7]);
    BLS12381Fq::byte(raw[8]); BLS12381Fq::byte(raw[9]); BLS12381Fq::byte(raw[10]); BLS12381Fq::byte(raw[11]);
    BLS12381Fq::byte(raw[12]); BLS12381Fq::byte(raw[13]); BLS12381Fq::byte(raw[14]); BLS12381Fq::byte(raw[15]);
    BLS12381Fq::byte(raw[16]); BLS12381Fq::byte(raw[17]); BLS12381Fq::byte(raw[18]); BLS12381Fq::byte(raw[19]);
    BLS12381Fq::byte(raw[20]); BLS12381Fq::byte(raw[21]); BLS12381Fq::byte(raw[22]); BLS12381Fq::byte(raw[23]);
    BLS12381Fq::byte(raw[24]); BLS12381Fq::byte(raw[25]); BLS12381Fq::byte(raw[26]); BLS12381Fq::byte(raw[27]);
    BLS12381Fq::byte(raw[28]); BLS12381Fq::byte(raw[29]); BLS12381Fq::byte(raw[30]); BLS12381Fq::byte(raw[31]);
    BLS12381Fq::byte(raw[32]); BLS12381Fq::byte(raw[33]); BLS12381Fq::byte(raw[34]); BLS12381Fq::byte(raw[35]);
    BLS12381Fq::byte(raw[36]); BLS12381Fq::byte(raw[37]); BLS12381Fq::byte(raw[38]); BLS12381Fq::byte(raw[39]);
    BLS12381Fq::byte(raw[40]); BLS12381Fq::byte(raw[41]); BLS12381Fq::byte(raw[42]); BLS12381Fq::byte(raw[43]);
    BLS12381Fq::byte(raw[44]); BLS12381Fq::byte(raw[45]); BLS12381Fq::byte(raw[46]); BLS12381Fq::byte(raw[47]);
    let point = from_raw_on_curve(hint::<[Field; 11]>("bls12_381.g1.decode", raw));
    let canonical = to_bytes(point);
    assert_eq!(canonical[0], raw[0], "noncanonical G1 bytes");
    assert_eq!(canonical[1], raw[1], "noncanonical G1 bytes");
    assert_eq!(canonical[2], raw[2], "noncanonical G1 bytes");
    assert_eq!(canonical[3], raw[3], "noncanonical G1 bytes");
    assert_eq!(canonical[4], raw[4], "noncanonical G1 bytes");
    assert_eq!(canonical[5], raw[5], "noncanonical G1 bytes");
    assert_eq!(canonical[6], raw[6], "noncanonical G1 bytes");
    assert_eq!(canonical[7], raw[7], "noncanonical G1 bytes");
    assert_eq!(canonical[8], raw[8], "noncanonical G1 bytes");
    assert_eq!(canonical[9], raw[9], "noncanonical G1 bytes");
    assert_eq!(canonical[10], raw[10], "noncanonical G1 bytes");
    assert_eq!(canonical[11], raw[11], "noncanonical G1 bytes");
    assert_eq!(canonical[12], raw[12], "noncanonical G1 bytes");
    assert_eq!(canonical[13], raw[13], "noncanonical G1 bytes");
    assert_eq!(canonical[14], raw[14], "noncanonical G1 bytes");
    assert_eq!(canonical[15], raw[15], "noncanonical G1 bytes");
    assert_eq!(canonical[16], raw[16], "noncanonical G1 bytes");
    assert_eq!(canonical[17], raw[17], "noncanonical G1 bytes");
    assert_eq!(canonical[18], raw[18], "noncanonical G1 bytes");
    assert_eq!(canonical[19], raw[19], "noncanonical G1 bytes");
    assert_eq!(canonical[20], raw[20], "noncanonical G1 bytes");
    assert_eq!(canonical[21], raw[21], "noncanonical G1 bytes");
    assert_eq!(canonical[22], raw[22], "noncanonical G1 bytes");
    assert_eq!(canonical[23], raw[23], "noncanonical G1 bytes");
    assert_eq!(canonical[24], raw[24], "noncanonical G1 bytes");
    assert_eq!(canonical[25], raw[25], "noncanonical G1 bytes");
    assert_eq!(canonical[26], raw[26], "noncanonical G1 bytes");
    assert_eq!(canonical[27], raw[27], "noncanonical G1 bytes");
    assert_eq!(canonical[28], raw[28], "noncanonical G1 bytes");
    assert_eq!(canonical[29], raw[29], "noncanonical G1 bytes");
    assert_eq!(canonical[30], raw[30], "noncanonical G1 bytes");
    assert_eq!(canonical[31], raw[31], "noncanonical G1 bytes");
    assert_eq!(canonical[32], raw[32], "noncanonical G1 bytes");
    assert_eq!(canonical[33], raw[33], "noncanonical G1 bytes");
    assert_eq!(canonical[34], raw[34], "noncanonical G1 bytes");
    assert_eq!(canonical[35], raw[35], "noncanonical G1 bytes");
    assert_eq!(canonical[36], raw[36], "noncanonical G1 bytes");
    assert_eq!(canonical[37], raw[37], "noncanonical G1 bytes");
    assert_eq!(canonical[38], raw[38], "noncanonical G1 bytes");
    assert_eq!(canonical[39], raw[39], "noncanonical G1 bytes");
    assert_eq!(canonical[40], raw[40], "noncanonical G1 bytes");
    assert_eq!(canonical[41], raw[41], "noncanonical G1 bytes");
    assert_eq!(canonical[42], raw[42], "noncanonical G1 bytes");
    assert_eq!(canonical[43], raw[43], "noncanonical G1 bytes");
    assert_eq!(canonical[44], raw[44], "noncanonical G1 bytes");
    assert_eq!(canonical[45], raw[45], "noncanonical G1 bytes");
    assert_eq!(canonical[46], raw[46], "noncanonical G1 bytes");
    assert_eq!(canonical[47], raw[47], "noncanonical G1 bytes");
    point
  }

  fn from_bytes(raw: [Field; 48]) -> Point {
    let point = from_bytes_on_curve(raw);
    assert_subgroup(point);
    point
  }

  fn bytes64(value: Field) -> [Field; 8] {
    let raw = hint::<[Field; 8]>("bls12_381.g1.bytes64", value);
    BLS12381Fq::byte(raw[0]);
    BLS12381Fq::byte(raw[1]);
    BLS12381Fq::byte(raw[2]);
    BLS12381Fq::byte(raw[3]);
    BLS12381Fq::byte(raw[4]);
    BLS12381Fq::byte(raw[5]);
    BLS12381Fq::byte(raw[6]);
    BLS12381Fq::byte(raw[7]);
    assert_eq!(1 * raw[0] + 256 * raw[1] + 65536 * raw[2] + 16777216 * raw[3] + 4294967296 * raw[4] + 1099511627776 * raw[5] + 281474976710656 * raw[6] + 72057594037927936 * raw[7], value, "commitment length bytes");
    raw
  }

  inline fn prepend8(raw: [Field; 8], tail: Lists::List<Field>) -> Lists::List<Field> {
    let tail = &(Lists::Node::Cons(raw[7], tail));
    let tail = &(Lists::Node::Cons(raw[6], tail));
    let tail = &(Lists::Node::Cons(raw[5], tail));
    let tail = &(Lists::Node::Cons(raw[4], tail));
    let tail = &(Lists::Node::Cons(raw[3], tail));
    let tail = &(Lists::Node::Cons(raw[2], tail));
    let tail = &(Lists::Node::Cons(raw[1], tail));
    let tail = &(Lists::Node::Cons(raw[0], tail));
    tail
  }

  inline fn prepend48(raw: [Field; 48], tail: Lists::List<Field>) -> Lists::List<Field> {
    let tail = &(Lists::Node::Cons(raw[47], tail));
    let tail = &(Lists::Node::Cons(raw[46], tail));
    let tail = &(Lists::Node::Cons(raw[45], tail));
    let tail = &(Lists::Node::Cons(raw[44], tail));
    let tail = &(Lists::Node::Cons(raw[43], tail));
    let tail = &(Lists::Node::Cons(raw[42], tail));
    let tail = &(Lists::Node::Cons(raw[41], tail));
    let tail = &(Lists::Node::Cons(raw[40], tail));
    let tail = &(Lists::Node::Cons(raw[39], tail));
    let tail = &(Lists::Node::Cons(raw[38], tail));
    let tail = &(Lists::Node::Cons(raw[37], tail));
    let tail = &(Lists::Node::Cons(raw[36], tail));
    let tail = &(Lists::Node::Cons(raw[35], tail));
    let tail = &(Lists::Node::Cons(raw[34], tail));
    let tail = &(Lists::Node::Cons(raw[33], tail));
    let tail = &(Lists::Node::Cons(raw[32], tail));
    let tail = &(Lists::Node::Cons(raw[31], tail));
    let tail = &(Lists::Node::Cons(raw[30], tail));
    let tail = &(Lists::Node::Cons(raw[29], tail));
    let tail = &(Lists::Node::Cons(raw[28], tail));
    let tail = &(Lists::Node::Cons(raw[27], tail));
    let tail = &(Lists::Node::Cons(raw[26], tail));
    let tail = &(Lists::Node::Cons(raw[25], tail));
    let tail = &(Lists::Node::Cons(raw[24], tail));
    let tail = &(Lists::Node::Cons(raw[23], tail));
    let tail = &(Lists::Node::Cons(raw[22], tail));
    let tail = &(Lists::Node::Cons(raw[21], tail));
    let tail = &(Lists::Node::Cons(raw[20], tail));
    let tail = &(Lists::Node::Cons(raw[19], tail));
    let tail = &(Lists::Node::Cons(raw[18], tail));
    let tail = &(Lists::Node::Cons(raw[17], tail));
    let tail = &(Lists::Node::Cons(raw[16], tail));
    let tail = &(Lists::Node::Cons(raw[15], tail));
    let tail = &(Lists::Node::Cons(raw[14], tail));
    let tail = &(Lists::Node::Cons(raw[13], tail));
    let tail = &(Lists::Node::Cons(raw[12], tail));
    let tail = &(Lists::Node::Cons(raw[11], tail));
    let tail = &(Lists::Node::Cons(raw[10], tail));
    let tail = &(Lists::Node::Cons(raw[9], tail));
    let tail = &(Lists::Node::Cons(raw[8], tail));
    let tail = &(Lists::Node::Cons(raw[7], tail));
    let tail = &(Lists::Node::Cons(raw[6], tail));
    let tail = &(Lists::Node::Cons(raw[5], tail));
    let tail = &(Lists::Node::Cons(raw[4], tail));
    let tail = &(Lists::Node::Cons(raw[3], tail));
    let tail = &(Lists::Node::Cons(raw[2], tail));
    let tail = &(Lists::Node::Cons(raw[1], tail));
    let tail = &(Lists::Node::Cons(raw[0], tail));
    tail
  }

  fn point_list_bytes(points: Lists::List<Point>) -> Lists::List<Field> {
    match *points {
      Lists::Node::Nil => &(Lists::Node::Nil),
      Lists::Node::Cons(point, rest) => prepend48(to_bytes(point), point_list_bytes(rest)),
    }
  }

  fn row_list_bytes(rows: Lists::List<Lists::List<Point>>) -> Lists::List<Field> {
    match *rows {
      Lists::Node::Nil => &(Lists::Node::Nil),
      Lists::Node::Cons(points, rest) => {
        let row = prepend8(bytes64(Lists::length(points)), point_list_bytes(points));
        Lists::concat(row, row_list_bytes(rest))
      },
    }
  }

  fn commitment_bytes(rows: Lists::List<Lists::List<Point>>) -> Lists::List<Field> {
    prepend8(bytes64(Lists::length(rows)), row_list_bytes(rows))
  }
}
⟧

def program : Modules.Program BLS12381.F :=
  (dependencies.append declarations).toField BLS12381.F

end Aiur.Library.Field.BLS12381.G1
