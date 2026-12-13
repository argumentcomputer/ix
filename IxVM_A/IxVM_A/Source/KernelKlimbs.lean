import Aiur.Modules.Function

/-! # IxVM module `KernelKlimbs`

Natural numbers as little-endian lists of 64-bit limbs.

Named Aiur declarations, elaborated together by `IxVM_A.Program`. -/

namespace IxVM_A

aiur_module KernelKlimbs where

def klimbs_succ := aiur_fn⟦
  fn klimbs_succ(n: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      match (*(n)) {
        Lists::Node::Nil => {
          (&(Lists::Node::Cons([UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], (&(Lists::Node::Nil))))) } ,
        Lists::Node::Cons(limb, rest) => {
          let pair = UInt64::add(limb, [UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]);
          match pair {
            (sum, carry) => {
              match UInt8::to_field(carry) {
                0 => {  (&(Lists::Node::Cons(sum, rest))) } ,
                _ => {  (&(Lists::Node::Cons(sum, klimbs_succ(rest)))) } ,
              } } ,
          } } ,
      }
    }
⟧

def klimbs_add_carry := aiur_fn⟦
  fn klimbs_add_carry(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs, carry: Field) -> KernelTypes::KLimbs {
      match (*(a)) {
        Lists::Node::Nil => {
          match carry {
            0 => {  b } ,
            _ => {  klimbs_succ(b) } ,
          } } ,
        Lists::Node::Cons(la, ra) => {
          match (*(b)) {
            Lists::Node::Nil => {
              match carry {
                0 => {  a } ,
                _ => {  klimbs_succ(a) } ,
              } } ,
            Lists::Node::Cons(lb, rb) => {
              let pair1 = UInt64::add(la, lb);
              match pair1 {
                (sum1, carry1) => {
                  match carry {
                    0 => {
                      (&(Lists::Node::Cons(sum1, klimbs_add_carry(ra, rb, UInt8::to_field(carry1))))) } ,
                    _ => {
                      let pair2 = UInt64::add(sum1, [UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]);
                      match pair2 {
                        (sum2, carry2) => {
                          let total_carry = UInt8::to_field(carry1) + UInt8::to_field(carry2);
                          (&(Lists::Node::Cons(sum2, klimbs_add_carry(ra, rb, total_carry)))) } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def klimbs_add := aiur_fn⟦
  fn klimbs_add(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      klimbs_add_carry(a, b, 0)
    }
⟧

def klimbs_sub_borrow := aiur_fn⟦
  fn klimbs_sub_borrow(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs, borrow: Field) -> (KernelTypes::KLimbs, Field) {
      match (*(a)) {
        Lists::Node::Nil => {
          match (*(b)) {
            Lists::Node::Nil => {

              ((&(Lists::Node::Nil)), borrow) } ,
            Lists::Node::Cons(_, _) => {

              match klimbs_is_zero(b) {
                1 => {  ((&(Lists::Node::Nil)), borrow) } ,
                _ => {  ((&(Lists::Node::Nil)), 1) } ,
              } } ,
          } } ,
        Lists::Node::Cons(la, ra) => {
          match (*(b)) {
            Lists::Node::Nil => {

              match borrow {
                0 => {  (a, 0) } ,
                _ => {
                  let pair = UInt64::sub_with_borrow(la, [UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]);
                  match pair {
                    (diff, br) => {
                      let pair2 = klimbs_sub_borrow(ra, (&(Lists::Node::Nil)), br);
                      match pair2 {
                        (rest_res, br2) => {
                          ((&(Lists::Node::Cons(diff, rest_res))), br2) } ,
                      } } ,
                  } } ,
              } } ,
            Lists::Node::Cons(lb, rb) => {
              let pair1 = UInt64::sub_with_borrow(la, lb);
              match pair1 {
                (sum1, br1) => {
                  match borrow {
                    0 => {
                      let rec_pair = klimbs_sub_borrow(ra, rb, br1);
                      match rec_pair {
                        (rest_res, br_final) => {
                          ((&(Lists::Node::Cons(sum1, rest_res))), br_final) } ,
                      } } ,
                    _ => {
                      let pair2 = UInt64::sub_with_borrow(sum1, [UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]);
                      match pair2 {
                        (sum2, br2) => {
                          let total = br1 + br2;
                          let rec_pair = klimbs_sub_borrow(ra, rb, total);
                          match rec_pair {
                            (rest_res, br_final) => {
                              ((&(Lists::Node::Cons(sum2, rest_res))), br_final) } ,
                          } } ,
                      } } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def klimbs_normalize := aiur_fn⟦
  fn klimbs_normalize(n: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      match (*(n)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(limb, rest) => {
          let normalized_rest = klimbs_normalize(rest);
          match (*(normalized_rest)) {
            Lists::Node::Nil => {
              match UInt64::is_zero(limb) {
                1 => {  (&(Lists::Node::Nil)) } ,
                0 => {  (&(Lists::Node::Cons(limb, (&(Lists::Node::Nil))))) } ,
              } } ,
            _ => {  (&(Lists::Node::Cons(limb, normalized_rest))) } ,
          } } ,
      }
    }
⟧

def klimbs_sub := aiur_fn⟦
  fn klimbs_sub(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      let pair = klimbs_sub_borrow(a, b, 0);
      match pair {
        (result, borrow) => {
          match borrow {
            1 => {  (&(Lists::Node::Nil)) } ,
            0 => {  klimbs_normalize(result) } ,
          } } ,
      }
    }
⟧

def klimbs_le := aiur_fn⟦
  fn klimbs_le(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> Field {
      let pair = klimbs_sub_borrow(a, b, 0);
      match pair {
        (result, borrow) => {
          match borrow {
            1 => {  1 } ,
            _ => {  klimbs_is_zero(result) } ,
          } } ,
      }
    }
⟧

def klimbs_dec := aiur_fn⟦
  fn klimbs_dec(a: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      let one = (&(Lists::Node::Cons([UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], (&(Lists::Node::Nil)))));
      klimbs_sub(a, one)
    }
⟧

def divmod_256 := aiur_fn⟦
  fn divmod_256(x: Field, q: Field) -> (Field, Field) {
      match UInt32::less_than_fields(x, 256) {
        1 => {  (x, q) } ,
        0 => {  divmod_256(x - 256, q + 1) } ,
      }
    }
⟧

def klimbs_mul := aiur_fn⟦
  fn klimbs_mul(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      match (*(a)) {
        Lists::Node::Nil => {  a } ,
        Lists::Node::Cons(a_limb, rest) => {
          let hi = klimbs_mul(rest, b);
          match UInt64::is_zero(a_limb) {
            1 => {
              match (*(hi)) {
                Lists::Node::Nil => {  hi } ,
                _ => {  (&(Lists::Node::Cons([UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], hi))) } ,
              } } ,
            0 => {
              let prod = klimbs_mul_single(a_limb, b, [UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0]);
              match (*(hi)) {
                Lists::Node::Nil => {  prod } ,
                _ => {
                  let shifted = (&(Lists::Node::Cons([UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], hi)));
                  klimbs_add(prod, shifted) } ,
              } } ,
          } } ,
      }
    }
⟧

def klimbs_mul_single := aiur_fn⟦
  fn klimbs_mul_single(a_limb: UInt64::U64, b: KernelTypes::KLimbs, carry: UInt64::U64) -> KernelTypes::KLimbs {
      match (*(b)) {
        Lists::Node::Nil => {
          match UInt64::is_zero(carry) {
            1 => {  (&(Lists::Node::Nil)) } ,
            0 => {  (&(Lists::Node::Cons(carry, (&(Lists::Node::Nil))))) } ,
          } } ,
        Lists::Node::Cons(b_limb, rest) => {
          match UInt64::mul(a_limb, b_limb) {
            (lo, hi) => {
              match UInt64::add(lo, carry) {
                (sum, carry_out) => {

                  match UInt8::to_field(carry_out) {
                    0 => {  (&(Lists::Node::Cons(sum,
                      klimbs_mul_single(a_limb, rest, hi)))) } ,
                    _ => {  (&(Lists::Node::Cons(sum,
                      klimbs_mul_single(a_limb, rest, UInt64::wrapping_succ(hi))))) } ,
                  } } ,
              } } ,
          } } ,
      }
    }
⟧

def klimbs_is_zero := aiur_fn⟦
  fn klimbs_is_zero(x: KernelTypes::KLimbs) -> Field {
      match (*(x)) {
        Lists::Node::Nil => {  1 } ,
        Lists::Node::Cons(limb, rest) => {
          match UInt64::is_zero(limb) {
            1 => {  klimbs_is_zero(rest) } ,
            0 => {  0 } ,
          } } ,
      }
    }
⟧

def klimbs_div_mod := aiur_fn⟦
  fn klimbs_div_mod(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> (KernelTypes::KLimbs, KernelTypes::KLimbs) {
      let (q_hint, r_hint) = IxVMCompat::ordinary_div_mod(a, b);

      let q = klimbs_normalize(q_hint);
      let r = klimbs_normalize(r_hint);
      let qb = klimbs_mul(q, b);
      let lhs = klimbs_normalize(klimbs_add(qb, r));
      let rhs = klimbs_normalize(a);

      assert_eq!(KernelLevels::klimbs_eq(lhs, rhs), 1, "div/mod hint: q*b + r != a");
      match klimbs_is_zero(b) {
        1 => {

          assert_eq!(klimbs_is_zero(q), 1,
            "div/mod hint: division by zero must yield a zero quotient");
          (q, r) } ,
        0 => {

          assert_eq!(klimbs_le(klimbs_succ(r), b), 1,
            "div/mod hint: remainder is not less than the divisor");
          (q, r) } ,
      }
    }
⟧

def klimbs_div := aiur_fn⟦
  fn klimbs_div(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      match klimbs_div_mod(a, b) { (q, _) => {  q } , }
    }
⟧

def klimbs_mod := aiur_fn⟦
  fn klimbs_mod(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      match klimbs_div_mod(a, b) { (_, r) => {  r } , }
    }
⟧

def klimbs_gcd := aiur_fn⟦
  fn klimbs_gcd(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      match klimbs_is_zero(b) {
        1 => {  a } ,
        0 => {  klimbs_gcd(b, klimbs_mod(a, b)) } ,
      }
    }
⟧

def klimbs_pow := aiur_fn⟦
  fn klimbs_pow(base: KernelTypes::KLimbs, exp: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      match klimbs_is_zero(exp) {
        1 => {  (&(Lists::Node::Cons([UInt8::BYTE_1, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], (&(Lists::Node::Nil))))) } ,
        0 => {
          let two = (&(Lists::Node::Cons([UInt8::BYTE_2, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], (&(Lists::Node::Nil)))));
          let (half, r) = klimbs_div_mod(exp, two);
          let sq = klimbs_pow(klimbs_normalize(klimbs_mul(base, base)), klimbs_normalize(half));
          match klimbs_is_zero(r) {
            1 => {  sq } ,
            0 => {  klimbs_mul(base, sq) } ,
          } } ,
      }
    }
⟧

def klimbs_land := aiur_fn⟦
  fn klimbs_land(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      match (*(a)) {
        Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
        Lists::Node::Cons(la, ra) => {
          match (*(b)) {
            Lists::Node::Nil => {  (&(Lists::Node::Nil)) } ,
            Lists::Node::Cons(lb, rb) => {
              (&(Lists::Node::Cons(UInt64::and(la, lb), klimbs_land(ra, rb)))) } ,
          } } ,
      }
    }
⟧

def klimbs_lor := aiur_fn⟦
  fn klimbs_lor(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      match (*(a)) {
        Lists::Node::Nil => {  b } ,
        Lists::Node::Cons(la, ra) => {
          match (*(b)) {
            Lists::Node::Nil => {  a } ,
            Lists::Node::Cons(lb, rb) => {
              (&(Lists::Node::Cons(UInt64::or(la, lb), klimbs_lor(ra, rb)))) } ,
          } } ,
      }
    }
⟧

def klimbs_xor_op := aiur_fn⟦
  fn klimbs_xor_op(a: KernelTypes::KLimbs, b: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      match (*(a)) {
        Lists::Node::Nil => {  b } ,
        Lists::Node::Cons(la, ra) => {
          match (*(b)) {
            Lists::Node::Nil => {  a } ,
            Lists::Node::Cons(lb, rb) => {
              (&(Lists::Node::Cons(UInt64::xor(la, lb), klimbs_xor_op(ra, rb)))) } ,
          } } ,
      }
    }
⟧

def klimbs_shl := aiur_fn⟦
  fn klimbs_shl(a: KernelTypes::KLimbs, n: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      let two = (&(Lists::Node::Cons([UInt8::BYTE_2, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], (&(Lists::Node::Nil)))));
      klimbs_mul(a, klimbs_pow(two, n))
    }
⟧

def klimbs_shr := aiur_fn⟦
  fn klimbs_shr(a: KernelTypes::KLimbs, n: KernelTypes::KLimbs) -> KernelTypes::KLimbs {
      let two = (&(Lists::Node::Cons([UInt8::BYTE_2, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0, UInt8::BYTE_0], (&(Lists::Node::Nil)))));
      klimbs_div(a, klimbs_pow(two, n))
    }
⟧

end

end IxVM_A
