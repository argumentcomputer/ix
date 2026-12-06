//! Conversions between curve scalars and the integers they represent, and
//! the base-field modulus of a curve, for the Fq relation advice and its
//! tests.
use crate::kzg::{curve::KzgCurve, field::CurveScalar};
use ark_ff::{BigInteger, PrimeField};
use num_bigint::BigUint;

/// The canonical integer of `v`.
pub fn integer<C: KzgCurve>(v: CurveScalar<C>) -> BigUint {
  let mut bytes = [0; 32];
  for (output, word) in
    bytes.as_chunks_mut::<8>().0.iter_mut().zip(v.canonical_limbs_le())
  {
    *output = word.to_le_bytes();
  }
  BigUint::from_bytes_le(&bytes)
}

/// The scalar with canonical integer `v`; `v` must fit in four limbs.
pub fn scalar<C: KzgCurve>(v: &BigUint) -> CurveScalar<C> {
  let digits = v.to_u64_digits();
  let mut limbs = [0; 4];
  assert!(digits.len() <= 4);
  limbs[..digits.len()].copy_from_slice(&digits);
  CurveScalar::<C>::from_limbs_le(limbs)
}

/// The base-field modulus of curve `C`.
pub fn modulus<C: KzgCurve>() -> BigUint {
  BigUint::from_bytes_le(&C::Fq::MODULUS.to_bytes_le())
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::kzg::curve::{Bls12381, Bn254};

  fn check_round_trip<C: KzgCurve>() {
    for value in [0u64, 1, 93, u64::MAX] {
      let n = BigUint::from(value);
      assert_eq!(integer::<C>(scalar::<C>(&n)), n);
    }
    let largest = BigUint::from_bytes_le(&C::Fr::MODULUS.to_bytes_le()) - 1u8;
    assert_eq!(integer::<C>(scalar::<C>(&largest)), largest);
    assert!(modulus::<C>() > largest);
  }

  #[test]
  fn scalars_round_trip_through_their_canonical_integers() {
    check_round_trip::<Bn254>();
    check_round_trip::<Bls12381>();
  }
}
