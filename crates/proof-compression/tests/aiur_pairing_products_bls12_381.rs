use aiur::{
  artifact::WidePackage, bytecode::Instruction, field::FieldBackend,
  hints::HintChannels, trace::TracePlan,
};
use ark_bls12_381::Fq;
use ark_ff::{BigInteger, PrimeField};
use ix_proof_compression::{
  aiur_backend::native_field::{integer, modulus},
  aiur_backend::{Bls12381, fq, pairing},
  kzg::{Bls12381 as Curve, Bls12381Scalar},
};
use num_bigint::BigUint;
use std::{collections::HashSet, path::PathBuf, sync::Arc};

const PAIRS: &str = "bls12_381.pairing.fq_products_pairs";

fn plan() -> TracePlan<'static, Bls12381> {
  let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
    .join("../aiur/tests/fixtures/bls12-381-fq-products.ixa");
  let package = WidePackage::decode(&std::fs::read(path).unwrap()).unwrap();
  let trace = package.trace.unwrap();
  let mut program = package.program.check_with(Bls12381).unwrap();
  program.track_depth(&trace).unwrap();
  TracePlan::new(Arc::new(program), trace).unwrap()
}
fn channels() -> HintChannels<Bls12381Scalar> {
  let mut result = HintChannels::new();
  fq::register_for::<Curve>(&mut result).unwrap();
  pairing::register_for::<Curve>(&mut result).unwrap();
  result
}
fn encoded(value: &BigUint) -> Bls12381Scalar {
  let words = value.to_u64_digits();
  let mut limbs = [0; 4];
  limbs[..words.len()].copy_from_slice(&words);
  Bls12381.from_word(aiur::FieldWord::from_limbs_le(limbs))
}
fn element(value: &BigUint) -> Fq {
  Fq::from_le_bytes_mod_order(&value.to_bytes_le())
}
fn arguments(values: [Fq; 4], subtract: bool) -> Vec<Bls12381Scalar> {
  values
    .into_iter()
    .flat_map(fq::encode_for::<Curve>)
    .chain([Bls12381.from_u64(u64::from(subtract))])
    .collect()
}
fn seeded(seed: u8) -> Fq {
  Fq::from_le_bytes_mod_order(blake3::hash(&[seed]).as_bytes())
}

#[test]
fn combined_product_advice_and_source_match_integer_reduction() {
  let plan = plan();
  let channels = channels();
  let executor = plan.program().prepare_hint_channels(&[], &channels).unwrap();
  let p = modulus::<Curve>();
  let radix = BigUint::from(1u8) << 80usize;
  let cases = [
    Fq::from(0),
    Fq::from(1),
    -Fq::from(1),
    -Fq::from(2),
    element(&radix),
    element(&(&radix - 1u8)),
    element(&((BigUint::from(1u8) << 320usize) - 1u8)),
    element(&(BigUint::from(1u8) << 320usize)),
    seeded(1),
    seeded(2),
    -seeded(3),
  ];
  for (i, &a) in cases.iter().enumerate() {
    for values in [
      [a, a, a, a],
      [
        a,
        cases[(i + 1) % cases.len()],
        cases[(i + 2) % cases.len()],
        cases[(i + 3) % cases.len()],
      ],
      [a, -Fq::from(1), Fq::from(0), a],
    ] {
      for subtract in [false, true] {
        let args = arguments(values, subtract);
        let candidate = pairing::advice_for::<Curve>(PAIRS, &args).unwrap();
        assert_eq!(candidate.len(), 14);
        let quotient = candidate[5..10]
          .iter()
          .rev()
          .fold(BigUint::from(0u8), |value, &limb| {
            (value << 80usize) + integer::<Curve>(limb)
          });
        assert!(quotient < 3u8 * &p);
        assert!(
          candidate[10..]
            .iter()
            .all(|&carry| integer::<Curve>(carry).bits() <= 86)
        );
        let second = values[2] * values[3];
        let expected =
          values[0] * values[1] + if subtract { -second } else { second };
        assert_eq!(fq::decode_for::<Curve>(&candidate[..5]).unwrap(), expected);
        assert_eq!(
          executor.execute("FqProductsTest::products", args).unwrap().output,
          fq::encode_for::<Curve>(expected)
        );
      }
    }
  }
  let scalar_modulus =
    BigUint::from_bytes_le(&ark_bls12_381::Fr::MODULUS.to_bytes_le());
  assert!(
    128u8 * radix.pow(3) + 128u8 * radix.pow(2) + 128u8 * &radix
      < scalar_modulus
  );
  for value in [BigUint::from(0u8), (BigUint::from(1u8) << 86usize) - 1u8] {
    executor.execute("FqProductsTest::range86", vec![encoded(&value)]).unwrap();
  }
  assert!(
    executor
      .execute(
        "FqProductsTest::range86",
        vec![encoded(&(BigUint::from(1u8) << 86usize))]
      )
      .is_err()
  );
  let mut bad = arguments([Fq::from(1); 4], false);
  bad[20] = Bls12381.from_u64(2);
  assert!(executor.execute("FqProductsTest::products", bad).is_err());
  let mut noncanonical = arguments([Fq::from(1); 4], false);
  let modulus_limbs: Vec<_> =
    (0..5).map(|i| encoded(&((&p >> (80 * i)) & (&radix - 1u8)))).collect();
  noncanonical[..5].copy_from_slice(&modulus_limbs);
  assert!(executor.execute("FqProductsTest::products", noncanonical).is_err());
}

fn poisoned(
  plan: &TracePlan<'_, Bls12381>,
  change: impl Fn(&mut Vec<Bls12381Scalar>) + Send + Sync + 'static,
) -> HintChannels<Bls12381Scalar> {
  let mut channels = HintChannels::new();
  let mut seen = HashSet::new();
  let change = Arc::new(change);
  for function in &plan.program().program().functions {
    for instruction in &function.code {
      let Instruction::Hint { channel, r#type, key_type, .. } = instruction
      else {
        continue;
      };
      if !seen.insert(channel.clone()) {
        continue;
      }
      let name = channel.clone();
      let change = change.clone();
      channels
        .insert(
          channel,
          key_type.clone(),
          r#type.clone(),
          move |input, output| {
            let mut candidate = if name == "bls12_381.fq.u16_80"
              && integer::<Curve>(input[0]).bits() > 80
            {
              vec![Bls12381.zero(); 5]
            } else if name.starts_with("bls12_381.pairing.") {
              pairing::advice_for::<Curve>(&name, input)?
            } else {
              fq::advice_for::<Curve>(&name, input)?
            };
            if name == PAIRS {
              change(&mut candidate);
            }
            output.copy_from_slice(&candidate);
            Ok(())
          },
        )
        .unwrap();
    }
  }
  channels
}

#[test]
fn source_rejects_forged_signed_quotients_carries_and_endpoints() {
  let plan = plan();
  let args =
    arguments([-Fq::from(1), -Fq::from(2), Fq::from(3), Fq::from(7)], true);
  for index in [0usize, 4, 5, 9, 10, 11, 12, 13] {
    let hints = poisoned(&plan, move |values| values[index] += Bls12381.one());
    let executor = plan.program().prepare_hint_channels(&[], &hints).unwrap();
    assert!(
      executor.execute("FqProductsTest::products", args.clone()).is_err(),
      "accepted altered advice slot {index}"
    );
  }
  let hints =
    poisoned(&plan, |values| values[5] = Bls12381.neg(Bls12381.one()));
  let executor = plan.program().prepare_hint_channels(&[], &hints).unwrap();
  let error =
    executor.execute("FqProductsTest::products", args.clone()).err().unwrap();
  assert!(
    !error.to_string().contains("advice value exceeds"),
    "rejection relied on honest decomposition advice"
  );
  let hints = poisoned(&plan, |values| {
    let maximum = encoded(&((BigUint::from(1u8) << 80usize) - 1u8));
    values[5..10].fill(maximum);
  });
  let executor = plan.program().prepare_hint_channels(&[], &hints).unwrap();
  assert!(executor.execute("FqProductsTest::products", args).is_err());
}
