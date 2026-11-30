use aiur::{
  artifact::WidePackage, field::FieldBackend, hints::HintChannels,
  trace::TracePlan,
};
use ark_bls12_381::{
  Bls12_381 as Engine, Config, Fq, Fq2, Fq6, Fq12, Fr, G1Affine, G2Affine,
};
use ark_ec::{
  AffineRepr, CurveGroup,
  bls12::Bls12Config,
  pairing::{MillerLoopOutput, Pairing},
};
use ark_ff::{
  BigInteger, CyclotomicMultSubgroup, Field, One, PrimeField, Zero,
};
use ark_serialize::CanonicalSerialize;
use ix_proof_compression::{
  aiur_backend::{Bls12381, fq, g1, pairing},
  kzg::{Bls12381 as Curve, Bls12381Scalar},
};
use std::{path::PathBuf, sync::Arc};

/// Public test scalar of the `--tau` fixture written by
/// `aiur_pairing_lines_bls12_381`.
const TEST_TAU_DOMAIN: &[u8] = b"ix-aiur-bls12-381-pairing-test-tau";

fn fixture(name: &str) -> PathBuf {
  PathBuf::from(env!("CARGO_MANIFEST_DIR"))
    .join("../aiur/tests/fixtures")
    .join(name)
}
fn package(name: &str) -> WidePackage {
  WidePackage::decode(&std::fs::read(fixture(name)).unwrap()).unwrap()
}
fn plan(package: WidePackage) -> TracePlan<'static, Bls12381> {
  let trace = package.trace.unwrap();
  let mut program = package.program.check_with(Bls12381).unwrap();
  program.track_depth(&trace).unwrap();
  TracePlan::new(Arc::new(program), trace).unwrap()
}
fn channels() -> HintChannels<Bls12381Scalar> {
  let mut channels = HintChannels::new();
  fq::register_for::<Curve>(&mut channels).unwrap();
  g1::register_for::<Curve>(&mut channels).unwrap();
  pairing::register_for::<Curve>(&mut channels).unwrap();
  channels
}
fn tau() -> Fr {
  Fr::from_le_bytes_mod_order(blake3::hash(TEST_TAU_DOMAIN).as_bytes())
}
fn tau_anchors() -> [G2Affine; 2] {
  let q = G2Affine::generator();
  [q, (q * tau()).into_affine()]
}
fn line_table(package: &WidePackage) -> &Vec<Vec<aiur::FieldWord>> {
  &package
    .program
    .tables
    .iter()
    .find(|table| table.name == "BLS12381Pairing::line_outputs")
    .unwrap()
    .rows
}
fn table_words(rows: &[[Bls12381Scalar; 63]]) -> Vec<Vec<aiur::FieldWord>> {
  rows
    .iter()
    .map(|row| row.iter().map(|&value| Bls12381.to_word(value)).collect())
    .collect()
}
fn raw(points: [G1Affine; 2]) -> Vec<Bls12381Scalar> {
  points.into_iter().flat_map(g1::encode_for::<Curve>).collect()
}
fn chunks(points: [G1Affine; 2]) -> Vec<Bls12381Scalar> {
  g1::encode_chunks_for::<Curve>(points).unwrap()
}
/// Little-endian 16-byte chunks of two 48-byte compressed encodings, without
/// curve or subgroup validation.
fn chunks_of_bytes(points: [[u8; 48]; 2]) -> Vec<Bls12381Scalar> {
  points
    .iter()
    .flat_map(|bytes| {
      bytes
        .as_chunks::<16>()
        .0
        .iter()
        .map(|block| Bls12381Scalar::new(Fr::from(u128::from_le_bytes(*block))))
    })
    .collect()
}
fn compressed_unchecked(point: G1Affine) -> [u8; 48] {
  let mut bytes = [0u8; 48];
  point.serialize_compressed(bytes.as_mut_slice()).unwrap();
  bytes
}
fn off_subgroup_points() -> [G1Affine; 2] {
  let torsion = G1Affine::new_unchecked(Fq::from(0u8), Fq::from(2u8));
  let other = (1u64..1000)
    .find_map(|x| {
      G1Affine::get_point_from_x_unchecked(Fq::from(x), false)
        .filter(|p| !p.is_in_correct_subgroup_assuming_on_curve())
    })
    .unwrap();
  for point in [torsion, other] {
    assert!(point.is_on_curve());
    assert!(!point.is_in_correct_subgroup_assuming_on_curve());
  }
  [torsion, other]
}
fn fp12(seed: u8) -> Fq12 {
  let values: Vec<_> = (0..12u8)
    .map(|index| {
      Fq::from_le_bytes_mod_order(blake3::hash(&[seed, index]).as_bytes())
    })
    .collect();
  Fq12::new(
    Fq6::new(
      Fq2::new(values[0], values[1]),
      Fq2::new(values[2], values[3]),
      Fq2::new(values[4], values[5]),
    ),
    Fq6::new(
      Fq2::new(values[6], values[7]),
      Fq2::new(values[8], values[9]),
      Fq2::new(values[10], values[11]),
    ),
  )
}
/// A seeded element with the edge components `p - 1` and `0` and a negated
/// component.
fn edge_fp12(seed: u8) -> Fq12 {
  let mut value = fp12(seed);
  value.c0.c0.c0 = -Fq::from(1u8);
  value.c1.c2.c1 = -value.c1.c2.c1;
  value.c1.c0.c0 = Fq::zero();
  value
}

#[test]
fn prepared_tables_match_native_miller_loop_and_generator_anchors() {
  let q = G2Affine::generator();
  let anchors = [q, q];
  let rows = pairing::fixed_lines_bls12_381(anchors).unwrap();
  assert_eq!(rows.len(), 68);
  assert_eq!(rows.iter().filter(|row| row[0] == Bls12381.one()).count(), 62);
  let generator_package = package("bls12-381-pairing.ixa");
  assert_eq!(line_table(&generator_package), &table_words(&rows));
  let p = (G1Affine::generator() * Fr::from(7u8)).into_affine();
  for points in
    [[p, -p], [p, p], [p, G1Affine::identity()], [G1Affine::identity(); 2]]
  {
    assert_eq!(
      pairing::evaluate_fixed_lines_bls12_381(&rows, points).unwrap(),
      Engine::multi_miller_loop(points, anchors).0
    );
  }
  let tau_anchors = tau_anchors();
  let tau_rows = pairing::fixed_lines_bls12_381(tau_anchors).unwrap();
  assert_eq!(
    line_table(&package("bls12-381-pairing-tau.ixa")),
    &table_words(&tau_rows)
  );
  let points = [p, (G1Affine::generator() * Fr::from(11u8)).into_affine()];
  assert_eq!(
    pairing::evaluate_fixed_lines_bls12_381(&tau_rows, points).unwrap(),
    Engine::multi_miller_loop(points, tau_anchors).0
  );
  for anchors in [
    [G2Affine::identity(); 2],
    [q, G2Affine::identity()],
    [G2Affine::identity(), q],
  ] {
    assert!(pairing::fixed_lines_bls12_381(anchors).is_err());
  }
  let malformed = G2Affine::new_unchecked(Fq2::one(), Fq2::one());
  assert!(pairing::fixed_lines_bls12_381([q, malformed]).is_err());
  let twist_torsion = (1u64..1000)
    .find_map(|x| {
      G2Affine::get_point_from_x_unchecked(
        Fq2::new(Fq::from(x), Fq::one()),
        false,
      )
      .filter(|p| !p.is_in_correct_subgroup_assuming_on_curve())
    })
    .unwrap();
  assert!(pairing::fixed_lines_bls12_381([q, twist_torsion]).is_err());
}

#[test]
fn constrained_tower_matches_arkworks() {
  let plan = plan(package("bls12-381-pairing.ixa"));
  let channels = channels();
  let executor = plan.program().prepare_hint_channels(&[], &channels).unwrap();
  for (a, b) in [(fp12(17), fp12(93)), (edge_fp12(5), fp12(41))] {
    for (
      name,
      encode_a,
      encode_b,
      expected_mul,
      expected_square,
      expected_inverse,
    ) in [
      (
        "fp2",
        pairing::encode_fp2_bls(a.c0.c0).to_vec(),
        pairing::encode_fp2_bls(b.c0.c0).to_vec(),
        pairing::encode_fp2_bls(a.c0.c0 * b.c0.c0).to_vec(),
        pairing::encode_fp2_bls(a.c0.c0.square()).to_vec(),
        pairing::encode_fp2_bls(a.c0.c0.inverse().unwrap()).to_vec(),
      ),
      (
        "fp6",
        pairing::encode_fp6_bls(a.c0).to_vec(),
        pairing::encode_fp6_bls(b.c0).to_vec(),
        pairing::encode_fp6_bls(a.c0 * b.c0).to_vec(),
        pairing::encode_fp6_bls(a.c0.square()).to_vec(),
        pairing::encode_fp6_bls(a.c0.inverse().unwrap()).to_vec(),
      ),
      (
        "fp12",
        pairing::encode_fp12_bls(a).to_vec(),
        pairing::encode_fp12_bls(b).to_vec(),
        pairing::encode_fp12_bls(a * b).to_vec(),
        pairing::encode_fp12_bls(a.square()).to_vec(),
        pairing::encode_fp12_bls(a.inverse().unwrap()).to_vec(),
      ),
    ] {
      let args: Vec<_> = encode_a.iter().chain(&encode_b).copied().collect();
      assert_eq!(
        executor
          .execute(&format!("PairingTest::{name}_mul"), args)
          .unwrap()
          .output,
        expected_mul,
        "{name} multiplication"
      );
      assert_eq!(
        executor
          .execute(&format!("PairingTest::{name}_square"), encode_a.clone())
          .unwrap()
          .output,
        expected_square,
        "{name} square"
      );
      assert_eq!(
        executor
          .execute(&format!("PairingTest::{name}_inverse"), encode_a)
          .unwrap()
          .output,
        expected_inverse,
        "{name} inverse"
      );
    }
    for power in 1..=3 {
      let mut expected = a;
      expected.frobenius_map_in_place(power);
      assert_eq!(
        executor
          .execute(
            &format!("PairingTest::fp12_frobenius{power}"),
            pairing::encode_fp12_bls(a).to_vec()
          )
          .unwrap()
          .output,
        pairing::encode_fp12_bls(expected),
        "fp12 frobenius{power}"
      );
      let mut expected = a.c0;
      expected.frobenius_map_in_place(power);
      assert_eq!(
        executor
          .execute(
            &format!("PairingTest::fp6_frobenius{power}"),
            pairing::encode_fp6_bls(a.c0).to_vec()
          )
          .unwrap()
          .output,
        pairing::encode_fp6_bls(expected),
        "fp6 frobenius{power}"
      );
    }
  }
  let a = fp12(17);
  let mut conjugate = a;
  conjugate.conjugate_in_place();
  let first = conjugate * a.inverse().unwrap();
  let mut easy = first;
  easy.frobenius_map_in_place(2);
  easy *= first;
  assert_eq!(
    executor
      .execute("PairingTest::easy_final", pairing::encode_fp12_bls(a).to_vec())
      .unwrap()
      .output,
    pairing::encode_fp12_bls(easy),
    "easy final exponentiation"
  );
  assert_eq!(
    executor
      .execute(
        "PairingTest::cyclotomic_square",
        pairing::encode_fp12_bls(a).to_vec()
      )
      .unwrap()
      .output,
    pairing::encode_fp12_bls(easy.square()),
    "cyclotomic square"
  );
  let mut power = easy.cyclotomic_exp(Config::X);
  if Config::X_IS_NEGATIVE {
    power.conjugate_in_place();
  }
  assert_eq!(
    executor
      .execute("PairingTest::exp_x", pairing::encode_fp12_bls(a).to_vec())
      .unwrap()
      .output,
    pairing::encode_fp12_bls(power),
    "exponentiation by x"
  );
  for value in [a, edge_fp12(5)] {
    let expected =
      Engine::final_exponentiation(MillerLoopOutput(value)).unwrap().0;
    assert_eq!(
      executor
        .execute(
          "PairingTest::final_exponentiation",
          pairing::encode_fp12_bls(value).to_vec()
        )
        .unwrap()
        .output,
      pairing::encode_fp12_bls(expected),
      "final exponentiation"
    );
  }
  assert!(
    executor
      .execute("PairingTest::fp12_inverse", vec![Bls12381.zero(); 60])
      .is_err()
  );
}

#[test]
fn constrained_pairing_checks_cancellation_infinity_and_encoding() {
  let plan = plan(package("bls12-381-pairing.ixa"));
  let channels = channels();
  let executor = plan.program().prepare_hint_channels(&[], &channels).unwrap();
  let g = G1Affine::generator();
  let q = G2Affine::generator();
  let p = (g * Fr::from(7u8)).into_affine();
  let minus_p = (g * -Fr::from(7u8)).into_affine();
  for points in [
    [g, -g],
    [p, minus_p],
    [p, p],
    [p, G1Affine::identity()],
    [G1Affine::identity(), p],
    [G1Affine::identity(); 2],
  ] {
    let args = raw(points);
    let miller = executor.execute("PairingTest::miller", args.clone()).unwrap();
    assert_eq!(
      miller.output,
      pairing::encode_fp12_bls(Engine::multi_miller_loop(points, [q, q]).0),
      "Miller loop"
    );
    let expected = Engine::multi_pairing(points, [q, q]).is_zero();
    assert_eq!(
      executor.execute("PairingTest::check", args).is_ok(),
      expected,
      "raw pairing check"
    );
    assert_eq!(
      executor.execute("PairingTest::check_chunks", chunks(points)).is_ok(),
      expected,
      "chunked pairing check"
    );
  }
  let mut malformed = raw([p, minus_p]);
  malformed[4] += Bls12381.one();
  assert!(executor.execute("PairingTest::check", malformed).is_err());

  let off_curve_x = (1u64..1000)
    .map(Fq::from)
    .find(|&x| G1Affine::get_point_from_x_unchecked(x, false).is_none())
    .unwrap();
  let mut off_curve = [0u8; 48];
  off_curve.copy_from_slice(&off_curve_x.into_bigint().to_bytes_be());
  off_curve[0] |= 0x80;
  assert!(
    executor
      .execute(
        "PairingTest::check_chunks",
        chunks_of_bytes([off_curve, compressed_unchecked(-g)])
      )
      .is_err()
  );
  let mut off_curve_raw = raw([g, -g]);
  off_curve_raw[..5].copy_from_slice(&fq::encode_for::<Curve>(off_curve_x));
  assert!(executor.execute("PairingTest::check", off_curve_raw).is_err());

  for torsion in off_subgroup_points() {
    let bytes = compressed_unchecked(torsion);
    for pair in [
      [bytes, compressed_unchecked(G1Affine::identity())],
      [compressed_unchecked(G1Affine::identity()), bytes],
      [bytes, compressed_unchecked(-torsion)],
    ] {
      assert!(
        executor
          .execute("PairingTest::check_chunks", chunks_of_bytes(pair))
          .is_err(),
        "accepted an on-curve point outside the prime-order subgroup"
      );
    }
    assert!(
      executor.execute("PairingTest::check", raw([torsion, -torsion])).is_err()
    );
  }
}

#[test]
fn constrained_pairing_binds_tau_anchor() {
  let anchors = tau_anchors();
  let package = package("bls12-381-pairing-tau.ixa");
  let rows = pairing::fixed_lines_bls12_381(anchors).unwrap();
  assert_eq!(line_table(&package), &table_words(&rows));
  let plan = plan(package);
  let channels = channels();
  let executor = plan.program().prepare_hint_channels(&[], &channels).unwrap();
  let g = G1Affine::generator();
  let tau_g = (g * tau()).into_affine();
  let points = [tau_g, -g];
  assert!(Engine::multi_pairing(points, anchors).is_zero());
  assert_eq!(
    pairing::evaluate_fixed_lines_bls12_381(&rows, points).unwrap(),
    Engine::multi_miller_loop(points, anchors).0
  );
  assert_eq!(
    executor.execute("PairingTest::miller", raw(points)).unwrap().output,
    pairing::encode_fp12_bls(Engine::multi_miller_loop(points, anchors).0)
  );
  executor.execute("PairingTest::check", raw(points)).unwrap();
  executor.execute("PairingTest::check_chunks", chunks(points)).unwrap();
  executor
    .execute("PairingTest::check", raw([G1Affine::identity(); 2]))
    .unwrap();
  let a = Fr::from(5u8);
  let scaled = [(tau_g * a).into_affine(), (g * -a).into_affine()];
  assert!(Engine::multi_pairing(scaled, anchors).is_zero());
  executor.execute("PairingTest::check_chunks", chunks(scaled)).unwrap();
  for changed in [
    [(tau_g + g).into_affine(), -g],
    [tau_g, g],
    [-g, tau_g],
    [tau_g, G1Affine::identity()],
  ] {
    assert!(!Engine::multi_pairing(changed, anchors).is_zero());
    assert!(executor.execute("PairingTest::check", raw(changed)).is_err());
    assert!(
      executor.execute("PairingTest::check_chunks", chunks(changed)).is_err()
    );
  }
}
