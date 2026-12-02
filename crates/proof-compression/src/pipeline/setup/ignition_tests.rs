use super::*;

#[test]
fn release_parameters_fix_identity_degree_and_anchors() -> storage::Result<()> {
  let release = verifying_keys::ignition_parameters()?;
  assert_eq!(SetupClass::of(&release), SetupClass::Ignition);
  for index in 0..6 {
    let mut changed = release.clone();
    match index {
      0 => changed.public_setup.id[0] ^= 1,
      1 => changed.public_setup.max_degree += 1,
      2 => changed.g1[0] = -changed.g1[0],
      3 => changed.g1[1] = -changed.g1[1],
      4 => changed.g2 = -changed.g2,
      _ => changed.tau_g2 = -changed.tau_g2,
    }
    assert_eq!(SetupClass::of(&changed), SetupClass::Development);
  }
  let source = SetupSource::<Bn254>::ignition(PathBuf::from("absent-srs.bin"))?;
  assert_eq!(source.class(), SetupClass::Ignition);
  assert_eq!(source.srs(8, true)?.g1, release.g1);
  assert!(source.srs(8, false).is_err());
  Ok(())
}

#[test]
fn release_identity_does_not_depend_on_path_or_stage() -> storage::Result<()> {
  let a = SetupConfig::Ignition { srs: PathBuf::from("a.bin") }
    .for_stage::<Bn254>(FIRST_SEED, 8)?;
  let b = SetupConfig::Ignition { srs: PathBuf::from("b.bin") }
    .for_stage::<Bn254>(b"other-stage", 8)?;
  assert_eq!(a.identity(8, 2)?, b.identity(8, 2)?);
  assert_ne!(a.identity(8, 2)?, a.identity(4, 2)?);
  assert_ne!(a.identity(8, 2)?, a.identity(8, 4)?);
  assert_ne!(
    a.identity(8, 2)?,
    a.clone().with_transcript(TranscriptKind::Keccak256).identity(8, 2)?
  );
  Ok(())
}

#[test]
fn missing_release_requires_explicit_development() -> storage::Result<()> {
  let error = SetupConfig::from_ignition_env(false, |_| None).err().unwrap();
  assert!(error.to_string().contains("compress setup"));
  let config = SetupConfig::from_ignition_env(true, |name| {
    assert_eq!(name, "IX_KZG_SRS_CACHE");
    Some("development-cache".into())
  })?;
  assert_eq!(config.class(), SetupClass::Development);
  assert_eq!(
    config.for_stage::<Bn254>(FIRST_SEED, 8)?.identity(8, 2)?,
    SetupSource::<Bn254>::development(FIRST_SEED, 7)?.identity(8, 2)?
  );
  Ok(())
}

#[test]
fn from_ignition_env_rejects_spoofed_or_corrupted_srs() -> storage::Result<()> {
  use ark_ff::{BigInteger, PrimeField};

  let dir = crate::test_support::TempDir::new("ignition-srs-sha256");

  // 1. Plain corrupted/arbitrary file under IX_KZG_SRS is rejected.
  let corrupted = dir.join("corrupted-srs.bin");
  fs::write(&corrupted, b"not-the-released-ignition-srs")?;
  let err = SetupConfig::from_ignition_env(false, |name| {
    (name == IGNITION_SRS_VAR).then(|| corrupted.as_os_str().to_os_string())
  })
  .err()
  .expect("corrupted Ignition SRS must be rejected");
  let msg = err.to_string();
  assert!(
    msg.contains("differs from the released Ignition SRS")
      && msg.contains(IGNITION_SRS_VAR),
    "unexpected error for corrupted SRS: {msg}"
  );

  // 2. A spoofed gnark-formatted file carrying the real Ignition 2-point
  // prefix and G2 anchors (which passes `srs(2, false)` alone) is still
  // rejected fail-closed by the full-file SHA-256 pin check.
  let release = verifying_keys::ignition_parameters()?;
  let mut bytes = 2u32.to_be_bytes().to_vec();
  let encode_g1 = |p: crate::kzg::curve::G1Affine| {
    [p.x, p.y]
      .into_iter()
      .flat_map(|v| v.into_bigint().to_bytes_be())
      .collect::<Vec<_>>()
  };
  for p in release.g1 {
    bytes.extend(encode_g1(p));
  }
  for p in [release.g2, release.tau_g2] {
    for v in [p.x.c1, p.x.c0, p.y.c1, p.y.c0] {
      bytes.extend(v.into_bigint().to_bytes_be());
    }
  }
  bytes.extend(encode_g1(release.g1[0]));
  // Match gnark::VK_BYTES = 2*128 + 64 + 2*2*66*2*64 = 34_112.
  bytes.resize(4 + 2 * 64 + 34_112, 0);

  let spoofed = dir.join("spoofed-ignition-srs.bin");
  fs::write(&spoofed, &bytes)?;
  // Confirm the 2-point anchor check alone would accept this file.
  SetupSource::<Bn254>::ignition(spoofed.clone())?.srs(2, false)?;
  // Runtime `from_ignition_env` must refuse it due to SHA-256 mismatch.
  let err = SetupConfig::from_ignition_env(false, |name| {
    (name == IGNITION_SRS_VAR).then(|| spoofed.as_os_str().to_os_string())
  })
  .err()
  .expect("spoofed Ignition SRS with matching anchors must be rejected");
  let msg = err.to_string();
  assert!(
    msg.contains("differs from the released Ignition SRS")
      && msg.contains(IGNITION_SRS_VAR),
    "unexpected error for spoofed SRS: {msg}"
  );
  Ok(())
}

#[test]
#[ignore = "requires the released native gnark SRS under IX_KZG_SRS or IX_PARAMS_DIR"]
fn installed_gnark_srs_matches_release() -> storage::Result<()> {
  let config = SetupConfig::from_env(false)?;
  let source = config.for_stage::<Bn254>(FIRST_SEED, 1024)?;
  let srs = source.srs(1024, false)?;
  srs.validate()?;
  assert_eq!(
    SetupClass::of(&VerifierParams::from_srs(&srs)),
    SetupClass::Ignition
  );
  assert_eq!(
    source.config(1024, 2, true)?.transcript_seed(),
    source.config(1024, 2, false)?.transcript_seed()
  );
  Ok(())
}
