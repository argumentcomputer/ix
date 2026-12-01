//! `ix compress setup`: everything a fresh machine computes once before its
//! first compression of the bundled version. The Ignition SRS is checked
//! against its pin, and the fixed preprocessing of the first KZG stage and
//! the recursive stage is published to the fixed cache under the identity
//! those stages look it up by.
//!
//! Under Ignition each stage's cache identity follows from bundled pins and
//! the setup alone, so a stage whose entry is present and checks costs only
//! that check. A missing stage is derived without a proof, its key checked
//! against its pin, and its fixed columns committed and published.
//! Development setups have no pins: the first stage is still found by its
//! pinned plan, but the recursive stage is rebuilt to find its identity,
//! and only missing entries are committed.
use super::{
  CompressConfig, FixedRoot, Result, SetupClass, SetupConfig,
  claims::first_claims,
  first,
  fixed_cache::{FixedCache, Prepared},
  prover::FixedSetup,
  root,
  setup::IGNITION_SRS_VAR,
  storage::Manifest,
  verifying_keys, wrap,
};
use crate::kzg::curve::{Bls12381, Bn254, Curve, KzgCurve};
use sha2::{Digest, Sha256};
use std::{fs, io::Read, path::Path};

/// SHA-256 of the released Ignition SRS file.
pub(super) const IGNITION_SRS_SHA256: &str =
  "06db33d8aa83291237aec6b8fa74752d3d4a516db0bb1221f4a554e8f8510a93";

pub(crate) fn sha256_file(path: &Path) -> Result<[u8; 32]> {
  let mut file = fs::File::open(path)?;
  let mut hasher = Sha256::new();
  let mut buffer = vec![0; 1 << 24];
  loop {
    let read = file.read(&mut buffer)?;
    if read == 0 {
      break;
    }
    hasher.update(&buffer[..read]);
  }
  Ok(hasher.finalize().into())
}

fn hex(bytes: &[u8]) -> String {
  bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn gigabytes(bytes: u64) -> String {
  format!(
    "{}.{} GB",
    bytes / 1_000_000_000,
    bytes % 1_000_000_000 / 100_000_000
  )
}

fn report(stage: &str, prepared: Prepared) {
  match prepared {
    Prepared::Present { bytes } => {
      eprintln!("{stage}: present ({}), skipped", gigabytes(bytes));
    },
    Prepared::Published { bytes } => {
      eprintln!("{stage}: published ({})", gigabytes(bytes));
    },
  }
}

/// Check the Ignition SRS file `config` loads against its pin, whichever
/// variable selected it, for deriving release keys (`examples/release_keys`):
/// any non-Ignition setup or mismatched Ignition SRS digest is refused.
pub fn check_release_srs(config: &SetupConfig) -> Result<()> {
  let SetupConfig::Ignition { srs } = config else {
    return Err("release keys are derived under the Ignition SRS only".into());
  };
  if sha256_file(srs)? != verifying_keys::decode(IGNITION_SRS_SHA256)? {
    return Err(
      format!("{} differs from the released Ignition SRS", srs.display())
        .into(),
    );
  }
  eprintln!("parameters: {} verified", srs.display());
  Ok(())
}

/// Check the ceremony SRS file `config` loads against its pin.
///
/// Setting `IX_KZG_SRS` only selects an alternate local path for the released
/// Ignition SRS file; it never waives the `IGNITION_SRS_SHA256` pin check
/// before publishing into the shared Ignition `FixedCache`.
fn check_srs(config: &SetupConfig) -> Result<()> {
  match config {
    SetupConfig::Ignition { srs } => {
      if sha256_file(srs)? != verifying_keys::decode(IGNITION_SRS_SHA256)? {
        return Err(
          format!(
            "{} differs from the released Ignition SRS; delete it or fix {IGNITION_SRS_VAR} and rerun",
            srs.display()
          )
          .into(),
        );
      }
      eprintln!("parameters: {} verified", srs.display());
      Ok(())
    },
    SetupConfig::Filecoin { cache, manifest } => {
      let _ =
        crate::kzg::srs::filecoin::load_filecoin_cache(cache, *manifest, 2)?;
      eprintln!(
        "parameters: Filecoin challenge_19 cache {} verified (manifest {})",
        cache.display(),
        blake3::Hash::from_bytes(*manifest).to_hex()
      );
      Ok(())
    },
    SetupConfig::Development { .. } => {
      eprintln!("parameters: development setup, no ceremony SRS needed");
      Ok(())
    },
  }
}

/// Run `build` against a private staging cache root inside `cache_root`,
/// verify the derived pin via `verify`, and only then atomically promote the
/// staged `FixedCache` entry into `cache_root`. Any build or pin-check failure
/// removes the staging root without publishing into `cache_root`.
fn stage_and_promote<T>(
  cache_root: &Path,
  target_cache: &FixedCache,
  stage_label: &str,
  build: impl FnOnce(&Path) -> Result<T>,
  verify: impl FnOnce(&T) -> Result<()>,
) -> Result<(T, Prepared)> {
  fs::create_dir_all(cache_root)?;
  let staging_root =
    super::storage::temporary_path(&cache_root.join(stage_label));
  fs::create_dir(&staging_root)?;
  let outcome = (|| -> Result<(T, Prepared)> {
    let value = build(&staging_root)?;
    verify(&value)?;
    let mut staged_entries = Vec::new();
    for entry in fs::read_dir(&staging_root)? {
      let entry = entry?;
      if entry.path().is_dir() {
        staged_entries.push(entry.file_name());
      }
    }
    if staged_entries.len() != 1 {
      return Err(
        format!(
          "expected one staged fixed-cache entry, found {}",
          staged_entries.len()
        )
        .into(),
      );
    }
    let name = &staged_entries[0];
    let staged_dir = staging_root.join(name);
    let final_dir = cache_root.join(name);
    let prepared = match fs::rename(&staged_dir, &final_dir) {
      Ok(()) => {
        super::storage::sync_directory(cache_root)?;
        let bytes = target_cache
          .check()?
          .ok_or("promoted fixed cache entry did not match target identity")?;
        Prepared::Published { bytes }
      },
      Err(error)
        if matches!(
          error.kind(),
          std::io::ErrorKind::AlreadyExists
            | std::io::ErrorKind::DirectoryNotEmpty
        ) && final_dir.is_dir() =>
      {
        let bytes = target_cache
          .check()?
          .ok_or("concurrently published fixed cache entry is missing")?;
        Prepared::Present { bytes }
      },
      Err(error) => return Err(error.into()),
    };
    Ok((value, prepared))
  })();
  let _ = fs::remove_dir_all(&staging_root);
  outcome
}

/// The first stage's manifest for its fixed setup `parts`, with the claims
/// of a zero statement, as `first::setup` derives it.
fn first_manifest<C: KzgCurve>(parts: &[FixedSetup<C>]) -> Manifest<C> {
  Manifest {
    widths: parts.iter().map(|(circuit, _)| circuit.main_width).collect(),
    heights: parts
      .iter()
      .map(|(circuit, _)| circuit.preprocessed_height)
      .collect(),
    claims: first_claims::<C>(parts.len(), &[0; 18]),
  }
}

/// The first stage's manifest and fixed setup, from its cache entry or
/// derived and published, and the entry's status.
fn prepare_first_for<C: KzgCurve>(
  root_vk: &[u8],
  config: &SetupConfig,
  cache_root: &Path,
) -> Result<(Option<(Manifest<C>, Vec<FixedSetup<C>>)>, Prepared, FixedCache)> {
  let plan_id = verifying_keys::decode(verifying_keys::FIRST_PLAN_ID)?;
  let cache = first::fixed_cache::<C>(
    &plan_id,
    verifying_keys::FIRST_LOG_HEIGHT,
    config,
    cache_root,
  )?;
  if let Some(bytes) = cache.check()? {
    return Ok((None, Prepared::Present { bytes }, cache));
  }
  let fri = {
    let key = aiur::trace::stark::VerifyingKey::from_bytes(root_vk)?;
    let layout = verifying_keys::release_root_layout(root_vk)?;
    root::verifier(&key, &FixedRoot::from_bytes(layout)?)?
  };
  let ((manifest, parts, _), prepared) = stage_and_promote(
    cache_root,
    &cache,
    "first-stage",
    |staging_root| {
      let (manifest, parts, prepared) = first::setup::<C>(
        &fri,
        verifying_keys::FIRST_LOG_HEIGHT,
        config,
        Some(staging_root),
      )?;
      let (derived, _prepared) =
        prepared.ok_or("first stage was not cached")?;
      Ok((manifest, parts, derived))
    },
    |(_, _, derived)| {
      if *derived != plan_id {
        return Err(
          format!(
            "derived first-stage plan {} differs from its pin",
            hex(derived)
          )
          .into(),
        );
      }
      Ok(())
    },
  )?;
  Ok((Some((manifest, parts)), prepared, cache))
}

/// Publish the fixed preprocessing of the bundled version's stages for the
/// aggregation backend `root_vk` under `config`, and check the ceremony SRS.
pub fn prepare(root_vk: &[u8], config: &CompressConfig) -> Result<()> {
  match config.curve {
    Curve::Bn254 => prepare_for::<Bn254>(root_vk, config),
    Curve::Bls12381 => prepare_for::<Bls12381>(root_vk, config),
  }
}

fn prepare_for<C: KzgCurve>(
  root_vk: &[u8],
  config: &CompressConfig,
) -> Result<()> {
  let setup = &config.setup;
  let cache_root = config.fixed_cache.as_path();
  check_srs(setup)?;
  verifying_keys::release_root_layout(root_vk)?;
  fs::create_dir_all(cache_root)?;
  eprintln!("fixed cache ({}): {}", C::NAME, cache_root.display());
  let (mut first_setup, prepared, first_cache) =
    prepare_first_for::<C>(root_vk, setup, cache_root)?;
  report("first KZG", prepared);
  let mut first_setup = || -> Result<(Manifest<C>, Vec<FixedSetup<C>>)> {
    if let Some(derived) = first_setup.take() {
      return Ok(derived);
    }
    let parts = first_cache.setup_parts::<C>()?;
    Ok((first_manifest::<C>(&parts), parts))
  };

  if C::CURVE == Curve::Bn254 && setup.class() == SetupClass::Ignition {
    let recursive =
      wrap::VerifyingKey::<Bn254>::from_bytes(verifying_keys::RECURSIVE_VK)?;
    let height = recursive.system()?.circuits[0].preprocessed_height;
    let identity =
      verifying_keys::decode(verifying_keys::RECURSIVE_FRONTEND_ID)?;
    let cache =
      wrap::fixed_cache::<Bn254>(&identity, height, setup, cache_root)?;
    let prepared = match cache.check()? {
      Some(bytes) => Prepared::Present { bytes },
      None => {
        let (manifest, parts) = first_setup()?;
        let frontend = wrap::frontend::<C>(&manifest, parts, setup)?;
        if frontend.identity() != identity {
          return Err(
            format!(
              "derived recursive frontend {} differs from its pin",
              hex(frontend.identity())
            )
            .into(),
          );
        }
        let (_, prepared) = stage_and_promote(
          cache_root,
          &cache,
          "recursive-stage",
          |staging_root| {
            let (vk, _prepared) = frontend.prepared_key(setup, staging_root)?;
            Ok(vk)
          },
          |vk| {
            if vk.to_bytes()? != verifying_keys::RECURSIVE_VK {
              return Err("derived recursive key differs from its pin".into());
            }
            Ok(())
          },
        )?;
        prepared
      },
    };
    report("recursive KZG", prepared);
  } else {
    let (manifest, parts) = first_setup()?;
    let (_, prepared) = wrap::frontend::<C>(&manifest, parts, setup)?
      .prepared_key(setup, cache_root)?;
    report("recursive KZG", prepared);
  }
  Ok(())
}

/// Retired legacy Go/gnark PLONK setup helper; use `aiur_backend::plonk::native`.
pub fn prepare_plonk(_config: &CompressConfig) -> Result<()> {
  Err(super::plonk::retired_error())
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::kzg::Scalar;
  use multi_stark::{
    plonkish::CircuitBuilder,
    traits::{Algebra, Field},
  };

  fn compiled() -> multi_stark::plonkish::MultiStarkCircuit<Scalar> {
    let mut b = CircuitBuilder::new();
    let table =
      b.fixed_table("small", vec![vec![Scalar::ONE], vec![Scalar::TWO]]);
    let x = b.input("x");
    b.lookup(table, &[x]);
    let y = b.mul(x, x);
    b.expose_public(y);
    b.finish()
      .lower_to_multi_stark_sharded(Scalar::from_u8(94), 16)
      .unwrap()
      .merge_table_traces(16)
      .unwrap()
  }

  #[test]
  fn prepared_preprocessing_is_published_once_in_the_prover_format()
  -> Result<()> {
    let scratch = crate::test_support::TempDir::new("setup-publish");
    let root = scratch.join("cache");
    let compiled = compiled();
    let setup =
      crate::pipeline::setup::SetupSource::<Bn254>::development(b"setup", 63)?;
    let config = setup.config(16, 2, false)?;
    let cache = FixedCache::from_identity(&root, b"setup-fixture");
    assert_eq!(cache.check()?, None);
    let (parts, first) = cache.prepare(&config, &compiled)?;
    let Prepared::Published { bytes } = first else {
      panic!("expected a new entry, found {first:?}");
    };
    assert_eq!(cache.check()?, Some(bytes));
    let (again, second) = cache.prepare(&config, &compiled)?;
    assert_eq!(second, Prepared::Present { bytes });
    let encode = |parts: &[FixedSetup]| {
      bincode::serde::encode_to_vec(parts, bincode::config::standard()).unwrap()
    };
    assert_eq!(encode(&parts), encode(&again));
    assert_eq!(
      encode(&parts),
      encode(&super::super::prover::fixed_setup(&config, &compiled,)?)
    );
    // A stage restores the entry and reads its fixed columns in place.
    let staged = root.join("stage");
    let shape = cache.restore(&staged)?.ok_or("entry was not restored")?;
    assert_eq!(shape.heights.len(), compiled.num_circuits());
    let fixed = cache.fixed_directory(&staged)?;
    assert!(fixed.starts_with(cache.directory()));
    let read =
      super::super::prover::fixed_setup_in(&config, &compiled, &fixed)?;
    assert_eq!(encode(&parts), encode(&read));
    // Only the entry is left beside the staged stage: no partial directories.
    let names: Vec<_> = fs::read_dir(&root)?
      .map(|entry| Ok(entry?.file_name()))
      .collect::<Result<_>>()?;
    assert_eq!(names.len(), 2);
    // A damaged entry fails the check instead of being skipped.
    let checkpoint = cache.directory().join("kzg/fixed-0.bin");
    let mut bytes = fs::read(&checkpoint)?;
    *bytes.last_mut().unwrap() ^= 1;
    fs::remove_file(&checkpoint)?;
    fs::write(&checkpoint, bytes)?;
    assert!(cache.check().is_err());
    Ok(())
  }

  #[test]
  fn check_srs_and_stage_and_promote_prevent_unpinned_fixed_cache_poisoning()
  -> Result<()> {
    let scratch = crate::test_support::TempDir::new("n6-pin-before-publish");
    let fake_srs = scratch.join("corrupted-ignition.srs");
    fs::write(&fake_srs, b"not-the-released-ignition-srs")?;
    let err = check_srs(&SetupConfig::Ignition { srs: fake_srs })
      .expect_err("corrupted Ignition SRS must always be refused");
    assert!(
      err.to_string().contains("differs from the released Ignition SRS"),
      "unexpected check_srs error: {err}"
    );

    let root = scratch.join("cache");
    let compiled = compiled();
    let setup =
      crate::pipeline::setup::SetupSource::<Bn254>::development(b"n6", 63)?;
    let config = setup.config(16, 2, false)?;
    let identity = b"n6-staged-fixture";
    let target = FixedCache::from_identity(&root, identity);
    assert_eq!(target.check()?, None);

    // Pin failure must NOT publish or leave staging leftovers in `root`.
    let pin_err = stage_and_promote(
      &root,
      &target,
      "n6-stage",
      |staging_root| {
        let staged_cache = FixedCache::from_identity(staging_root, identity);
        let (parts, _) = staged_cache.prepare(&config, &compiled)?;
        Ok(parts)
      },
      |_| Err("simulated pin mismatch".into()),
    )
    .err()
    .expect("pin mismatch must fail");
    assert!(pin_err.to_string().contains("simulated pin mismatch"));
    assert_eq!(
      target.check()?,
      None,
      "failed pin check must never poison the shared FixedCache"
    );
    let entries: Vec<_> =
      fs::read_dir(&root)?.collect::<std::io::Result<_>>()?;
    assert!(
      entries.is_empty(),
      "failed stage_and_promote must leave cache root clean, found {}",
      entries.len()
    );

    // Passing pin check promotes atomically and validates via target.check().
    let (_, prepared) = stage_and_promote(
      &root,
      &target,
      "n6-stage",
      |staging_root| {
        let staged_cache = FixedCache::from_identity(staging_root, identity);
        let (parts, _) = staged_cache.prepare(&config, &compiled)?;
        Ok(parts)
      },
      |_| Ok(()),
    )?;
    let Prepared::Published { bytes } = prepared else {
      panic!("expected Published, got {prepared:?}");
    };
    assert_eq!(target.check()?, Some(bytes));
    Ok(())
  }
}
