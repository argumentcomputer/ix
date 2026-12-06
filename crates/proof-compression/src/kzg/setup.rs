//! Setup selection for BN254 (Aztec Ignition) and BLS12-381 (Filecoin
//! `challenge_19`), plus explicitly requested known-trapdoor development
//! setups for either curve.
//!
//! For BN254, the pinned Ignition anchors ([`super::srs::ignition`]) authorize
//! a gnark-format SRS file. For BLS12-381, the Filecoin policy loads an
//! authenticated prefix of the `challenge_19` ($2^{27}$) phase-one powers of
//! tau from the cache named by `IX_KZG_FILECOIN_CACHE` (or
//! `$IX_PARAMS_DIR/bls12-381-filecoin-challenge19/filecoin-prefix-2p27.bin`),
//! pinned by `IX_KZG_FILECOIN_MANIFEST` or the built-in `2^27` receipt.
use super::{
  PublicSetup, Srs, VerifierParams,
  curve::{Bls12381, Bn254, Curve, KzgCurve},
  field::CurveScalar,
  srs::{
    filecoin::{
      FILECOIN_PREFIX_2P27_MANIFEST_BLAKE3, filecoin_anchors,
      load_filecoin_cache,
    },
    gnark,
    ignition::{IGNITION_SRS_SHA256, ignition_anchors, ignition_parameters},
  },
};
use multi_stark::traits::TwoAdicField;
use sha2::{Digest, Sha256};
use std::ffi::OsString;
use std::fs;
use std::marker::PhantomData;
use std::path::{Path, PathBuf};

pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

/// The stage seed an installed ceremony file is probed with; ceremony setups
/// ignore it.
const PROBE_SEED: &[u8] = b"ix-kzg-setup-probe";
pub(crate) const IGNITION_SRS_VAR: &str = "IX_KZG_SRS";
pub(crate) const FILECOIN_CACHE_VAR: &str = "IX_KZG_FILECOIN_CACHE";
pub(crate) const FILECOIN_MANIFEST_VAR: &str = "IX_KZG_FILECOIN_MANIFEST";
pub(crate) const PARAMETERS_DIR_VAR: &str = "IX_PARAMS_DIR";
const IGNITION_DIRECTORY: &str = "bn254-ignition-main-197";
const IGNITION_FILE: &str = "srs.bin";
const FILECOIN_DIRECTORY: &str = "bls12-381-filecoin-challenge19";
const FILECOIN_FILE: &str = "filecoin-prefix-2p27.bin";

/// `IX_PARAMS_DIR`, else `$HOME/.ix/compression/params`.
fn parameters_directory_from(
  mut lookup: impl FnMut(&str) -> Option<OsString>,
) -> Option<PathBuf> {
  lookup(PARAMETERS_DIR_VAR).map(PathBuf::from).or_else(|| {
    lookup("HOME")
      .map(|home| PathBuf::from(home).join(".ix/compression/params"))
  })
}

fn parse_hex_32(name: &str, text: &str) -> Result<[u8; 32]> {
  let text = text.trim();
  let text = text.strip_prefix("0x").unwrap_or(text);
  if text.len() != 64 || !text.is_ascii() {
    return Err(format!("{name} must be a 64-character hex digest").into());
  }
  let mut out = [0u8; 32];
  for (i, slot) in out.iter_mut().enumerate() {
    *slot = u8::from_str_radix(&text[2 * i..2 * i + 2], 16)
      .map_err(|err| format!("{name} contains non-hex characters: {err}"))?;
  }
  Ok(out)
}

fn sha256_file(path: &Path) -> Result<[u8; 32]> {
  let mut file = fs::File::open(path)?;
  let mut hasher = Sha256::new();
  std::io::copy(&mut file, &mut hasher)?;
  Ok(hasher.finalize().into())
}

/// The trust class of verifier parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SetupClass {
  /// The pinned Aztec Ignition BN254 parameters.
  Ignition,
  /// Filecoin `challenge_19` ($2^{27}$) phase-one powers of tau for BLS12-381.
  Filecoin,
  /// A trapdoor derived from a seed; anyone can forge proofs.
  Development,
  /// A circuit-specific Groth16 key admitted independently of the proof.
  Groth16,
}

impl SetupClass {
  /// Match the complete setup identity and anchors authorized by the curve's
  /// production ceremony.
  pub fn of<C: KzgCurve>(params: &VerifierParams<C>) -> Self {
    match C::CURVE {
      Curve::Bn254 => {
        let Ok(actual) = params.to_bytes() else {
          return Self::Development;
        };
        let Ok(actual) = VerifierParams::<Bn254>::from_bytes(&actual) else {
          return Self::Development;
        };
        let release = ignition_parameters();
        if actual.public_setup == release.public_setup
          && actual.g1 == release.g1
          && actual.g2 == release.g2
          && actual.tau_g2 == release.tau_g2
        {
          Self::Ignition
        } else {
          Self::Development
        }
      },
      Curve::Bls12381 => {
        let Ok(actual) = params.to_bytes() else {
          return Self::Development;
        };
        let Ok(actual) = VerifierParams::<Bls12381>::from_bytes(&actual) else {
          return Self::Development;
        };
        let pinned = filecoin_anchors();
        if actual.public_setup == pinned.public_setup
          && actual.g1 == [pinned.g1[0], pinned.g1[1]]
          && actual.g2 == pinned.g2
          && actual.tau_g2 == pinned.tau_g2
        {
          Self::Filecoin
        } else {
          Self::Development
        }
      },
    }
  }

  pub fn label(self) -> &'static str {
    match self {
      Self::Ignition => "ignition",
      Self::Filecoin => "filecoin",
      Self::Groth16 => "groth16",
      Self::Development => "development",
    }
  }

  pub fn description(self) -> &'static str {
    match self {
      Self::Ignition => "the released Aztec Ignition BN254 powers of tau",
      Self::Filecoin => {
        "the Filecoin challenge_19 (2^27) BLS12-381 phase-one powers of tau"
      },
      Self::Groth16 => "an admitted Groth16 circuit-specific ceremony",
      Self::Development => {
        "a known-trapdoor development SRS (not production-secure)"
      },
    }
  }
}

fn bn254_development_refused<T>() -> Result<T> {
  Err(
    format!(
      "no BN254 Ignition SRS is installed; run `ix compress setup`, \
     set {IGNITION_SRS_VAR} to the released gnark SRS, or pass --dev-kzg-srs \
     to use the known-trapdoor development setup (not production-secure)"
    )
    .into(),
  )
}

fn bls12_381_development_refused<T>() -> Result<T> {
  Err(
    format!(
      "no BLS12-381 Filecoin challenge_19 SRS cache is installed; set \
     {FILECOIN_CACHE_VAR} to an authenticated prefix cache (optionally \
     {FILECOIN_MANIFEST_VAR} for a non-2^27 prefix), or pass --dev-kzg-srs \
     to use the known-trapdoor development setup (not production-secure)"
    )
    .into(),
  )
}

#[derive(Clone)]
pub enum SetupConfig {
  #[non_exhaustive]
  Ignition { srs: PathBuf },
  #[non_exhaustive]
  Filecoin { cache: PathBuf, manifest: [u8; 32] },
  #[non_exhaustive]
  Development { cache_directory: Option<PathBuf> },
}

impl SetupConfig {
  /// Select the release BN254 SRS or the explicitly requested development setup.
  pub fn from_env(development: bool) -> Result<Self> {
    Self::from_env_for_curve(Curve::Bn254, development)
  }

  /// Select the curve's ceremony SRS or the explicitly requested development setup.
  pub fn from_env_for_curve(curve: Curve, development: bool) -> Result<Self> {
    match curve {
      Curve::Bn254 => {
        Self::from_ignition_env(development, |name| std::env::var_os(name))
      },
      Curve::Bls12381 => {
        Self::from_filecoin_env(development, |name| std::env::var_os(name))
      },
    }
  }

  fn from_ignition_env(
    development: bool,
    mut lookup: impl FnMut(&str) -> Option<OsString>,
  ) -> Result<Self> {
    if development {
      return Ok(Self::Development {
        cache_directory: lookup("IX_KZG_SRS_CACHE").map(PathBuf::from),
      });
    }
    let path = lookup(IGNITION_SRS_VAR).map(PathBuf::from).or_else(|| {
      parameters_directory_from(&mut lookup)
        .map(|directory| directory.join(IGNITION_DIRECTORY).join(IGNITION_FILE))
    });
    let Some(srs) = path.filter(|path| path.is_file()) else {
      return bn254_development_refused();
    };
    if sha256_file(&srs)?
      != parse_hex_32("IGNITION_SRS_SHA256", IGNITION_SRS_SHA256)?
    {
      return Err(
        format!(
          "{} differs from the released Ignition SRS; delete it or fix {IGNITION_SRS_VAR} and rerun",
          srs.display()
        )
        .into(),
      );
    }
    let config = Self::Ignition { srs };
    config.for_stage::<Bn254>(PROBE_SEED, 2)?.srs(2, false)?;
    Ok(config)
  }

  fn from_filecoin_env(
    development: bool,
    mut lookup: impl FnMut(&str) -> Option<OsString>,
  ) -> Result<Self> {
    if development {
      return Ok(Self::Development {
        cache_directory: lookup("IX_KZG_SRS_CACHE").map(PathBuf::from),
      });
    }
    let path = lookup(FILECOIN_CACHE_VAR).map(PathBuf::from).or_else(|| {
      parameters_directory_from(&mut lookup)
        .map(|directory| directory.join(FILECOIN_DIRECTORY).join(FILECOIN_FILE))
    });
    let Some(cache) = path.filter(|path| path.is_file()) else {
      return bls12_381_development_refused();
    };
    let manifest = match lookup(FILECOIN_MANIFEST_VAR) {
      Some(value) => {
        let text = value
          .to_str()
          .ok_or(format!("{FILECOIN_MANIFEST_VAR} must be valid UTF-8"))?;
        parse_hex_32(FILECOIN_MANIFEST_VAR, text)?
      },
      None => FILECOIN_PREFIX_2P27_MANIFEST_BLAKE3,
    };
    let config = Self::Filecoin { cache, manifest };
    config.for_stage::<Bls12381>(PROBE_SEED, 2)?.srs(2, false)?;
    Ok(config)
  }

  pub fn class(&self) -> SetupClass {
    match self {
      Self::Ignition { .. } => SetupClass::Ignition,
      Self::Filecoin { .. } => SetupClass::Filecoin,
      Self::Development { .. } => SetupClass::Development,
    }
  }

  /// The setup source for a stage of trace height `height`; `seed` selects
  /// the development trapdoor and is ignored by the ceremony setups.
  pub(crate) fn for_stage<C: KzgCurve>(
    &self,
    seed: &[u8],
    height: usize,
  ) -> Result<SetupSource<C>> {
    if height < 2
      || !height.is_power_of_two()
      || height.ilog2() as usize > CurveScalar::<C>::TWO_ADICITY
    {
      return Err("invalid trace height".into());
    }
    match self {
      Self::Ignition { srs } => {
        if C::CURVE != Curve::Bn254 {
          return Err(
            "BN254 Ignition SRS cannot be used with BLS12-381".into(),
          );
        }
        let source = SetupSource::<C>::ignition(srs.clone())?;
        source.check_height(height)?;
        Ok(source)
      },
      Self::Filecoin { cache, manifest } => {
        if C::CURVE != Curve::Bls12381 {
          return Err(
            "BLS12-381 Filecoin SRS cannot be used with BN254".into(),
          );
        }
        let source = SetupSource::<C>::filecoin(cache.clone(), *manifest)?;
        source.check_height(height)?;
        Ok(source)
      },
      Self::Development { cache_directory } => {
        let mut source = SetupSource::<C>::development(seed, height - 1)?;
        if let Some(directory) = cache_directory {
          source = source.with_cache_directory(directory.clone());
        }
        Ok(source)
      },
    }
  }
}

#[derive(Clone)]
enum Policy {
  Development { seed: Vec<u8>, cache_directory: Option<PathBuf> },
  Ignition { srs: PathBuf },
  Filecoin { cache: PathBuf, manifest: [u8; 32] },
}

pub(crate) struct SetupSource<C: KzgCurve = Bn254> {
  policy: Policy,
  public_setup: PublicSetup,
  _curve: PhantomData<C>,
}

impl<C: KzgCurve> Clone for SetupSource<C> {
  fn clone(&self) -> Self {
    Self {
      policy: self.policy.clone(),
      public_setup: self.public_setup,
      _curve: PhantomData,
    }
  }
}

impl<C: KzgCurve> SetupSource<C> {
  pub(crate) fn development(
    seed: &[u8],
    public_max_degree: usize,
  ) -> Result<Self> {
    if public_max_degree < 1 || public_max_degree.checked_add(1).is_none() {
      return Err("invalid public degree allowance".into());
    }
    Ok(Self {
      policy: Policy::Development {
        seed: seed.to_vec(),
        cache_directory: None,
      },
      public_setup: PublicSetup::known_trapdoor_for::<C>(
        public_max_degree,
        seed,
      ),
      _curve: PhantomData,
    })
  }

  pub(crate) fn ignition(srs: PathBuf) -> Result<Self> {
    if C::CURVE != Curve::Bn254 {
      return Err("Ignition setup is only valid for BN254".into());
    }
    Ok(Self {
      public_setup: ignition_parameters().public_setup,
      policy: Policy::Ignition { srs },
      _curve: PhantomData,
    })
  }

  pub(crate) fn filecoin(cache: PathBuf, manifest: [u8; 32]) -> Result<Self> {
    if C::CURVE != Curve::Bls12381 {
      return Err("Filecoin setup is only valid for BLS12-381".into());
    }
    Ok(Self {
      public_setup: filecoin_anchors().public_setup,
      policy: Policy::Filecoin { cache, manifest },
      _curve: PhantomData,
    })
  }

  /// Serve development parameters from a shared directory of cached
  /// files, keyed by prefix length and seed, instead of regenerating them.
  pub(crate) fn with_cache_directory(mut self, directory: PathBuf) -> Self {
    match &mut self.policy {
      Policy::Development { cache_directory, .. } => {
        *cache_directory = Some(directory);
      },
      Policy::Ignition { .. } | Policy::Filecoin { .. } => {},
    }
    self
  }

  #[cfg(test)]
  fn class(&self) -> SetupClass {
    match self.policy {
      Policy::Development { .. } => SetupClass::Development,
      Policy::Ignition { .. } => SetupClass::Ignition,
      Policy::Filecoin { .. } => SetupClass::Filecoin,
    }
  }

  fn check_height(&self, height: usize) -> Result<()> {
    if height < 2
      || !height.is_power_of_two()
      || height.ilog2() as usize > CurveScalar::<C>::TWO_ADICITY
      || height - 1 > self.public_setup.max_degree
    {
      return Err("trace height exceeds public setup allowance".into());
    }
    Ok(())
  }

  /// The powers for a trace of `height` rows, or only the verifier's
  /// anchors `[G, τG]`, `H`, `τH` when `verify_only`.
  #[tracing::instrument(level = "info", skip_all, name = "compression/setup")]
  pub(crate) fn srs(&self, height: usize, verify_only: bool) -> Result<Srs<C>> {
    self.check_height(height)?;
    let length = if verify_only { 2 } else { height };
    match &self.policy {
      Policy::Ignition { .. } if verify_only => {
        convert_srs::<Bn254, C>(ignition_anchors())
      },
      Policy::Ignition { srs } => {
        let srs = gnark::load(srs, length, self.public_setup)?;
        if SetupClass::of(&VerifierParams::from_srs(&srs))
          != SetupClass::Ignition
        {
          return Err(
            "SRS anchors differ from the pinned Ignition parameters".into(),
          );
        }
        convert_srs::<Bn254, C>(srs)
      },
      Policy::Filecoin { .. } if verify_only => {
        convert_srs::<Bls12381, C>(filecoin_anchors())
      },
      Policy::Filecoin { cache, manifest } => {
        let srs = load_filecoin_cache(cache, *manifest, length)?;
        if SetupClass::of(&VerifierParams::from_srs(&srs))
          != SetupClass::Filecoin
        {
          return Err(
            "SRS anchors differ from the pinned Filecoin challenge_19 parameters"
              .into(),
          );
        }
        convert_srs::<Bls12381, C>(srs)
      },
      Policy::Development { seed, cache_directory } => {
        if !verify_only && let Some(directory) = cache_directory {
          return Ok(Srs::<C>::unsafe_dev_setup_prefix_in_cache_directory(
            length,
            self.public_setup.max_degree,
            seed,
            directory,
          )?);
        }
        Ok(Srs::<C>::unsafe_dev_setup_prefix(
          length,
          self.public_setup.max_degree,
          seed,
        ))
      },
    }
  }
}

/// Safe type-level cast between identical `Srs<From>` and `Srs<To>` verified
/// at runtime via `From::CURVE == To::CURVE` and `Any::downcast`.
fn convert_srs<From: KzgCurve, To: KzgCurve>(
  srs: Srs<From>,
) -> Result<Srs<To>> {
  let boxed: Box<dyn std::any::Any> = Box::new(srs);
  boxed
    .downcast::<Srs<To>>()
    .map(|b| *b)
    .map_err(|_unmatched| "curve mismatch while loading ceremony SRS".into())
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::test_support::TempDir;

  fn check_development_views<C: KzgCurve>() -> Result<()> {
    let setup = SetupSource::<C>::development(b"setup-views", 63)?;
    let prover = setup.srs(64, false)?;
    let verifier = setup.srs(64, true)?;
    assert_eq!(prover.public_setup, verifier.public_setup);
    assert_eq!(prover.max_len(), 64);
    assert_eq!(verifier.max_len(), 2);
    assert_eq!(prover.g1[..2], verifier.g1[..]);
    assert_eq!(prover.tau_g2, verifier.tau_g2);
    assert_ne!(
      SetupSource::<C>::development(b"other", 63)?.srs(64, true)?.tau_g2,
      verifier.tau_g2
    );
    assert_ne!(
      SetupSource::<C>::development(b"setup-views", 127)?
        .srs(64, true)?
        .public_setup,
      verifier.public_setup
    );
    assert!(setup.srs(128, true).is_err());
    Ok(())
  }

  #[test]
  fn development_prover_and_verifier_views_share_anchors() -> Result<()> {
    check_development_views::<Bn254>()?;
    check_development_views::<Bls12381>()?;
    Ok(())
  }

  #[test]
  fn cache_directory_yields_the_generated_parameters() -> Result<()> {
    let dir = TempDir::new("setup-cache-dir");
    let generated = SetupSource::<Bn254>::development(b"setup-cache", 63)?;
    let directory = SetupSource::<Bn254>::development(b"setup-cache", 63)?
      .with_cache_directory(dir.join("shared"));
    let a = generated.srs(64, false)?;
    let b = directory.srs(64, false)?;
    let c = directory.srs(64, false)?;
    assert_eq!(a.g1, b.g1);
    assert_eq!(b.g1, c.g1);
    assert_eq!(a.public_setup, c.public_setup);
    assert_eq!(fs::read_dir(dir.join("shared"))?.count(), 1);
    Ok(())
  }

  #[test]
  fn setup_rejects_unsupported_trace_heights() -> Result<()> {
    let max_height = 1usize << crate::kzg::Scalar::TWO_ADICITY;
    let source =
      SetupSource::<Bn254>::development(PROBE_SEED, max_height * 2 - 1)?;
    assert!(source.srs(max_height, true).is_ok());
    assert!(source.srs(max_height * 2, true).is_err());
    assert!(source.srs(3, true).is_err());
    assert!(
      SetupConfig::from_env(true)?
        .for_stage::<Bn254>(PROBE_SEED, max_height * 2)
        .is_err()
    );
    Ok(())
  }

  #[test]
  fn filecoin_fixture_loads_classifies_and_rejects_cross_curve() -> Result<()> {
    use crate::kzg::srs::filecoin::{
      FILECOIN_PREFIX_2P8_FIXTURE, FILECOIN_PREFIX_2P8_MANIFEST_BLAKE3,
    };
    let fixture = PathBuf::from(FILECOIN_PREFIX_2P8_FIXTURE);
    let manifest = FILECOIN_PREFIX_2P8_MANIFEST_BLAKE3;
    let config = SetupConfig::Filecoin { cache: fixture.clone(), manifest };
    assert_eq!(config.class(), SetupClass::Filecoin);
    assert!(config.for_stage::<Bn254>(PROBE_SEED, 256).is_err());
    let source = config.for_stage::<Bls12381>(PROBE_SEED, 256)?;
    assert_eq!(source.class(), SetupClass::Filecoin);
    let srs = source.srs(256, false)?;
    srs.validate()?;
    let params = VerifierParams::from_srs(&srs);
    assert_eq!(SetupClass::of(&params), SetupClass::Filecoin);
    assert_eq!(source.srs(256, true)?.g1[..], srs.g1[..2]);
    let err = SetupConfig::from_filecoin_env(false, |_| None).err().unwrap();
    assert!(err.to_string().contains(FILECOIN_CACHE_VAR));
    let loaded = SetupConfig::from_filecoin_env(false, |name| match name {
      FILECOIN_CACHE_VAR => Some(fixture.as_os_str().to_os_string()),
      FILECOIN_MANIFEST_VAR => {
        Some(blake3::Hash::from_bytes(manifest).to_hex().as_str().into())
      },
      _ => None,
    })?;
    assert_eq!(loaded.class(), SetupClass::Filecoin);
    Ok(())
  }

  #[test]
  fn pinned_ignition_parameters_fix_identity_degree_and_anchors() -> Result<()>
  {
    let release = ignition_parameters();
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
    let source =
      SetupSource::<Bn254>::ignition(PathBuf::from("absent-srs.bin"))?;
    assert_eq!(source.class(), SetupClass::Ignition);
    assert_eq!(source.srs(8, true)?.g1, release.g1);
    assert!(source.srs(8, false).is_err());
    assert!(SetupSource::<Bls12381>::ignition(PathBuf::new()).is_err());
    Ok(())
  }

  #[test]
  fn ignition_anchors_do_not_depend_on_path_or_stage() -> Result<()> {
    let a = SetupConfig::Ignition { srs: PathBuf::from("a.bin") }
      .for_stage::<Bn254>(PROBE_SEED, 8)?;
    let b = SetupConfig::Ignition { srs: PathBuf::from("b.bin") }
      .for_stage::<Bn254>(b"other-stage", 8)?;
    let (a, b) = (a.srs(8, true)?, b.srs(8, true)?);
    assert_eq!(a.g1, b.g1);
    assert_eq!(a.tau_g2, b.tau_g2);
    assert_eq!(a.public_setup, b.public_setup);
    Ok(())
  }

  #[test]
  fn missing_release_requires_explicit_development() -> Result<()> {
    let error = SetupConfig::from_ignition_env(false, |_| None).err().unwrap();
    assert!(error.to_string().contains("compress setup"));
    let config = SetupConfig::from_ignition_env(true, |name| {
      assert_eq!(name, "IX_KZG_SRS_CACHE");
      Some("development-cache".into())
    })?;
    assert_eq!(config.class(), SetupClass::Development);
    assert_eq!(
      config.for_stage::<Bn254>(PROBE_SEED, 8)?.srs(8, true)?.tau_g2,
      SetupSource::<Bn254>::development(PROBE_SEED, 7)?.srs(8, true)?.tau_g2
    );
    Ok(())
  }

  #[test]
  fn from_ignition_env_rejects_spoofed_or_corrupted_srs() -> Result<()> {
    use ark_ff::{BigInteger, PrimeField};

    let dir = TempDir::new("ignition-srs-sha256");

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
    let release = ignition_parameters();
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
  fn installed_gnark_srs_matches_release() -> Result<()> {
    let config = SetupConfig::from_env(false)?;
    let source = config.for_stage::<Bn254>(PROBE_SEED, 1024)?;
    let srs = source.srs(1024, false)?;
    srs.validate()?;
    assert_eq!(
      SetupClass::of(&VerifierParams::from_srs(&srs)),
      SetupClass::Ignition
    );
    Ok(())
  }
}
