//! Terminal `Cryptix.CertiWHIR` Option D2 (`WHIR-in-WHIR`, Option A `m_4 = 23`,
//! `F9 04` transparent `< 512,000 B` / `F9 05` ZOOK MSB-blinded ZK `< 560,000 B`)
//! configuration, bound proving, and verification integration for `ix-prover`.
//!
//! Links W2's `whir-prover` (`../Cryptix/whir-prover`, real unforgeable `Hop 3`
//! `PROG_VERIFY_BATCH_V7` + `Hop 4` `WhirVerAir`), enforces exact `Ix 0.6.0`
//! framing (`[0xF9, 0x04, 0x00, 0x06]` / `[0xF9, 0x05, 0x00, 0x06]`), strict
//! mode-aware envelope caps, `64 B` keyed `BLAKE2b-512` leaf salts, and the
//! `zk_seed.len() >= 32` entropy floor on caller-supplied seeds.
//!
//! All legacy dummy `hop4_witness_for_root_claim` / `prove_terminal_root` stubs
//! have been removed: [`prove_bound_root_d2`] and [`verify_hop4`] exclusively
//! prove and verify cryptographically bound Option D2 `WhirEnvelopeHeaderV2`
//! (`envelopeVersion = 2`) envelopes!

use stark_key::security::check_v7_zk_seed;
pub use whir_prover::{
  Digest64, Ext5, HEADER_TRANSPARENT as WHIR_TRANSPARENT_HEADER,
  HEADER_ZK as WHIR_ZK_HEADER, Hop4ProofStats, Val, WhirParams, WhirProofStats,
};

use crate::whir_d2::{
  Hop4Preset, WhirD2CompressConfig, WhirD2Compressor, WhirEnvelopeHeaderV2,
  max_envelope_bytes_for_mode,
};

/// Strict `< 500 KiB` (`512_000` bytes) terminal `F9 04` transparent proof ceiling.
pub const WHIR_MAX_PROOF_BYTES: usize =
  whir_prover::WHIR_MAX_TRANSPARENT_ENVELOPE_BYTES;

/// Strict `< 550 KiB` (`560_000` bytes) terminal `F9 05` ZK proof ceiling (Option A `m_4 = 23`).
pub const WHIR_MAX_ZK_PROOF_BYTES: usize = whir_prover::WHIR_MAX_ENVELOPE_BYTES;

/// Default production 128-bit PQ transparent query PoW grinding bits (`qpow = 28`).
pub const WHIR_DEFAULT_QUERY_POW_BITS: usize = 28;

/// Per-leaf keyed `BLAKE2b-512` salt width (`64 B`) in `v7-whir-128-zk` (`F9 05`).
pub const WHIR_ZK_LEAF_SALT_BYTES: usize =
  whir_prover::wire::ZK_LEAF_SALT_BYTES;

/// Locked 128-bit PQ terminal Option D2 `CertiWHIR` parameter families.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WhirPreset {
  /// `v7-J`: Option A `m_4 = 23` (`~449.2 KiB` trans, `~525.9 KiB` ZK).
  V7J,
  /// `CDHZ25`: Option A `m_4 = 23` (`~460.3 KiB` trans, `~527.5 KiB` ZK).
  Cdhz25,
}

impl WhirPreset {
  pub const fn name(self) -> &'static str {
    match self {
      Self::V7J => "v7-J",
      Self::Cdhz25 => "CDHZ25",
    }
  }

  pub const fn to_d2_preset(self) -> Hop4Preset {
    match self {
      Self::V7J => Hop4Preset::V7J,
      Self::Cdhz25 => Hop4Preset::Cdhz25,
    }
  }

  pub fn parse(raw: &str) -> Result<Self, String> {
    match raw.to_ascii_lowercase().as_str() {
      "v7-j" | "v7j" => Ok(Self::V7J),
      "cdhz25" => Ok(Self::Cdhz25),
      other => Err(format!(
        "unknown CertiWHIR preset {other:?} (expected `v7-j` or `cdhz25`)"
      )),
    }
  }

  pub fn transparent_params(self, query_pow_bits: usize) -> WhirParams {
    match self {
      Self::V7J => WhirParams::hop4_v7_j_transparent(query_pow_bits),
      Self::Cdhz25 => WhirParams::hop4_cdhz25_transparent(query_pow_bits),
    }
  }

  pub fn zk_params(self, query_pow_bits: usize) -> WhirParams {
    match self {
      Self::V7J => WhirParams::hop4_v7_j_zk(query_pow_bits),
      Self::Cdhz25 => WhirParams::hop4_cdhz25_zk(query_pow_bits),
    }
  }

  pub fn params(self, mode: WhirMode, query_pow_bits: usize) -> WhirParams {
    match mode {
      WhirMode::Transparent => self.transparent_params(query_pow_bits),
      WhirMode::Zk => self.zk_params(query_pow_bits),
    }
  }
}

/// Terminal `CertiWHIR` wire/proving mode (`F9 04` transparent vs `F9 05` ZK).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WhirMode {
  /// Transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`).
  Transparent,
  /// Hiding ZOOK MSB-blinded `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`,
  /// `64 B` keyed `BLAKE2b-512` leaf salts, `< 560,000 B`).
  Zk,
}

impl WhirMode {
  pub const fn header(self) -> [u8; 4] {
    match self {
      Self::Transparent => WHIR_TRANSPARENT_HEADER,
      Self::Zk => WHIR_ZK_HEADER,
    }
  }

  pub const fn is_zk(self) -> bool {
    matches!(self, Self::Zk)
  }

  pub const fn max_envelope_bytes(self) -> usize {
    max_envelope_bytes_for_mode(self.is_zk())
  }

  pub const fn label(self) -> &'static str {
    match self {
      Self::Transparent => "v7-whir-128 (F9 04)",
      Self::Zk => "v7-whir-128-zk (F9 05)",
    }
  }

  pub fn parse(raw: &str) -> Result<Self, String> {
    match raw.to_ascii_lowercase().as_str() {
      "transparent" | "f904" | "v7-whir-128" => Ok(Self::Transparent),
      "zk" | "f905" | "v7-whir-128-zk" => Ok(Self::Zk),
      other => Err(format!(
        "unknown CertiWHIR mode {other:?} (expected `transparent` or `zk`)"
      )),
    }
  }
}

/// Detect the terminal `CertiWHIR` mode from a proof's 4-byte framing header.
pub fn detect_whir_mode(proof: &[u8]) -> Option<WhirMode> {
  if proof.starts_with(&WHIR_TRANSPARENT_HEADER) {
    Some(WhirMode::Transparent)
  } else if proof.starts_with(&WHIR_ZK_HEADER) {
    Some(WhirMode::Zk)
  } else {
    None
  }
}

/// Execution device for terminal `CertiWHIR` proving.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum WhirDevice {
  #[default]
  Cpu,
  Cuda(i32),
}

impl WhirDevice {
  pub const fn from_option(device: Option<i32>) -> Self {
    match device {
      None => Self::Cpu,
      Some(id) => Self::Cuda(id),
    }
  }

  pub fn validate(self) -> Result<(), String> {
    if let Self::Cuda(id) = self {
      if id < 0 {
        return Err(format!("negative CUDA device {id}"));
      }
      #[cfg(not(feature = "cuda"))]
      {
        return Err(
          "CUDA device requested for CertiWHIR from a CPU build; build with --features cuda"
            .into(),
        );
      }
    }
    Ok(())
  }

  pub fn label(self) -> String {
    match self {
      Self::Cpu => "CPU".into(),
      Self::Cuda(id) => format!("CUDA:{id}"),
    }
  }
}

/// Complete configuration for terminal Hop-4 Option D2 `CertiWHIR` proving & verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirConfig {
  pub preset: Option<WhirPreset>,
  pub mode: WhirMode,
  pub params: WhirParams,
  pub device: WhirDevice,
  pub enforce_max_proof_bytes: bool,
}

impl WhirConfig {
  /// Locked production Option A `v7-J` transparent Hop-4 config (`m_4 = 23, qpow = 28`).
  pub fn v7_j_transparent() -> Self {
    Self::from_preset(WhirPreset::V7J, WhirMode::Transparent, 28)
  }

  /// Locked production Option A `v7-J` ZOOK MSB ZK Hop-4 config (`m_4 = 23, qpow = 32`).
  pub fn v7_j_zk() -> Self {
    Self::from_preset(WhirPreset::V7J, WhirMode::Zk, 32)
  }

  /// Locked production Option A `CDHZ25` transparent Hop-4 config (`m_4 = 23, qpow = 28`).
  pub fn cdhz25_transparent() -> Self {
    Self::from_preset(WhirPreset::Cdhz25, WhirMode::Transparent, 28)
  }

  /// Locked production Option A `CDHZ25` ZOOK MSB ZK Hop-4 config (`m_4 = 23, qpow = 34`).
  pub fn cdhz25_zk() -> Self {
    Self::from_preset(WhirPreset::Cdhz25, WhirMode::Zk, 34)
  }

  pub fn from_preset(
    preset: WhirPreset,
    mode: WhirMode,
    query_pow_bits: usize,
  ) -> Self {
    Self {
      preset: Some(preset),
      mode,
      params: preset.params(mode, query_pow_bits),
      device: WhirDevice::Cpu,
      enforce_max_proof_bytes: true,
    }
  }

  /// Custom parameter configuration (for small-domain tests and diagnostics).
  pub fn custom(mode: WhirMode, params: WhirParams) -> Self {
    Self {
      preset: None,
      mode,
      params,
      device: WhirDevice::Cpu,
      enforce_max_proof_bytes: true,
    }
  }

  #[must_use]
  pub const fn with_device(mut self, device: WhirDevice) -> Self {
    self.device = device;
    self
  }

  #[must_use]
  pub const fn with_max_proof_bytes_enforced(mut self, enforce: bool) -> Self {
    self.enforce_max_proof_bytes = enforce;
    self
  }

  pub fn validate(&self) -> Result<(), String> {
    self.device.validate()?;
    match self.mode {
      WhirMode::Transparent => {
        self.params.validate().map_err(|e| format!("invalid WHIR params: {e:?}"))
      },
      WhirMode::Zk => self
        .params
        .validate_zk()
        .map_err(|e| format!("invalid WHIR-ZK params: {e:?}")),
    }
  }
}

/// Verified output of bound Option D2 terminal `CertiWHIR` proving (`F9 04` or `F9 05`).
#[derive(Clone, Debug)]
pub struct WhirHop4Proof {
  pub mode: WhirMode,
  pub preset: Option<WhirPreset>,
  pub params: WhirParams,
  pub proof: Vec<u8>,
  pub root0: Digest64,
  pub stats: Hop4ProofStats,
  /// Intermediate verified standalone `F9 04` Transparent envelope (`< 512,000 B`)
  /// emitted alongside `F9 05` ZK when `via_m24_bridge` runs (`Hop 3 -> Hop 4a -> Hop 4b`).
  pub hop4a_transparent_proof: Option<Vec<u8>>,
}

/// Prove and self-verify a real cryptographically bound Option D2 (`WHIR-in-WHIR`,
/// `WhirEnvelopeHeaderV2`) proof for a Pure Protocol `v7` `PinnedBatchProof`
/// (`1 <= shard_count <= 8`), running live `Hop 3` (`PROG_VERIFY_BATCH_V7`) and
/// `Hop 4` (`WhirVerAir`, direct or `Hop 4a -> Hop 4b` bridged) inside `whir-prover`.
///
/// Fails closed if `config.preset` is `None` (`WhirConfig::custom`) or if
/// `config.params.query_pow_bits` disagrees with the locked Option A production preset
/// (P2-3: never silently overrides caller geometry). When `config.mode` is ZK and
/// `zk_seed` is `None`, draws fresh 32-byte OS CSPRNG entropy via `fill_os_csprng_seed`.
pub fn prove_bound_root_d2(
  config: &WhirConfig,
  aggr_vk_bytes: &[u8],
  claims_bytes: &[u8],
  batch_proof_bytes: &[u8],
  shard_count: usize,
  zk_seed: Option<&[u8]>,
  require_pinned_vk: bool,
) -> Result<WhirHop4Proof, String> {
  prove_bound_root_d2_with_tier(
    config,
    aggr_vk_bytes,
    claims_bytes,
    batch_proof_bytes,
    shard_count,
    zk_seed,
    require_pinned_vk,
    None,
  )
}

/// Variant of [`prove_bound_root_d2`] supporting an explicit `Hop3Tier` override
/// (e.g. `Some(Hop3Tier::Shards5)` `m = 26` for `Hop 2.5` narrow-tiling 1-shard proofs).
#[allow(clippy::too_many_arguments)]
pub fn prove_bound_root_d2_with_tier(
  config: &WhirConfig,
  aggr_vk_bytes: &[u8],
  claims_bytes: &[u8],
  batch_proof_bytes: &[u8],
  shard_count: usize,
  zk_seed: Option<&[u8]>,
  require_pinned_vk: bool,
  hop3_tier_override: Option<crate::whir_d2::Hop3Tier>,
) -> Result<WhirHop4Proof, String> {
  config.validate()?;
  let preset = config.preset.ok_or_else(|| {
    "prove_bound_root_d2 requires a locked Option D2 preset (v7-j or cdhz25), not WhirConfig::custom"
      .to_owned()
  })?;
  let d2_preset = preset.to_d2_preset();
  let tier = match hop3_tier_override {
    Some(ov) => ov,
    None => crate::whir_d2::Hop3Tier::select_for_shards(shard_count)
      .map_err(|e| e.to_string())?,
  };
  let expected_qpow: usize = if !config.mode.is_zk() && !matches!(tier, crate::whir_d2::Hop3Tier::Shard1) {
    usize::from(crate::whir_d2::WHIR_PROD_M24_TRANS_QPOW)
  } else {
    usize::from(d2_preset.expected_prod_query_pow_bits(config.mode.is_zk()))
  };
  if config.params.query_pow_bits != expected_qpow {
    return Err(format!(
      "prove_bound_root_d2 refuses mismatched query_pow_bits={} for locked Option A preset {} ({}, tier={}): expected {}",
      config.params.query_pow_bits,
      preset.name(),
      config.mode.label(),
      tier.name(),
      expected_qpow,
    ));
  }
  let seed_arr: Option<[u8; 32]> = if config.mode.is_zk() {
    match zk_seed {
      Some(raw) => {
        check_v7_zk_seed(raw)?;
        let mut arr = [0u8; 32];
        arr.copy_from_slice(&raw[..32]);
        Some(arr)
      },
      None => Some(crate::whir_d2::fill_os_csprng_seed()?),
    }
  } else {
    None
  };
  let d2_cfg = WhirD2CompressConfig {
    preset: d2_preset,
    mode: config.mode,
    device: config.device,
    zk_seed: seed_arr,
    require_pinned_vk,
    enforce_size_cap: config.enforce_max_proof_bytes,
    enforce_prod_geometry: true,
    panel_cols: None,
    hop3_tier_override,
  };
  let comp = WhirD2Compressor::with_live_backend(d2_cfg);
  let out = comp
    .compress_batch_proof(aggr_vk_bytes, claims_bytes, batch_proof_bytes, shard_count)
    .map_err(|e| e.to_string())?;
  Ok(WhirHop4Proof {
    mode: config.mode,
    preset: config.preset,
    params: out.header.hop4_whir_params(),
    proof: out.envelope,
    root0: out.hop4_root0,
    stats: out.stats,
    hop4a_transparent_proof: out.hop4a_transparent_envelope,
  })
}

/// Verify a bound Option D2 `WhirEnvelopeHeaderV2` proof (`F9 04` transparent or
/// `F9 05` ZOOK MSB-blinded ZK) fail-closed on CPU via `whir_prover::verify_hop4_bound_envelope_bridged`,
/// rejecting legacy `v1` stubs, oversized envelopes, wrong mode/preset, and tampered proofs.
pub fn verify_hop4(
  config: &WhirConfig,
  proof: &[u8],
) -> Result<(Digest64, f64), String> {
  let enforce_prod = config.preset.is_some();
  let hdr = WhirEnvelopeHeaderV2::decode(
    proof,
    enforce_prod,
    config.enforce_max_proof_bytes,
  )
  .map_err(|e| e.to_string())?;
  if hdr.zk != config.mode.is_zk() {
    return Err(format!(
      "CertiWHIR mode mismatch: expected {}, got {}",
      config.mode.label(),
      if hdr.zk { "ZK (F9 05)" } else { "transparent (F9 04)" }
    ));
  }
  if let Some(expected_preset) = config.preset
    && hdr.preset != expected_preset.to_d2_preset()
  {
    return Err(format!(
      "CertiWHIR preset mismatch: expected {}, got {}",
      expected_preset.name(),
      hdr.preset.name()
    ));
  }
  let custom_h4 = if enforce_prod { None } else { Some(&config.params) };
  let (_, root0, verify_ms) = whir_prover::verify_hop4_bound_envelope_bridged(
    proof,
    &hdr.inner_vk_digest_64,
    &hdr.claim_digest_64,
    None,
    None,
    None,
    custom_h4,
    enforce_prod,
  )
  .map_err(|e| format!("CertiWHIR Option D2 verify failed: {e:?}"))?;
  Ok((root0, verify_ms))
}

/// Output of direct multi-column `CertiWHIR` PCS opening (`prove_whir_columns`).
#[derive(Clone, Debug)]
pub struct WhirMultiProof {
  pub mode: WhirMode,
  pub proof: Vec<u8>,
  pub root0: Digest64,
  pub targets: Vec<Ext5>,
  pub stats: WhirProofStats,
}

/// Prove multi-column `CertiWHIR` PCS opening directly (`F9 04` transparent or
/// `F9 05` ZOOK MSB-blinded ZK) over `cols` at `eval_point`.
pub fn prove_whir_columns(
  config: &WhirConfig,
  cols: &[Vec<Val>],
  eval_point: &[Ext5],
  zk_seed: Option<&[u8]>,
) -> Result<WhirMultiProof, String> {
  config.validate()?;
  let seed_arr: Option<[u8; 32]> = if config.mode.is_zk() {
    match zk_seed {
      Some(raw) => {
        check_v7_zk_seed(raw)?;
        let mut arr = [0u8; 32];
        arr.copy_from_slice(&raw[..32]);
        Some(arr)
      },
      None => Some(crate::whir_d2::fill_os_csprng_seed()?),
    }
  } else {
    None
  };
  if cols.len() != config.params.num_cols {
    return Err(format!(
      "column count {} != params.num_cols {}",
      cols.len(),
      config.params.num_cols
    ));
  }
  if eval_point.len() != config.params.log_n {
    return Err(format!(
      "eval_point len {} != params.log_n {}",
      eval_point.len(),
      config.params.log_n
    ));
  }
  let (proof, root0, targets, stats) = match config.device {
    WhirDevice::Cpu => match config.mode {
      WhirMode::Transparent => {
        whir_prover::prove_whir(&config.params, cols, eval_point, true)
      },
      WhirMode::Zk => {
        let (p, r0, targets, _mask_target, stats) =
          whir_prover::prove_whir_zk_seeded(
            &config.params,
            cols,
            eval_point,
            true,
            seed_arr.as_ref(),
          );
        (p, r0, targets, stats)
      },
    },
    WhirDevice::Cuda(id) => {
      #[cfg(feature = "cuda")]
      {
        let ctx = whir_prover::CudaContext::new(id);
        match config.mode {
          WhirMode::Transparent => ctx
            .prove_whir(&config.params, cols, eval_point, true)
            .map_err(|e| format!("CertiWHIR CUDA prove failed: {e}"))?,
          WhirMode::Zk => ctx
            .prove_whir_zk_seeded(
              &config.params,
              cols,
              eval_point,
              true,
              seed_arr.as_ref(),
            )
            .map(|(p, r0, targets, _mask_target, stats)| {
              (p, r0, targets, stats)
            })
            .map_err(|e| format!("CertiWHIR CUDA ZK prove failed: {e}"))?,
        }
      }
      #[cfg(not(feature = "cuda"))]
      {
        let _ = id;
        return Err(
          "CUDA device requested for CertiWHIR from a CPU build; build with --features cuda"
            .into(),
        );
      }
    },
  };
  let cap = config.mode.max_envelope_bytes();
  if config.enforce_max_proof_bytes && proof.len() >= cap {
    return Err(format!(
      "CertiWHIR multi-column proof size {} B violates < {cap} B cap",
      proof.len()
    ));
  }
  Ok(WhirMultiProof { mode: config.mode, proof, root0, targets, stats })
}

/// Verify a direct multi-column `CertiWHIR` PCS proof (`F9 04` transparent or
/// `F9 05` ZOOK MSB-blinded ZK) fail-closed.
pub fn verify_whir_columns(
  config: &WhirConfig,
  proof: &[u8],
  eval_point: &[Ext5],
  targets: &[Ext5],
) -> Result<Digest64, String> {
  if proof.len() < 4 || proof[..4] != config.mode.header() {
    return Err("CertiWHIR multi-column proof framing header mismatch".into());
  }
  let cap = config.mode.max_envelope_bytes();
  if config.enforce_max_proof_bytes && proof.len() >= cap {
    return Err(format!(
      "CertiWHIR multi-column proof size {} B exceeds < {cap} B cap",
      proof.len()
    ));
  }
  match config.mode {
    WhirMode::Transparent => {
      whir_prover::verify_whir_multi(&config.params, proof, eval_point, targets)
        .map_err(|e| format!("CertiWHIR transparent multi verify failed: {e:?}"))
    },
    WhirMode::Zk => {
      whir_prover::verify_whir_zk_multi(
        &config.params,
        proof,
        eval_point,
        targets,
      )
      .map(|(root0, _mask)| root0)
      .map_err(|e| format!("CertiWHIR ZK multi verify failed: {e:?}"))
    },
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use multi_stark::p3_field::PrimeCharacteristicRing;

  #[test]
  fn preset_and_device_guards_match_spec() {
    assert_eq!(WHIR_TRANSPARENT_HEADER, [0xF9, 0x04, 0x00, 0x06]);
    assert_eq!(WHIR_ZK_HEADER, [0xF9, 0x05, 0x00, 0x06]);
    assert_eq!(WHIR_ZK_LEAF_SALT_BYTES, 64);
    assert_eq!(WHIR_MAX_PROOF_BYTES, 512_000);
    assert_eq!(WHIR_MAX_ZK_PROOF_BYTES, 560_000);

    for cfg in [
      WhirConfig::v7_j_transparent(),
      WhirConfig::v7_j_zk(),
      WhirConfig::cdhz25_transparent(),
      WhirConfig::cdhz25_zk(),
    ] {
      cfg.validate().expect("production Option A preset must validate");
      assert_eq!(cfg.params.log_n, 23);
    }
    assert_eq!(WhirPreset::parse("v7-j").unwrap(), WhirPreset::V7J);
    assert_eq!(WhirPreset::parse("CDHZ25").unwrap(), WhirPreset::Cdhz25);
    assert!(WhirPreset::parse("unknown").is_err());
    assert_eq!(WhirMode::parse("transparent").unwrap(), WhirMode::Transparent);
    assert_eq!(WhirMode::parse("zk").unwrap(), WhirMode::Zk);
    assert!(WhirMode::parse("v6").is_err());

    assert!(WhirDevice::Cuda(-1).validate().is_err());
    #[cfg(not(feature = "cuda"))]
    assert!(WhirDevice::Cuda(0).validate().is_err());
  }

  #[test]
  fn verify_hop4_rejects_v1_stubs_and_malformed_envelopes() {
    let cfg = WhirConfig::v7_j_zk();
    // Legacy v1 stub (envelopeVersion = 1) must fail closed.
    let mut v1 = vec![0u8; 200];
    v1[0..4].copy_from_slice(&WHIR_ZK_HEADER);
    v1[4] = 5;
    v1[5] = 1;
    v1[6..8].copy_from_slice(&20u16.to_le_bytes());
    v1[8] = 28;
    v1[9] = 20;
    v1[10] = 1;
    v1[11] = 1; // v1!
    v1[12] = 64;
    let err = verify_hop4(&cfg, &v1).expect_err("v1 stub must be rejected");
    assert!(err.contains("envelopeVersion") || err.contains("v1"), "{err}");
  }

  #[test]
  fn multi_column_whir_transparent_and_zk_roundtrip() {
    let params = WhirParams::small_test(4);
    let n = 1usize << params.log_n;
    let cols: Vec<Vec<Val>> = (0..params.num_cols)
      .map(|c| {
        (0..n)
          .map(|i| Val::from_u64(((i as u64) * 19 + (c as u64) * 7 + 3) % 997))
          .collect()
      })
      .collect();
    let eval_point: Vec<Ext5> = (0..params.log_n)
      .map(|i| Ext5::from_u64(11 + (i as u64) * 13))
      .collect();

    let cfg_t = WhirConfig::custom(WhirMode::Transparent, params.clone());
    let pt = prove_whir_columns(&cfg_t, &cols, &eval_point, None)
      .expect("prove multi trans");
    assert_eq!(
      verify_whir_columns(&cfg_t, &pt.proof, &eval_point, &pt.targets)
        .expect("verify multi trans"),
      pt.root0
    );

    let cfg_z = WhirConfig::custom(WhirMode::Zk, params);
    // P1-1: short, all-zero, and constant seeds must fail closed; OS CSPRNG (`None`) and diverse seeds pass.
    assert!(
      prove_whir_columns(&cfg_z, &cols, &eval_point, Some(&[1u8; 16])).is_err()
    );
    assert!(
      prove_whir_columns(&cfg_z, &cols, &eval_point, Some(&[0u8; 32])).is_err()
    );
    assert!(
      prove_whir_columns(&cfg_z, &cols, &eval_point, Some(&[1u8; 32])).is_err()
    );
    let diverse_seed: [u8; 32] =
      core::array::from_fn(|i| u8::try_from((i * 17 + 3) & 0xFF).unwrap());
    let pz = prove_whir_columns(&cfg_z, &cols, &eval_point, Some(&diverse_seed))
      .expect("prove multi zk");
    assert_eq!(
      verify_whir_columns(&cfg_z, &pz.proof, &eval_point, &pz.targets)
        .expect("verify multi zk"),
      pz.root0
    );
    let pz_os = prove_whir_columns(&cfg_z, &cols, &eval_point, None)
      .expect("prove multi zk with OS CSPRNG");
    assert_eq!(
      verify_whir_columns(&cfg_z, &pz_os.proof, &eval_point, &pz_os.targets)
        .expect("verify multi zk OS CSPRNG"),
      pz_os.root0
    );
    let mut bad_targets = pz.targets;
    bad_targets[0] += Ext5::ONE;
    assert!(
      verify_whir_columns(&cfg_z, &pz.proof, &eval_point, &bad_targets)
        .is_err()
    );

    // P2-3: `prove_bound_root_d2` refuses `WhirConfig::custom` and mismatched `qpow` overrides.
    let err_custom = prove_bound_root_d2(&cfg_z, &[], &[], &[], 1, None, false)
      .expect_err("WhirConfig::custom must be rejected by prove_bound_root_d2");
    assert!(err_custom.contains("WhirConfig::custom"), "{err_custom}");
    let bad_qpow_cfg = WhirConfig::from_preset(WhirPreset::Cdhz25, WhirMode::Zk, 28);
    let err_qpow = prove_bound_root_d2(&bad_qpow_cfg, &[], &[], &[], 1, None, false)
      .expect_err("mismatched qpow must be rejected by prove_bound_root_d2");
    assert!(err_qpow.contains("query_pow_bits=28"), "{err_qpow}");
    let bad_seed_cfg = WhirConfig::cdhz25_zk();
    let err_zero_seed = prove_bound_root_d2(&bad_seed_cfg, &[], &[], &[], 1, Some(&[0u8; 32]), false)
      .expect_err("all-zero seed must be rejected by prove_bound_root_d2");
    assert!(err_zero_seed.contains("all-zero"), "{err_zero_seed}");
  }
}
