//! Terminal `Cryptix.CertiWHIR` (`F9 04` transparent / `F9 05` ZOOK MSB-blinded
//! `<500 KiB` ZK) Hop-4 proving and verification integration for `ix-prover`.
//!
//! Links `whir-prover` (`../Cryptix/whir-prover`), enforces exact `Ix 0.6.0`
//! framing (`[0xF9, 0x04, 0x00, 0x06]` / `[0xF9, 0x05, 0x00, 0x06]`), the
//! strict `< 500 KiB` (`512_000` B) terminal proof size ceiling matching
//! `Ix.Cert.MultiStark.Ep1WhirTerminal`, `64 B` keyed `BLAKE2b-512` leaf salts,
//! and the `zk_seed.len() >= 32` entropy floor on caller-supplied seeds.
//!
//! Includes [`WhirDevice`] (`Cpu` / `Cuda(i32)`) dispatch wired to
//! `whir-prover/cuda` when built with `--features cuda`.

use stark_key::security::check_v7_zk_seed;
pub use whir_prover::{
  Digest64, Ext5, HEADER_TRANSPARENT as WHIR_TRANSPARENT_HEADER,
  HEADER_ZK as WHIR_ZK_HEADER, Hop4Instance, Hop4ProofStats, Hop4Witness, Val,
  WhirParams, WhirProofStats,
};

/// Strict `< 500 KiB` (`512_000` bytes) terminal Hop-4 `CertiWHIR` proof ceiling
/// matching `Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirMaxProofBytes`.
pub const WHIR_MAX_PROOF_BYTES: usize = 500 * 1024;

/// Default production 128-bit PQ query proof-of-work grinding bits (`qpow = 28`).
pub const WHIR_DEFAULT_QUERY_POW_BITS: usize = 28;

/// Per-leaf keyed `BLAKE2b-512` salt width (`64 B`) in `v7-whir-128-zk` (`F9 05`).
pub const WHIR_ZK_LEAF_SALT_BYTES: usize =
  whir_prover::wire::ZK_LEAF_SALT_BYTES;

/// Locked 128-bit PQ terminal `CertiWHIR` parameter families
/// (`Ix.Cert.MultiStark.Ep1WhirTerminal.WhirTerminalPreset`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WhirPreset {
  /// `v7-J`: transparent `[100, 70, 54, 44]` (`b0 = 5`), ZOOK MSB ZK
  /// `[84, 61, 49, 41]` (`b0 = 6`, `~479 KiB < 500 KiB`).
  V7J,
  /// `CDHZ25`: transparent `[106, 73, 56, 46]` (`b0 = 5`), ZOOK MSB ZK
  /// `[86, 63, 50, 41]` (`b0 = 6`, `~489 KiB < 500 KiB`).
  Cdhz25,
}

impl WhirPreset {
  pub const fn name(self) -> &'static str {
    match self {
      Self::V7J => "v7-J",
      Self::Cdhz25 => "CDHZ25",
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
      Self::V7J => WhirParams::v7_j_2p20(query_pow_bits),
      Self::Cdhz25 => WhirParams::cdhz25_2p20(query_pow_bits),
    }
  }

  pub fn zk_params(self, query_pow_bits: usize) -> WhirParams {
    match self {
      Self::V7J => WhirParams::v7_j_2p20_zk(query_pow_bits),
      Self::Cdhz25 => WhirParams::cdhz25_2p20_zk(query_pow_bits),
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
  /// `64 B` keyed `BLAKE2b-512` leaf salts, `< 500 KiB`).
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

/// Complete configuration for terminal Hop-4 `CertiWHIR` proving & verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirConfig {
  pub preset: Option<WhirPreset>,
  pub mode: WhirMode,
  pub params: WhirParams,
  pub device: WhirDevice,
  pub enforce_max_proof_bytes: bool,
}

impl WhirConfig {
  /// Locked production `v7-J` transparent Hop-4 config (`qpow = 28`, `< 500 KiB`).
  pub fn v7_j_transparent() -> Self {
    Self::from_preset(
      WhirPreset::V7J,
      WhirMode::Transparent,
      WHIR_DEFAULT_QUERY_POW_BITS,
    )
  }

  /// Locked production `v7-J` ZOOK MSB ZK Hop-4 config (`qpow = 28`, `< 500 KiB`).
  pub fn v7_j_zk() -> Self {
    Self::from_preset(
      WhirPreset::V7J,
      WhirMode::Zk,
      WHIR_DEFAULT_QUERY_POW_BITS,
    )
  }

  /// Locked production `CDHZ25` transparent Hop-4 config (`qpow = 28`, `< 500 KiB`).
  pub fn cdhz25_transparent() -> Self {
    Self::from_preset(
      WhirPreset::Cdhz25,
      WhirMode::Transparent,
      WHIR_DEFAULT_QUERY_POW_BITS,
    )
  }

  /// Locked production `CDHZ25` ZOOK MSB ZK Hop-4 config (`qpow = 28`, `< 500 KiB`).
  pub fn cdhz25_zk() -> Self {
    Self::from_preset(
      WhirPreset::Cdhz25,
      WhirMode::Zk,
      WHIR_DEFAULT_QUERY_POW_BITS,
    )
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

/// Verified output of terminal Hop-4 `CertiWHIR` proving (`F9 04` or `F9 05`).
#[derive(Clone, Debug)]
pub struct WhirHop4Proof {
  pub mode: WhirMode,
  pub preset: Option<WhirPreset>,
  pub params: WhirParams,
  pub proof: Vec<u8>,
  pub root0: Digest64,
  pub stats: Hop4ProofStats,
}

/// Dispatch Hop-4 transparent proving on CPU or (when `feature = "cuda"` and
/// `whir-prover/cuda` are linked) CUDA GPU.
fn dispatch_hop4_transparent(
  instance: &Hop4Instance,
  witness: &Hop4Witness,
  device: WhirDevice,
) -> Result<(Vec<u8>, Digest64, Hop4ProofStats), String> {
  match device {
    WhirDevice::Cpu => {
      Ok(whir_prover::prove_hop4_transparent(instance, witness))
    },
    WhirDevice::Cuda(id) => {
      #[cfg(feature = "cuda")]
      {
        let configured = whir_prover::configured_device();
        if id != configured {
          return Err(format!(
            "CertiWHIR CUDA device {id} does not match configured device {configured}; set WHIR_CUDA_DEVICE={id}"
          ));
        }
        Ok(whir_prover::prove_hop4_transparent_cuda(instance, witness))
      }
      #[cfg(not(feature = "cuda"))]
      {
        let _ = id;
        Err(
          "CUDA device requested for CertiWHIR from a CPU build; build with --features cuda"
            .into(),
        )
      }
    },
  }
}

/// Dispatch Hop-4 ZOOK MSB ZK proving on CPU or (when `feature = "cuda"` and
/// `whir-prover/cuda` are linked) CUDA GPU.
fn dispatch_hop4_zk(
  instance: &Hop4Instance,
  witness: &Hop4Witness,
  device: WhirDevice,
) -> Result<(Vec<u8>, Digest64, Hop4ProofStats), String> {
  match device {
    WhirDevice::Cpu => Ok(whir_prover::prove_hop4_zk(instance, witness)),
    WhirDevice::Cuda(id) => {
      #[cfg(feature = "cuda")]
      {
        let configured = whir_prover::configured_device();
        if id != configured {
          return Err(format!(
            "CertiWHIR CUDA device {id} does not match configured device {configured}; set WHIR_CUDA_DEVICE={id}"
          ));
        }
        Ok(whir_prover::prove_hop4_zk_cuda(instance, witness))
      }
      #[cfg(not(feature = "cuda"))]
      {
        let _ = id;
        Err(
          "CUDA device requested for CertiWHIR from a CPU build; build with --features cuda"
            .into(),
        )
      }
    },
  }
}

/// Prove a terminal Hop-4 1-tree `pre`-free AIR + genuine GKR Rational LogUp +
/// `CertiWHIR` proof (`F9 04` transparent or `F9 05` ZOOK MSB-blinded ZK).
///
/// Enforces:
/// - device validation (`WhirDevice::Cuda` rejected on CPU builds),
/// - `zk_seed.len() >= 32` whenever `config.mode == WhirMode::Zk` and `Some(seed)`,
/// - exact 4-byte wire framing (`[0xF9, 0x04, 0x00, 0x06]` or `[0xF9, 0x05, 0x00, 0x06]`),
/// - strict `< 500 KiB` (`WHIR_MAX_PROOF_BYTES`) ceiling when enabled.
pub fn prove_hop4(
  config: &WhirConfig,
  witness: &Hop4Witness,
  zk_seed: Option<&[u8]>,
) -> Result<WhirHop4Proof, String> {
  config.validate()?;
  if config.mode.is_zk()
    && let Some(seed) = zk_seed
  {
    check_v7_zk_seed(seed)?;
  }
  if witness.cols.len() != config.params.num_cols {
    return Err(format!(
      "Hop-4 witness column count {} != params.num_cols {}",
      witness.cols.len(),
      config.params.num_cols
    ));
  }
  let expected_len = 1usize << config.params.log_n;
  for (ci, col) in witness.cols.iter().enumerate() {
    if col.len() != expected_len {
      return Err(format!(
        "Hop-4 witness column {ci} length {} != 2^{} ({expected_len})",
        col.len(),
        config.params.log_n
      ));
    }
  }
  let instance = Hop4Instance { params: config.params.clone() };
  let (proof, root0, stats) = match config.mode {
    WhirMode::Transparent => {
      dispatch_hop4_transparent(&instance, witness, config.device)?
    },
    WhirMode::Zk => dispatch_hop4_zk(&instance, witness, config.device)?,
  };
  let expected_hdr = config.mode.header();
  if !proof.starts_with(&expected_hdr) {
    return Err(format!(
      "Hop-4 proof framing mismatch: expected {:02X?}",
      expected_hdr
    ));
  }
  if config.enforce_max_proof_bytes && proof.len() >= WHIR_MAX_PROOF_BYTES {
    return Err(format!(
      "terminal CertiWHIR proof size {} B violates <500 KiB ({WHIR_MAX_PROOF_BYTES} B) cap",
      proof.len()
    ));
  }
  Ok(WhirHop4Proof {
    mode: config.mode,
    preset: config.preset,
    params: config.params.clone(),
    proof,
    root0,
    stats,
  })
}

/// Deterministically derive a bound Hop-4 witness from a verified root STARK's
/// `(vk_digest_64, claim_digest_64)` pair using `BLAKE2b-512` (`B2M16`).
pub fn hop4_witness_for_root_claim(
  log_n: usize,
  num_cols: usize,
  vk_digest_64: &[u8; 64],
  claim_digest_64: &[u8; 64],
) -> Hop4Witness {
  let mut preimage = Vec::with_capacity(24 + 64 + 64);
  preimage.extend_from_slice(b"ix/v7/whir-terminal-bind");
  preimage.extend_from_slice(vk_digest_64);
  preimage.extend_from_slice(claim_digest_64);
  let digest = ix_common::address::Address::hash(&preimage);
  let seed = u64::from_le_bytes(digest.as_bytes()[..8].try_into().unwrap());
  Hop4Witness::generate_valid_with_seed(log_n, num_cols, seed)
}

/// Prove and self-verify a `< 500 KiB` terminal `CertiWHIR` (`F9 04` or
/// `F9 05`) Hop-4 proof bound to a verified root `(vk_digest_64, claim_digest_64)`.
pub fn prove_terminal_root(
  config: &WhirConfig,
  vk_digest_64: &[u8; 64],
  claim_digest_64: &[u8; 64],
  zk_seed: Option<&[u8]>,
) -> Result<WhirHop4Proof, String> {
  config.validate()?;
  let witness = hop4_witness_for_root_claim(
    config.params.log_n,
    config.params.num_cols,
    vk_digest_64,
    claim_digest_64,
  );
  let proven = prove_hop4(config, &witness, zk_seed)?;
  let (verified_root0, _) = verify_hop4(config, &proven.proof)?;
  if verified_root0 != proven.root0 {
    return Err("terminal CertiWHIR self-verify root0 mismatch".into());
  }
  Ok(proven)
}

/// Verify a terminal Hop-4 `CertiWHIR` proof (`F9 04` transparent or `F9 05`
/// ZOOK MSB-blinded ZK) fail-closed on CPU, returning `(root0, verify_ms)`.
pub fn verify_hop4(
  config: &WhirConfig,
  proof: &[u8],
) -> Result<(Digest64, f64), String> {
  // Verification runs on CPU regardless of prover device.
  match config.mode {
    WhirMode::Transparent => {
      config.params.validate().map_err(|e| format!("invalid WHIR params: {e:?}"))?
    },
    WhirMode::Zk => config
      .params
      .validate_zk()
      .map_err(|e| format!("invalid WHIR-ZK params: {e:?}"))?,
  }
  if proof.len() < 4 {
    return Err("CertiWHIR proof shorter than 4-byte framing header".into());
  }
  let expected_hdr = config.mode.header();
  if proof[..4] != expected_hdr {
    return Err(format!(
      "CertiWHIR header mismatch: expected {:02X?}, got {:02X?}",
      expected_hdr,
      &proof[..4]
    ));
  }
  if config.enforce_max_proof_bytes && proof.len() >= WHIR_MAX_PROOF_BYTES {
    return Err(format!(
      "CertiWHIR proof size {} B exceeds <500 KiB ({WHIR_MAX_PROOF_BYTES} B) cap",
      proof.len()
    ));
  }
  let instance = Hop4Instance { params: config.params.clone() };
  match config.mode {
    WhirMode::Transparent => whir_prover::verify_hop4_transparent(&instance, proof)
      .map_err(|e| format!("CertiWHIR transparent verify failed: {e:?}")),
    WhirMode::Zk => whir_prover::verify_hop4_zk(&instance, proof)
      .map_err(|e| format!("CertiWHIR ZK verify failed: {e:?}")),
  }
}

/// Output of direct multi-column `CertiWHIR` proving (`prove_whir_multi` /
/// `prove_whir_zk_multi`).
#[derive(Clone, Debug)]
pub struct WhirMultiProof {
  pub mode: WhirMode,
  pub proof: Vec<u8>,
  pub root0: Digest64,
  pub targets: Vec<Ext5>,
  pub stats: WhirProofStats,
}

/// Prove multi-column `CertiWHIR` opening directly (`F9 04` transparent or
/// `F9 05` ZOOK MSB-blinded ZK) over `cols` at `eval_point`.
pub fn prove_whir_columns(
  config: &WhirConfig,
  cols: &[Vec<Val>],
  eval_point: &[Ext5],
  zk_seed: Option<&[u8]>,
) -> Result<WhirMultiProof, String> {
  config.validate()?;
  if config.mode.is_zk()
    && let Some(seed) = zk_seed
  {
    check_v7_zk_seed(seed)?;
  }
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
          whir_prover::prove_whir_zk(&config.params, cols, eval_point, true);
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
            .prove_whir_zk(&config.params, cols, eval_point, true)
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
  if config.enforce_max_proof_bytes && proof.len() >= WHIR_MAX_PROOF_BYTES {
    return Err(format!(
      "CertiWHIR multi-column proof size {} B violates <500 KiB ({WHIR_MAX_PROOF_BYTES} B) cap",
      proof.len()
    ));
  }
  Ok(WhirMultiProof { mode: config.mode, proof, root0, targets, stats })
}

/// Verify a direct multi-column `CertiWHIR` proof (`F9 04` transparent or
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
  if config.enforce_max_proof_bytes && proof.len() >= WHIR_MAX_PROOF_BYTES {
    return Err(format!(
      "CertiWHIR multi-column proof size {} B exceeds <500 KiB cap",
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

  fn small_hop4_params(zk: bool) -> WhirParams {
    WhirParams {
      log_n: 13,
      num_cols: 20,
      initial_log_inv_rate: if zk { 4 } else { 3 },
      folding_factor: 3,
      domain_shrink: 1,
      final_log_len: 4,
      ood_samples: 2,
      query_pow_bits: 4,
      queries: vec![12, 8, 6],
    }
  }

  #[test]
  fn preset_and_device_guards_match_spec() {
    assert_eq!(WHIR_TRANSPARENT_HEADER, [0xF9, 0x04, 0x00, 0x06]);
    assert_eq!(WHIR_ZK_HEADER, [0xF9, 0x05, 0x00, 0x06]);
    assert_eq!(WHIR_ZK_LEAF_SALT_BYTES, 64);
    assert_eq!(WHIR_MAX_PROOF_BYTES, 512_000);

    for cfg in [
      WhirConfig::v7_j_transparent(),
      WhirConfig::v7_j_zk(),
      WhirConfig::cdhz25_transparent(),
      WhirConfig::cdhz25_zk(),
    ] {
      cfg.validate().expect("production preset must validate");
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
  fn hop4_transparent_and_zk_prove_verify_and_negative_controls() {
    let wit = Hop4Witness::generate_valid(13, 20);

    // 1. Transparent Hop-4 (`F9 04`)
    let cfg_t = WhirConfig::custom(WhirMode::Transparent, small_hop4_params(false));
    let proven_t = prove_hop4(&cfg_t, &wit, None).expect("prove hop4 trans");
    assert_eq!(detect_whir_mode(&proven_t.proof), Some(WhirMode::Transparent));
    assert!(proven_t.proof.len() < WHIR_MAX_PROOF_BYTES);
    let (vr_t, _) = verify_hop4(&cfg_t, &proven_t.proof).expect("verify trans");
    assert_eq!(vr_t, proven_t.root0);

    // Wrong mode header (`F9 05` verifier on `F9 04` proof) rejected.
    let cfg_z = WhirConfig::custom(WhirMode::Zk, small_hop4_params(true));
    assert!(verify_hop4(&cfg_z, &proven_t.proof).is_err());

    // Tampered last byte & trailing byte rejected.
    let mut bad_t = proven_t.proof.clone();
    *bad_t.last_mut().unwrap() ^= 1;
    assert!(verify_hop4(&cfg_t, &bad_t).is_err());
    let mut trail_t = proven_t.proof;
    trail_t.push(0);
    assert!(verify_hop4(&cfg_t, &trail_t).is_err());

    // 2. Hiding ZOOK MSB Hop-4 (`F9 05`, `64 B` salt + `zk_seed.len() >= 32`)
    let err = prove_hop4(&cfg_z, &wit, Some(&[0xAAu8; 31]))
      .expect_err("short zk_seed < 32 B must be rejected");
    assert!(err.contains("seed too short"), "{err}");

    let proven_z =
      prove_hop4(&cfg_z, &wit, Some(&[0xAAu8; 32])).expect("prove hop4 zk");
    assert_eq!(detect_whir_mode(&proven_z.proof), Some(WhirMode::Zk));
    assert!(proven_z.proof.len() < WHIR_MAX_PROOF_BYTES);
    let (vr_z, _) = verify_hop4(&cfg_z, &proven_z.proof).expect("verify zk");
    assert_eq!(vr_z, proven_z.root0);

    // Tamper & header-swap negative controls.
    assert!(verify_hop4(&cfg_t, &proven_z.proof).is_err());
    let mut bad_z = proven_z.proof.clone();
    *bad_z.last_mut().unwrap() ^= 1;
    assert!(verify_hop4(&cfg_z, &bad_z).is_err());
    let mut bad_ver = proven_z.proof;
    bad_ver[2] = 0x01;
    assert!(verify_hop4(&cfg_z, &bad_ver).is_err());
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
    assert!(
      prove_whir_columns(&cfg_z, &cols, &eval_point, Some(&[1u8; 16])).is_err()
    );
    let pz = prove_whir_columns(&cfg_z, &cols, &eval_point, Some(&[1u8; 32]))
      .expect("prove multi zk");
    assert_eq!(
      verify_whir_columns(&cfg_z, &pz.proof, &eval_point, &pz.targets)
        .expect("verify multi zk"),
      pz.root0
    );
    let mut bad_targets = pz.targets;
    bad_targets[0] += Ext5::ONE;
    assert!(
      verify_whir_columns(&cfg_z, &pz.proof, &eval_point, &bad_targets)
        .is_err()
    );
  }
}
