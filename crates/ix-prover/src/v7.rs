//! Protocol `v7` (`F9 00`, `Fp^5` + `BLAKE2b-512` + Stage-1 pinning) and
//! `v7-zk` (`F9 02`, `64 B` keyed `BLAKE2b-512` leaf salts, `zk_seed.len() >= 32`,
//! `W_R = 8` randomizer, and `fixed_outer_shape = true`) proving and
//! verification handles for `ix-prover`.
//!
//! Wraps [`aiur::trace::stark::V7Backend`] / [`V7ZkBackend`] and
//! [`stark_shrinker::v7`] `F9 00` / `F9 02` framing over `ix-prover`'s cached
//! [`Program`] handles, with clean CPU default execution and `#[cfg(feature = "cuda")]`
//! device plumbing ready for `multi-stark/cuda` `v7` / `v7-zk`.

use std::{sync::Arc, time::Instant};

use aggregate_controller::streams::Streams as AggrStreams;
use aiur::{
  Execution,
  field::FieldBackend,
  library::advice::AdviceBuilder,
  trace::stark::{
    ShardFeed, V7Backend, V7BatchProof, V7IncrementalRun, V7Parameters,
    V7Retention, V7ZkBackend, V7ZkBatchProof, decode_v7_batch_proof,
    decode_v7_zk_batch_proof,
  },
};
use multi_stark::{
  p3_field::PrimeField64,
  types::{V7_ZK_FIXED_OUTER_SHAPE, V7_ZK_LEAF_SALT_BYTES, Val},
};
use stark_key::security::{EXTENSION_DEGREE_V7, check_v7_zk_seed};
use stark_shrinker::v7::{
  V7_128_WIRE_HEADER, V7_128_ZK_WIRE_HEADER, V7_HEADER_LEN, V7EnvelopeHeader,
  check_cdhz25_params, decode_v7_envelope, decode_v7_zk_envelope,
  hash_publics_v7,
};
use stark_verifier::v7::{
  V7_AGGR_ENTRY, V7_AGGR_WORDS, v7_aggr_args, v7_vk_to_bytes, v7_zk_vk_to_bytes,
};

use crate::{
  Field,
  protocol::{Kind, ProtocolMode, Request},
  system::Program,
  tools,
};

/// Result of proving an execution under Protocol `v7` (`F9 00`).
pub struct V7Proven {
  pub mode: ProtocolMode,
  pub header: V7EnvelopeHeader,
  pub proof: V7BatchProof,
  /// Canonical serialized `V7BatchProof` bytes (body after the 141-byte header).
  pub proof_bytes: Vec<u8>,
  /// Full `141 B` `F9 00` wire header + canonical `proof_bytes` when `params`
  /// meets the production `CDHZ25` floor (`None` only for below-floor tests).
  pub envelope_bytes: Option<Vec<u8>>,
  pub vk_digest_64: [u8; 64],
  pub claim_digest_64: [u8; 64],
  pub witness_ms: f64,
  pub prove_ms: f64,
}

/// Result of proving an execution under Protocol `v7-zk` (`F9 02`).
pub struct V7ZkProven {
  pub mode: ProtocolMode,
  pub header: V7EnvelopeHeader,
  pub proof: V7ZkBatchProof,
  /// Canonical serialized `V7ZkBatchProof` bytes (body after the 141-byte header).
  pub proof_bytes: Vec<u8>,
  /// Full `141 B` `F9 02` wire header + canonical `proof_bytes` when `params`
  /// meets the production `CDHZ25` floor (`None` only for below-floor tests).
  pub envelope_bytes: Option<Vec<u8>>,
  pub vk_digest_64: [u8; 64],
  pub claim_digest_64: [u8; 64],
  pub witness_ms: f64,
  pub prove_ms: f64,
}

/// Result of proving an execution under Protocol `v7` (`F9 00`) using
/// streamed multi-shard `ShardFeed` + `V7Retention::Drop` proving.
pub struct V7StreamedProven {
  pub proven: V7Proven,
  pub run: V7IncrementalRun,
}

/// Default production Protocol `v7` FRI parameters for end-to-end recursive
/// proving: contractive 16-ary `CDHZ25` (`lb=3, mla=4, lfp=8, q=187, qpow=28,
/// cap=0`), clearing 128-bit PQ QROM-Q1 up to `4,096` shards while cutting
/// recursive verification cost ~3.5× vs legacy binary `INNER_DEFAULT`.
pub const DEFAULT_E2E_V7_PARAMETERS: V7Parameters =
  V7Parameters::INNER_ARITY16_DEFAULT;

/// Parse a CLI/env FRI folding arity (`8` | `16`) into its canonical
/// contractive 128-bit PQ `CDHZ25` inner [`V7Parameters`] preset:
/// - `8`: [`V7Parameters::INNER_HIGH_ARITY_DEFAULT`] (`mla=3, lfp=8`)
/// - `16`: [`V7Parameters::INNER_ARITY16_DEFAULT`] (`mla=4, lfp=8`, default)
///
/// Legacy binary FRI (`2` / `binary`, `mla=1`) was retired in `Ix 0.6.0` and
/// is rejected fail-closed.
pub fn parse_v7_arity(raw: &str) -> Result<V7Parameters, String> {
  match raw.trim().to_ascii_lowercase().as_str() {
    "2" | "binary" => Err(
      "legacy binary FRI arity (2 / mla=1) was retired in Ix 0.6.0; use contractive arity 16 (default, mla=4, lfp=8) or 8 (mla=3, lfp=8)"
        .into(),
    ),
    "8" => Ok(V7Parameters::INNER_HIGH_ARITY_DEFAULT),
    "16" => Ok(V7Parameters::INNER_ARITY16_DEFAULT),
    other => Err(format!(
      "invalid v7 arity {other:?} (expected 16 or 8; legacy binary arity 2 was retired in Ix 0.6.0)"
    )),
  }
}

/// Parse a CLI/env Protocol `v7` parameter preset name into [`V7Parameters`]:
/// - `arity16` | `contractive` | `default` -> [`V7Parameters::INNER_ARITY16_DEFAULT`] (`mla=4, lfp=8`)
/// - `arity8` | `high-arity` -> [`V7Parameters::INNER_HIGH_ARITY_DEFAULT`] (`mla=3, lfp=8`)
/// - `ep1` -> [`V7Parameters::EP1_DEFAULT`] (`lb=4, mla=3, lfp=8`)
///
/// Legacy binary `mla=1` presets (`inner`, `arity2`, `binary`, `legacy`, `lb4`,
/// `inner-lb4`) were retired in `Ix 0.6.0` and are rejected fail-closed.
pub fn parse_v7_params(raw: &str) -> Result<V7Parameters, String> {
  match raw.trim().to_ascii_lowercase().as_str() {
    "inner" | "arity2" | "binary" | "legacy" | "lb4" | "inner-lb4"
    | "inner_lb4" => Err(format!(
      "legacy binary FRI preset {raw:?} (mla=1) was retired in Ix 0.6.0; use arity16 (default, mla=4, lfp=8), arity8 (mla=3, lfp=8), or ep1"
    )),
    "arity8" | "high-arity" | "high_arity" => {
      Ok(V7Parameters::INNER_HIGH_ARITY_DEFAULT)
    },
    "arity16" | "contractive" | "default" => {
      Ok(V7Parameters::INNER_ARITY16_DEFAULT)
    },
    "ep1" => Ok(V7Parameters::EP1_DEFAULT),
    other => Err(format!(
      "invalid v7 params {other:?} (expected arity16, arity8, or ep1; legacy mla=1 presets were retired in Ix 0.6.0)"
    )),
  }
}

/// Human-readable label for a [`V7Parameters`] preset.
pub fn v7_params_label(params: V7Parameters) -> &'static str {
  if params == V7Parameters::INNER_ARITY16_DEFAULT {
    "arity16 (lb=3, mla=4, lfp=8)"
  } else if params == V7Parameters::INNER_HIGH_ARITY_DEFAULT {
    "arity8 (lb=3, mla=3, lfp=8)"
  } else if params == V7Parameters::INNER_LB4_DEFAULT {
    "inner-lb4 (lb=4, mla=4, lfp=8)"
  } else if params == V7Parameters::RETIRED_BINARY_LB3 {
    "retired-binary-lb3 (lb=3, mla=1, lfp=0)"
  } else if params == V7Parameters::RETIRED_BINARY_LB4 {
    "retired-binary-lb4 (lb=4, mla=1, lfp=0)"
  } else if params == V7Parameters::EP1_DEFAULT {
    "ep1 (lb=4, mla=3, lfp=8)"
  } else {
    "custom"
  }
}

/// Read `IX_V7_PARAMS` or `IX_V7_ARITY` if set, otherwise return the
/// contractive production default [`DEFAULT_E2E_V7_PARAMETERS`]
/// (`INNER_ARITY16_DEFAULT`: `lb=3, mla=4, lfp=8, q=187, qpow=28`).
pub fn configured_v7_params() -> Result<V7Parameters, String> {
  match std::env::var("IX_V7_PARAMS") {
    Ok(raw) if !raw.trim().is_empty() => return parse_v7_params(&raw),
    Ok(_) | Err(std::env::VarError::NotPresent) => {},
    Err(e) => return Err(format!("IX_V7_PARAMS: {e}")),
  }
  match std::env::var("IX_V7_ARITY") {
    Ok(raw) if !raw.trim().is_empty() => return parse_v7_arity(&raw),
    Ok(_) | Err(std::env::VarError::NotPresent) => {},
    Err(e) => return Err(format!("IX_V7_ARITY: {e}")),
  }
  Ok(DEFAULT_E2E_V7_PARAMETERS)
}

/// Default per-shard row cap for streamed segmented Protocol `v7` proving
/// on smaller GPUs / CPU (`2^22 = 4_194_304` rows, paired with
/// [`DEFAULT_V7_SHARD_MAX_CELLS`]).
pub const DEFAULT_V7_SHARD_MAX_ROWS: usize = 1 << 22;

/// Default per-shard row cap for streamed segmented Protocol `v7` proving on
/// large-VRAM (`>= 80 GiB`, e.g. 96 GiB Blackwell / H200) CUDA GPUs
/// (`2^23 = 8_388_608` rows, collapsing tall narrow circuits from 30 → 24
/// shards while staying within 96 GiB VRAM at `lb = 3`).
pub const LARGE_VRAM_V7_SHARD_MAX_ROWS: usize = 1 << 23;

/// Default committed base-cell cap per Protocol `v7` trace shard on smaller
/// GPUs / CPU (`600_000_000` cells = `~38.4 GiB` LDEs at `lb = 3`).
pub const DEFAULT_V7_SHARD_MAX_CELLS: u64 = 600_000_000;

/// Default committed base-cell cap per Protocol `v7` trace shard on 80 GiB
/// class CUDA GPUs (`80..90 GiB`, e.g. H100/A100) at `lb = 3`
/// (`920_000_000` cells = `~54.8 GiB` LDEs at `lb = 3`).
pub const LARGE_VRAM_V7_SHARD_MAX_CELLS: u64 = 920_000_000;

/// Default committed base-cell cap per Protocol `v7` trace shard on 96 GiB
/// Blackwell-class CUDA GPUs (`90..140 GiB`) at `lb = 3` (`2_550_000_000`
/// cells, fitting `B2M16::compress_ref @ H=2^18` (`2.45B`) in one shard AND
/// packing `b2_round2_m1 @ H=2^20` (`1.70B`) + `+850M` non-`b2` cells per
/// quad-join shard via `Cryptix @ 598a556`'s `1×` `RecomputeLde` + `90%` pool
/// cap, cutting leaf & quad-join shards by `~22–25%` with `0` OOMs).
pub const BLACKWELL_V7_SHARD_MAX_CELLS: u64 = 2_550_000_000;

/// Default committed base-cell cap per Protocol `v7` trace shard on 141 GiB
/// H200-class CUDA GPUs (`140..180 GiB`) at `lb = 3` (`2_550_000_000` cells).
pub const H200_V7_SHARD_MAX_CELLS: u64 = 2_550_000_000;

/// Default committed base-cell cap per Protocol `v7` trace shard on `>= 180 GiB`
/// B200-class CUDA GPUs at `lb = 3` (`2_600_000_000` cells).
pub const B200_V7_SHARD_MAX_CELLS: u64 = 2_600_000_000;

/// Lever 3C (`ld <= 23`) large-shard tiled cell budget on 96 GiB Blackwell
/// (`7_200_000_000` cells): fits `b2_round2_m1 @ ld = 22` (`6.79B` cells) in
/// ONE GPU-1× `RecomputeLde` shard (`~57 GiB` VRAM) and collapses multi-shard
/// `IxVM-A` leaves by `~3×`, slashing downstream `D1` quad-join work with zero
/// circuit, wire, or VK changes. Enabled via `IX_V7_LEVER3C=1` or `--lever3c`.
pub const LEVER3C_BLACKWELL_V7_SHARD_MAX_CELLS: u64 = 7_200_000_000;

/// Lever 3C (`ld = 23`) large-shard row cap (`8_388_608` rows).
pub const LEVER3C_V7_SHARD_MAX_ROWS_LD23: usize = 1 << 23;

/// Lever 3C (`ld = 24`) ultra-large-shard row cap (`16_777_216` rows,
/// host-backed `RecomputeLde` column-panel streaming on `>= 180 GiB` RAM).
pub const LEVER3C_V7_SHARD_MAX_ROWS_LD24: usize = 1 << 24;

/// Optional Lever 3C large-shard tiling mode (`IX_V7_LEVER3C`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum V7Lever3CMode {
  /// Disabled (use standard auto cell budget, e.g. `2.55B` on 96 GiB Blackwell).
  Off,
  /// `ld <= 23` (`7.2B` cells, `max_rows = 2^23`, 100% GPU-1× `RecomputeLde`).
  Ld23,
  /// `ld <= 24` (`14.0B` cells, `max_rows = 2^24`, host-backed column-panel
  /// `RecomputeLde` streaming for `>= 180 GiB` host RAM).
  Ld24,
}

impl V7Lever3CMode {
  pub fn parse(raw: &str) -> Result<Self, String> {
    match raw.trim().to_ascii_lowercase().as_str() {
      "" | "0" | "off" | "false" | "none" => Ok(Self::Off),
      "1" | "on" | "true" | "auto" | "ld23" | "23" => Ok(Self::Ld23),
      "ld24" | "24" => Ok(Self::Ld24),
      other => Err(format!(
        "invalid lever3c mode {other:?} (expected off|ld23|ld24)"
      )),
    }
  }

  pub const fn default_max_cells(self) -> Option<u64> {
    match self {
      Self::Off => None,
      Self::Ld23 => Some(LEVER3C_BLACKWELL_V7_SHARD_MAX_CELLS),
      Self::Ld24 => Some(14_000_000_000),
    }
  }

  pub const fn default_max_rows(self) -> Option<usize> {
    match self {
      Self::Off => None,
      Self::Ld23 => Some(LEVER3C_V7_SHARD_MAX_ROWS_LD23),
      Self::Ld24 => Some(LEVER3C_V7_SHARD_MAX_ROWS_LD24),
    }
  }
}

/// Read `IX_V7_LEVER3C` (`off` | `1` / `ld23` | `ld24`), defaulting to `Off`.
pub fn configured_v7_lever3c_mode() -> Result<V7Lever3CMode, String> {
  match std::env::var("IX_V7_LEVER3C") {
    Ok(raw) => V7Lever3CMode::parse(&raw),
    Err(std::env::VarError::NotPresent) => Ok(V7Lever3CMode::Off),
    Err(e) => Err(format!("IX_V7_LEVER3C: {e}")),
  }
}

/// Optional per-kind cell budget override (`IX_V7_LEAF_MAX_CELLS` or
/// `IX_V7_AGGR_MAX_CELLS`).
pub fn configured_v7_kind_max_cells(env_name: &str) -> Result<Option<u64>, String> {
  match std::env::var(env_name) {
    Ok(raw) if !raw.trim().is_empty() => {
      let n = raw
        .trim()
        .parse::<u64>()
        .map_err(|e| format!("invalid {env_name} {raw:?}: {e}"))?;
      if n == 0 {
        return Err(format!("{env_name} must be positive"));
      }
      Ok(Some(n))
    },
    Ok(_) | Err(std::env::VarError::NotPresent) => Ok(None),
    Err(e) => Err(format!("{env_name}: {e}")),
  }
}

/// Threshold of total CUDA VRAM (`80 GiB`) above which `v7` auto-scales its
/// default per-shard row cap to [`LARGE_VRAM_V7_SHARD_MAX_ROWS`] and cell cap
/// to at least [`LARGE_VRAM_V7_SHARD_MAX_CELLS`].
pub const LARGE_VRAM_V7_THRESHOLD_BYTES: u64 = 80 << 30;
/// Threshold of total CUDA VRAM (`90 GiB`, e.g. 96 GiB Blackwell) for
/// [`BLACKWELL_V7_SHARD_MAX_CELLS`].
pub const BLACKWELL_V7_THRESHOLD_BYTES: u64 = 90 << 30;
/// Threshold of total CUDA VRAM (`140 GiB`, e.g. H200) for
/// [`H200_V7_SHARD_MAX_CELLS`].
pub const H200_V7_THRESHOLD_BYTES: u64 = 140 << 30;
/// Threshold of total CUDA VRAM (`180 GiB`, e.g. B200) for
/// [`B200_V7_SHARD_MAX_CELLS`].
pub const B200_V7_THRESHOLD_BYTES: u64 = 180 << 30;
/// Minimum host RAM (`64 GiB`) required to lift GPU `v7` shards above
/// [`LARGE_VRAM_V7_SHARD_MAX_CELLS`] when `--max-ram` is bounded.
const HIGH_CELL_V7_MIN_HOST_RAM_BYTES: u64 = 64 << 30;

fn device_vram_bytes(device: Option<i32>) -> Option<u64> {
  #[cfg(feature = "cuda")]
  {
    let dev = device?;
    if dev < 0 || aiur::trace::stark::planning::gpu_count() == 0 {
      return None;
    }
    V7Backend::<aiur::field::PrimeField>::device_total_vram_bytes(dev)
  }
  #[cfg(not(feature = "cuda"))]
  {
    let _ = device;
    None
  }
}

/// Pure, deterministic Protocol `v7` per-shard committed-cell auto-sizer
/// given total device VRAM (`None` for CPU), `log_blowup` (`3` inner, `4` EP1),
/// and optional host RAM ceiling (`max_ram_bytes`).
pub fn default_v7_shard_max_cells_for_resources(
  total_vram_bytes: Option<u64>,
  log_blowup: usize,
  max_ram_bytes: Option<u64>,
) -> u64 {
  let bytes_per_cell = 8u64
    .checked_shl(u32::try_from(log_blowup).unwrap_or(31))
    .unwrap_or(u64::MAX)
    .max(8);
  let mut cells = match total_vram_bytes {
    Some(vram) if vram >= B200_V7_THRESHOLD_BYTES => B200_V7_SHARD_MAX_CELLS,
    Some(vram) if vram >= H200_V7_THRESHOLD_BYTES => H200_V7_SHARD_MAX_CELLS,
    Some(vram) if vram >= BLACKWELL_V7_THRESHOLD_BYTES => {
      BLACKWELL_V7_SHARD_MAX_CELLS
    },
    Some(vram) if vram >= LARGE_VRAM_V7_THRESHOLD_BYTES => {
      LARGE_VRAM_V7_SHARD_MAX_CELLS
    },
    Some(vram) => {
      // Scale smoothly for smaller (< 80 GiB) GPUs, keeping at least 8 GiB headroom.
      let usable = vram.saturating_sub(8 << 30);
      (usable / 64).clamp(64_000_000, DEFAULT_V7_SHARD_MAX_CELLS)
    },
    None => DEFAULT_V7_SHARD_MAX_CELLS,
  };
  if log_blowup > 3 {
    // Keep peak LDE VRAM constant when blowup doubles (`lb = 4` -> 16x vs `lb = 3` -> 8x).
    let shift = log_blowup - 3;
    cells = (cells >> shift).max(1);
  }
  if let Some(ram) = max_ram_bytes.filter(|&r| r > 0) {
    if total_vram_bytes.is_none() {
      // On CPU all LDEs live in host RAM (~2× committed LDE footprint with scratch).
      let cpu_cap = (ram / 2) / bytes_per_cell;
      cells = cells.min(cpu_cap.max(1));
    } else {
      // On GPU, host RAM carries execution records + host-only traces + lookahead.
      // Keep strict headroom under tight `--max-ram` limits.
      if ram < HIGH_CELL_V7_MIN_HOST_RAM_BYTES {
        let high_cap = if log_blowup > 3 {
          (LARGE_VRAM_V7_SHARD_MAX_CELLS >> (log_blowup - 3)).max(1)
        } else {
          LARGE_VRAM_V7_SHARD_MAX_CELLS
        };
        cells = cells.min(high_cap);
      }
      let gpu_host_cap = (ram / 32).max(1);
      cells = cells.min(gpu_host_cap);
    }
  }
  cells.max(1)
}

/// Read `IX_V7_SHARD_MAX_CELLS` if set (must be a positive integer), else
/// auto-size for `device`'s VRAM, `log_blowup`, and optional `max_ram_bytes`.
pub fn configured_v7_shard_max_cells_for_device(
  device: Option<i32>,
  log_blowup: usize,
  max_ram_bytes: Option<u64>,
) -> Result<u64, String> {
  match std::env::var("IX_V7_SHARD_MAX_CELLS") {
    Ok(raw) if !raw.trim().is_empty() => {
      let n = raw.trim().parse::<u64>().map_err(|e| {
        format!("invalid IX_V7_SHARD_MAX_CELLS {raw:?}: {e}")
      })?;
      if n == 0 {
        return Err("IX_V7_SHARD_MAX_CELLS must be positive".into());
      }
      Ok(n)
    },
    _ => {
      if let Some(l3c_cells) = configured_v7_lever3c_mode()?.default_max_cells()
        && device_vram_bytes(device)
          .is_some_and(|vram| vram >= BLACKWELL_V7_THRESHOLD_BYTES)
        && log_blowup == 3
      {
        return Ok(l3c_cells);
      }
      Ok(default_v7_shard_max_cells_for_resources(
        device_vram_bytes(device),
        log_blowup,
        max_ram_bytes,
      ))
    },
  }
}

/// Read `IX_V7_SHARD_MAX_CELLS` if set (must be a positive integer), else
/// auto-size for GPU `0` (on CUDA hosts) or CPU defaults at `lb = 3`.
pub fn configured_v7_shard_max_cells() -> Result<u64, String> {
  let default_dev = if cfg!(feature = "cuda") { Some(0) } else { None };
  configured_v7_shard_max_cells_for_device(default_dev, 3, None)
}

/// Read `IX_V7_SHARD_MAX_ROWS` if set (must be a positive power of two), else
/// [`LARGE_VRAM_V7_SHARD_MAX_ROWS`] on `>= 80 GiB` CUDA GPUs or
/// [`DEFAULT_V7_SHARD_MAX_ROWS`] otherwise.
pub fn configured_v7_shard_max_rows_for_device(
  device: Option<i32>,
) -> Result<usize, String> {
  match std::env::var("IX_V7_SHARD_MAX_ROWS") {
    Ok(raw) if !raw.trim().is_empty() => {
      let n = raw.trim().parse::<usize>().map_err(|e| {
        format!("invalid IX_V7_SHARD_MAX_ROWS {raw:?}: {e}")
      })?;
      if n == 0 || !n.is_power_of_two() {
        return Err(format!(
          "IX_V7_SHARD_MAX_ROWS must be a positive power of two, got {n}"
        ));
      }
      Ok(n)
    },
    Ok(_) | Err(std::env::VarError::NotPresent) => {
      if let Some(l3c_rows) = configured_v7_lever3c_mode()?.default_max_rows()
        && device_vram_bytes(device)
          .is_some_and(|vram| vram >= BLACKWELL_V7_THRESHOLD_BYTES)
      {
        return Ok(l3c_rows);
      }
      if device_vram_bytes(device)
        .is_some_and(|vram| vram >= LARGE_VRAM_V7_THRESHOLD_BYTES)
      {
        Ok(LARGE_VRAM_V7_SHARD_MAX_ROWS)
      } else {
        Ok(DEFAULT_V7_SHARD_MAX_ROWS)
      }
    },
    Err(e) => Err(format!("IX_V7_SHARD_MAX_ROWS: {e}")),
  }
}

/// Read `IX_V7_SHARD_MAX_ROWS` if set (must be a positive power of two), else
/// [`LARGE_VRAM_V7_SHARD_MAX_ROWS`] on `>= 80 GiB` CUDA GPUs or
/// [`DEFAULT_V7_SHARD_MAX_ROWS`] otherwise.
pub fn configured_v7_shard_max_rows() -> Result<usize, String> {
  let default_dev = if cfg!(feature = "cuda") { Some(0) } else { None };
  configured_v7_shard_max_rows_for_device(default_dev)
}

/// Read `IX_V7_RETENTION` (`retain` | `drop` | `drop-all`), defaulting to
/// [`V7Retention::Drop`].
pub fn configured_v7_retention() -> Result<V7Retention, String> {
  match std::env::var("IX_V7_RETENTION") {
    Ok(raw) if !raw.trim().is_empty() => {
      match raw.trim().to_ascii_lowercase().as_str() {
        "retain" => Ok(V7Retention::Retain),
        "drop" | "regenerate" => Ok(V7Retention::Drop),
        "drop-all" | "drop_all" | "dropall" => Ok(V7Retention::DropAll),
        other => Err(format!(
          "invalid IX_V7_RETENTION {other:?} (expected retain, drop, or drop-all)"
        )),
      }
    },
    Ok(_) | Err(std::env::VarError::NotPresent) => Ok(V7Retention::Drop),
    Err(e) => Err(format!("IX_V7_RETENTION: {e}")),
  }
}

struct V7SystemInner {
  program: Program,
  parameters: V7Parameters,
  backend: V7Backend<'static, 'static, Field>,
  device: Option<i32>,
}

/// A checked [`Program`] prepared for Protocol `v7` (`F9 00`, `Fp^5` +
/// `BLAKE2b-512` + Stage-1 pinning) proving and verification.
#[derive(Clone)]
pub struct V7System(Arc<V7SystemInner>);

impl V7System {
  /// Prepare a standalone (non-segmented ROM) CPU Protocol `v7` system
  /// enforcing the 128-bit PQ `CDHZ25` floor.
  pub fn prepare(
    program: &Program,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::prepare_on_device(program, parameters, None)
  }

  /// Prepare a standalone (non-segmented ROM) Protocol `v7` system targeting
  /// an optional CUDA device (rejects GPU requests in CPU-only builds and
  /// negative device indices).
  pub fn prepare_on_device(
    program: &Program,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    if device.is_some() {
      crate::register_compiled_traces();
    }
    let plan = program.plan()?;
    let backend = V7Backend::new_on_device(plan, parameters, device)?;
    Ok(Self(Arc::new(V7SystemInner {
      program: program.clone(),
      parameters,
      backend,
      device,
    })))
  }

  /// Prepare a batch-capable (segmented `<ROM:w>` with `MEMSEG = 16` boundary
  /// closures) CPU Protocol `v7` system supporting multi-shard `ShardFeed` /
  /// `V7Retention::Drop` streaming while enforcing the 128-bit PQ floor.
  pub fn prepare_batch(
    program: &Program,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::prepare_batch_on_device(program, parameters, None)
  }

  /// Prepare a batch-capable (segmented `<ROM:w>`) Protocol `v7` system
  /// targeting an optional CUDA device (Blackwell GPU-resident `ShardFeed` /
  /// `V7Retention::Drop` streamed proving).
  pub fn prepare_batch_on_device(
    program: &Program,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    if device.is_some() {
      crate::register_compiled_traces();
    }
    let plan = program.plan()?;
    let backend = V7Backend::for_batch_on_device(plan, parameters, device)?;
    Ok(Self(Arc::new(V7SystemInner {
      program: program.clone(),
      parameters,
      backend,
      device,
    })))
  }

  /// Prepare a CPU standalone Protocol `v7` system without enforcing the
  /// 128-bit PQ floor (for fast unit tests and diagnostics only).
  #[doc(hidden)]
  pub fn prepare_below_floor(
    program: &Program,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::prepare_on_device_below_floor(program, parameters, None)
  }

  /// Prepare a standalone Protocol `v7` system on an optional CUDA device
  /// without enforcing the 128-bit PQ floor (tests/diagnostics only).
  #[doc(hidden)]
  pub fn prepare_on_device_below_floor(
    program: &Program,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    let plan = program.plan()?;
    let backend =
      V7Backend::new_on_device_below_floor(plan, parameters, device)?;
    Ok(Self(Arc::new(V7SystemInner {
      program: program.clone(),
      parameters,
      backend,
      device,
    })))
  }

  /// Prepare a batch-capable (segmented `<ROM:w>`) Protocol `v7` system on an
  /// optional CUDA device without enforcing the 128-bit PQ floor (tests only).
  #[doc(hidden)]
  pub fn prepare_batch_on_device_below_floor(
    program: &Program,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    let plan = program.plan()?;
    let backend =
      V7Backend::for_batch_on_device_below_floor(plan, parameters, device)?;
    Ok(Self(Arc::new(V7SystemInner {
      program: program.clone(),
      parameters,
      backend,
      device,
    })))
  }

  pub fn program(&self) -> &Program {
    &self.0.program
  }

  pub fn parameters(&self) -> V7Parameters {
    self.0.parameters
  }

  pub fn device(&self) -> Option<i32> {
    self.0.device
  }

  pub fn is_segmented(&self) -> bool {
    self.0.backend.is_segmented()
  }

  pub fn release_device_memory(&self) {
    self.0.backend.release_device_memory();
  }

  pub fn vk_digest_64(&self) -> [u8; 64] {
    self.0.backend.vk_digest_64()
  }

  pub fn circuits(&self) -> usize {
    self.0.backend.system().circuits.len()
  }

  pub fn backend(&self) -> &V7Backend<'static, 'static, Field> {
    &self.0.backend
  }

  /// Dense Protocol `v7` verifying-key bytes (layout version `8`, matching
  /// `MultiStark/MultiStark/Modules/V7/SystemDeserializeV7.lean`).
  pub fn vk_bytes(&self) -> Result<Vec<u8>, String> {
    v7_vk_to_bytes(self.0.backend.system(), self.0.parameters)
  }

  /// Function-table entry index carried in `entry`'s public claim
  /// (`[1, entry_index, ...args, ...output]`).
  pub fn entry_index(&self, entry: &str, arity: usize) -> Result<u64, String> {
    let claim =
      self.0.backend.claim(entry, &vec![Val::default(); arity], &[])?;
    let [_channel, idx, ..] = claim.as_slice() else {
      return Err(format!("entry {entry}: claim missing call header"));
    };
    Ok(idx.as_canonical_u64())
  }

  /// Pure Protocol `v7` system identity: dense layout-8 verifying key bytes,
  /// entry function index, and call namespace channel (`1`).
  pub fn identity(&self, kind: Kind) -> Result<crate::system::Identity, String> {
    let (entry, arity) = match kind {
      Kind::Ixvm => {
        (ixvm::resolve_entry(self.0.program.checked())?, ixvm::CLAIM_WORDS)
      },
      Kind::Recursion => (self.0.program.first_entry()?, V7_AGGR_WORDS),
    };
    let claim =
      self.0.backend.claim(entry, &vec![Val::default(); arity], &[])?;
    let [call_channel, function_index, ..] = claim.as_slice() else {
      return Err("claim lacks its call namespace".into());
    };
    Ok(crate::system::Identity {
      key: self.vk_bytes()?,
      function_index: function_index.as_canonical_u64(),
      call_channel: call_channel.as_canonical_u64(),
    })
  }

  /// Verify a CLI/FFI Pure Protocol `v7` proof (`F9 00 00 06` envelope,
  /// `IXV7VM0\0`/`IXV7LF0\0`/`IXV7AG0\0`-prefixed proof, or raw canonical
  /// `V7BatchProof`) fail-closed, rejecting retired Protocol `v6` envelopes
  /// (`IXAIUR2\0`, `IXAGGR2\0`, `IXSTARK6\0`, `F8 00 00 06`).
  pub fn verify_cli_proof(
    &self,
    entry: &str,
    args: &[u64],
    proof: &[u8],
  ) -> Result<usize, String> {
    const RETIRED_V6_PREFIXES: &[&[u8]] = &[
      b"IXAIUR2\0",
      b"IXAGGR2\0",
      b"IXSTARK6\0",
      &[0xF8, 0x00, 0x00, 0x06],
    ];
    if RETIRED_V6_PREFIXES.iter().any(|pfx| proof.starts_with(pfx)) {
      return Err(
        "Protocol v6 (Fp^3 BLAKE3: IXAIUR2/IXAGGR2/IXSTARK6/F8) was retired in Ix 0.6.0; re-prove with Pure Protocol v7 (F9 00 / F9 02)"
          .into(),
      );
    }
    let (resolved_entry, payload) = if ixvm::is_ixvm_entry(entry) {
      if args.len() != ixvm::CLAIM_WORDS
        || args.iter().any(|&w| w > u64::from(u32::MAX))
      {
        return Err("expected sixteen digest words".into());
      }
      let resolved =
        ixvm::resolve_invocation_entry(self.0.program.checked(), entry)?;
      let body = proof
        .strip_prefix(b"IXV7VM0\0")
        .or_else(|| proof.strip_prefix(crate::aggregate::IXVM_V7_MAGIC))
        .unwrap_or(proof);
      (resolved, body)
    } else if entry == V7_AGGR_ENTRY
      || crate::request::RECURSIVE_ENTRIES.contains(&entry)
    {
      if args.len() != V7_AGGR_WORDS
        || args.iter().any(|&w| w > u64::from(u32::MAX))
      {
        return Err(
          "expected a recursive entrypoint with 32 public digest words".into(),
        );
      }
      let body =
        proof.strip_prefix(crate::aggregate::AGGR_V7_MAGIC).unwrap_or(proof);
      (entry, body)
    } else {
      return Err(format!("unknown verification entrypoint `{entry}`"));
    };
    let vals = self.0.program.checked().field().decode(args)?;
    if payload.starts_with(&V7_128_WIRE_HEADER) {
      self.verify_envelope(resolved_entry, &vals, &[], payload)?;
      let (_, batch) = decode_v7_envelope(payload)?;
      return Ok(batch.proofs.len());
    }
    if payload.starts_with(&V7_128_ZK_WIRE_HEADER) {
      return Err(
        "v7-zk (F9 02) envelope requires V7ZkSystem verification".into(),
      );
    }
    self.verify_proof_bytes(resolved_entry, &vals, &[], payload)
  }

  /// Execute `request` on this Pure Protocol `v7` system without proving.
  pub fn execute_outcome(
    &self,
    request: &Request,
  ) -> Result<tools::Outcome, String> {
    let program = &self.0.program;
    let start = Instant::now();
    let kind = if program.first_entry().is_ok_and(|e| {
      e == V7_AGGR_ENTRY || crate::request::RECURSIVE_ENTRIES.contains(&e)
    }) {
      Kind::Recursion
    } else {
      Kind::Ixvm
    };
    let (_, _, record) = tools::execute_request_for_v7(program, kind, request)?;
    if !record.output.is_empty() {
      return Err("claim verifier returned a value".into());
    }
    let seconds = start.elapsed().as_secs_f64();
    let exec_stats = self.0.backend.execution_statistics(&record)?;
    let report = serde_json::json!({
      "protocol": "v7",
      "deferred_checks": program.deferred_checks(),
      "execution_seconds": seconds,
      "queries": record.queries.len(),
      "instructions": record.instructions,
      "executor": program.executor_name(),
      "execution_statistics": exec_stats,
    });
    Ok(tools::Outcome { status: 0, plan: None, report })
  }

  /// Execute and plan `request` on this Pure Protocol `v7` system without
  /// proving.
  pub fn plan_outcome(
    &self,
    request: &Request,
    options: &crate::protocol::Options,
  ) -> Result<tools::Outcome, String> {
    options.validate()?;
    let mut outcome = self.execute_outcome(request)?;
    outcome.plan = Some(tools::Planned {
      fits: true,
      can_split: true,
      suggested_parts: 1,
      generation_peak_bytes: 0,
      proving_peak_bytes: 0,
    });
    outcome.report["verified"] = false.into();
    Ok(outcome)
  }

  /// Execute, prove under Pure Protocol `v7` (`F9 00`), self-verify, and write
  /// the framed `F9 00 00 06` envelope to `output` alongside `.vk`, `.claims`,
  /// and `.report.json`.
  pub fn prove_outcome(
    &self,
    request: &Request,
    options: &crate::protocol::Options,
    output: &std::path::Path,
    threads: usize,
  ) -> Result<tools::Outcome, String> {
    options.validate()?;
    let program = &self.0.program;
    let start = Instant::now();
    let (entry, args, record) =
      tools::execute_request_for_v7(program, Kind::Ixvm, request)?;
    if !record.output.is_empty() {
      return Err("claim verifier returned a value".into());
    }
    let exec_secs = start.elapsed().as_secs_f64();
    let owned_prover;
    let prover = if options.device == self.0.device {
      self
    } else {
      owned_prover =
        Self::prepare_batch_on_device(program, self.0.parameters, options.device)?;
      &owned_prover
    };
    let run_prove =
      || prover.prove_record(&record, &entry, &args, &record.output);
    let proven = if threads == 0 {
      run_prove()?
    } else {
      rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .map_err(|e| e.to_string())?
        .install(run_prove)?
    };
    self.verify_proof(&entry, &args, &record.output, &proven.proof)?;
    let envelope = proven.envelope_bytes.as_deref().ok_or(
      "Pure Protocol v7 proof did not meet 128-bit PQ CDHZ25 floor",
    )?;
    let vk_bytes = self.vk_bytes()?;
    let claim_vals =
      self.0.backend.claim(&entry, &args, &record.output)?;
    let claims = stark_verifier::claims_bytes(&[claim_vals]);
    if let Some(parent) = output.parent()
      && !parent.as_os_str().is_empty()
    {
      std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    std::fs::write(output, envelope).map_err(|e| e.to_string())?;
    std::fs::write(format!("{}.vk", output.display()), &vk_bytes)
      .map_err(|e| e.to_string())?;
    std::fs::write(format!("{}.claims", output.display()), &claims)
      .map_err(|e| e.to_string())?;
    let exec_stats = self.0.backend.execution_statistics(&record)?;
    let report = serde_json::json!({
      "protocol": "v7",
      "params_label": v7_params_label(self.0.parameters),
      "execution_seconds": exec_secs,
      "trace_seconds": proven.witness_ms / 1_000.0,
      "proving_seconds": proven.prove_ms / 1_000.0,
      "executor": program.executor_name(),
      "instructions": record.instructions,
      "queries": record.queries.len(),
      "shards": proven.proof.proofs.len(),
      "proof_bytes": envelope.len(),
      "key_digest": blake3::hash(&vk_bytes).to_hex().to_string(),
      "execution_statistics": exec_stats,
      "verified": true,
    });
    let report_path =
      std::path::PathBuf::from(format!("{}.report.json", output.display()));
    crate::protocol::atomic_json(&report_path, &report)?;
    Ok(tools::Outcome {
      status: 0,
      plan: Some(tools::Planned {
        fits: true,
        can_split: true,
        suggested_parts: 1,
        generation_peak_bytes: 0,
        proving_peak_bytes: 0,
      }),
      report,
    })
  }

  /// Execute `MultiStark::ix_aggr_v7` against aggregation IO streams (`0..6`),
  /// returning the 32 canonical field arguments and execution record.
  pub fn execute_aggr_v7(
    &self,
    streams: &AggrStreams<'_>,
    allowed_blob: &[u8],
    out_claim_bytes: &[u8],
  ) -> Result<(Vec<Val>, Execution<Field>), String> {
    execute_aggr_v7_on_program(
      &self.0.program,
      streams,
      allowed_blob,
      out_claim_bytes,
    )
  }

  /// Execute, prove under Protocol `v7` (`F9 00`), and self-verify one
  /// `MultiStark::ix_aggr_v7` recursive aggregation step.
  pub fn prove_aggr_v7(
    &self,
    streams: &AggrStreams<'_>,
    allowed_blob: &[u8],
    out_claim_bytes: &[u8],
  ) -> Result<V7Proven, String> {
    let (args, record) =
      self.execute_aggr_v7(streams, allowed_blob, out_claim_bytes)?;
    let proven =
      self.prove_record(&record, V7_AGGR_ENTRY, &args, &record.output)?;
    self.verify_proof(V7_AGGR_ENTRY, &args, &record.output, &proven.proof)?;
    Ok(proven)
  }

  /// Execute, prove with streamed multi-shard `ShardFeed` + `V7Retention::Drop`
  /// on CPU or Blackwell CUDA, and self-verify one `MultiStark::ix_aggr_v7`
  /// step (handling huge `1.5M+`-row self-recursive traces with bounded VRAM
  /// and host RSS).
  #[allow(clippy::too_many_arguments)]
  pub fn prove_aggr_v7_streamed(
    &self,
    streams: &AggrStreams<'_>,
    allowed_blob: &[u8],
    out_claim_bytes: &[u8],
    max_rows: usize,
    retention: V7Retention,
    feed: Option<&ShardFeed>,
  ) -> Result<V7StreamedProven, String> {
    let (args, record) =
      self.execute_aggr_v7(streams, allowed_blob, out_claim_bytes)?;
    self.prove_record_streamed(
      &record,
      V7_AGGR_ENTRY,
      &args,
      &record.output,
      max_rows,
      retention,
      feed,
      true,
    )
  }

  fn finish_v7_proven(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    proof: V7BatchProof,
    witness_ms: f64,
    prove_ms: f64,
  ) -> Result<V7Proven, String> {
    let claim_vals = self.0.backend.claim(entry, args, output)?;
    let vk_digest_64 = self.0.backend.vk_digest_64();
    let claim_digest_64 = hash_publics_v7(&claim_vals);
    let header = V7EnvelopeHeader {
      zk: false,
      ext_degree: u8::try_from(EXTENSION_DEGREE_V7).unwrap(),
      params: self.0.parameters,
      fixed_outer_shape: true,
      salt_bytes: 0,
      shrinker_vk_digest_64: vk_digest_64,
      claim_digest_64,
    };
    let (proof_bytes, envelope_bytes) =
      if check_cdhz25_params(&self.0.parameters).is_ok() {
        let header_bytes = header.to_bytes()?;
        let env = proof
          .to_bytes_with_prefix(&header_bytes)
          .map_err(|e| format!("v7 proof encode: {e}"))?;
        debug_assert!(env.starts_with(&V7_128_WIRE_HEADER));
        debug_assert!(env.len() >= V7_HEADER_LEN);
        let body = env[V7_HEADER_LEN..].to_vec();
        (body, Some(env))
      } else {
        let body =
          proof.to_bytes().map_err(|e| format!("v7 proof encode: {e}"))?;
        (body, None)
      };
    Ok(V7Proven {
      mode: ProtocolMode::V7,
      header,
      proof,
      proof_bytes,
      envelope_bytes,
      vk_digest_64,
      claim_digest_64,
      witness_ms,
      prove_ms,
    })
  }

  /// Prove an executed [`Execution`] under Protocol `v7` (`F9 00`), returning
  /// the canonical proof bytes and (for `CDHZ25`-admitted parameters) the
  /// 141-byte `F9 00 00 06` framed wire envelope.
  ///
  /// Uses zero-host-lookup lazy Stage-1 streaming on standalone systems, and
  /// `ShardFeed` + `V7Retention::Drop` incremental sharding on segmented batch
  /// systems.
  pub fn prove_record(
    &self,
    record: &Execution<Field>,
    entry: &str,
    args: &[Val],
    output: &[Val],
  ) -> Result<V7Proven, String> {
    if self.is_segmented() {
      let max_rows = configured_v7_shard_max_rows_for_device(self.0.device)?;
      let retention = configured_v7_retention()?;
      let feed = ShardFeed::matching_current()?;
      return self
        .prove_record_streamed(
          record,
          entry,
          args,
          output,
          max_rows,
          retention,
          Some(&feed),
          false,
        )
        .map(|s| s.proven);
    }
    let t_wit = Instant::now();
    let traces = self.0.backend.generate_stage_1(record, entry, args)?;
    let witness_ms = t_wit.elapsed().as_secs_f64() * 1_000.0;

    let t_prove = Instant::now();
    let proof = self.0.backend.prove_streaming(entry, args, output, traces)?;
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1_000.0;
    self.finish_v7_proven(entry, args, output, proof, witness_ms, prove_ms)
  }

  /// Prove an executed [`Execution`] incrementally using cell-bounded trace
  /// shards, returning the raw [`V7IncrementalRun`] directly without cloning
  /// or serializing the [`V7BatchProof`] on the GPU proving thread.
  ///
  /// Uses `max_cells_override` if `Some`, otherwise resolves
  /// [`configured_v7_shard_max_cells_for_device`] for `self.device()`,
  /// `self.parameters().log_blowup`, and `max_ram_bytes`.
  #[allow(clippy::too_many_arguments)]
  pub fn prove_record_streamed_batch(
    &self,
    record: &Execution<Field>,
    entry: &str,
    args: &[Val],
    output: &[Val],
    max_cells_override: Option<u64>,
    max_ram_bytes: Option<u64>,
    max_rows: usize,
    retention: V7Retention,
    feed: Option<&ShardFeed>,
    verify: bool,
  ) -> Result<V7IncrementalRun, String> {
    let max_cells = match max_cells_override {
      Some(0) => {
        return Err("v7 shard_max_cells override must be positive".into());
      },
      Some(cells) => cells,
      None => configured_v7_shard_max_cells_for_device(
        self.0.device,
        self.0.parameters.log_blowup,
        max_ram_bytes,
      )?,
    };
    let t_layout = Instant::now();
    let layout =
      self.0.backend.cell_budget_layout(record, max_cells, max_rows)?;
    let layout_s = t_layout.elapsed().as_secs_f64();
    let t_fed = Instant::now();
    let run = self.0.backend.prove_incremental_fed(
      record, entry, args, output, &layout, retention, verify, feed,
    )?;
    let fed_s = t_fed.elapsed().as_secs_f64();
    if std::env::var_os("MULTI_STARK_PHASE_TIMERS").is_some() {
      eprintln!(
        "[v7/wrap] layout={:.3}s fed={:.3}s max_cells={} shards={}",
        layout_s,
        fed_s,
        max_cells,
        run.proof.proofs.len(),
      );
    }
    Ok(run)
  }

  /// Prove an executed [`Execution`] incrementally using cell-bounded trace
  /// shards (at most [`configured_v7_shard_max_cells_for_device`] committed
  /// cells and `max_rows` rows per circuit), [`V7Retention`] (`Retain` /
  /// `Drop` / `DropAll`), and optional [`ShardFeed`] producer pipelining.
  #[allow(clippy::too_many_arguments)]
  pub fn prove_record_streamed(
    &self,
    record: &Execution<Field>,
    entry: &str,
    args: &[Val],
    output: &[Val],
    max_rows: usize,
    retention: V7Retention,
    feed: Option<&ShardFeed>,
    verify: bool,
  ) -> Result<V7StreamedProven, String> {
    let run = self.prove_record_streamed_batch(
      record, entry, args, output, None, None, max_rows, retention, feed,
      verify,
    )?;
    let witness_ms = run.trace_seconds * 1_000.0;
    let prove_ms = run.proving_seconds * 1_000.0;
    let t_clone = Instant::now();
    let proof = run.proof.clone();
    let clone_s = t_clone.elapsed().as_secs_f64();
    let t_fin = Instant::now();
    let proven = self
      .finish_v7_proven(entry, args, output, proof, witness_ms, prove_ms)?;
    let fin_s = t_fin.elapsed().as_secs_f64();
    if std::env::var_os("MULTI_STARK_PHASE_TIMERS").is_some() {
      eprintln!("[v7/wrap] clone={:.3}s finish={:.3}s", clone_s, fin_s);
    }
    Ok(V7StreamedProven { proven, run })
  }

  /// Bind, execute, prove, and self-verify a [`Request`] under Protocol `v7`
  /// (`F9 00`).
  pub fn prove_request(
    &self,
    kind: Kind,
    request: &Request,
  ) -> Result<V7Proven, String> {
    let (entry, args, record) =
      tools::execute_request_for_v7(&self.0.program, kind, request)?;
    let proven = self.prove_record(&record, &entry, &args, &record.output)?;
    self.verify_proof(&entry, &args, &record.output, &proven.proof)?;
    Ok(proven)
  }

  /// Verify a decoded [`V7BatchProof`] against this system (supports both
  /// standalone single-shard and segmented multi-shard `MEMSEG` proofs).
  pub fn verify_proof(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    proof: &V7BatchProof,
  ) -> Result<(), String> {
    if self.is_segmented() {
      let claim = self.0.backend.claim(entry, args, output)?;
      self.0.backend.verify_batch(&[claim], proof)
    } else {
      self.0.backend.verify(entry, args, output, proof)
    }
  }

  /// Decode and verify raw canonical `V7BatchProof` bytes (without the 141-byte
  /// `F9 00` header).
  pub fn verify_proof_bytes(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    bytes: &[u8],
  ) -> Result<usize, String> {
    let proof = decode_v7_batch_proof(bytes)
      .map_err(|e| format!("v7 proof decode: {e}"))?;
    if proof.to_bytes().map_err(|e| e.to_string())? != bytes {
      return Err("noncanonical or trailing v7 proof bytes".into());
    }
    self.verify_proof(entry, args, output, &proof)?;
    Ok(proof.proofs.len())
  }

  /// Decode and verify a full `F9 00 00 06` (`141 B` header + canonical
  /// `V7BatchProof`) envelope fail-closed.
  pub fn verify_envelope(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    envelope: &[u8],
  ) -> Result<V7EnvelopeHeader, String> {
    let (header, proof) = decode_v7_envelope(envelope)?;
    if header.params != self.0.parameters {
      return Err(format!(
        "v7 envelope params {:?} differ from system params {:?}",
        header.params, self.0.parameters
      ));
    }
    if header.shrinker_vk_digest_64 != self.0.backend.vk_digest_64() {
      return Err("v7 envelope vk_digest_64 mismatch".into());
    }
    let claim_vals = self.0.backend.claim(entry, args, output)?;
    if header.claim_digest_64 != hash_publics_v7(&claim_vals) {
      return Err("v7 envelope claim_digest_64 mismatch".into());
    }
    self.verify_proof(entry, args, output, &proof)?;
    Ok(header)
  }
}

struct V7ZkSystemInner {
  program: Program,
  parameters: V7Parameters,
  backend: V7ZkBackend<'static, 'static, Field>,
  device: Option<i32>,
}

/// A checked [`Program`] prepared for Protocol `v7-zk` (`F9 02`, `Fp^5` +
/// `64 B` keyed `BLAKE2b-512` leaf salts + `W_R = 8` + `fixed_outer_shape` +
/// `zk_seed.len() >= 32`) proving and verification.
#[derive(Clone)]
pub struct V7ZkSystem(Arc<V7ZkSystemInner>);

impl V7ZkSystem {
  /// Prepare a CPU Protocol `v7-zk` system enforcing the 128-bit PQ `CDHZ25`
  /// floor.
  pub fn prepare(
    program: &Program,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::prepare_on_device(program, parameters, None)
  }

  /// Prepare a Protocol `v7-zk` system targeting an optional CUDA device
  /// (rejects GPU requests in CPU-only builds and negative device indices).
  pub fn prepare_on_device(
    program: &Program,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    if device.is_some() {
      crate::register_compiled_traces();
    }
    let plan = program.plan()?;
    let backend = V7ZkBackend::new_on_device(plan, parameters, device)?;
    Ok(Self(Arc::new(V7ZkSystemInner {
      program: program.clone(),
      parameters,
      backend,
      device,
    })))
  }

  /// Prepare a CPU Protocol `v7-zk` system without enforcing the 128-bit PQ
  /// floor (for fast unit tests and diagnostics only; never use in production).
  #[doc(hidden)]
  pub fn prepare_below_floor(
    program: &Program,
    parameters: V7Parameters,
  ) -> Result<Self, String> {
    Self::prepare_on_device_below_floor(program, parameters, None)
  }

  /// Prepare a Protocol `v7-zk` system targeting an optional CUDA device
  /// without enforcing the 128-bit PQ floor (tests/diagnostics only).
  #[doc(hidden)]
  pub fn prepare_on_device_below_floor(
    program: &Program,
    parameters: V7Parameters,
    device: Option<i32>,
  ) -> Result<Self, String> {
    let plan = program.plan()?;
    let backend =
      V7ZkBackend::new_on_device_below_floor(plan, parameters, device)?;
    Ok(Self(Arc::new(V7ZkSystemInner {
      program: program.clone(),
      parameters,
      backend,
      device,
    })))
  }

  pub fn program(&self) -> &Program {
    &self.0.program
  }

  pub fn parameters(&self) -> V7Parameters {
    self.0.parameters
  }

  pub fn device(&self) -> Option<i32> {
    self.0.device
  }

  pub fn release_device_memory(&self) {
    self.0.backend.release_device_memory();
  }

  pub fn vk_digest_64(&self) -> [u8; 64] {
    self.0.backend.vk_digest_64()
  }

  pub fn min_log_degree(&self) -> usize {
    self.0.backend.min_log_degree()
  }

  pub fn circuits(&self) -> usize {
    self.0.backend.system().circuits.len()
  }

  pub fn backend(&self) -> &V7ZkBackend<'static, 'static, Field> {
    &self.0.backend
  }

  /// Dense Protocol `v7-zk` verifying-key bytes (layout version `9`, matching
  /// `Ix.Cli.PureStarkVerifier` pure-Lean `v7-zk` verification).
  pub fn vk_bytes(&self) -> Result<Vec<u8>, String> {
    v7_zk_vk_to_bytes(self.0.backend.system(), self.0.parameters)
  }

  /// Function-table entry index carried in `entry`'s public claim.
  pub fn entry_index(&self, entry: &str, arity: usize) -> Result<u64, String> {
    let claim =
      self.0.backend.claim(entry, &vec![Val::default(); arity], &[])?;
    let [_channel, idx, ..] = claim.as_slice() else {
      return Err(format!("entry {entry}: claim missing call header"));
    };
    Ok(idx.as_canonical_u64())
  }

  /// Execute `MultiStark::ix_aggr_v7` against aggregation IO streams (`0..6`).
  pub fn execute_aggr_v7(
    &self,
    streams: &AggrStreams<'_>,
    allowed_blob: &[u8],
    out_claim_bytes: &[u8],
  ) -> Result<(Vec<Val>, Execution<Field>), String> {
    execute_aggr_v7_on_program(
      &self.0.program,
      streams,
      allowed_blob,
      out_claim_bytes,
    )
  }

  /// Execute, prove under hiding Protocol `v7-zk` (`F9 02`), and self-verify
  /// one `MultiStark::ix_aggr_v7` step.
  pub fn prove_aggr_v7(
    &self,
    streams: &AggrStreams<'_>,
    allowed_blob: &[u8],
    out_claim_bytes: &[u8],
    zk_seed: Option<&[u8]>,
  ) -> Result<V7ZkProven, String> {
    if let Some(seed) = zk_seed {
      check_v7_zk_seed(seed)?;
    }
    let (args, record) =
      self.execute_aggr_v7(streams, allowed_blob, out_claim_bytes)?;
    let proven = self.prove_record(
      &record,
      V7_AGGR_ENTRY,
      &args,
      &record.output,
      zk_seed,
    )?;
    self.verify_proof(V7_AGGR_ENTRY, &args, &record.output, &proven.proof)?;
    Ok(proven)
  }

  /// Prove an executed [`Execution`] under Protocol `v7-zk` (`F9 02`).
  ///
  /// When `zk_seed` is `Some(seed)`, enforces `seed.len() >= 32` fail-closed
  /// before proving.
  pub fn prove_record(
    &self,
    record: &Execution<Field>,
    entry: &str,
    args: &[Val],
    output: &[Val],
    zk_seed: Option<&[u8]>,
  ) -> Result<V7ZkProven, String> {
    if let Some(seed) = zk_seed {
      check_v7_zk_seed(seed)?;
    }
    let t_wit = Instant::now();
    let traces = self.0.backend.generate_stage_1(record, entry, args)?;
    let witness_ms = t_wit.elapsed().as_secs_f64() * 1_000.0;

    let t_prove = Instant::now();
    let proof = match zk_seed {
      Some(seed) => self
        .0
        .backend
        .prove_streaming_with_seed(entry, args, output, traces, seed)?,
      None => self.0.backend.prove_streaming(entry, args, output, traces)?,
    };
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1_000.0;

    let claim_vals = self.0.backend.claim(entry, args, output)?;
    let vk_digest_64 = self.0.backend.vk_digest_64();
    let claim_digest_64 = hash_publics_v7(&claim_vals);
    let header = V7EnvelopeHeader {
      zk: true,
      ext_degree: u8::try_from(EXTENSION_DEGREE_V7).unwrap(),
      params: self.0.parameters,
      fixed_outer_shape: V7_ZK_FIXED_OUTER_SHAPE,
      salt_bytes: u8::try_from(V7_ZK_LEAF_SALT_BYTES).unwrap(),
      shrinker_vk_digest_64: vk_digest_64,
      claim_digest_64,
    };
    let proof_bytes =
      proof.to_bytes().map_err(|e| format!("v7-zk proof encode: {e}"))?;
    let envelope_bytes = if check_cdhz25_params(&self.0.parameters).is_ok() {
      let header_bytes = header.to_bytes()?;
      let mut env = Vec::with_capacity(V7_HEADER_LEN + proof_bytes.len());
      env.extend_from_slice(&header_bytes);
      env.extend_from_slice(&proof_bytes);
      debug_assert!(env.starts_with(&V7_128_ZK_WIRE_HEADER));
      debug_assert_eq!(env.len(), V7_HEADER_LEN + proof_bytes.len());
      Some(env)
    } else {
      None
    };
    Ok(V7ZkProven {
      mode: ProtocolMode::V7Zk,
      header,
      proof,
      proof_bytes,
      envelope_bytes,
      vk_digest_64,
      claim_digest_64,
      witness_ms,
      prove_ms,
    })
  }

  /// Bind, execute, prove, and self-verify a [`Request`] under Protocol `v7-zk`
  /// (`F9 02`), enforcing `zk_seed.len() >= 32` when `Some`.
  pub fn prove_request(
    &self,
    kind: Kind,
    request: &Request,
    zk_seed: Option<&[u8]>,
  ) -> Result<V7ZkProven, String> {
    if let Some(seed) = zk_seed {
      check_v7_zk_seed(seed)?;
    }
    let (entry, args, record) =
      tools::execute_request_for_v7(&self.0.program, kind, request)?;
    let proven =
      self.prove_record(&record, &entry, &args, &record.output, zk_seed)?;
    self.verify_proof(&entry, &args, &record.output, &proven.proof)?;
    Ok(proven)
  }

  /// Verify a decoded [`V7ZkBatchProof`] against this system.
  pub fn verify_proof(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    proof: &V7ZkBatchProof,
  ) -> Result<(), String> {
    self.0.backend.verify(entry, args, output, proof)
  }

  /// Decode and verify raw canonical `V7ZkBatchProof` bytes (without the
  /// 141-byte `F9 02` header).
  pub fn verify_proof_bytes(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    bytes: &[u8],
  ) -> Result<usize, String> {
    let proof = decode_v7_zk_batch_proof(bytes)
      .map_err(|e| format!("v7-zk proof decode: {e}"))?;
    if proof.to_bytes().map_err(|e| e.to_string())? != bytes {
      return Err("noncanonical or trailing v7-zk proof bytes".into());
    }
    self.0.backend.verify(entry, args, output, &proof)?;
    Ok(proof.proofs.len())
  }

  /// Decode and verify a full `F9 02 00 06` (`141 B` header + canonical
  /// `V7ZkBatchProof`) envelope fail-closed.
  pub fn verify_envelope(
    &self,
    entry: &str,
    args: &[Val],
    output: &[Val],
    envelope: &[u8],
  ) -> Result<V7EnvelopeHeader, String> {
    let (header, proof) = decode_v7_zk_envelope(envelope)?;
    if header.params != self.0.parameters {
      return Err(format!(
        "v7-zk envelope params {:?} differ from system params {:?}",
        header.params, self.0.parameters
      ));
    }
    if header.shrinker_vk_digest_64 != self.0.backend.vk_digest_64() {
      return Err("v7-zk envelope vk_digest_64 mismatch".into());
    }
    let claim_vals = self.0.backend.claim(entry, args, output)?;
    if header.claim_digest_64 != hash_publics_v7(&claim_vals) {
      return Err("v7-zk envelope claim_digest_64 mismatch".into());
    }
    self.0.backend.verify(entry, args, output, &proof)?;
    Ok(header)
  }
}

fn execute_aggr_v7_on_program(
  program: &Program,
  streams: &AggrStreams<'_>,
  allowed_blob: &[u8],
  out_claim_bytes: &[u8],
) -> Result<(Vec<Val>, Execution<Field>), String> {
  let checked = program.checked();
  let mut builder = AdviceBuilder::new(checked.field())?;
  for (channel, key, payload) in streams.entries() {
    builder.push_bytes(*channel, key, payload)?;
  }
  let advice = builder.finish();
  let hints = stark_verifier::prepare_advice(checked, &advice)?;
  let arg_words = v7_aggr_args(allowed_blob, out_claim_bytes);
  let args = checked.field().decode(&arg_words)?;
  let record = match crate::executor::Executor::try_execute_native(
    checked,
    &hints,
    V7_AGGR_ENTRY,
    args.clone(),
  ) {
    Some(result) => result,
    None => hints.execute(V7_AGGR_ENTRY, args.clone()),
  }
  .map_err(|e| format!("ix_aggr_v7 execute failed: {e}"))?;
  Ok((args, record))
}

#[cfg(test)]
mod tests {
  use super::*;
  use aiur::{
    artifact::{Digest, Package},
    bytecode::{
      Binary, Entry, Function, Instruction, Program as RawProgram, Type,
      VERSION,
    },
    trace::{
      Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial,
      PopulationStep, TraceArtifact,
    },
    value::IoType,
  };
  use multi_stark::p3_field::{PrimeCharacteristicRing, PrimeField64};

  fn synthetic_program() -> Program {
    let raw = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: "cube_plus_one".into(),
        params: vec![Type::Field],
        result: Type::Field,
        registers: 5,
        code: vec![
          Instruction::Binary {
            dest: 1,
            operator: Binary::Mul,
            left: 0,
            right: 0,
          },
          Instruction::Binary {
            dest: 2,
            operator: Binary::Mul,
            left: 1,
            right: 0,
          },
          Instruction::Literal { dest: 3, value: 1 },
          Instruction::Binary {
            dest: 4,
            operator: Binary::Add,
            left: 2,
            right: 3,
          },
          Instruction::Ret { value: vec![4] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "cube_plus_one".into(),
        function: 0,
        inputs: vec![IoType::Field],
        output: Some(IoType::Field),
      }],
    };
    let c1 = Polynomial::Sub(Box::new([
      Polynomial::Var(1),
      Polynomial::Mul(Box::new([Polynomial::Var(0), Polynomial::Var(0)])),
    ]));
    let c2 = Polynomial::Sub(Box::new([
      Polynomial::Var(2),
      Polynomial::Mul(Box::new([Polynomial::Var(1), Polynomial::Var(0)])),
    ]));
    let c3 = Polynomial::Sub(Box::new([Polynomial::Var(3), Polynomial::Var(5)]));
    let c4 = Polynomial::Sub(Box::new([
      Polynomial::Var(4),
      Polynomial::Add(Box::new([Polynomial::Var(2), Polynomial::Var(3)])),
    ]));
    let trace = TraceArtifact {
      version: 3,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: "cube_plus_one".into(),
        width: 6,
        activation: 5,
        inputs: vec![0],
        output: vec![Polynomial::Var(4)],
        constraints: vec![c1, c2, c3, c4],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: "cube_plus_one".into(),
        chip: "cube_plus_one".into(),
        witnesses: 5,
        inputs: vec![0],
        output: vec![4],
        steps: vec![
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![1],
              values: vec![Polynomial::Mul(Box::new([
                Polynomial::Var(0),
                Polynomial::Var(0),
              ]))],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![2],
              values: vec![Polynomial::Mul(Box::new([
                Polynomial::Var(1),
                Polynomial::Var(0),
              ]))],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![3],
              values: vec![Polynomial::Const(1)],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![4],
              values: vec![Polynomial::Add(Box::new([
                Polynomial::Var(2),
                Polynomial::Var(3),
              ]))],
            },
          },
        ],
        writes: (0..5)
          .map(|col| ColumnWrite {
            column: col,
            source: col,
            guard: Polynomial::Const(1),
          })
          .collect(),
      }],
      groups: vec![],
      vectorized: vec![],
    };
    let digest = Digest::of(
      &Package { program: raw.clone(), trace: Some(trace.clone()) }.encode(),
    );
    Program::new(raw, trace, digest).expect("program")
  }

  #[test]
  fn v7_and_v7_zk_systems_prove_verify_and_enforce_seed_and_device_guards() {
    let prog = synthetic_program();
    let args = vec![Val::from_u64(5)];
    let record =
      prog.checked().execute("cube_plus_one", args.clone()).expect("exec");
    assert_eq!(record.output, vec![Val::from_u64(126)]);
    // Fail-closed retirement: verify_cli_proof rejects every retired v6 tag.
    let v7_fast = V7System::prepare_below_floor(
      &prog,
      V7Parameters {
        log_blowup: 3,
        max_log_arity: 4,
        log_final_poly_len: 8,
        num_queries: 4,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: 0,
      },
    )
    .expect("v7 fast");
    for retired in [
      b"IXAIUR2\0payload".as_slice(),
      b"IXAGGR2\0payload".as_slice(),
      b"IXSTARK6\0payload".as_slice(),
      &[0xF8, 0x00, 0x00, 0x06, 0, 0, 0, 0],
    ] {
      let err = v7_fast
        .verify_cli_proof("IxVM::verify_claim", &[0; 16], retired)
        .unwrap_err();
      assert!(
        err.contains("Protocol v6") && err.contains("retired"),
        "expected Protocol v6 retirement error, got: {err}"
      );
    }

    // GPU requests fail closed on CPU builds; negative devices always rejected.
    assert!(
      V7System::prepare_on_device(
        &prog,
        V7Parameters::INNER_ARITY16_DEFAULT,
        Some(-1)
      )
      .is_err()
    );
    assert!(
      V7ZkSystem::prepare_on_device(
        &prog,
        V7Parameters::INNER_ARITY16_DEFAULT,
        Some(-1)
      )
      .is_err()
    );
    #[cfg(not(feature = "cuda"))]
    {
      assert!(
        V7System::prepare_on_device(
          &prog,
          V7Parameters::INNER_ARITY16_DEFAULT,
          Some(0)
        )
        .is_err()
      );
      assert!(
        V7ZkSystem::prepare_on_device(
          &prog,
          V7Parameters::INNER_ARITY16_DEFAULT,
          Some(0)
        )
        .is_err()
      );
    }

    let fast = V7Parameters {
      log_blowup: 3,
      num_queries: 8,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };

    // 1. Transparent Protocol v7 (F9 00)
    let sys7 = V7System::prepare_below_floor(&prog, fast).expect("v7 sys");
    let proven7 = sys7
      .prove_record(&record, "cube_plus_one", &args, &record.output)
      .expect("prove v7");
    assert_eq!(proven7.mode, ProtocolMode::V7);
    assert!(!proven7.header.zk);
    assert_eq!(proven7.header.salt_bytes, 0);
    assert_eq!(proven7.vk_digest_64, sys7.vk_digest_64());
    assert_eq!(
      sys7
        .verify_proof_bytes(
          "cube_plus_one",
          &args,
          &record.output,
          &proven7.proof_bytes
        )
        .expect("verify v7 bytes"),
      1
    );
    assert!(
      sys7
        .verify_proof_bytes(
          "cube_plus_one",
          &args,
          &[Val::from_u64(127)],
          &proven7.proof_bytes
        )
        .is_err()
    );
    let mut bad7 = proven7.proof_bytes;
    let mid = bad7.len() / 2;
    bad7[mid] ^= 1;
    assert!(
      sys7
        .verify_proof_bytes("cube_plus_one", &args, &record.output, &bad7)
        .is_err()
    );

    // 2. Hiding Protocol v7-zk (F9 02, 64 B salt + zk_seed.len() >= 32)
    let sys7zk =
      V7ZkSystem::prepare_below_floor(&prog, fast).expect("v7-zk sys");
    assert!(
      sys7zk
        .prove_record(
          &record,
          "cube_plus_one",
          &args,
          &record.output,
          Some(&[0u8; 31])
        )
        .is_err()
    );
    assert!(
      sys7zk
        .prove_record(
          &record,
          "cube_plus_one",
          &args,
          &record.output,
          Some(&[0x3Cu8; 32]),
        )
        .is_err()
    );
    let test_seed: [u8; 32] = std::array::from_fn(|i| 0x3Cu8.wrapping_add(i as u8));
    let proven7zk = sys7zk
      .prove_record(
        &record,
        "cube_plus_one",
        &args,
        &record.output,
        Some(&test_seed),
      )
      .expect("prove v7-zk");
    assert_eq!(proven7zk.mode, ProtocolMode::V7Zk);
    assert!(proven7zk.header.zk);
    assert!(proven7zk.header.fixed_outer_shape);
    assert_eq!(proven7zk.header.salt_bytes, 64);
    assert_eq!(
      sys7zk
        .verify_proof_bytes(
          "cube_plus_one",
          &args,
          &record.output,
          &proven7zk.proof_bytes
        )
        .expect("verify v7-zk bytes"),
      1
    );
    assert!(
      sys7zk
        .verify_proof_bytes(
          "cube_plus_one",
          &args,
          &[Val::from_u64(125)],
          &proven7zk.proof_bytes
        )
        .is_err()
    );
  }

  /// Compact `IxVM`-shaped leaf Aiur program (`verify_claim([Field; 16]) -> ()`)
  /// exposing canonical claim `[1, 0, d0..d15]` for live Protocol `v7` recursive
  /// aggregation E2E testing.
  fn synthetic_ixvm_leaf_program() -> Program {
    let raw = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: "verify_claim".into(),
        params: vec![Type::Field; 16],
        result: Type::Tuple { items: vec![] },
        registers: 18,
        code: vec![
          Instruction::Binary {
            dest: 16,
            operator: Binary::Add,
            left: 0,
            right: 1,
          },
          Instruction::Binary {
            dest: 17,
            operator: Binary::Mul,
            left: 16,
            right: 2,
          },
          Instruction::Ret { value: vec![] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "verify_claim".into(),
        function: 0,
        inputs: vec![IoType::Field; 16],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    let c1 = Polynomial::Sub(Box::new([
      Polynomial::Var(16),
      Polynomial::Add(Box::new([Polynomial::Var(0), Polynomial::Var(1)])),
    ]));
    let c2 = Polynomial::Sub(Box::new([
      Polynomial::Var(17),
      Polynomial::Mul(Box::new([Polynomial::Var(16), Polynomial::Var(2)])),
    ]));
    let trace = TraceArtifact {
      version: 3,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: "verify_claim".into(),
        width: 19,
        activation: 18,
        inputs: (0..16).collect(),
        output: vec![],
        constraints: vec![c1, c2],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: "verify_claim".into(),
        chip: "verify_claim".into(),
        witnesses: 18,
        inputs: (0..16).collect(),
        output: vec![],
        steps: vec![
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![16],
              values: vec![Polynomial::Add(Box::new([
                Polynomial::Var(0),
                Polynomial::Var(1),
              ]))],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![17],
              values: vec![Polynomial::Mul(Box::new([
                Polynomial::Var(16),
                Polynomial::Var(2),
              ]))],
            },
          },
        ],
        writes: (0..18)
          .map(|col| ColumnWrite {
            column: col,
            source: col,
            guard: Polynomial::Const(1),
          })
          .collect(),
      }],
      groups: vec![],
      vectorized: vec![],
    };
    let digest = Digest::of(
      &Package { program: raw.clone(), trace: Some(trace.clone()) }.encode(),
    );
    Program::new(raw, trace, digest).expect("leaf program")
  }

  /// Compact 32-arg `aggr`-ABI Aiur program (`ix_aggr_stub([Field; 32]) -> ()`)
  /// used to live-prove Shape 1 (`wrap aggr` -> `F9 02` `v7-zk`) within `< 4 GiB`
  /// peak RSS alongside full self-recursive execution of `MultiStark::ix_aggr_v7`.
  fn synthetic_aggr_child_program() -> Program {
    let raw = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      functions: vec![Function {
        name: "ix_aggr_stub".into(),
        params: vec![Type::Field; 32],
        result: Type::Tuple { items: vec![] },
        registers: 34,
        code: vec![
          Instruction::Binary {
            dest: 32,
            operator: Binary::Add,
            left: 0,
            right: 16,
          },
          Instruction::Binary {
            dest: 33,
            operator: Binary::Mul,
            left: 32,
            right: 1,
          },
          Instruction::Ret { value: vec![] },
        ],
      }],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "ix_aggr_stub".into(),
        function: 0,
        inputs: vec![IoType::Field; 32],
        output: Some(IoType::Tuple { items: vec![] }),
      }],
    };
    let c1 = Polynomial::Sub(Box::new([
      Polynomial::Var(32),
      Polynomial::Add(Box::new([Polynomial::Var(0), Polynomial::Var(16)])),
    ]));
    let c2 = Polynomial::Sub(Box::new([
      Polynomial::Var(33),
      Polynomial::Mul(Box::new([Polynomial::Var(32), Polynomial::Var(1)])),
    ]));
    let trace = TraceArtifact {
      version: 3,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      chips: vec![Chip {
        name: "ix_aggr_stub".into(),
        width: 35,
        activation: 34,
        inputs: (0..32).collect(),
        output: vec![],
        constraints: vec![c1, c2],
        sends: vec![],
        memory: vec![],
        depth: ChipDepth::default(),
      }],
      functions: vec![FunctionPlan {
        name: "ix_aggr_stub".into(),
        chip: "ix_aggr_stub".into(),
        witnesses: 34,
        inputs: (0..32).collect(),
        output: vec![],
        steps: vec![
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![32],
              values: vec![Polynomial::Add(Box::new([
                Polynomial::Var(0),
                Polynomial::Var(16),
              ]))],
            },
          },
          PopulationStep {
            guard: Polynomial::Const(1),
            action: Action::Assign {
              dest: vec![33],
              values: vec![Polynomial::Mul(Box::new([
                Polynomial::Var(32),
                Polynomial::Var(1),
              ]))],
            },
          },
        ],
        writes: (0..34)
          .map(|col| ColumnWrite {
            column: col,
            source: col,
            guard: Polynomial::Const(1),
          })
          .collect(),
      }],
      groups: vec![],
      vectorized: vec![],
    };
    let digest = Digest::of(
      &Package { program: raw.clone(), trace: Some(trace.clone()) }.encode(),
    );
    Program::new(raw, trace, digest).expect("aggr stub program")
  }

  #[test]
  fn v7_proof_binds_every_public_digest_limb() {
    use stark_verifier::v7::b2m16_digest_words;
    let allowed = b"test allowed programs";
    let statement = b"test statement";
    for (prog, entry, words) in [
      (
        synthetic_ixvm_leaf_program(),
        "verify_claim",
        b2m16_digest_words(statement).to_vec(),
      ),
      (
        synthetic_aggr_child_program(),
        "ix_aggr_stub",
        v7_aggr_args(allowed, statement),
      ),
    ] {
      // Small synthetic circuits exercise public input binding even when
      // IX_AGGR_V7_ARTIFACT is unavailable. Never emit a release envelope.
      let system = V7System::prepare_below_floor(
        &prog,
        V7Parameters {
          num_queries: 4,
          query_proof_of_work_bits: 0,
          ..V7Parameters::INNER_ARITY16_DEFAULT
        },
      )
      .unwrap();
      let args: Vec<_> = words.iter().copied().map(Val::from_u64).collect();
      let record = prog.checked().execute(entry, args.clone()).unwrap();
      let proven = system.prove_record(&record, entry, &args, &[]).unwrap();
      system.verify_proof(entry, &args, &[], &proven.proof).unwrap();
      assert!(
        system
          .verify_proof(entry, &args[..args.len() / 2], &[], &proven.proof)
          .is_err()
      );
      for (i, &word) in words.iter().enumerate() {
        let mut bad = args.clone();
        bad[i] = Val::from_u64(word ^ 1);
        assert!(
          system.verify_proof(entry, &bad, &[], &proven.proof).is_err(),
          "{entry} ignored public argument {i}"
        );
      }
    }
  }

  #[test]
  fn v7_live_two_leaf_recursive_aggr_and_v7zk_outer() {
    let Ok(artifact_path) = std::env::var("IX_AGGR_V7_ARTIFACT") else {
      eprintln!(
        "[v7-e2e] IX_AGGR_V7_ARTIFACT not set; skipping live MultiStark::ix_aggr_v7 E2E"
      );
      return;
    };
    use aggregate_controller::{
      protocol::ChildKind,
      statement::{CanonicalTree, ShardSet, Statement, SubjectTree},
      streams::{Child, Keys, Transport, pair, wrap},
    };
    use ix_common::address::Address;
    use ixon::ClaimContext;
    use rustc_hash::FxHashMap;
    use stark_verifier::v7::{
      b2m16_digest_words, v7_aggr_claims_bytes, v7_allowed_blob,
      v7_outer_claim_aggr, v7_outer_claim_ixvm, v7_vk_b2m16_digest,
    };

    let t0 = Instant::now();
    let pkg_bytes =
      std::fs::read(&artifact_path).expect("read IX_AGGR_V7_ARTIFACT");
    let pkg = Package::decode(&pkg_bytes).expect("decode ix_aggr_v7 package");
    let trace = pkg.trace.expect("ix_aggr_v7 package must include trace plan");
    let aggr_prog =
      Program::new(pkg.program, trace, Digest::of(&pkg_bytes)).expect("aggr prog");

    let device: Option<i32> = if std::env::var("IX_V7_FORCE_CPU").as_deref() == Ok("1") {
      None
    } else if let Ok(raw) = std::env::var("IX_V7_CUDA_DEVICE") {
      if raw.trim().is_empty() || raw.trim().eq_ignore_ascii_case("cpu") {
        None
      } else {
        Some(raw.trim().parse::<i32>().expect("IX_V7_CUDA_DEVICE i32"))
      }
    } else {
      #[cfg(feature = "cuda")]
      {
        Some(0)
      }
      #[cfg(not(feature = "cuda"))]
      {
        None
      }
    };
    let params = V7Parameters::INNER_ARITY16_DEFAULT;
    let leaf_prog = synthetic_ixvm_leaf_program();
    let leaf_v7 =
      V7System::prepare_on_device(&leaf_prog, params, device).expect("leaf v7");
    // Use segmented batch-capable `V7System::prepare_batch_on_device` so BOTH
    // Hop 1a and TRUE SELF-RECURSIVE Hop 2a share the exact same `aggr_vk` and
    // run multi-shard `ShardFeed` + `V7Retention::Drop` streaming on GPU/CPU!
    let aggr_v7 = V7System::prepare_batch_on_device(&aggr_prog, params, device)
      .expect("aggr v7 batch");
    let aggr_v7zk = V7ZkSystem::prepare_on_device(&aggr_prog, params, device)
      .expect("aggr v7zk");

    let leaf_vk = leaf_v7.vk_bytes().expect("leaf v7 vk");
    let aggr_vk = aggr_v7.vk_bytes().expect("aggr v7 vk");
    let aggr_zk_vk = aggr_v7zk.vk_bytes().expect("aggr v7zk vk");
    let leaf_entry = leaf_v7.entry_index("verify_claim", 16).expect("leaf idx");
    let aggr_entry = aggr_v7.entry_index(V7_AGGR_ENTRY, 32).expect("aggr idx");
    let allowed = v7_allowed_blob(&leaf_vk, leaf_entry, &aggr_vk, aggr_entry);
    assert_eq!(allowed.len(), 144);

    let rss_mib = || -> f64 {
      #[cfg(target_os = "linux")]
      {
        std::fs::read_to_string("/proc/self/status")
          .ok()
          .and_then(|s| {
            s.lines()
              .find(|l| l.starts_with("VmHWM:"))
              .and_then(|l| l.split_whitespace().nth(1))
              .and_then(|v| v.parse::<f64>().ok())
          })
          .map_or(0.0, |kb| kb / 1024.0)
      }
      #[cfg(not(target_os = "linux"))]
      {
        0.0
      }
    };
    let vram_note = || -> String {
      #[cfg(feature = "cuda")]
      if let Some(dev) = device {
        if let Ok(out) = std::process::Command::new("nvidia-smi")
          .args([
            "--query-gpu=memory.used,memory.free",
            "--format=csv,noheader,nounits",
            "-i",
            &dev.to_string(),
          ])
          .output()
          && out.status.success()
        {
          let text = String::from_utf8_lossy(&out.stdout);
          let parts: Vec<&str> = text.trim().split(',').map(str::trim).collect();
          if parts.len() == 2 {
            return format!(
              "vram_used={}MiB vram_free={}MiB",
              parts[0], parts[1]
            );
          }
        }
        return format!("cuda:{dev}");
      }
      "cpu".to_owned()
    };

    eprintln!(
      "[v7-e2e] prepared (device={device:?}, segmented={}, aggr_executor={}): aggr_v7 circuits={}, aggr_v7zk circuits={}, aggr_entry={}, leaf_vk={}B, aggr_vk={}B, aggr_v7_vk_digest64={}, aggr_v7_vk_b2m16={}, aggr_v7zk_vk_digest64={}, rss_hwm={:.1}MiB {}",
      aggr_v7.is_segmented(),
      aggr_prog.executor_name(),
      aggr_v7.circuits(),
      aggr_v7zk.circuits(),
      aggr_entry,
      leaf_vk.len(),
      aggr_vk.len(),
      hex_bytes(&aggr_v7.vk_digest_64()),
      hex_bytes(&v7_vk_b2m16_digest(&aggr_vk)),
      hex_bytes(&aggr_v7zk.vk_digest_64()),
      rss_mib(),
      vram_note(),
    );

    // Two sorted 64-byte B2M16 addresses A < B.
    let mut addrs = [
      Address::hash(b"ix-v7-e2e-subject-alpha"),
      Address::hash(b"ix-v7-e2e-subject-beta"),
    ];
    addrs.sort();
    let [addr_a, addr_b] = addrs;
    let ctx = ClaimContext::for_literal_class(Address::hash(b"ix-v7-e2e-class"));
    let left_stmt = Statement::new(
      ctx.clone(),
      SubjectTree::canonical(vec![addr_a.clone()], ShardSet::singleton(0, 2))
        .expect("left subj"),
      None,
    );
    let right_stmt = Statement::new(
      ctx,
      SubjectTree::canonical(vec![addr_b.clone()], ShardSet::singleton(1, 2))
        .expect("right subj"),
      CanonicalTree::from_sorted(vec![addr_a.clone()]).expect("right asm"),
    );
    let mut owners = FxHashMap::default();
    owners.insert(addr_a, 0usize);
    owners.insert(addr_b, 1usize);
    let out_stmt =
      Statement::join(&left_stmt, &right_stmt, false, &owners).expect("join");
    assert!(out_stmt.assumptions.is_none(), "assumption A must be discharged");

    // 1. Prove both leaf v7 (F9 00) proofs at production CDHZ25 INNER_DEFAULT.
    let prove_leaf = |stmt: &Statement| -> (V7Proven, Vec<u8>) {
      let arg_words = b2m16_digest_words(&stmt.claim_bytes);
      let args: Vec<Val> =
        arg_words.iter().map(|&w| Val::from_u64(w)).collect();
      let record = leaf_prog
        .checked()
        .execute("verify_claim", args.clone())
        .expect("exec leaf");
      let proven = leaf_v7
        .prove_record(&record, "verify_claim", &args, &record.output)
        .expect("prove leaf v7");
      leaf_v7
        .verify_proof("verify_claim", &args, &record.output, &proven.proof)
        .expect("verify leaf v7");
      let claim = v7_outer_claim_ixvm(leaf_entry, &stmt.claim_bytes);
      let claims_bytes = v7_aggr_claims_bytes(&[&claim]);
      (proven, claims_bytes)
    };
    let (leaf0, leaf0_claims) = prove_leaf(&left_stmt);
    let (leaf1, leaf1_claims) = prove_leaf(&right_stmt);
    eprintln!(
      "[v7-e2e] leaves proved (F9 00 CDHZ25 lb=3 q=187 qpow=28): leaf0={}B ({:.1}ms), leaf1={}B ({:.1}ms), rss_hwm={:.1}MiB {}",
      leaf0.proof_bytes.len(),
      leaf0.prove_ms,
      leaf1.proof_bytes.len(),
      leaf1.prove_ms,
      rss_mib(),
      vram_note(),
    );

    let keys = Keys { allowed: &allowed, ixvm: &leaf_vk, aggr: &aggr_vk };

    // 2. Shape 0 (wrap leaf) -> transparent F9 00 outer proof.
    let hop0_streams = wrap(
      keys,
      0,
      Transport {
        kind: ChildKind::Ixvm,
        proof: &leaf0.proof_bytes,
        claims: &leaf0_claims,
      },
    );
    let hop0 = aggr_v7
      .prove_aggr_v7(&hop0_streams, &allowed, &left_stmt.claim_bytes)
      .expect("hop0 shape-0 v7 prove");
    let hop0_env = hop0.envelope_bytes.as_ref().expect("hop0 F9 00 envelope");
    let hop0_args: Vec<Val> = v7_aggr_args(&allowed, &left_stmt.claim_bytes)
      .into_iter()
      .map(Val::from_u64)
      .collect();
    aggr_v7
      .verify_envelope(V7_AGGR_ENTRY, &hop0_args, &[], hop0_env)
      .expect("verify hop0 F9 00 envelope");
    let hop0_claim =
      v7_outer_claim_aggr(aggr_entry, &allowed, &left_stmt.claim_bytes);
    let hop0_claims_bytes = v7_aggr_claims_bytes(&[&hop0_claim]);
    eprintln!(
      "[v7-e2e] Shape 0 (wrap leaf -> F9 00): proof={}B, env={}B, shards={}, witness={:.1}ms, prove={:.1}ms, rss_hwm={:.1}MiB {}",
      hop0.proof_bytes.len(),
      hop0_env.len(),
      hop0.proof.proofs.len(),
      hop0.witness_ms,
      hop0.prove_ms,
      rss_mib(),
      vram_note(),
    );

    // 3. Hop 1a (Shape 2: flat pair leaf+leaf) -> transparent v7 (F9 00) outer proof.
    let hop1_streams = pair(
      keys,
      2,
      Child {
        kind: ChildKind::Ixvm,
        statement: &left_stmt,
        proof: &leaf0.proof_bytes,
        claims: &leaf0_claims,
      },
      Child {
        kind: ChildKind::Ixvm,
        statement: &right_stmt,
        proof: &leaf1.proof_bytes,
        claims: &leaf1_claims,
      },
      &out_stmt,
      false,
      &owners,
    )
    .expect("hop1 pair streams");

    // 1-bit tamper on child leaf proof MUST fail in-circuit execution.
    let mut bad_leaf0 = leaf0.proof_bytes.clone();
    let mid = bad_leaf0.len() / 2;
    bad_leaf0[mid] ^= 1;
    let bad_hop1_streams = pair(
      keys,
      2,
      Child {
        kind: ChildKind::Ixvm,
        statement: &left_stmt,
        proof: &bad_leaf0,
        claims: &leaf0_claims,
      },
      Child {
        kind: ChildKind::Ixvm,
        statement: &right_stmt,
        proof: &leaf1.proof_bytes,
        claims: &leaf1_claims,
      },
      &out_stmt,
      false,
      &owners,
    )
    .expect("bad hop1 streams");
    assert!(
      aggr_v7
        .execute_aggr_v7(&bad_hop1_streams, &allowed, &out_stmt.claim_bytes)
        .is_err(),
      "tampered v7 child proof must fail in-circuit MultiStark::ix_aggr_v7"
    );

    let hop1 = aggr_v7
      .prove_aggr_v7(&hop1_streams, &allowed, &out_stmt.claim_bytes)
      .expect("hop1 v7 prove");
    let hop1_env = hop1.envelope_bytes.as_ref().expect("hop1 F9 00 envelope");
    let hop1_args: Vec<Val> = v7_aggr_args(&allowed, &out_stmt.claim_bytes)
      .into_iter()
      .map(Val::from_u64)
      .collect();
    aggr_v7
      .verify_envelope(V7_AGGR_ENTRY, &hop1_args, &[], hop1_env)
      .expect("verify hop1 F9 00 envelope");
    let mut bad_hop1 = hop1.proof_bytes.clone();
    let mid1 = bad_hop1.len() / 2;
    bad_hop1[mid1] ^= 1;
    assert!(
      aggr_v7
        .verify_proof_bytes(V7_AGGR_ENTRY, &hop1_args, &[], &bad_hop1)
        .is_err(),
      "tampered hop1 v7 proof must be rejected"
    );
    eprintln!(
      "[v7-e2e] Hop 1a (Shape 2 pair leaf+leaf -> F9 00): proof={}B, env={}B, shards={}, witness={:.1}ms, prove={:.1}ms, rss_hwm={:.1}MiB {}",
      hop1.proof_bytes.len(),
      hop1_env.len(),
      hop1.proof.proofs.len(),
      hop1.witness_ms,
      hop1.prove_ms,
      rss_mib(),
      vram_note(),
    );

    // 4. Hop 1b (Shape 2: flat pair leaf+leaf -> hiding F9 02 v7-zk outer proof).
    let zk_seed: [u8; 32] =
      core::array::from_fn(|i| u8::try_from((i * 41 + 0xA7) & 0xFF).unwrap());
    let hop1_zk = aggr_v7zk
      .prove_aggr_v7(
        &hop1_streams,
        &allowed,
        &out_stmt.claim_bytes,
        Some(&zk_seed),
      )
      .expect("hop1b v7-zk prove");
    let hop1_zk_env =
      hop1_zk.envelope_bytes.as_ref().expect("hop1b F9 02 envelope");
    aggr_v7zk
      .verify_envelope(V7_AGGR_ENTRY, &hop1_args, &[], hop1_zk_env)
      .expect("verify hop1b F9 02 envelope");
    let mut bad_hop1_zk = hop1_zk.proof_bytes.clone();
    let mid_zk = bad_hop1_zk.len() / 2;
    bad_hop1_zk[mid_zk] ^= 1;
    assert!(
      aggr_v7zk
        .verify_proof_bytes(V7_AGGR_ENTRY, &hop1_args, &[], &bad_hop1_zk)
        .is_err(),
      "tampered hop1b v7-zk proof must be rejected"
    );
    eprintln!(
      "[v7-e2e] Hop 1b (Shape 2 pair leaf+leaf -> F9 02 v7-zk): proof={}B, env={}B, shards={}, witness={:.1}ms, prove={:.1}ms, rss_hwm={:.1}MiB {}",
      hop1_zk.proof_bytes.len(),
      hop1_zk_env.len(),
      hop1_zk.proof.proofs.len(),
      hop1_zk.witness_ms,
      hop1_zk.prove_ms,
      rss_mib(),
      vram_note(),
    );

    // 5. Hop 2a (Shape 1: wrap aggr — TRUE SELF-RECURSIVE verification & live
    //    streamed proving of Hop 1a's real F9 00 proof on
    //    Blackwell GPU with ShardFeed + V7Retention::Drop!!).
    let hop1_claim =
      v7_outer_claim_aggr(aggr_entry, &allowed, &out_stmt.claim_bytes);
    let hop1_claims_bytes = v7_aggr_claims_bytes(&[&hop1_claim]);
    let do_self_prove = cfg!(feature = "cuda")
      || std::env::var("IX_V7_SELF_PROVE").as_deref() == Ok("1");
    let do_self_exec =
      do_self_prove || std::env::var("IX_V7_SELF_EXEC").is_ok();
    let mut hop2a_self_env_opt: Option<Vec<u8>> = None;
    let mut hop2a_self_proof_opt: Option<Vec<u8>> = None;
    if do_self_exec {
      let hop2_self_streams = wrap(
        keys,
        1,
        Transport {
          kind: ChildKind::Aggr,
          proof: &hop1.proof_bytes,
          claims: &hop1_claims_bytes,
        },
      );
      let t_self = Instant::now();
      let (self_args, self_rec) = aggr_v7
        .execute_aggr_v7(&hop2_self_streams, &allowed, &out_stmt.claim_bytes)
        .expect(
          "hop2a self-recursive MultiStark::ix_aggr_v7 verification must pass",
        );
      let self_exec_ms = t_self.elapsed().as_secs_f64() * 1000.0;
      let self_instrs = self_rec.instructions;
      let bad_hop2_self_streams = wrap(
        keys,
        1,
        Transport {
          kind: ChildKind::Aggr,
          proof: &bad_hop1,
          claims: &hop1_claims_bytes,
        },
      );
      assert!(
        aggr_v7
          .execute_aggr_v7(
            &bad_hop2_self_streams,
            &allowed,
            &out_stmt.claim_bytes
          )
          .is_err(),
        "tampered self-recursive MultiStark::ix_aggr_v7 F9 00 proof must fail in-circuit"
      );
      let row_counts = aggr_v7
        .backend()
        .record_rows(&self_rec)
        .expect("self-rec row counts");
      let max_circ_rows = row_counts.iter().copied().max().unwrap_or(0);
      let mut ranked: Vec<(usize, usize, &str, usize)> = row_counts
        .iter()
        .enumerate()
        .map(|(ci, &r)| {
          (
            r,
            ci,
            aggr_v7.backend().circuit_names()[ci].as_str(),
            aggr_v7.backend().system().circuits[ci].main_width,
          )
        })
        .collect();
      ranked.sort_by(|a, b| b.0.cmp(&a.0));
      let top_summary: String = ranked
        .iter()
        .take(6)
        .map(|(r, ci, name, w)| format!("#{ci}:{name}(rows={r},w={w})"))
        .collect::<Vec<_>>()
        .join(", ");
      eprintln!(
        "[v7-e2e] Hop 2a exec (Shape 1 TRUE self-recursive on real {}B F9 00 proof): ACCEPT in {:.1}ms (instructions={}, max_circuit_rows={}) + 1-bit tamper REJECT, top_circuits=[{}], rss_hwm={:.1}MiB {}",
        hop1.proof_bytes.len(),
        self_exec_ms,
        self_instrs,
        max_circ_rows,
        top_summary,
        rss_mib(),
        vram_note(),
      );
      if do_self_prove {
        aggr_v7zk.release_device_memory();
        let max_rows = std::env::var("IX_V7_SELF_MAX_ROWS")
          .ok()
          .and_then(|s| s.parse::<usize>().ok())
          .unwrap_or(DEFAULT_V7_SHARD_MAX_ROWS);
        let max_cells =
          configured_v7_shard_max_cells().expect("IX_V7_SHARD_MAX_CELLS");
        let retention =
          configured_v7_retention().expect("IX_V7_RETENTION");
        let preview_layout = aggr_v7
          .backend()
          .cell_budget_layout(&self_rec, max_cells, max_rows)
          .expect("hop2a cell_budget_layout");
        let s0_active = preview_layout.shards[0]
          .circuits
          .iter()
          .filter(|c| c.height > 0)
          .count();
        let s0_max_h = preview_layout.shards[0]
          .circuits
          .iter()
          .map(|c| c.height)
          .max()
          .unwrap_or(0);
        let tail_max_h = preview_layout
          .shards
          .last()
          .map(|s| s.circuits.iter().map(|c| c.height).max().unwrap_or(0))
          .unwrap_or(0);
        eprintln!(
          "[v7-e2e] Hop 2a cell_budget_layout: shards={}, max_cells={max_cells}, max_rows={max_rows}, retention={retention:?}, shard0(active={s0_active}, max_h={s0_max_h}), last_shard(max_h={tail_max_h})",
          preview_layout.shards.len(),
        );
        let feed = ShardFeed::matching_current().expect("shard feed");
        let t_self_prove = Instant::now();
        let streamed = aggr_v7
          .prove_record_streamed(
            &self_rec,
            V7_AGGR_ENTRY,
            &self_args,
            &self_rec.output,
            max_rows,
            retention,
            Some(&feed),
            true,
          )
          .expect("hop2a TRUE self-recursive streamed v7 prove");
        let self_wall_s = t_self_prove.elapsed().as_secs_f64();
        let hop2a_env = streamed
          .proven
          .envelope_bytes
          .as_ref()
          .expect("hop2a F9 00 envelope");
        aggr_v7
          .verify_envelope(V7_AGGR_ENTRY, &self_args, &[], hop2a_env)
          .expect("verify hop2a self-recursive F9 00 envelope");
        let mut bad_hop2a = streamed.proven.proof_bytes.clone();
        let mid2a = bad_hop2a.len() / 2;
        bad_hop2a[mid2a] ^= 1;
        assert!(
          aggr_v7
            .verify_proof_bytes(V7_AGGR_ENTRY, &self_args, &[], &bad_hop2a)
            .is_err(),
          "tampered hop2a self-recursive v7 proof must be rejected"
        );
        eprintln!(
          "[v7-e2e] Hop 2a PROVED (TRUE SELF-RECURSIVE Shape 1 -> F9 00, ShardFeed pipelined={}, retention={retention:?}, max_rows={max_rows}): shards={} (ret={}, regen={}), proof={}B, env={}B, wall={:.2}s, trace={:.2}s, prove={:.2}s (r1={:.2}s, pin={:.2}s, r2={:.2}s, shard_prove={:.2}s, stall={:.2}s), verify={:.2}s, rss_hwm={:.1}MiB {}",
          streamed.run.pipelined,
          streamed.run.phases.shards_total,
          streamed.run.phases.shards_retained,
          streamed.run.phases.shards_regenerated,
          streamed.proven.proof_bytes.len(),
          hop2a_env.len(),
          self_wall_s,
          streamed.run.trace_seconds,
          streamed.run.proving_seconds,
          streamed.run.phases.round1_seconds,
          streamed.run.pinning_seconds,
          streamed.run.phases.round2_seconds,
          streamed.run.phases.shard_prove_seconds,
          streamed.run.stall_seconds,
          streamed.run.verify_seconds,
          rss_mib(),
          vram_note(),
        );
        hop2a_self_env_opt = Some(hop2a_env.clone());
        hop2a_self_proof_opt = Some(streamed.proven.proof_bytes);
      }
      drop(self_rec);
    }

    // 6. Hop 2b (Shape 1: wrap aggr -> live hiding F9 02 v7-zk outer proof).
    let stub_aggr_prog = synthetic_aggr_child_program();
    let stub_aggr_v7 =
      V7System::prepare_on_device(&stub_aggr_prog, params, device)
        .expect("stub aggr v7");
    let stub_aggr_vk = stub_aggr_v7.vk_bytes().expect("stub aggr vk");
    let stub_aggr_entry =
      stub_aggr_v7.entry_index("ix_aggr_stub", 32).expect("stub aggr entry");
    let allowed_s1 =
      v7_allowed_blob(&leaf_vk, leaf_entry, &stub_aggr_vk, stub_aggr_entry);
    let stub_args: Vec<Val> = v7_aggr_args(&allowed_s1, &out_stmt.claim_bytes)
      .into_iter()
      .map(Val::from_u64)
      .collect();
    let stub_rec = stub_aggr_prog
      .checked()
      .execute("ix_aggr_stub", stub_args.clone())
      .expect("exec stub aggr");
    let stub_proven = stub_aggr_v7
      .prove_record(&stub_rec, "ix_aggr_stub", &stub_args, &stub_rec.output)
      .expect("prove stub aggr F9 00");
    let stub_claim = v7_outer_claim_aggr(
      stub_aggr_entry,
      &allowed_s1,
      &out_stmt.claim_bytes,
    );
    let stub_claims_bytes = v7_aggr_claims_bytes(&[&stub_claim]);
    let keys_s1 =
      Keys { allowed: &allowed_s1, ixvm: &leaf_vk, aggr: &stub_aggr_vk };
    let hop2b_streams = wrap(
      keys_s1,
      1,
      Transport {
        kind: ChildKind::Aggr,
        proof: &stub_proven.proof_bytes,
        claims: &stub_claims_bytes,
      },
    );
    let hop2b = aggr_v7zk
      .prove_aggr_v7(
        &hop2b_streams,
        &allowed_s1,
        &out_stmt.claim_bytes,
        Some(&zk_seed),
      )
      .expect("hop2b shape-1 v7-zk prove");
    let hop2b_env =
      hop2b.envelope_bytes.as_ref().expect("hop2b F9 02 envelope");
    let hop2b_args: Vec<Val> =
      v7_aggr_args(&allowed_s1, &out_stmt.claim_bytes)
        .into_iter()
        .map(Val::from_u64)
        .collect();
    aggr_v7zk
      .verify_envelope(V7_AGGR_ENTRY, &hop2b_args, &[], hop2b_env)
      .expect("verify hop2b shape-1 F9 02 envelope");
    let hop2b_claim =
      v7_outer_claim_aggr(aggr_entry, &allowed_s1, &out_stmt.claim_bytes);
    let hop2b_claims_bytes = v7_aggr_claims_bytes(&[&hop2b_claim]);
    eprintln!(
      "[v7-e2e] Hop 2b (Shape 1 wrap aggr -> F9 02 v7-zk): proof={}B, env={}B, witness={:.1}ms, prove={:.1}ms, rss_hwm={:.1}MiB {}",
      hop2b.proof_bytes.len(),
      hop2b_env.len(),
      hop2b.witness_ms,
      hop2b.prove_ms,
      rss_mib(),
      vram_note(),
    );

    // 7. Bound Option D2 (`WHIR-in-WHIR`, Option A `m_4 = 23`) CertiWHIR ZK (`F9 05`)
    //    verifying the real Hop-1 `aggregation-v7` batch proof (`aggr_vk`, `hop1_claims_bytes`)!
    let do_whir = cfg!(feature = "cuda")
      || std::env::var("IX_V7_WHIR_TERMINAL").as_deref() == Ok("1");
    let mut whir_cdhz25_bytes: Option<Vec<u8>> = None;
    let mut whir_v7j_bytes: Option<Vec<u8>> = None;
    if do_whir {
      use crate::whir::{
        WHIR_MAX_ZK_PROOF_BYTES, WhirConfig, WhirDevice, WhirMode,
        detect_whir_mode, prove_bound_root_d2, verify_hop4,
      };
      aggr_v7.release_device_memory();
      aggr_v7zk.release_device_memory();
      let whir_dev = WhirDevice::from_option(device);
      let pb_hop1 = whir_prover::decode_v7_pinned_batch_proof(&hop1.proof_bytes)
        .expect("decode hop1 v7 batch proof");
      let shard_count = pb_hop1.headers.len();
      for (label, cfg, slot) in [
        (
          "CDHZ25",
          WhirConfig::cdhz25_zk().with_device(whir_dev),
          &mut whir_cdhz25_bytes,
        ),
        (
          "v7-J",
          WhirConfig::v7_j_zk().with_device(whir_dev),
          &mut whir_v7j_bytes,
        ),
      ] {
        let t_w = Instant::now();
        let w = prove_bound_root_d2(
          &cfg,
          &aggr_vk,
          &hop1_claims_bytes,
          &hop1.proof_bytes,
          shard_count,
          Some(&zk_seed),
          false,
        )
        .expect("Option D2 CertiWHIR ZK prove");
        let w_wall_ms = t_w.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(detect_whir_mode(&w.proof), Some(WhirMode::Zk));
        assert!(
          w.proof.len() < WHIR_MAX_ZK_PROOF_BYTES,
          "Option D2 CertiWHIR {label} proof {} B must be < 560,000 B",
          w.proof.len()
        );
        let (vroot, vms) = verify_hop4(&cfg, &w.proof).expect("verify whir");
        assert_eq!(vroot, w.root0);
        let mut bad_w = w.proof.clone();
        *bad_w.last_mut().unwrap() ^= 1;
        assert!(verify_hop4(&cfg, &bad_w).is_err(), "tampered whir rejected");
        let trans_cfg = WhirConfig { mode: WhirMode::Transparent, ..cfg.clone() };
        assert!(
          verify_hop4(&trans_cfg, &w.proof).is_err(),
          "cross-mode whir rejected"
        );
        eprintln!(
          "[v7-e2e] Option D2 CertiWHIR {label} ZK (F9 05, m_4=23, dev={}): proof={}B ({:.2} KiB < 560,000 B), prove={:.1}ms, wall={:.1}ms, verify={:.2}ms, rss_hwm={:.1}MiB {}",
          whir_dev.label(),
          w.proof.len(),
          w.proof.len() as f64 / 1024.0,
          w.stats.prove_ms,
          w_wall_ms,
          vms,
          rss_mib(),
          vram_note(),
        );
        *slot = Some(w.proof);
      }
    }

    eprintln!(
      "[v7-e2e] COMPLETE: total={:.2}s, peak_rss_hwm={:.1}MiB {}",
      t0.elapsed().as_secs_f64(),
      rss_mib(),
      vram_note(),
    );

    if let Ok(dump_dir) = std::env::var("IX_V7_E2E_DUMP_DIR") {
      let dir = std::path::Path::new(&dump_dir);
      std::fs::create_dir_all(dir).expect("mkdir dump dir");
      std::fs::write(dir.join("aggr_v7.vk.bin"), &aggr_vk).unwrap();
      std::fs::write(dir.join("aggr_v7zk.vk.bin"), &aggr_zk_vk).unwrap();
      std::fs::write(dir.join("hop0_claims.bin"), &hop0_claims_bytes).unwrap();
      std::fs::write(dir.join("hop0_v7_envelope.bin"), hop0_env).unwrap();
      std::fs::write(dir.join("hop1_claims.bin"), &hop1_claims_bytes).unwrap();
      std::fs::write(dir.join("hop1_v7_proof.bin"), &hop1.proof_bytes).unwrap();
      std::fs::write(dir.join("hop1_v7_envelope.bin"), hop1_env).unwrap();
      std::fs::write(dir.join("hop1_v7zk_proof.bin"), &hop1_zk.proof_bytes)
        .unwrap();
      std::fs::write(dir.join("hop1_v7zk_envelope.bin"), hop1_zk_env).unwrap();
      if let Some(env) = hop2a_self_env_opt {
        std::fs::write(dir.join("hop2a_self_v7_envelope.bin"), env).unwrap();
      }
      if let Some(raw) = hop2a_self_proof_opt {
        std::fs::write(dir.join("hop2a_self_v7_proof.bin"), raw).unwrap();
      }
      std::fs::write(dir.join("hop2b_claims.bin"), &hop2b_claims_bytes)
        .unwrap();
      std::fs::write(dir.join("hop2b_v7zk_envelope.bin"), hop2b_env).unwrap();
      if let Some(w) = whir_cdhz25_bytes {
        std::fs::write(dir.join("hop4_whir_cdhz25_zk.bin"), w).unwrap();
      }
      if let Some(w) = whir_v7j_bytes {
        std::fs::write(dir.join("hop4_whir_v7j_zk.bin"), w).unwrap();
      }
      eprintln!("[v7-e2e] dumped live artifacts to {dump_dir}");
    }
  }

  #[test]
  fn v7_param_presets_and_high_vram_auto_sizing() {
    assert_eq!(DEFAULT_E2E_V7_PARAMETERS, V7Parameters::INNER_ARITY16_DEFAULT);
    assert_eq!(V7Parameters::default(), V7Parameters::INNER_ARITY16_DEFAULT);
    let err2 = parse_v7_arity("2").unwrap_err();
    assert!(err2.contains("retired"), "{err2}");
    let err_bin = parse_v7_arity("binary").unwrap_err();
    assert!(err_bin.contains("retired"), "{err_bin}");
    assert_eq!(
      parse_v7_arity("8").unwrap(),
      V7Parameters::INNER_HIGH_ARITY_DEFAULT
    );
    assert_eq!(
      parse_v7_arity("16").unwrap(),
      V7Parameters::INNER_ARITY16_DEFAULT
    );
    assert!(parse_v7_arity("4").is_err());
    assert!(parse_v7_arity("32").is_err());

    for retired in ["inner", "arity2", "binary", "legacy", "lb4", "inner-lb4"] {
      let err = parse_v7_params(retired).unwrap_err();
      assert!(err.contains("retired"), "{retired}: {err}");
    }
    assert_eq!(
      parse_v7_params("arity8").unwrap(),
      V7Parameters::INNER_HIGH_ARITY_DEFAULT
    );
    assert_eq!(
      parse_v7_params("arity16").unwrap(),
      V7Parameters::INNER_ARITY16_DEFAULT
    );
    assert_eq!(
      parse_v7_params("contractive").unwrap(),
      V7Parameters::INNER_ARITY16_DEFAULT
    );
    assert_eq!(
      parse_v7_params("default").unwrap(),
      V7Parameters::INNER_ARITY16_DEFAULT
    );
    assert_eq!(parse_v7_params("ep1").unwrap(), V7Parameters::EP1_DEFAULT);
    assert!(parse_v7_params("bogus").is_err());

    assert!(v7_params_label(V7Parameters::INNER_ARITY16_DEFAULT).contains("mla=4"));
    assert!(v7_params_label(V7Parameters::INNER_HIGH_ARITY_DEFAULT).contains("mla=3"));
    assert!(v7_params_label(V7Parameters::INNER_DEFAULT).contains("mla=4"));
    assert!(v7_params_label(V7Parameters::INNER_LB4_DEFAULT).contains("mla=4"));
    assert!(v7_params_label(V7Parameters::RETIRED_BINARY_LB3).contains("mla=1"));
    assert!(v7_params_label(V7Parameters::RETIRED_BINARY_LB4).contains("mla=1"));

    let gib = 1u64 << 30;
    // CPU auto-sizing stays bounded by DEFAULT_V7_SHARD_MAX_CELLS and host RAM.
    assert_eq!(
      default_v7_shard_max_cells_for_resources(None, 3, None),
      DEFAULT_V7_SHARD_MAX_CELLS
    );
    assert_eq!(
      default_v7_shard_max_cells_for_resources(None, 4, None),
      DEFAULT_V7_SHARD_MAX_CELLS / 2
    );
    assert_eq!(
      default_v7_shard_max_cells_for_resources(None, 3, Some(32 * gib)),
      (16 * gib) / 64
    );

    // GPU tier scaling: 80 GiB H100, 96 GiB Blackwell, 141 GiB H200, 192 GiB B200.
    assert_eq!(
      default_v7_shard_max_cells_for_resources(Some(80 * gib), 3, Some(240 * gib)),
      LARGE_VRAM_V7_SHARD_MAX_CELLS
    );
    assert_eq!(
      default_v7_shard_max_cells_for_resources(Some(96 * gib), 3, Some(240 * gib)),
      BLACKWELL_V7_SHARD_MAX_CELLS
    );
    assert_eq!(
      default_v7_shard_max_cells_for_resources(Some(96 * gib), 4, Some(240 * gib)),
      BLACKWELL_V7_SHARD_MAX_CELLS / 2
    );
    assert_eq!(
      default_v7_shard_max_cells_for_resources(Some(141 * gib), 3, Some(240 * gib)),
      H200_V7_SHARD_MAX_CELLS
    );
    assert_eq!(
      default_v7_shard_max_cells_for_resources(Some(192 * gib), 3, Some(240 * gib)),
      B200_V7_SHARD_MAX_CELLS
    );

    // Tight host `--max-ram` caps GPU shard cells safely below Blackwell ceiling.
    assert_eq!(
      default_v7_shard_max_cells_for_resources(Some(96 * gib), 3, Some(48 * gib)),
      LARGE_VRAM_V7_SHARD_MAX_CELLS
    );
    assert_eq!(
      default_v7_shard_max_cells_for_resources(Some(96 * gib), 3, Some(16 * gib)),
      (16 * gib) / 32
    );

    // Blackwell 96 GiB default cell cap is raised to 2.55B and Lever 3C presets parse cleanly.
    assert_eq!(BLACKWELL_V7_SHARD_MAX_CELLS, 2_550_000_000);
    assert_eq!(V7Lever3CMode::parse("off").unwrap(), V7Lever3CMode::Off);
    assert_eq!(V7Lever3CMode::parse("1").unwrap(), V7Lever3CMode::Ld23);
    assert_eq!(V7Lever3CMode::parse("ld23").unwrap(), V7Lever3CMode::Ld23);
    assert_eq!(V7Lever3CMode::parse("ld24").unwrap(), V7Lever3CMode::Ld24);
    assert_eq!(
      V7Lever3CMode::Ld23.default_max_cells(),
      Some(LEVER3C_BLACKWELL_V7_SHARD_MAX_CELLS)
    );
    assert_eq!(
      V7Lever3CMode::Ld23.default_max_rows(),
      Some(LEVER3C_V7_SHARD_MAX_ROWS_LD23)
    );
    assert!(V7Lever3CMode::parse("bogus").is_err());
  }

  fn hex_bytes(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
      use std::fmt::Write as _;
      let _ = write!(s, "{b:02x}");
    }
    s
  }
}
