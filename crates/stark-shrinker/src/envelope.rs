//! The `IXSTARK6\0` envelope prefix, its schema version, and the constants and
//! modes of Endpoint 1 native `Fp^3` STARK shrinking (`--stark` /
//! `--stark-zk`).

use multi_stark::p3_adapter::zk::ZK_RANDOMIZER_WIDTH;
use stark_key::security::min_zk_log_degree_for_arity;

/// 9-byte magic prefix distinguishing shrunk native `Fp^3` STARK envelopes from
/// `IXAIUR2\0`, `IXAGGR2\0`, and KZG/Groth16 (`IXCMP*`/`IXBN*`) payloads.
pub const ENVELOPE_MAGIC: &[u8; 9] = b"IXSTARK6\0";

/// Envelope schema version for v3 Lean-compiled Aiur FRI-tailored proofs
/// (`WideExport` / `lean-wide-v1`, standalone `.ixa` / `compiled-trace-v1`, or
/// `TilingExport2` / `lean-tiling2-v1` with `OuterFriParams`, FRI-arity height
/// alignment, and `compact-v1` wire encoding).
pub const AIUR_WIDE_ENVELOPE_VERSION: u16 = 3;

/// Retired `v5` (`Fp^2`) is rejected fail-closed; only Protocol `v6` (`Fp^3`)
/// and `v6-zk` (`Fp^3` hiding) are admitted.
pub const PROTOCOL_VERSION: u16 = 6;

/// Cubic Goldilocks extension degree (`Fp^3 = Fp[X] / (X^3 - X - 1)`).
pub const EXTENSION_DEGREE: u16 = 3;

/// `FriBatching::Tensor` wire tag. Horner batching (`0`) is rejected fail-closed.
pub const FRI_BATCHING_TENSOR: u8 = 1;

/// Recursive verifier entrypoint of the `MultiStark::verify_multi_stark_proof`
/// package, wrapped by the v3 shrinker when a package has no CompressWrap entry.
pub const ENTRYPOINT: &str = "MultiStark::verify_multi_stark_proof";

/// Statement-digest entrypoint wrapped by the v3 Lean-compiled Aiur shrinker
/// (`CompressWrap::verify_root(0^8, statement_digest)`).
pub const COMPRESS_WRAP_ENTRYPOINT: &str = "CompressWrap::verify_root";

/// Aiur circuit-lowering identifier carried in v3 `IXSTARK6\0` headers and
/// bound into the independent shrinker VK digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum AiurLowering {
  /// Lean-exported `WideExport` (`lean-wide-v1`) circuits with FRI-tailored
  /// function grouping and fixed scalar ROM tables (zero `MEMSEG` leakage).
  LeanWideV1 = 1,
  /// Standalone Lean-compiled `.ixa` circuits lowered via non-segmented ROMs
  /// (zero `MEMSEG` leakage), used for unit tests or when `wide_export` is not
  /// supplied.
  CompiledTraceV1 = 2,
  /// Goldilocks `TilingExport2` (`ix-tiling-v2-layout-1`) lowering: either
  /// 4-circuit mixed compact (narrow shard + wide `Blake3::g_function` /
  /// `Blake3::compress_channel_carrier` unit + compact maps/ROMs) or 1-circuit
  /// horizontally packed `SingleCircuit`.
  LeanTiling2V1 = 3,
}

impl AiurLowering {
  pub const fn tag(self) -> u8 {
    self as u8
  }

  pub fn from_tag(tag: u8) -> Result<Self, String> {
    match tag {
      1 => Ok(Self::LeanWideV1),
      2 => Ok(Self::CompiledTraceV1),
      3 => Ok(Self::LeanTiling2V1),
      other => Err(format!(
        "unsupported IXSTARK6 v3 Aiur lowering tag {other} (expected 1=lean-wide-v1, 2=compiled-trace-v1, 3=lean-tiling2-v1)"
      )),
    }
  }

  pub const fn as_str(self) -> &'static str {
    match self {
      Self::LeanWideV1 => "lean-wide-v1",
      Self::CompiledTraceV1 => "compiled-trace-v1",
      Self::LeanTiling2V1 => "lean-tiling2-v1",
    }
  }
}

/// Output mode of the native `Fp^3` STARK shrinker.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ShrinkMode {
  /// `--stark`: transparent Protocol `v6` (`GoldilocksBlake3V6Config`, NON-ZK).
  Stark128 = 1,
  /// `--stark-zk`: hiding Protocol `v6-zk` (`GoldilocksBlake3V6ZkConfig`).
  Stark128Zk = 2,
}

impl ShrinkMode {
  pub const fn tag(self) -> u8 {
    self as u8
  }

  pub fn from_tag(tag: u8) -> Result<Self, String> {
    match tag {
      1 => Ok(Self::Stark128),
      2 => Ok(Self::Stark128Zk),
      other => Err(format!(
        "unsupported IXSTARK6 mode tag {other} (expected 1 for --stark or 2 for --stark-zk)"
      )),
    }
  }

  pub const fn is_zk(self) -> bool {
    matches!(self, Self::Stark128Zk)
  }

  pub const fn cli_flag(self) -> &'static str {
    match self {
      Self::Stark128 => "--stark",
      Self::Stark128Zk => "--stark-zk",
    }
  }

  pub const fn protocol_name(self) -> &'static str {
    match self {
      Self::Stark128 => "Protocol v6",
      Self::Stark128Zk => "Protocol v6-zk",
    }
  }

  /// Expected `zk_randomizer_width` for this mode.
  pub const fn expected_randomizer_width(self) -> usize {
    match self {
      Self::Stark128 => 0,
      Self::Stark128Zk => ZK_RANDOMIZER_WIDTH,
    }
  }

  /// Expected `min_log_degree` for this mode at `(num_queries, max_log_arity)`.
  pub const fn expected_min_log_degree(
    self,
    num_queries: usize,
    max_log_arity: usize,
  ) -> usize {
    match self {
      Self::Stark128 => 0,
      Self::Stark128Zk => min_zk_log_degree_for_arity(
        num_queries,
        EXTENSION_DEGREE as usize,
        max_log_arity,
      ),
    }
  }
}

/// Fast prefix check matching `Ix.Cli.StarkShrinker.isShrunk`.
pub fn is_shrunk(bytes: &[u8]) -> bool {
  bytes.starts_with(ENVELOPE_MAGIC)
}

/// Read the `IXSTARK6\0` envelope schema version (`3` = Lean-compiled Aiur
/// FRI-tailored; no verifier in this crate accepts any other version).
pub fn envelope_version(bytes: &[u8]) -> Result<u16, String> {
  if bytes.len() < ENVELOPE_MAGIC.len() + 2 {
    return Err("IXSTARK6 envelope too short to contain version".into());
  }
  if !is_shrunk(bytes) {
    return Err("invalid magic: expected IXSTARK6\\0 envelope".into());
  }
  Ok(u16::from_le_bytes([
    bytes[ENVELOPE_MAGIC.len()],
    bytes[ENVELOPE_MAGIC.len() + 1],
  ]))
}
