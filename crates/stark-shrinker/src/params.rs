//! Outer FRI parameters of the v3 Aiur shrinker and the shape limits and
//! security floor every admitted outer proof must satisfy.

use crate::envelope::ShrinkMode;
use multi_stark::types::{CommitmentParameters, FriParameters};

/// The outer FRI shapes [`OuterFriParams::check`] admits: folding arity up to
/// 8 (`max_log_arity <= 3`), a final polynomial of up to `2^8` coefficients,
/// and (for every shape) a single Merkle root, `cap_height = 0`.
pub const OUTER_SHAPE_LIMITS: stark_key::security::ShapeLimits =
  stark_key::security::ShapeLimits {
    max_log_arity: 3,
    max_log_final_poly_len: 8,
  };

/// Outer FRI parameters for out-of-circuit verification of shrunk Protocol
/// `v6` and `v6-zk` STARK proofs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OuterFriParams {
  pub log_blowup: usize,
  pub num_queries: usize,
  pub commit_proof_of_work_bits: usize,
  pub query_proof_of_work_bits: usize,
  pub cap_height: usize,
  pub max_log_arity: usize,
  pub log_final_poly_len: usize,
}

impl OuterFriParams {
  /// Standard Protocol `v6` binary-FRI parameters (`lb=2, q=128, qpow=20`,
  /// `cap=0, max_log_arity=1, log_final_poly_len=0`), matching
  /// `aiur::stark::Parameters::DEFAULT` for transparent intermediate hops.
  pub const BINARY_DEFAULT: Self = Self {
    log_blowup: 2,
    num_queries: 128,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 20,
    cap_height: 0,
    max_log_arity: 1,
    log_final_poly_len: 0,
  };

  /// Legacy binary-FRI profile outside the proved production presets (`lb=4, q=66, qpow=20`, `cap=0,
  /// max_log_arity=1, log_final_poly_len=8`): 149.03b finite-`m` Johnson,
  /// 80.19b provable unique-decoding, 284b conjectured.
  pub const CUDA_COMPACT_128: Self = Self {
    log_blowup: 4,
    num_queries: 66,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 20,
    cap_height: 0,
    max_log_arity: 1,
    log_final_poly_len: 8,
  };

  /// 8-ary FRI profile with a lighter proof of work (`lb=4, q=62, qpow=24`,
  /// `max_log_arity=3, log_final_poly_len=8`): 145.21b Johnson, 80.54b UD,
  /// 272b conjectured.
  pub const COMPACT_400KB_FAST: Self = Self {
    log_blowup: 4,
    num_queries: 62,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 24,
    cap_height: 0,
    max_log_arity: 3,
    log_final_poly_len: 8,
  };

  /// Default 8-ary FRI profile (`lb=4, q=58, qpow=28`, `max_log_arity=3,
  /// log_final_poly_len=8`): 141.39b Johnson, 80.90b UD, 260b conjectured.
  pub const COMPACT_400KB_BALANCED: Self = Self {
    log_blowup: 4,
    num_queries: 58,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 28,
    cap_height: 0,
    max_log_arity: 3,
    log_final_poly_len: 8,
  };

  /// Smallest-proof 8-ary FRI profile (`lb=4, q=55, qpow=30`,
  /// `max_log_arity=3, log_final_poly_len=8`): 137.53b Johnson, 80.16b UD,
  /// 250b conjectured.
  pub const ULTRA_COMPACT_400KB_ZK: Self = Self {
    log_blowup: 4,
    num_queries: 55,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 30,
    cap_height: 0,
    max_log_arity: 3,
    log_final_poly_len: 8,
  };

  /// Blowup-32 (`lb=5`) fast-PoW 8-ary FRI profile for terminal unpinned outer
  /// hops (`lb=5, q=47, qpow=24, max_log_arity=3, log_final_poly_len=8`):
  /// 139.39b Johnson, 68.89b UD, 259b conjectured, `< 500 KiB` for both
  /// transparent `v6` and hiding `v6-zk` (`CertiFri.FriParams.compact400KBFastLb5`).
  pub const COMPACT_400KB_FAST_LB5: Self = Self {
    log_blowup: 5,
    num_queries: 47,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 24,
    cap_height: 0,
    max_log_arity: 3,
    log_final_poly_len: 8,
  };

  /// Blowup-32 (`lb=5`) balanced 8-ary FRI profile for terminal unpinned outer
  /// hops (`lb=5, q=45, qpow=28, max_log_arity=3, log_final_poly_len=8`):
  /// 138.48b Johnson, 70.98b UD, 253b conjectured, `< 500 KiB` for both
  /// transparent `v6` and hiding `v6-zk` (`CertiFri.FriParams.compact400KBBalancedLb5`).
  pub const COMPACT_400KB_BALANCED_LB5: Self = Self {
    log_blowup: 5,
    num_queries: 45,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 28,
    cap_height: 0,
    max_log_arity: 3,
    log_final_poly_len: 8,
  };

  /// Blowup-32 (`lb=5`) compact 8-ary FRI profile for terminal unpinned outer
  /// hops (`lb=5, q=44, qpow=30, max_log_arity=3, log_final_poly_len=8`):
  /// 138.02b Johnson, 72.02b UD, 250b conjectured, `< 500 KiB` for both
  /// transparent `v6` and hiding `v6-zk` (`CertiFri.FriParams.ultraCompact400KBZkLb5`).
  pub const ULTRA_COMPACT_400KB_ZK_LB5: Self = Self {
    log_blowup: 5,
    num_queries: 44,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 30,
    cap_height: 0,
    max_log_arity: 3,
    log_final_poly_len: 8,
  };

  pub const fn commitment(self) -> CommitmentParameters {
    CommitmentParameters {
      log_blowup: self.log_blowup,
      cap_height: self.cap_height,
    }
  }

  pub const fn fri(self) -> FriParameters {
    FriParameters {
      log_final_poly_len: self.log_final_poly_len,
      max_log_arity: self.max_log_arity,
      num_queries: self.num_queries,
      commit_proof_of_work_bits: self.commit_proof_of_work_bits,
      query_proof_of_work_bits: self.query_proof_of_work_bits,
    }
  }

  pub const fn johnson_millibits(self) -> usize {
    stark_key::security::johnson_millibits(&self.commitment(), &self.fri())
  }

  pub const fn provable_ud_millibits(self) -> Option<usize> {
    stark_key::security::provable_ud_millibits(&self.commitment(), &self.fri())
  }

  pub const fn conjectured_bits(self) -> usize {
    stark_key::security::conjectured_bits(&self.commitment(), &self.fri())
  }

  /// Whether these outer FRI parameters are supported by `multi-stark`'s CUDA
  /// backend (`cap_height == 0 && (1..=4).contains(&self.max_log_arity)`).
  pub const fn is_cuda_compatible(self) -> bool {
    self.cap_height == 0 && self.max_log_arity >= 1 && self.max_log_arity <= 4
  }

  /// Enforce the Protocol `v6` production floor on these exact values for a
  /// terminal **unpinned** outer proof
  /// (`stark_key::security::check_with_shape` with [`OUTER_SHAPE_LIMITS`]):
  /// - `cap_height = 0` (single-root commitments)
  /// - `max_log_arity in 1..=3`, `log_final_poly_len <= 8`
  /// - `log_blowup in 1..=4`, `commit_pow <= 32`, `query_pow <= 32`
  /// - query-phase floors: `>= 128.000b` finite-`m` (`m=16`) Johnson,
  ///   `>= 80.000b` unique-decoding, `>= 220b` conjectured
  ///
  /// The query-phase estimates are the heuristic part of the check.
  /// Admitted parameters must also match a proved Protocol v6 unpinned preset.
  /// For intermediate hops with `stage_1_pinning = true`, use
  /// [`Self::check_pinned`] or [`Self::check_for_pinning`].
  pub fn check(self) -> Result<(), String> {
    self.check_for_pinning(false)
  }

  /// Enforce the Protocol `v6` **pinned** production floor on these exact
  /// values (`stage_1_pinning = true`): admits only the binary inner preset or
  /// `EP1_PINNED_PRESETS` (`COMPACT_400KB_BALANCED` `L = 8` and
  /// `ULTRA_COMPACT_400KB_ZK` `L = 10`), rejecting `COMPACT_400KB_FAST`
  /// (`CertiFri.Stark.Preset.pinned .fast = false`).
  pub fn check_pinned(self) -> Result<(), String> {
    self.check_for_pinning(true)
  }

  /// Enforce the Protocol `v6` production floor for explicit `stage_1_pinning`.
  pub fn check_for_pinning(self, stage_1_pinning: bool) -> Result<(), String> {
    stark_key::security::check_with_shape_for_pinning(
      &self.commitment(),
      &self.fri(),
      OUTER_SHAPE_LIMITS,
      stage_1_pinning,
    )
    .map_err(|e| format!("outer FRI parameters rejected: {e}"))
  }

  /// Check mode-specific `v6` / `v6-zk` invariants plus CUDA constraints when
  /// a GPU device is requested or the `cuda` feature is enabled.
  pub fn check_for_mode(
    self,
    mode: ShrinkMode,
    device: Option<i32>,
  ) -> Result<(), String> {
    self.check()?;
    if mode.is_zk() && self.log_blowup < 3 {
      return Err(format!(
        "v6-zk shrinker requires log_blowup >= 3 (got {})",
        self.log_blowup
      ));
    }
    if cfg!(feature = "cuda") && !self.is_cuda_compatible() {
      return Err(format!(
        "CUDA builds require cap_height=0 and max_log_arity in 1..=4 (got cap_height={}, max_log_arity={})",
        self.cap_height, self.max_log_arity
      ));
    }
    if device.is_some() && !cfg!(feature = "cuda") {
      return Err(
        "GPU device requested from a CPU-only build; enable feature `cuda`"
          .into(),
      );
    }
    Ok(())
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::envelope::EXTENSION_DEGREE;
  use stark_key::security::min_zk_log_degree_for_arity;

  #[test]
  fn outer_fri_presets_meet_128bit_security_floor() {
    for (name, p) in [
      ("CUDA_COMPACT_128", OuterFriParams::CUDA_COMPACT_128),
      ("COMPACT_400KB_FAST", OuterFriParams::COMPACT_400KB_FAST),
      ("COMPACT_400KB_BALANCED", OuterFriParams::COMPACT_400KB_BALANCED),
      ("ULTRA_COMPACT_400KB_ZK", OuterFriParams::ULTRA_COMPACT_400KB_ZK),
      ("COMPACT_400KB_FAST_LB5", OuterFriParams::COMPACT_400KB_FAST_LB5),
      (
        "COMPACT_400KB_BALANCED_LB5",
        OuterFriParams::COMPACT_400KB_BALANCED_LB5,
      ),
      (
        "ULTRA_COMPACT_400KB_ZK_LB5",
        OuterFriParams::ULTRA_COMPACT_400KB_ZK_LB5,
      ),
    ] {
      let admitted = p != OuterFriParams::CUDA_COMPACT_128;
      assert_eq!(p.check().is_ok(), admitted, "{name} production floor");
      let pinned_admitted = matches!(
        p,
        OuterFriParams::COMPACT_400KB_BALANCED
          | OuterFriParams::ULTRA_COMPACT_400KB_ZK
      );
      assert_eq!(
        p.check_pinned().is_ok(),
        pinned_admitted,
        "{name} pinned floor"
      );
      assert_eq!(
        p.check_for_pinning(false).is_ok(),
        admitted,
        "{name} unpinned floor"
      );
      assert_eq!(
        p.check_for_pinning(true).is_ok(),
        pinned_admitted,
        "{name} pinned floor (explicit)"
      );
      assert!(p.johnson_millibits() >= 128_000, "{name} < 128b Johnson");
      let min_ud = if p.log_blowup == 5 {
        stark_key::security::MIN_EP1_LB5_UD_BITS * 1000
      } else {
        80_000
      };
      assert!(
        p.provable_ud_millibits().unwrap() >= min_ud,
        "{name} < {}b UD",
        min_ud / 1000
      );
      assert!(p.conjectured_bits() >= 220, "{name} < 220b conjectured");
      assert!(p.is_cuda_compatible(), "{name} must be CUDA compatible");
      let zk_min = ShrinkMode::Stark128Zk
        .expected_min_log_degree(p.num_queries, p.max_log_arity);
      assert_eq!(
        zk_min,
        min_zk_log_degree_for_arity(
          p.num_queries,
          EXTENSION_DEGREE as usize,
          p.max_log_arity
        )
      );
      assert!(zk_min >= 7);
      if p.max_log_arity == 3 {
        assert!(zk_min >= 9, "{name}: 8-ary ZK profile must require logN >= 9");
      }
      for mode in [ShrinkMode::Stark128, ShrinkMode::Stark128Zk] {
        assert_eq!(p.check_for_mode(mode, None).is_ok(), admitted, "{name}");
      }
    }
    let base = OuterFriParams::COMPACT_400KB_BALANCED;
    for shape in [
      OuterFriParams { cap_height: 1, ..base },
      OuterFriParams { max_log_arity: 0, ..base },
      OuterFriParams { max_log_arity: 5, ..base },
    ] {
      assert!(!shape.is_cuda_compatible(), "{shape:?}");
      assert!(shape.check().is_err(), "{shape:?}");
    }
  }

  #[test]
  fn check_for_mode_rejects_low_blowup_zk_and_cpu_device_requests() {
    let low_blowup = OuterFriParams {
      log_blowup: 2,
      num_queries: 128,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 20,
      cap_height: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    };
    low_blowup.check_for_mode(ShrinkMode::Stark128, None).unwrap();
    let err =
      low_blowup.check_for_mode(ShrinkMode::Stark128Zk, None).unwrap_err();
    assert!(err.contains("log_blowup >= 3"), "{err}");
    if !cfg!(feature = "cuda") {
      let err = OuterFriParams::COMPACT_400KB_BALANCED
        .check_for_mode(ShrinkMode::Stark128, Some(0))
        .unwrap_err();
      assert!(err.contains("CPU-only"), "{err}");
    }
  }
}
