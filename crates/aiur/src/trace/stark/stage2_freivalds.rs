//! Stage-2 PCS-Pinned `Fp^5` Freivalds Challenge & Column-Pinning Binding for
//! Protocol `v7` (`Goldilocks^5` + RFC 7693 `BLAKE2b-512` + Stage-1 pinning `z_0`).
//!
//! # Zero-Wire-Change Cryptographic Design (100% Unmodified `Cryptix` & `verify-v7`)
//!
//! Protocol `v7` already commits every active circuit's Stage-1 main trace via
//! `BLAKE2b-512` Reed–Solomon Merkle trees (`stage_1_commit`), squeezes a Stage-1
//! pinning point `z_0 ∈ Fp^5`, opens every active Stage-1 column at `z_0`
//! (`proof.pinned`), and then squeezes the Stage-2 LogUp challenges `(β, γ) ∈ (Fp^5)^2`.
//!
//! This module exposes a clean, sound Stage-2 `Fp^5` Freivalds challenge hook
//! that eliminates **100% of online in-circuit `B2M16` / `Blake2bPacked` hashing**
//! of `(A, B, C)` while remaining **100% compatible with unmodified `Cryptix`
//! `multi-stark` and Pure-Lean zero-FFI `stark-export verify-v7 --tamper-test`**:
//!
//! 1. **Stage-1 Matrix PCS Commitment (`commit_stage1_matrices`):**
//!    Before any Freivalds challenge exists, the prover packs `(A, B, C)` in
//!    canonical 8-lane row-major chunks (`H_k = next_pow2(T_k).max(min_h)`) and
//!    commits them via `GoldilocksBlake2b512V7Config`'s native `BLAKE2b-512`
//!    Reed–Solomon PCS → 64-byte Merkle root `stage1_matrix_commit`.
//! 2. **Stage-2 `Fp^5` Fiat-Shamir Challenge Squeeze (`derive_stage2_challenge_fp5`):**
//!    Absorbing `(vk_digest_64, domain_tag, dims, matrix_shapes, stage1_matrix_commit)`
//!    into `GoldilocksBlake2b512V7Config`'s RFC 7693 `BLAKE2b-512` challenger
//!    yields `α ∈ Fp^5` (and optional `γ_batch ∈ Fp^5` for batched Q/K/V),
//!    strictly AFTER `(A, B, C)` are bound by `stage1_matrix_commit`.
//! 3. **Unmodified Pure-`v7` Execution & Proof (`V7BatchProof` / `F9 00`):**
//!    `FreivaldsStage2` runs with public challenge `α ∈ Fp^5`, streaming
//!    `(A', B', C')` through dedicated canonical chips (`load8_a_*`, `load8_b_*`,
//!    `load8_c_*`, 1 row per 8 entries, `off = 8*t`, `act = 1`, zero `Nil` rows),
//!    range-checking `A', B', C'` via the 510-row `ZkmlLuts`, and proving
//!    `A' (B' r(α)) = C' r(α)` via an **unmodified** Pure-`v7` (`F9 00`) proof!
//! 4. **Stage-1 `z_0`-Pinning Binding (`open_stage1_matrices_at_z0` / `verify_stage2_binding`):**
//!    Because `v7`'s own `z_0 ∈ Fp^5` is squeezed AFTER BOTH `stage1_matrix_commit`
//!    (absorbed via `α` in `claims`) AND `v7_proof.stage_1_commit` are fixed,
//!    opening `stage1_matrix_commit` at `z_0` and checking equality against
//!    `v7_proof.pinned` on `(data_cols[0..8])` PLUS checking `off_col(z_0)` and
//!    `act_col(z_0)` against the exact canonical polynomials
//!    `canonical_stride_poly(T, H, stride, z_0)` and `canonical_prefix1_poly(T, H, z_0)`
//!    prevents BOTH matrix substitution (`C_bad → C_honest`) AND row-permutation
//!    attacks with soundness error `≤ (N - 1 + 30(H - 1)) / p^5 < 2^{-289}`
//!    (`≪ 2^{-128}` PQ QROM, proved machine-checked in `FreivaldsStage2.lean`)!

use super::*;
use multi_stark::{
  config::{Com, PcsData, PcsProof, TranscriptMode},
  p3_field::{BasedVectorSpace, Field as P3Field, PrimeCharacteristicRing},
  traits::{Pcs, Transcript, batch_inverse},
};

/// Domain separator tag for deriving the Stage-2 `Fp^5` Freivalds challenge
/// `(α, γ_batch)` after `stage1_matrix_commit`.
const STAGE2_CHALLENGE_DOMAIN_TAG: u64 = 0x5637_5332_4652_5601;

/// Domain separator tag for the `z_0`-pinned FRI opening linking
/// `stage1_matrix_commit` to `v7_proof.pinned`.
const STAGE2_PIN_OPEN_DOMAIN_TAG: u64 = 0x5637_5332_5049_4E02;

/// Stage-2 `Fp^5` challenges already sampled inside any Protocol `v7` batch
/// proof immediately after `stage_1_commit` (and Stage-1 pinning `z_0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct V7Stage2Challenges {
  /// Stage-1 out-of-domain pinning challenge `z_0 ∈ Fp^5` drawn after
  /// `stage_1_commit` and `claims`.
  pub z0_pin: ExtVal5,
  /// Stage-2 LogUp lookup challenge `β ∈ Fp^5` drawn after `pinned` at `z_0`.
  pub beta_logup: ExtVal5,
  /// Stage-2 LogUp fingerprint challenge `γ ∈ Fp^5` drawn after `β`.
  pub gamma_logup: ExtVal5,
}

/// Extract the exact Stage-2 `Fp^5` challenges `(z_0, β, γ)` from any
/// Protocol `v7` batch proof, matching `multi-stark` and Pure-Lean
/// `PureVerifierV7` bit-for-bit.
pub fn extract_v7_stage2_challenges(
  system: &System<GoldilocksBlake2b512V7Config>,
  proof: &V7BatchProof,
) -> V7Stage2Challenges {
  let (_, z0_pin, beta_logup, gamma_logup) =
    system.pinned_batch_challenger(&proof.preamble, &proof.pinned);
  V7Stage2Challenges { z0_pin, beta_logup, gamma_logup }
}

/// Convert a 64-byte single-root `Commitment64` Merkle cap to `[u8; 64]`.
pub fn commitment64_to_bytes(
  com: &Com<GoldilocksBlake2b512V7Config>,
) -> Result<[u8; 64], String> {
  let roots = com.roots();
  if roots.len() != 1 {
    return Err(format!(
      "expected single-root v7 commitment (cap_height=0), got {} roots",
      roots.len()
    ));
  }
  let mut out = [0u8; 64];
  for (i, &word) in roots[0].iter().enumerate() {
    out[8 * i..8 * (i + 1)].copy_from_slice(&word.to_le_bytes());
  }
  Ok(out)
}

/// Convert an `ExtVal5` (`Fp^5 = Fp[X] / (X^5 - 3)`) into its 5 canonical
/// Goldilocks `Val` coordinates `[c0, c1, c2, c3, c4]`.
#[inline]
pub fn ext5_to_vals(x: ExtVal5) -> [Val; 5] {
  let s = x.as_basis_coefficients_slice();
  [s[0], s[1], s[2], s[3], s[4]]
}

/// Convert an `ExtVal5` into its 5 canonical `u64` coordinates `[c0..c4]`.
#[inline]
pub fn ext5_to_u64s(x: ExtVal5) -> [u64; 5] {
  ext5_to_vals(x).map(|v| v.as_canonical_u64())
}

/// Reconstruct an `ExtVal5` from 5 Goldilocks `Val` coordinates `[c0..c4]`.
#[inline]
pub fn vals_to_ext5(coords: [Val; 5]) -> ExtVal5 {
  <ExtVal5 as BasedVectorSpace<Val>>::from_basis_coefficients_fn(|i| coords[i])
}

/// Exact barycentric evaluation at `z_0 ∈ Fp^5` of the canonical degree-`< H`
/// prefix-1 indicator polynomial `P(g^t) = 1` for `0 ≤ t < active_rows` and
/// `P(g^t) = 0` for `active_rows ≤ t < H` on the natural subgroup `⟨g⟩` of
/// order `H = 2^log_h`.
///
/// Matches `multi-stark`'s Stage-1 pinning evaluation of a chip's `activation`
/// column bit-for-bit (`O(1)` when `active_rows == H`, `O(active_rows)` via
/// Montgomery batch inversion otherwise).
pub fn canonical_prefix1_poly(
  active_rows: usize,
  height: usize,
  z0: ExtVal5,
) -> Result<ExtVal5, String> {
  if height == 0 || !height.is_power_of_two() || active_rows > height {
    return Err(format!(
      "invalid canonical_prefix1_poly dims: active_rows={active_rows}, height={height}"
    ));
  }
  if active_rows == 0 {
    return Ok(ExtVal5::ZERO);
  }
  if active_rows == height {
    return Ok(ExtVal5::ONE);
  }
  let log_h = height.ilog2() as usize;
  let g = Val::two_adic_generator(log_h);
  let mut pts = Vec::with_capacity(active_rows);
  let mut cur = Val::ONE;
  for _ in 0..active_rows {
    pts.push(cur);
    cur *= g;
  }
  let diffs: Vec<ExtVal5> =
    pts.iter().map(|&x| z0 - ExtVal5::from(x)).collect();
  if diffs.iter().any(|d| d.is_zero()) {
    return Err("z0 lies on the trace subgroup".into());
  }
  let invs = batch_inverse(&diffs);
  let mut sum = ExtVal5::ZERO;
  for (&inv, &x) in invs.iter().zip(&pts) {
    sum += inv * x;
  }
  let z0_pow_h = z0.exp_power_of_2(log_h);
  let factor = (z0_pow_h - ExtVal5::ONE)
    * ExtVal5::from(Val::from_usize(height).inverse());
  Ok(sum * factor)
}

/// Exact barycentric evaluation at `z_0 ∈ Fp^5` of the canonical degree-`< H`
/// strided offset polynomial `P(g^t) = stride * t` for `0 ≤ t < active_rows`
/// and `P(g^t) = 0` for `active_rows ≤ t < H` on the natural subgroup `⟨g⟩` of
/// order `H = 2^log_h`.
///
/// Pinning a stream chip's `off` column against this exact value kills every
/// row-permutation, row-duplication, and index-swapping attack between Stage-1
/// `stage1_matrix_commit` and the `v7` proof!
pub fn canonical_stride_poly(
  active_rows: usize,
  height: usize,
  stride: u64,
  z0: ExtVal5,
) -> Result<ExtVal5, String> {
  if height == 0 || !height.is_power_of_two() || active_rows > height {
    return Err(format!(
      "invalid canonical_stride_poly dims: active_rows={active_rows}, height={height}"
    ));
  }
  if active_rows == 0 || stride == 0 {
    return Ok(ExtVal5::ZERO);
  }
  let log_h = height.ilog2() as usize;
  let g = Val::two_adic_generator(log_h);
  let mut pts = Vec::with_capacity(active_rows);
  let mut cur = Val::ONE;
  for _ in 0..active_rows {
    pts.push(cur);
    cur *= g;
  }
  let diffs: Vec<ExtVal5> =
    pts.iter().map(|&x| z0 - ExtVal5::from(x)).collect();
  if diffs.iter().any(|d| d.is_zero()) {
    return Err("z0 lies on the trace subgroup".into());
  }
  let invs = batch_inverse(&diffs);
  let mut sum = ExtVal5::ZERO;
  let stride_val = Val::from_u64(stride);
  for (t, (&inv, &x)) in invs.iter().zip(&pts).enumerate() {
    let off = Val::from_usize(t) * stride_val;
    sum += inv * (x * off);
  }
  let z0_pow_h = z0.exp_power_of_2(log_h);
  let factor = (z0_pow_h - ExtVal5::ONE)
    * ExtVal5::from(Val::from_usize(height).inverse());
  Ok(sum * factor)
}

/// Specification of one Stage-1 PCS-bound matrix stream chip (e.g.
/// `FreivaldsStage2::load8_a_int8`, `load8_b_int8`, `load8_c_i32`).
#[derive(Clone, Debug)]
pub struct Stage1StreamSpec<'a> {
  /// Exact Aiur chip/function name (e.g. `"FreivaldsStage2::load8_a_int8"`).
  pub circuit_name: &'a str,
  /// Row-major matrix entries as canonical Goldilocks field elements (`len = active_rows * lanes`).
  pub data: &'a [Val],
  /// Number of elements packed per stream row (typically `8` for `read8` chips).
  pub lanes: usize,
  /// Canonical offset stride per row (typically `8` so row `t` has `off = 8 * t`).
  pub stride: u64,
}

/// Resolved physical column metadata for one Stage-1 PCS-bound stream circuit,
/// extracted deterministically from `V7Backend`'s `TracePlan`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stage1StreamBinding {
  pub circuit_name: String,
  pub circuit_index: usize,
  pub off_col: usize,
  pub data_cols: Vec<usize>,
  pub act_col: usize,
  pub active_rows: usize,
  pub padded_height: usize,
  pub stride: u64,
}

/// Prover-side Stage-1 PCS commitment to `(A, B, C)` computed BEFORE the
/// Stage-2 `Fp^5` Freivalds challenge `α` is squeezed.
pub struct Stage1MatrixCommitment {
  /// Resolved stream-chip column bindings in commitment order.
  pub bindings: Vec<Stage1StreamBinding>,
  /// Single-root `BLAKE2b-512` Reed–Solomon Merkle commitment to `[mat_0, ...]`.
  pub commit: Com<GoldilocksBlake2b512V7Config>,
  /// Canonical 64-byte root of `commit`.
  pub commit_bytes: [u8; 64],
  /// Prover-side PCS LDE & Merkle tree retained for `z_0` opening.
  pub prover_data: PcsData<GoldilocksBlake2b512V7Config>,
}

/// Public statement & cryptographic Stage-2 `z_0`-pinning binding linking
/// `stage1_matrix_commit` (committed BEFORE `α ∈ Fp^5` was squeezed) to an
/// unmodified Protocol `v7` proof (`V7BatchProof` / `F9 00` envelope).
#[derive(Clone)]
pub struct Stage2FreivaldsBinding {
  /// Domain tag distinguishing circuit mode (`1` = INT8, `2` = FP8, `3` = QKV).
  pub domain_tag: u64,
  /// Public matrix dimensions (e.g. `[m_tiles, k_tiles, n_tiles]`).
  pub dims: Vec<u64>,
  /// Resolved stream-chip bindings in canonical order (`[A, B, C]`).
  pub bindings: Vec<Stage1StreamBinding>,
  /// Stage-1 PCS commitment to `[A, B, C]` computed BEFORE `α` was squeezed.
  pub stage1_matrix_commit: Com<GoldilocksBlake2b512V7Config>,
  /// Canonical 64-byte root of `stage1_matrix_commit`.
  pub stage1_matrix_commit_bytes: [u8; 64],
  /// Stage-2 `Fp^5` Freivalds challenge `α` squeezed from `stage1_matrix_commit`.
  pub alpha_fp5: ExtVal5,
  /// Optional secondary Stage-2 `Fp^5` batching challenge `γ_batch` (e.g. Q/K/V).
  pub gamma_batch_fp5: ExtVal5,
  /// Stage-1 pinning point `z_0 ∈ Fp^5` drawn inside the unmodified `v7` proof.
  pub z0_pin: ExtVal5,
  /// Opened data-column evaluations of `stage1_matrix_commit` at `z_0`
  /// (verified to match `v7_proof.pinned` bit-for-bit).
  pub opened_data_at_z0: Vec<Vec<ExtVal5>>,
  /// Full `CDHZ25` FRI opening proof of `stage1_matrix_commit` at `z_0`.
  pub stage1_pin_opening: PcsProof<GoldilocksBlake2b512V7Config>,
}

/// Derive the Stage-2 `Fp^5` Fiat-Shamir Freivalds challenge pair
/// `(α, γ_batch) ∈ (Fp^5)^2` strictly AFTER `stage1_matrix_commit` is fixed,
/// using `GoldilocksBlake2b512V7Config`'s RFC 7693 `BLAKE2b-512` challenger.
pub fn derive_stage2_challenge_fp5(
  config: &GoldilocksBlake2b512V7Config,
  vk_digest_64: [u8; 64],
  domain_tag: u64,
  dims: &[u64],
  bindings: &[Stage1StreamBinding],
  stage1_matrix_commit: &Com<GoldilocksBlake2b512V7Config>,
) -> (ExtVal5, ExtVal5) {
  let mut ch = config.initialise_challenger_for_mode(TranscriptMode::Batch);
  ch.observe_field(Val::from_u64(STAGE2_CHALLENGE_DOMAIN_TAG));
  ch.observe_digest64(vk_digest_64);
  ch.observe_field(Val::from_u64(domain_tag));
  ch.observe_field(Val::from_usize(dims.len()));
  for &d in dims {
    ch.observe_field(Val::from_u64(d));
  }
  ch.observe_field(Val::from_usize(bindings.len()));
  for b in bindings {
    ch.observe_field(Val::from_usize(b.circuit_index));
    ch.observe_field(Val::from_usize(b.active_rows));
    ch.observe_field(Val::from_usize(b.padded_height));
    ch.observe_field(Val::from_usize(b.data_cols.len()));
    ch.observe_field(Val::from_u64(b.stride));
  }
  ch.observe_commitment(stage1_matrix_commit.clone());
  let alpha: ExtVal5 = ch.sample_challenge();
  ch.observe_challenge(alpha);
  let gamma_batch: ExtVal5 = ch.sample_challenge();
  (alpha, gamma_batch)
}

fn pin_opening_challenger(
  config: &GoldilocksBlake2b512V7Config,
  vk_digest_64: [u8; 64],
  stage1_matrix_commit: &Com<GoldilocksBlake2b512V7Config>,
  v7_stage1_commit: &Com<GoldilocksBlake2b512V7Config>,
  z0_pin: ExtVal5,
  bindings: &[Stage1StreamBinding],
) -> <GoldilocksBlake2b512V7Config as ProofConfig>::Challenger {
  let mut ch = config.initialise_challenger_for_mode(TranscriptMode::Batch);
  ch.observe_field(Val::from_u64(STAGE2_PIN_OPEN_DOMAIN_TAG));
  ch.observe_digest64(vk_digest_64);
  ch.observe_commitment(stage1_matrix_commit.clone());
  ch.observe_commitment(v7_stage1_commit.clone());
  ch.observe_challenge(z0_pin);
  ch.observe_field(Val::from_usize(bindings.len()));
  for b in bindings {
    ch.observe_field(Val::from_usize(b.circuit_index));
    ch.observe_field(Val::from_usize(b.active_rows));
    ch.observe_field(Val::from_usize(b.padded_height));
    ch.observe_field(Val::from_usize(b.data_cols.len()));
  }
  ch
}

impl<B: WitnessField> V7Backend<'_, '_, B> {
  /// Resolve the physical circuit index and canonical column indices
  /// `(off_col, data_cols, act_col)` of a dedicated 1-lane ungrouped stream
  /// chip (e.g. `FreivaldsStage2::load8_a_int8`) directly from `TracePlan`.
  pub fn resolve_stage1_stream_binding(
    &self,
    spec: &Stage1StreamSpec<'_>,
  ) -> Result<Stage1StreamBinding, String> {
    if spec.lanes == 0 || !spec.data.len().is_multiple_of(spec.lanes) {
      return Err(format!(
        "stream {:?}: data len {} is not a multiple of lanes {}",
        spec.circuit_name,
        spec.data.len(),
        spec.lanes
      ));
    }
    let active_rows = spec.data.len() / spec.lanes;
    if active_rows == 0 {
      return Err(format!("stream {:?}: empty matrix data", spec.circuit_name));
    }
    let ci = self
      .names
      .iter()
      .position(|n| n == spec.circuit_name)
      .ok_or_else(|| {
        format!("stream circuit {:?} not found in V7Backend", spec.circuit_name)
      })?;
    if ci >= self.members.len() || self.circuit_lanes[ci] != 1 {
      return Err(format!(
        "stream circuit {:?} must be an ungrouped 1-lane function chip",
        spec.circuit_name
      ));
    }
    let chip_idx = self
      .plan
      .artifact
      .chips
      .iter()
      .position(|c| c.name == spec.circuit_name)
      .ok_or_else(|| {
        format!(
          "stream circuit {:?} missing from TraceArtifact::chips",
          spec.circuit_name
        )
      })?;
    let chip = &self.plan.artifact.chips[chip_idx];
    let placement = &self.placements[chip_idx];
    if placement.grouped || placement.lanes != 1 || placement.circuit != ci {
      return Err(format!(
        "stream circuit {:?} has incompatible grouped/vectorized placement",
        spec.circuit_name
      ));
    }
    if chip.inputs.is_empty() {
      return Err(format!(
        "stream circuit {:?} expected at least 1 input (off at index 0), got 0",
        spec.circuit_name,
      ));
    }
    if chip.output.len() != spec.lanes {
      return Err(format!(
        "stream circuit {:?} expected {} output lanes, got {}",
        spec.circuit_name,
        spec.lanes,
        chip.output.len()
      ));
    }
    let off_col = placement.columns[chip.inputs[0]];
    let act_col = placement.columns[chip.activation];
    let mut data_cols = Vec::with_capacity(spec.lanes);
    for (lane, expr) in chip.output.iter().enumerate() {
      match *expr {
        Polynomial::Var(v) => data_cols.push(placement.columns[v]),
        _ => {
          return Err(format!(
            "stream circuit {:?} output lane {lane} is not a direct column var",
            spec.circuit_name
          ));
        },
      }
    }
    let min_h = self.min_active_height();
    let padded_height = v7_padded_height(active_rows, min_h)?;
    Ok(Stage1StreamBinding {
      circuit_name: spec.circuit_name.to_owned(),
      circuit_index: ci,
      off_col,
      data_cols,
      act_col,
      active_rows,
      padded_height,
      stride: spec.stride,
    })
  }

  /// **Stage-1 PCS Commitment (`commit_stage1_matrices`):**
  /// Commits `(A, B, C)` via `GoldilocksBlake2b512V7Config`'s native
  /// `BLAKE2b-512` Reed–Solomon PCS BEFORE any Stage-2 Freivalds challenge
  /// `α ∈ Fp^5` is sampled (ZERO online `B2M16` hashing!).
  pub fn commit_stage1_matrices(
    &self,
    specs: &[Stage1StreamSpec<'_>],
  ) -> Result<Stage1MatrixCommitment, String> {
    if specs.is_empty() {
      return Err("commit_stage1_matrices requires at least one stream".into());
    }
    let pcs = self.system.config.pcs();
    let mut bindings = Vec::with_capacity(specs.len());
    let mut evals = Vec::with_capacity(specs.len());
    for spec in specs {
      let binding = self.resolve_stage1_stream_binding(spec)?;
      let h = binding.padded_height;
      let w = spec.lanes;
      let mut values = vec![Val::ZERO; h * w];
      values[..spec.data.len()].copy_from_slice(spec.data);
      let mat = RowMajorMatrix::new(values, w);
      let dom = pcs.natural_domain_for_degree(h);
      evals.push((dom, mat));
      bindings.push(binding);
    }
    let (commit, prover_data) = pcs.commit(evals);
    let commit_bytes = commitment64_to_bytes(&commit)?;
    Ok(Stage1MatrixCommitment { bindings, commit, commit_bytes, prover_data })
  }

  /// Derive the Stage-2 `Fp^5` Fiat-Shamir Freivalds challenge pair
  /// `(α, γ_batch)` bound to `self.vk_digest_64()`, `(domain_tag, dims)`, and
  /// `stage1.commit`.
  pub fn derive_stage2_challenge(
    &self,
    domain_tag: u64,
    dims: &[u64],
    stage1: &Stage1MatrixCommitment,
  ) -> (ExtVal5, ExtVal5) {
    derive_stage2_challenge_fp5(
      &self.system.config,
      self.vk_digest_64(),
      domain_tag,
      dims,
      &stage1.bindings,
      &stage1.commit,
    )
  }

  /// **Stage-2 `z_0`-Pinning Binding Prover (`bind_stage2_freivalds`):**
  /// Given a Stage-1 matrix commitment `stage1` and an unmodified Protocol `v7`
  /// proof `v7_proof` proved under `(α, γ_batch)`, opens `stage1.commit` at the
  /// exact `z_0 ∈ Fp^5` drawn inside `v7_proof`, asserts bit-for-bit equality
  /// against `v7_proof.pinned` (data columns + canonical `off` & `act` columns),
  /// and returns a verifiable [`Stage2FreivaldsBinding`].
  pub fn bind_stage2_freivalds(
    &self,
    domain_tag: u64,
    dims: &[u64],
    stage1: &Stage1MatrixCommitment,
    v7_proof: &V7BatchProof,
  ) -> Result<Stage2FreivaldsBinding, String> {
    if v7_proof.preamble.headers.len() != 1 || v7_proof.pinned.len() != 1 {
      return Err(
        "bind_stage2_freivalds requires a single-shard pinned v7 proof".into(),
      );
    }
    let (alpha_fp5, gamma_batch_fp5) =
      self.derive_stage2_challenge(domain_tag, dims, stage1);
    let chs = extract_v7_stage2_challenges(&self.system, v7_proof);
    let z0 = chs.z0_pin;
    let pcs = self.system.config.pcs();
    let points: Vec<Vec<ExtVal5>> = vec![vec![z0]; stage1.bindings.len()];
    let mut ch = pin_opening_challenger(
      &self.system.config,
      self.vk_digest_64(),
      &stage1.commit,
      &v7_proof.preamble.headers[0].stage_1_trace,
      z0,
      &stage1.bindings,
    );
    let (opened, stage1_pin_opening) =
      pcs.open(vec![(&stage1.prover_data, points)], &mut ch);
    let opened_data_at_z0: Vec<Vec<ExtVal5>> =
      opened[0].iter().map(|mat_open| mat_open[0].clone()).collect();
    let binding = Stage2FreivaldsBinding {
      domain_tag,
      dims: dims.to_vec(),
      bindings: stage1.bindings.clone(),
      stage1_matrix_commit: stage1.commit.clone(),
      stage1_matrix_commit_bytes: stage1.commit_bytes,
      alpha_fp5,
      gamma_batch_fp5,
      z0_pin: z0,
      opened_data_at_z0,
      stage1_pin_opening,
    };
    self.verify_stage2_freivalds_binding(&binding, v7_proof)?;
    Ok(binding)
  }

  /// **Stage-2 `z_0`-Pinning Binding Verifier (`verify_stage2_freivalds_binding`):**
  /// Fail-closed cryptographic verification of `Stage2FreivaldsBinding` against
  /// an unmodified Protocol `v7` proof (`v7_proof`), verifying:
  /// 1. `α` (and `γ_batch`) equal `BLAKE2b-512(..., stage1_matrix_commit)` and
  ///    match the `α` words committed in `v7_proof.preamble.headers[0].claims`;
  /// 2. `z_0` equals the exact Stage-1 pinning point drawn inside `v7_proof`;
  /// 3. For every bound matrix stream `(A, B, C)`:
  ///    - its stream circuit is active at exact height `padded_height` in `v7_proof`,
  ///    - `v7_proof.pinned` matches `opened_data_at_z0` on every `data_col` bit-for-bit,
  ///    - `v7_proof.pinned[off_col] == canonical_stride_poly(T, H, stride, z_0)`,
  ///    - `v7_proof.pinned[act_col] == canonical_prefix1_poly(T, H, z_0)`;
  /// 4. The `CDHZ25` FRI opening proof `stage1_pin_opening` validly opens
  ///    `stage1_matrix_commit` to `opened_data_at_z0` at `z_0`!
  pub fn verify_stage2_freivalds_binding(
    &self,
    binding: &Stage2FreivaldsBinding,
    v7_proof: &V7BatchProof,
  ) -> Result<(), String> {
    if v7_proof.preamble.headers.len() != 1 || v7_proof.pinned.len() != 1 {
      return Err("stage2 binding requires a single-shard v7 proof".into());
    }
    if binding.bindings.is_empty()
      || binding.opened_data_at_z0.len() != binding.bindings.len()
    {
      return Err("stage2 binding matrix count mismatch".into());
    }
    let commit_bytes = commitment64_to_bytes(&binding.stage1_matrix_commit)?;
    if commit_bytes != binding.stage1_matrix_commit_bytes {
      return Err("stage2 stage1_matrix_commit_bytes mismatch".into());
    }
    let (expected_alpha, expected_gamma) = derive_stage2_challenge_fp5(
      &self.system.config,
      self.vk_digest_64(),
      binding.domain_tag,
      &binding.dims,
      &binding.bindings,
      &binding.stage1_matrix_commit,
    );
    if binding.alpha_fp5 != expected_alpha
      || binding.gamma_batch_fp5 != expected_gamma
    {
      return Err("stage2 Fiat-Shamir alpha/gamma challenge mismatch".into());
    }
    let chs = extract_v7_stage2_challenges(&self.system, v7_proof);
    if binding.z0_pin != chs.z0_pin {
      return Err("stage2 z0 pinning point disagrees with v7 transcript".into());
    }
    let z0 = chs.z0_pin;
    let header = &v7_proof.preamble.headers[0];
    let shard_pins = &v7_proof.pinned[0];

    // Check that the public claim in `v7_proof` actually carried `expected_alpha`
    // immediately after `[1, entry_id, dims...]`.
    if header.claims.len() != 1 {
      return Err("stage2 binding expects exactly 1 public claim".into());
    }
    let claim = &header.claims[0];
    let alpha_offset = 2 + binding.dims.len();
    if claim.len() < alpha_offset + 5 {
      return Err("stage2 claim too short to contain Fp^5 challenge".into());
    }
    let expected_alpha_vals = ext5_to_vals(expected_alpha);
    for (k, &exp_v) in expected_alpha_vals.iter().enumerate() {
      if claim[alpha_offset + k] != exp_v {
        return Err(format!(
          "stage2 claim alpha[{k}] mismatch (claim not bound to stage1_matrix_commit)"
        ));
      }
    }
    for (k, &dim) in binding.dims.iter().enumerate() {
      if claim[2 + k] != Val::from_u64(dim) {
        return Err(format!("stage2 claim dims[{k}] mismatch"));
      }
    }

    let pcs = self.system.config.pcs();
    let mut verify_mats = Vec::with_capacity(binding.bindings.len());
    for (b, opened_row) in
      binding.bindings.iter().zip(&binding.opened_data_at_z0)
    {
      if b.circuit_index >= header.active.len()
        || !header.active[b.circuit_index]
      {
        return Err(format!(
          "stage2 stream circuit {:?} is not active in v7 proof",
          b.circuit_name
        ));
      }
      let active_pos = header.active[..b.circuit_index]
        .iter()
        .filter(|&&on| on)
        .count();
      let log_h = usize::from(header.log_degrees[active_pos]);
      let actual_h = 1usize
        .checked_shl(u32::try_from(log_h).unwrap_or(u32::MAX))
        .ok_or("stage2 log_h overflow")?;
      if actual_h != b.padded_height {
        return Err(format!(
          "stage2 stream {:?} height mismatch: proof has {actual_h}, expected {}",
          b.circuit_name, b.padded_height
        ));
      }
      if self.system.preprocessed_indices[b.circuit_index].is_some() {
        return Err(format!(
          "stage2 stream {:?} unexpectedly has preprocessed columns",
          b.circuit_name
        ));
      }
      let pinned_row = &shard_pins[active_pos];
      if opened_row.len() != b.data_cols.len() {
        return Err(format!(
          "stage2 stream {:?} opened width mismatch",
          b.circuit_name
        ));
      }
      // 1. Every data lane in `v7_proof.pinned` must match `stage1_matrix_commit` at `z_0`.
      for (lane, (&col, &claimed)) in
        b.data_cols.iter().zip(opened_row).enumerate()
      {
        let pinned_val = *pinned_row.get(col).ok_or_else(|| {
          format!("stage2 stream {:?} data col {col} OOB", b.circuit_name)
        })?;
        if pinned_val != claimed {
          return Err(format!(
            "stage2 stream {:?} lane {lane} z0-pinning mismatch (Stage-1/Stage-2 matrix substitution caught!)",
            b.circuit_name
          ));
        }
      }
      // 2. Canonical offset column `off(z_0)` kills row-permutation / index-swapping attacks.
      let exp_off =
        canonical_stride_poly(b.active_rows, b.padded_height, b.stride, z0)?;
      let pinned_off = *pinned_row.get(b.off_col).ok_or_else(|| {
        format!("stage2 stream {:?} off col {} OOB", b.circuit_name, b.off_col)
      })?;
      if pinned_off != exp_off {
        return Err(format!(
          "stage2 stream {:?} canonical off(z0) mismatch (row permutation caught!)",
          b.circuit_name
        ));
      }
      // 3. Canonical activation column `act(z_0)` kills padding-injection attacks.
      let exp_act = canonical_prefix1_poly(b.active_rows, b.padded_height, z0)?;
      let pinned_act = *pinned_row.get(b.act_col).ok_or_else(|| {
        format!("stage2 stream {:?} act col {} OOB", b.circuit_name, b.act_col)
      })?;
      if pinned_act != exp_act {
        return Err(format!(
          "stage2 stream {:?} canonical act(z0) mismatch (padding tampering caught!)",
          b.circuit_name
        ));
      }
      let dom = pcs.natural_domain_for_degree(b.padded_height);
      verify_mats.push((dom, vec![(z0, opened_row.clone())]));
    }

    // 4. Verify the full FRI opening of `stage1_matrix_commit` at `z_0`.
    let mut ch = pin_opening_challenger(
      &self.system.config,
      self.vk_digest_64(),
      &binding.stage1_matrix_commit,
      &header.stage_1_trace,
      z0,
      &binding.bindings,
    );
    pcs
      .verify(
        vec![(binding.stage1_matrix_commit.clone(), verify_mats)],
        &binding.stage1_pin_opening,
        &mut ch,
      )
      .map_err(|e| format!("stage2 stage1_matrix_commit FRI verify failed: {e:?}"))
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::bytecode::{
    Binary, Entry, Function, Instruction, Program as RawProgram, Type, VERSION,
  };
  use crate::hints::HintChannels;
  use crate::trace::{
    Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial,
    PopulationStep, Send as TraceSend, TraceArtifact,
  };
  use crate::value::IoType;

  fn poly_var(i: usize) -> Polynomial {
    Polynomial::Var(i)
  }
  fn poly_const(v: u64) -> Polynomial {
    Polynomial::Const(v)
  }
  fn poly_add(a: Polynomial, b: Polynomial) -> Polynomial {
    Polynomial::Add(Box::new([a, b]))
  }
  fn poly_sub(a: Polynomial, b: Polynomial) -> Polynomial {
    Polynomial::Sub(Box::new([a, b]))
  }
  fn poly_mul(a: Polynomial, b: Polynomial) -> Polynomial {
    Polynomial::Mul(Box::new([a, b]))
  }

  /// Minimal synthetic 2-chip Stage-2 Freivalds-style Aiur program:
  /// - `stream_x(off)`: reads 2 elements from `"test.read2"` (1 row per chunk, `off = 2*t`)
  /// - `check_rlc(count, a0, a1, a2, a3, a4)`: computes `∑ x_j * a_0` and verifies
  ///   an inner-product claim using the Stage-2 `Fp^5` challenge `α` passed in public args!
  fn build_stage2_test_program() -> (crate::bytecode::CheckedProgram, TraceArtifact) {
    let pair_ty = Type::Tuple { items: vec![Type::Field; 2] };
    // Function 0: stream_x(off: Field) -> (Field, Field)
    // regs: 0 = off, 1 = x0, 2 = x1
    let fn_stream = Function {
      name: "stream_x".into(),
      params: vec![Type::Field],
      result: pair_ty.clone(),
      registers: 3,
      code: vec![
        Instruction::Hint {
          channel: "test.read2".into(),
          r#type: pair_ty.clone(),
          key_type: Type::Field,
          key: vec![0],
          dest: vec![1, 2],
        },
        Instruction::Ret { value: vec![1, 2] },
      ],
      is_mutable: false,
    };
    let chip_stream = Chip {
      name: "stream_x".into(),
      width: 4,
      activation: 3,
      inputs: vec![0],
      output: vec![poly_var(1), poly_var(2)],
      constraints: vec![],
      sends: vec![],
      memory: vec![],
      depth: ChipDepth::default(),
    };
    let plan_stream = FunctionPlan {
      name: "stream_x".into(),
      chip: "stream_x".into(),
      witnesses: 3,
      inputs: vec![0],
      output: vec![1, 2],
      steps: vec![PopulationStep {
        guard: poly_const(1),
        action: Action::Hint {
          channel: "test.read2".into(),
          instruction: 0,
          r#type: pair_ty,
          key_type: Type::Field,
          key: vec![poly_var(0)],
          dest: vec![1, 2],
        },
      }],
      writes: (0..3)
        .map(|c| ColumnWrite { column: c, source: c, guard: poly_const(1) })
        .collect(),
    };

    // Function 1: root(dim, a0, a1, a2, a3, a4) -> Field
    // Calls stream_x(0) and stream_x(2), constrains dot(x, [1, a0, a1, a2]) == hint("test.claim")
    // regs: 0=dim, 1..=5=alpha, 6=c0(0), 7=c2(2), 8..=9=r0, 10..=11=r1, 12..=19=arith
    let fn_root = Function {
      name: "root".into(),
      params: vec![
        Type::Field,
        Type::Field,
        Type::Field,
        Type::Field,
        Type::Field,
        Type::Field,
      ],
      result: Type::Field,
      registers: 20,
      code: vec![
        Instruction::Literal { dest: 6, value: 0 },
        Instruction::Literal { dest: 7, value: 2 },
        Instruction::Call { function: 0, args: vec![6], dest: vec![8, 9] },
        Instruction::Call { function: 0, args: vec![7], dest: vec![10, 11] },
        Instruction::Binary { dest: 12, operator: Binary::Mul, left: 9, right: 1 },
        Instruction::Binary { dest: 13, operator: Binary::Add, left: 8, right: 12 },
        Instruction::Binary { dest: 14, operator: Binary::Mul, left: 10, right: 2 },
        Instruction::Binary { dest: 15, operator: Binary::Add, left: 13, right: 14 },
        Instruction::Binary { dest: 16, operator: Binary::Mul, left: 11, right: 3 },
        Instruction::Binary { dest: 17, operator: Binary::Add, left: 15, right: 16 },
        Instruction::Hint {
          channel: "test.expected".into(),
          r#type: Type::Field,
          key_type: Type::Field,
          key: vec![6],
          dest: vec![18],
        },
        Instruction::AssertEq {
          left: vec![17],
          right: vec![18],
          message: Some("stage2 test dot mismatch".into()),
          runtime_check: true,
        },
        Instruction::Ret { value: vec![17] },
      ],
      is_mutable: false,
    };
    let chip_root = Chip {
      name: "root".into(),
      width: 21,
      activation: 20,
      inputs: vec![0, 1, 2, 3, 4, 5],
      output: vec![poly_var(17)],
      constraints: vec![
        poly_var(6),
        poly_sub(poly_var(7), poly_mul(poly_const(2), poly_var(20))),
        poly_sub(poly_var(12), poly_mul(poly_var(9), poly_var(1))),
        poly_sub(poly_var(13), poly_add(poly_var(8), poly_var(12))),
        poly_sub(poly_var(14), poly_mul(poly_var(10), poly_var(2))),
        poly_sub(poly_var(15), poly_add(poly_var(13), poly_var(14))),
        poly_sub(poly_var(16), poly_mul(poly_var(11), poly_var(3))),
        poly_sub(poly_var(17), poly_add(poly_var(15), poly_var(16))),
        poly_sub(poly_var(17), poly_var(18)),
      ],
      sends: vec![
        TraceSend {
          channel: "stream_x".into(),
          args: vec![poly_var(6)],
          result: vec![8, 9],
          enable: poly_var(20),
        },
        TraceSend {
          channel: "stream_x".into(),
          args: vec![poly_var(7)],
          result: vec![10, 11],
          enable: poly_var(20),
        },
      ],
      memory: vec![],
      depth: ChipDepth::default(),
    };
    let plan_root = FunctionPlan {
      name: "root".into(),
      chip: "root".into(),
      witnesses: 20,
      inputs: vec![0, 1, 2, 3, 4, 5],
      output: vec![17],
      steps: vec![
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign { dest: vec![6], values: vec![poly_const(0)] },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign { dest: vec![7], values: vec![poly_const(2)] },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Call {
            name: "stream_x".into(),
            args: vec![poly_var(6)],
            dest: vec![8, 9],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Call {
            name: "stream_x".into(),
            args: vec![poly_var(7)],
            dest: vec![10, 11],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign {
            dest: vec![12],
            values: vec![poly_mul(poly_var(9), poly_var(1))],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign {
            dest: vec![13],
            values: vec![poly_add(poly_var(8), poly_var(12))],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign {
            dest: vec![14],
            values: vec![poly_mul(poly_var(10), poly_var(2))],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign {
            dest: vec![15],
            values: vec![poly_add(poly_var(13), poly_var(14))],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign {
            dest: vec![16],
            values: vec![poly_mul(poly_var(11), poly_var(3))],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign {
            dest: vec![17],
            values: vec![poly_add(poly_var(15), poly_var(16))],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Hint {
            channel: "test.expected".into(),
            instruction: 10,
            r#type: Type::Field,
            key_type: Type::Field,
            key: vec![poly_var(6)],
            dest: vec![18],
          },
        },
      ],
      writes: (0..20)
        .map(|c| ColumnWrite { column: c, source: c, guard: poly_const(1) })
        .collect(),
    };

    let raw = RawProgram {
      version: VERSION,
      modulus: Val::ORDER_U64,
      no_memoize: false,
      functions: vec![fn_stream, fn_root],
      enums: vec![],
      tables: vec![],
      maps: vec![],
      entries: vec![Entry {
        name: "root".into(),
        function: 1,
        inputs: vec![IoType::Field; 6],
        output: Some(IoType::Field),
      }],
    };
    let checked = raw.check().expect("valid test program");
    let trace = TraceArtifact {
      version: 3,
      modulus: Val::ORDER_U64,
      limbs: vec![],
      chips: vec![chip_stream, chip_root],
      functions: vec![plan_stream, plan_root],
      groups: vec![],
      vectorized: vec![],
    };
    (checked, trace)
  }

  fn fast_stage2_params() -> V7Parameters {
    V7Parameters {
      log_blowup: 3,
      num_queries: 4,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      max_log_arity: 1,
      log_final_poly_len: 0,
    }
  }

  #[test]
  fn stage2_pcs_pinned_fp5_binding_positive_and_adversarial_controls() {
    let (program, trace) = build_stage2_test_program();
    let plan = TracePlan::new(&program, trace).expect("trace plan");
    let backend =
      V7Backend::new_below_floor(&plan, fast_stage2_params()).expect("v7 backend");

    // Stage 1: Commit matrix X = [10, 20, 30, 40] BEFORE α ∈ Fp^5 exists!
    let data_honest = [
      Val::from_u64(10),
      Val::from_u64(20),
      Val::from_u64(30),
      Val::from_u64(40),
    ];
    let spec_honest = Stage1StreamSpec {
      circuit_name: "stream_x",
      data: &data_honest,
      lanes: 2,
      stride: 2,
    };
    let stage1 = backend
      .commit_stage1_matrices(&[spec_honest])
      .expect("stage1 commit");
    let dims = [4u64];
    let (alpha, _gamma) = backend.derive_stage2_challenge(1, &dims, &stage1);
    let alpha_u64 = ext5_to_u64s(alpha);
    let alpha_vals = ext5_to_vals(alpha);

    // Stage 2: Execute & prove unmodified v7 proof using Stage-2 α ∈ Fp^5!
    let expected_dot = data_honest[0]
      + data_honest[1] * alpha_vals[0]
      + data_honest[2] * alpha_vals[1]
      + data_honest[3] * alpha_vals[2];
    let run_with_data = |xs: [Val; 4], exp: Val, alpha_arg: [u64; 5]| {
      let mut channels = HintChannels::new();
      channels
        .insert(
          "test.read2",
          Type::Field,
          Type::Tuple { items: vec![Type::Field; 2] },
          move |k: &[u64], out: &mut [u64]| {
            let off = usize::try_from(k[0]).unwrap();
            out[0] = xs[off].as_canonical_u64();
            out[1] = xs[off + 1].as_canonical_u64();
            Ok(())
          },
        )
        .unwrap();
      channels
        .insert(
          "test.expected",
          Type::Field,
          Type::Field,
          move |_k: &[u64], out: &mut [u64]| {
            out[0] = exp.as_canonical_u64();
            Ok(())
          },
        )
        .unwrap();
      let prepared = program.prepare_hint_channels(&[], &channels).unwrap();
      let args = vec![
        dims[0],
        alpha_arg[0],
        alpha_arg[1],
        alpha_arg[2],
        alpha_arg[3],
        alpha_arg[4],
      ];
      prepared.execute("root", args).map(|rec| {
        (
          rec,
          [
            dims[0],
            alpha_arg[0],
            alpha_arg[1],
            alpha_arg[2],
            alpha_arg[3],
            alpha_arg[4],
          ],
        )
      })
    };

    let (record, args) =
      run_with_data(data_honest, expected_dot, alpha_u64).expect("honest exec");
    let traces = backend
      .generate_stage_1(&record, "root", &args)
      .expect("stage1 traces");
    let v7_proof = backend
      .prove_streaming("root", &args, &record.output, traces)
      .expect("v7 prove");
    backend
      .verify("root", &args, &record.output, &v7_proof)
      .expect("v7 verify");

    // Positive control: Stage-2 z_0-pinned PCS binding MUST PASS!
    let binding = backend
      .bind_stage2_freivalds(1, &dims, &stage1, &v7_proof)
      .expect("positive Stage-2 binding");
    backend
      .verify_stage2_freivalds_binding(&binding, &v7_proof)
      .expect("positive Stage-2 binding verify");

    // Adversarial Control 1: Flip expected output by +1 -> execution MUST REJECT!
    assert!(
      run_with_data(data_honest, expected_dot + Val::ONE, alpha_u64).is_err(),
      "flipping expected dot by +1 must fail constraint"
    );

    // Adversarial Control 2: Matrix substitution attack!
    // Prover committed `data_bad` in Stage-1 BEFORE seeing α, then swapped in
    // `data_honest` inside the Stage-2 v7 proof -> z_0-pinning MUST REJECT!
    let data_bad = [
      Val::from_u64(10),
      Val::from_u64(21), // +1 tamper!
      Val::from_u64(30),
      Val::from_u64(40),
    ];
    let stage1_bad = backend
      .commit_stage1_matrices(&[Stage1StreamSpec {
        circuit_name: "stream_x",
        data: &data_bad,
        lanes: 2,
        stride: 2,
      }])
      .expect("stage1 bad commit");
    let (alpha_bad, _) = backend.derive_stage2_challenge(1, &dims, &stage1_bad);
    let alpha_bad_u64 = ext5_to_u64s(alpha_bad);
    let alpha_bad_vals = ext5_to_vals(alpha_bad);
    let dot_honest_at_bad_alpha = data_honest[0]
      + data_honest[1] * alpha_bad_vals[0]
      + data_honest[2] * alpha_bad_vals[1]
      + data_honest[3] * alpha_bad_vals[2];
    let (rec_swap, args_swap) =
      run_with_data(data_honest, dot_honest_at_bad_alpha, alpha_bad_u64)
        .expect("swapped exec succeeds locally");
    let tr_swap = backend
      .generate_stage_1(&rec_swap, "root", &args_swap)
      .expect("swapped traces");
    let proof_swap = backend
      .prove_streaming("root", &args_swap, &rec_swap.output, tr_swap)
      .expect("swapped v7 proof");
    // Unmodified v7 accepts `proof_swap` on its own, BUT `bind_stage2_freivalds`
    // MUST REJECT because `stage1_bad` disagrees with `proof_swap.pinned` at `z_0`!
    let swap_err = backend
      .bind_stage2_freivalds(1, &dims, &stage1_bad, &proof_swap)
      .err()
      .expect("Stage-1/Stage-2 matrix substitution MUST be rejected at z_0!");
    assert!(
      swap_err.contains("z0-pinning mismatch"),
      "unexpected swap err: {swap_err}"
    );

    // Adversarial Control 3: Tamper with `alpha_fp5` in binding -> MUST REJECT!
    let mut bad_alpha_binding = binding.clone();
    bad_alpha_binding.alpha_fp5 += ExtVal5::ONE;
    assert!(
      backend
        .verify_stage2_freivalds_binding(&bad_alpha_binding, &v7_proof)
        .is_err(),
      "tampered alpha_fp5 must reject"
    );

    // Adversarial Control 4: Tamper with `opened_data_at_z0` -> MUST REJECT!
    let mut bad_open_binding = binding.clone();
    bad_open_binding.opened_data_at_z0[0][0] += ExtVal5::ONE;
    assert!(
      backend
        .verify_stage2_freivalds_binding(&bad_open_binding, &v7_proof)
        .is_err(),
      "tampered opened_data_at_z0 must reject"
    );

    // Adversarial Control 5: Tamper with `v7_proof.pinned` `off` column -> MUST REJECT!
    let mut perm_proof = v7_proof.clone();
    let ci = binding.bindings[0].circuit_index;
    let active_pos = perm_proof.preamble.headers[0].active[..ci]
      .iter()
      .filter(|&&a| a)
      .count();
    perm_proof.pinned[0][active_pos][binding.bindings[0].off_col] +=
      ExtVal5::ONE;
    assert!(
      backend
        .verify_stage2_freivalds_binding(&binding, &perm_proof)
        .is_err(),
      "tampered canonical off(z0) must reject"
    );

    // Adversarial Control 6: Tamper with `v7_proof.pinned` `act` column -> MUST REJECT!
    let mut act_proof = v7_proof.clone();
    act_proof.pinned[0][active_pos][binding.bindings[0].act_col] +=
      ExtVal5::ONE;
    assert!(
      backend
        .verify_stage2_freivalds_binding(&binding, &act_proof)
        .is_err(),
      "tampered canonical act(z0) must reject"
    );
  }
}
