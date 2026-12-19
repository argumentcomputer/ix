//! Lossless, canonical, fail-closed fixed-shape codec for Protocol `v6` (`Fp^3`)
//! and `v6-zk` (`Fp^3` hiding) `multi-stark` proofs.
//!
//! `multi_stark::prover::Proof::to_bytes()` uses `bincode` Fixint, which prefixes
//! every nested `Vec<Val>` / `Vec<ExtVal3>` with an 8-byte `u64` length header
//! even when the verifier already knows the exact shape from `System`, `active`,
//! `log_degrees`, and `FriParameters`. Stripping those redundant fixed-shape
//! length prefixes saves ~20–40 KB per proof with zero change to soundness, ZK,
//! or the underlying `Proof<SC>` verified by `System::verify_multiple_claims`.
//!
//! The FRI commit phase is laid out from the tallest active trace, so a proof
//! with an inactive circuit whose fixed trace is taller than every active trace
//! is outside the codec's domain and is rejected by both the encoder and the
//! decoder with an explicit error (see `check_inactive_fixed_height`).

use multi_stark::{
  batch::{BatchPreamble, BatchProof, ShardHeader},
  config::ProofConfig,
  expr::Source,
  p3_adapter::zk::{HidingMultiProof, ZK_LEAF_SALT_BYTES},
  p3_field::{BasedVectorSpace, PrimeField64},
  prover::{Commitments, Proof},
  system::System,
  traits::Pcs,
  types::{
    Commitment, ExtVal3, FriParameters, GoldilocksBlake3V6Config,
    GoldilocksBlake3V6ZkConfig, Val,
  },
};
use p3_fri::{BatchMultiOpening, CommitPhaseMultiStep, FriProof};
use p3_merkle_tree::PrunedMerklePaths;

const CODEC_VERSION: u8 = 1;
const EXTENSION_D: usize = 3;

/// Maximum active trace log-degree enforced for 64.0-bit post-quantum QROM
/// soundness on inner pinned `v6` batches (`BatchLogDegLE 23` in
/// `Ix.Cert.MultiStark.BatchLogDeg23`).
///
/// Inner traces up to `2^23` rows are covered by the tightened 64.0-bit QROM
/// theorems; for 1-shard outer compact presets, use the per-preset ceilings
/// [`outer_qrom64_max_log_degree_for_fri`] /
/// [`outer_qrom64_max_log_degree_for_profile`] (`balanced`: `22`/`21`,
/// `fast`: `24`/`23`, `compact`: `19`/`18`).
pub const QROM64_MAX_LOG_DEGREE: u8 = 23;

/// Per-preset 64.0-bit PQ QROM active trace log-degree cap for transparent
/// `compact400KBBalanced` (`"balanced"`, `lb=4, q=58, qpow=28`).
pub const QROM64_OUTER_BALANCED_MAX_LOG_DEGREE: u8 = 22;
/// Per-preset 64.0-bit PQ QROM active trace log-degree cap for transparent
/// `compact400KBFast` (`"fast"`, `lb=4, q=62, qpow=24`).
pub const QROM64_OUTER_FAST_MAX_LOG_DEGREE: u8 = 24;
/// Per-preset 64.0-bit PQ QROM active trace log-degree cap for transparent
/// `ultraCompact400KBZk` (`"compact"`, `lb=4, q=55, qpow=30`).
pub const QROM64_OUTER_COMPACT_MAX_LOG_DEGREE: u8 = 19;

/// Per-preset 64.0-bit PQ QROM active trace log-degree cap for hiding
/// (`--stark-zk`) `compact400KBBalanced` (`"balanced"`, `lb=4, q=58, qpow=28`).
pub const QROM64_OUTER_ZK_BALANCED_MAX_LOG_DEGREE: u8 = 21;
/// Per-preset 64.0-bit PQ QROM active trace log-degree cap for hiding
/// (`--stark-zk`) `compact400KBFast` (`"fast"`, `lb=4, q=62, qpow=24`).
pub const QROM64_OUTER_ZK_FAST_MAX_LOG_DEGREE: u8 = 23;
/// Per-preset 64.0-bit PQ QROM active trace log-degree cap for hiding
/// (`--stark-zk`) `ultraCompact400KBZk` (`"compact"`, `lb=4, q=55, qpow=30`).
pub const QROM64_OUTER_ZK_COMPACT_MAX_LOG_DEGREE: u8 = 18;

/// Returns the exact per-preset 64.0-bit PQ QROM active trace log-degree cap
/// matching CertiFRI's joint multi-arity PCS RBR bounds and
/// `Ix.Cert.MultiStark.BatchLogDeg23.outerCompact64MaxLogDegreeOfFri`:
/// - `compact400KBBalanced`: transparent `22`, hiding (`--stark-zk`) `21`
/// - `compact400KBFast`: transparent `24`, hiding (`--stark-zk`) `23`
/// - `ultraCompact400KBZk`: transparent `19`, hiding (`--stark-zk`) `18`
///
/// Returns `None` for any FRI parameter tuple outside the three proved 8-ary
/// outer compact presets.
pub const fn outer_qrom64_max_log_degree_for_fri(
  zk: bool,
  log_blowup: usize,
  cap_height: usize,
  fri: &FriParameters,
) -> Option<u8> {
  if log_blowup != 4
    || cap_height != 0
    || fri.log_final_poly_len != 8
    || fri.max_log_arity != 3
    || fri.commit_proof_of_work_bits != 0
  {
    return None;
  }
  match (fri.num_queries, fri.query_proof_of_work_bits) {
    (58, 28) => Some(if zk {
      QROM64_OUTER_ZK_BALANCED_MAX_LOG_DEGREE
    } else {
      QROM64_OUTER_BALANCED_MAX_LOG_DEGREE
    }),
    (62, 24) => Some(if zk {
      QROM64_OUTER_ZK_FAST_MAX_LOG_DEGREE
    } else {
      QROM64_OUTER_FAST_MAX_LOG_DEGREE
    }),
    (55, 30) => Some(if zk {
      QROM64_OUTER_ZK_COMPACT_MAX_LOG_DEGREE
    } else {
      QROM64_OUTER_COMPACT_MAX_LOG_DEGREE
    }),
    _ => None,
  }
}

/// Returns the exact per-preset 64.0-bit PQ QROM active trace log-degree cap
/// for a named outer shrinker profile (`"balanced"`, `"fast"`, `"compact"`),
/// mirroring `Ix.Cert.MultiStark.BatchLogDeg23.outerCompact64MaxLogDegree`.
pub fn outer_qrom64_max_log_degree_for_profile(
  zk: bool,
  profile: &str,
) -> Option<u8> {
  match profile {
    "balanced" => Some(if zk {
      QROM64_OUTER_ZK_BALANCED_MAX_LOG_DEGREE
    } else {
      QROM64_OUTER_BALANCED_MAX_LOG_DEGREE
    }),
    "fast" => Some(if zk {
      QROM64_OUTER_ZK_FAST_MAX_LOG_DEGREE
    } else {
      QROM64_OUTER_FAST_MAX_LOG_DEGREE
    }),
    "compact" => Some(if zk {
      QROM64_OUTER_ZK_COMPACT_MAX_LOG_DEGREE
    } else {
      QROM64_OUTER_COMPACT_MAX_LOG_DEGREE
    }),
    _ => None,
  }
}

/// Fail-closed check that every active trace `log_degree` in a batch or compact
/// proof header is `<= max_log_degree` (e.g. [`QROM64_MAX_LOG_DEGREE`] = `23`
/// for 64.0-bit post-quantum QROM enforcement).
///
/// Returns the maximum active `log_degree` on success, or an explicit error if
/// `log_degrees` is empty or any active circuit exceeds `max_log_degree`.
pub fn check_batch_log_degree_cap(
  log_degrees: &[u8],
  max_log_degree: u8,
) -> Result<u8, String> {
  if log_degrees.is_empty() {
    return Err("compact codec: proof has no active circuits".into());
  }
  let mut max_seen = 0u8;
  for (pos, &ld) in log_degrees.iter().enumerate() {
    if ld > max_log_degree {
      return Err(format!(
        "compact codec: active circuit #{pos} log_degree {ld} exceeds \
         max_log_degree cap {max_log_degree}"
      ));
    }
    if ld > max_seen {
      max_seen = ld;
    }
  }
  Ok(max_seen)
}

/// Fail-closed check that every shard header and every shard proof in a decoded
/// `BatchProof` has all active `log_degrees <= max_log_degree`.
pub fn check_batch_proof_log_degree_cap<SC: ProofConfig>(
  batch: &BatchProof<SC>,
  max_log_degree: u8,
) -> Result<u8, String> {
  if batch.preamble.headers.is_empty()
    || batch.preamble.headers.len() != batch.proofs.len()
  {
    return Err(
      "compact codec: batch proof has empty or mismatched shard headers".into(),
    );
  }
  let mut max_seen = 0u8;
  for (si, (hdr, proof)) in
    batch.preamble.headers.iter().zip(&batch.proofs).enumerate()
  {
    let hdr_max = check_batch_log_degree_cap(&hdr.log_degrees, max_log_degree)
      .map_err(|err| {
        format!("shard {si} header failed log_degree cap check: {err}")
      })?;
    let proof_max =
      check_batch_log_degree_cap(&proof.log_degrees, max_log_degree).map_err(
        |err| format!("shard {si} proof failed log_degree cap check: {err}"),
      )?;
    max_seen = max_seen.max(hdr_max).max(proof_max);
  }
  Ok(max_seen)
}

/// Fail-closed header check that a compact-v1 proof (transparent `v6`, hiding
/// `v6-zk`, or 1-shard pinned `v6`) has a canonical header and every active
/// circuit's declared `log_degree` is `<= max_log_degree`.
///
/// Mirrors `Ix.Cert.MultiStark.BatchLogDeg23.compactHeaderLogDegLeB` in Lean:
/// parses `version == 1`, the canonical `active` bitmap (rejecting non-zero
/// padding bits and empty bitmaps), and each active circuit's `log_degree` byte,
/// rejecting any `log_degree > max_log_degree`.
pub fn check_compact_log_degree_cap(
  bytes: &[u8],
  num_circuits: usize,
  max_log_degree: u8,
) -> Result<u8, String> {
  let mut cur = Cursor::new(bytes);
  let version = cur.read_u8()?;
  if version != CODEC_VERSION {
    return Err(format!("compact codec: unsupported version {version}"));
  }
  let active = decode_active_bits(&mut cur, num_circuits)?;
  let num_active = active.iter().filter(|&&a| a).count();
  if num_active == 0 {
    return Err("compact codec: proof has no active circuits".into());
  }
  let log_degrees = cur.take(num_active)?;
  check_batch_log_degree_cap(log_degrees, max_log_degree)
}

/// Convenience wrapper enforcing [`QROM64_MAX_LOG_DEGREE`] (`<= 23`) on a
/// compact-v1 proof header for 64.0-bit post-quantum QROM mode.
pub fn check_compact_log_degree_cap_qrom64(
  bytes: &[u8],
  num_circuits: usize,
) -> Result<u8, String> {
  check_compact_log_degree_cap(bytes, num_circuits, QROM64_MAX_LOG_DEGREE)
}

/// Expected per-batch matrix widths and OOD point counts derived purely from
/// trusted `System` metadata plus the proof's `(active, log_degrees)`.
struct ProofLayout {
  active_indices: Vec<usize>,
  max_log_lde: usize,
  cap_height: usize,
  num_queries: usize,
  max_log_arity: usize,
  log_final_poly_len: usize,
  log_blowup: usize,
  has_preprocessed: bool,
  ood_shapes: [Vec<(usize, usize)>; 4], // (points, width) per matrix
  batch_widths: Vec<Vec<usize>>,        // 3 or 4 batches
  expected_log_arities: Vec<u8>,
}

/// Canonical FRI fold-arity schedule matching CertiFRI's `scheduleOfShape`:
/// given descending distinct LDE log-heights, greedily fold by up to
/// `max_log_arity` without skipping past the next pending input height or
/// `log_final_height`.
fn canonical_log_arities(
  mut distinct_heights_desc: Vec<usize>,
  log_final_height: usize,
  max_log_arity: usize,
) -> Result<Vec<u8>, String> {
  distinct_heights_desc.sort_unstable_by(|a, b| b.cmp(a));
  distinct_heights_desc.dedup();
  let Some(&tallest) = distinct_heights_desc.first() else {
    return Ok(Vec::new());
  };
  if tallest < log_final_height {
    return Err(
      "compact codec: tallest LDE height below FRI final height".into(),
    );
  }
  let mut pending_idx = 1usize;
  let mut cur = tallest;
  let mut out = Vec::new();
  while cur > log_final_height {
    let to_target = cur - log_final_height;
    let max_fold = match distinct_heights_desc.get(pending_idx) {
      Some(&next) if next < cur => (cur - next).min(to_target),
      _ => to_target,
    };
    let la = max_fold.min(max_log_arity);
    if la == 0 {
      return Err("compact codec: zero canonical FRI log_arity".into());
    }
    cur -= la;
    if distinct_heights_desc.get(pending_idx) == Some(&cur) {
      pending_idx += 1;
    }
    out.push(
      u8::try_from(la).map_err(|_err| "compact codec: log_arity overflow")?,
    );
  }
  Ok(out)
}

fn expected_cap_roots(cap_height: usize, log_height: usize) -> usize {
  1usize << cap_height.min(log_height)
}

/// Rejects an inactive circuit whose fixed trace is taller than every active
/// trace.
///
/// The fixed commitment holds every circuit's fixed trace whether or not the
/// circuit is active, and FRI folds from the tallest matrix of all committed
/// rounds, so such a trace would start the fold above `max_log_lde`, which is
/// derived from the active `log_degrees` alone. The compact layout does not
/// cover that shape: it is rejected here, identically by the encoder and the
/// decoder, rather than surfacing as a FRI round-count mismatch. Ix's outer
/// proofs never take this shape, since `WideOuterBackend::check_outer_shape`
/// requires every fixed table to be active at its fixed height, both before
/// proving and before verifying.
fn check_inactive_fixed_height(
  ci: usize,
  fixed_height: usize,
  max_active_log_degree: usize,
) -> Result<(), String> {
  let fixed_log = fixed_height.checked_ilog2().ok_or_else(|| {
    format!("compact codec: circuit {ci} has an empty fixed trace")
  })?;
  let fixed_log = usize::try_from(fixed_log).map_err(|err| {
    format!("compact codec: fixed log height overflow: {err}")
  })?;
  if fixed_log > max_active_log_degree {
    return Err(format!(
      "compact codec: inactive circuit {ci} has a fixed trace of height \
       2^{fixed_log}, taller than every active trace (2^{max_active_log_degree}); \
       the compact layout requires every inactive fixed trace to be no taller \
       than the tallest active trace"
    ));
  }
  Ok(())
}

/// Layout of a proof from trusted `System` metadata and the proof's
/// `(active, log_degrees)`.
///
/// Precondition (checked): no inactive circuit has a fixed trace taller than
/// the tallest active trace; see [`check_inactive_fixed_height`].
fn compute_layout<SC>(
  system: &System<SC>,
  cap_height: usize,
  fri: FriParameters,
  active: &[bool],
  log_degrees: &[u8],
) -> Result<ProofLayout, String>
where
  SC: ProofConfig<Challenge = ExtVal3>,
  SC::Pcs: Pcs<F = Val, Commitment = Commitment>,
{
  let is_zk = system.config.is_zk();
  let zk_shift = usize::from(is_zk);
  if active.len() != system.circuits.len() {
    return Err("active bitmap length mismatch".into());
  }
  let active_indices: Vec<usize> =
    active.iter().enumerate().filter_map(|(i, &a)| a.then_some(i)).collect();
  let num_active = active_indices.len();
  if num_active == 0 {
    return Err("proof has no active circuits".into());
  }
  if log_degrees.len() != num_active {
    return Err("log_degrees length mismatch".into());
  }
  let max_log_deg =
    log_degrees.iter().copied().map(usize::from).max().unwrap_or(0);
  let log_blowup = system.config.log_blowup();
  let max_log_lde = max_log_deg
    .checked_add(zk_shift)
    .and_then(|v| v.checked_add(log_blowup))
    .ok_or("max_log_lde overflow")?;

  let mut s1_ood = Vec::with_capacity(num_active);
  let mut s1_widths = Vec::with_capacity(num_active);
  let mut s2_ood = Vec::with_capacity(num_active + 1);
  let mut s2_widths = Vec::with_capacity(num_active + 1);
  let mut q_ood = Vec::with_capacity(num_active + 1);
  let mut q_widths = Vec::with_capacity(num_active + 1);

  for &ci in &active_indices {
    let c = &system.circuits[ci];
    let s1_pts = 1 + usize::from(system.opens_next_row(ci, Source::Main));
    s1_ood.push((s1_pts, c.main_width));
    s1_widths.push(c.main_width);

    s2_ood.push((2, c.stage_2_width));
    s2_widths.push(c.stage_2_width);

    let q_deg = c.quotient_degree_for(is_zk);
    let q_slices = if is_zk { 2 * q_deg } else { q_deg };
    let qw =
      q_slices.checked_mul(EXTENSION_D).ok_or("quotient width overflow")?;
    q_ood.push((1, qw));
    q_widths.push(qw);
  }

  if is_zk && num_active > 1 {
    let mask_w = (num_active - 1) * EXTENSION_D;
    s2_ood.push((1, mask_w));
    s2_widths.push(mask_w);
  }
  if is_zk {
    let rw = system.config.zk_randomizer_width();
    q_ood.push((1, rw));
    q_widths.push(rw);
  }

  let has_preprocessed = system.preprocessed_commit.is_some();
  let mut distinct_lde_heights: Vec<usize> = Vec::with_capacity(
    log_degrees.len()
      + if has_preprocessed { system.circuits.len() } else { 0 },
  );
  for &ld in log_degrees {
    let lde = usize::from(ld)
      .checked_add(zk_shift)
      .and_then(|v| v.checked_add(log_blowup))
      .ok_or("compact codec: LDE height overflow")?;
    distinct_lde_heights.push(lde);
  }
  let mut prep_ood = Vec::new();
  let mut prep_widths = Vec::new();
  if has_preprocessed {
    for (ci, (&prep_idx, &is_active)) in
      system.preprocessed_indices.iter().zip(active).enumerate()
    {
      if prep_idx.is_some() {
        let c = &system.circuits[ci];
        if !is_active {
          check_inactive_fixed_height(ci, c.preprocessed_height, max_log_deg)?;
        }
        let pts = if is_active {
          1 + usize::from(system.opens_next_row(ci, Source::Preprocessed))
        } else {
          usize::from(!system.config.omit_inactive_preprocessed_openings())
        };
        prep_ood.push((pts, c.preprocessed_width));
        prep_widths.push(c.preprocessed_width);
        if pts > 0 {
          let prep_log = c
            .preprocessed_height
            .checked_ilog2()
            .ok_or("compact codec: zero preprocessed height")?
            as usize;
          let lde = prep_log
            .checked_add(zk_shift)
            .and_then(|v| v.checked_add(log_blowup))
            .ok_or("compact codec: preprocessed LDE height overflow")?;
          distinct_lde_heights.push(lde);
        }
      }
    }
  }
  let log_final_height = log_blowup
    .checked_add(fri.log_final_poly_len)
    .ok_or("compact codec: FRI final height overflow")?;
  let expected_log_arities = canonical_log_arities(
    distinct_lde_heights,
    log_final_height,
    fri.max_log_arity,
  )?;

  let mut batch_widths = vec![s1_widths, s2_widths, q_widths];
  if has_preprocessed {
    batch_widths.push(prep_widths);
  }

  Ok(ProofLayout {
    active_indices,
    max_log_lde,
    cap_height,
    num_queries: fri.num_queries,
    max_log_arity: fri.max_log_arity,
    log_final_poly_len: fri.log_final_poly_len,
    log_blowup,
    has_preprocessed,
    ood_shapes: [s1_ood, s2_ood, q_ood, prep_ood],
    batch_widths,
    expected_log_arities,
  })
}

fn write_u16(out: &mut Vec<u8>, v: usize) -> Result<(), String> {
  let word = u16::try_from(v)
    .map_err(|err| format!("compact codec: {v} exceeds u16: {err}"))?;
  out.extend_from_slice(&word.to_le_bytes());
  Ok(())
}

fn write_u32(out: &mut Vec<u8>, v: usize) -> Result<(), String> {
  let word = u32::try_from(v)
    .map_err(|err| format!("compact codec: {v} exceeds u32: {err}"))?;
  out.extend_from_slice(&word.to_le_bytes());
  Ok(())
}

#[inline]
fn write_val(out: &mut Vec<u8>, v: Val) {
  out.extend_from_slice(&v.as_canonical_u64().to_le_bytes());
}

#[inline]
fn write_ext3(out: &mut Vec<u8>, e: ExtVal3) {
  let coeffs = e.as_basis_coefficients_slice();
  debug_assert_eq!(coeffs.len(), EXTENSION_D);
  for &c in coeffs {
    write_val(out, c);
  }
}

fn write_cap(
  out: &mut Vec<u8>,
  cap: &Commitment,
  expected_roots: usize,
) -> Result<(), String> {
  let roots = cap.roots();
  if roots.len() != expected_roots {
    return Err(format!(
      "compact codec: expected {expected_roots} cap roots, got {}",
      roots.len()
    ));
  }
  for root in roots {
    out.extend_from_slice(root);
  }
  Ok(())
}

fn write_ood_round(
  out: &mut Vec<u8>,
  round: &[Vec<Vec<ExtVal3>>],
  shapes: &[(usize, usize)],
) -> Result<(), String> {
  if round.len() != shapes.len() {
    return Err(format!(
      "compact codec: OOD matrix count {} != expected {}",
      round.len(),
      shapes.len()
    ));
  }
  for (mat, &(pts, width)) in round.iter().zip(shapes) {
    if mat.len() != pts {
      return Err(format!(
        "compact codec: OOD point count {} != expected {pts}",
        mat.len()
      ));
    }
    for row in mat {
      if row.len() != width {
        return Err(format!(
          "compact codec: OOD row width {} != expected {width}",
          row.len()
        ));
      }
      for &val in row {
        write_ext3(out, val);
      }
    }
  }
  Ok(())
}

fn write_pruned_hashes(
  out: &mut Vec<u8>,
  pruned: &PrunedMerklePaths<u8, 32>,
) -> Result<(), String> {
  write_u32(out, pruned.sibling_hashes.len())?;
  for hash in &pruned.sibling_hashes {
    out.extend_from_slice(hash);
  }
  Ok(())
}

fn write_hiding_multi(
  out: &mut Vec<u8>,
  proof: &HidingMultiProof,
) -> Result<(), String> {
  write_u16(out, proof.salts.len())?;
  for group in &proof.salts {
    write_u32(out, group.len())?;
    for salt in group {
      out.extend_from_slice(salt);
    }
  }
  write_pruned_hashes(out, &proof.pruned)
}

struct Cursor<'a> {
  bytes: &'a [u8],
  pos: usize,
}

impl<'a> Cursor<'a> {
  const fn new(bytes: &'a [u8]) -> Self {
    Self { bytes, pos: 0 }
  }

  fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
    let end = self.pos.checked_add(n).ok_or("compact codec offset overflow")?;
    let slice =
      self.bytes.get(self.pos..end).ok_or("compact codec: unexpected EOF")?;
    self.pos = end;
    Ok(slice)
  }

  fn read_u8(&mut self) -> Result<u8, String> {
    Ok(self.take(1)?[0])
  }

  fn read_u16(&mut self) -> Result<usize, String> {
    let b = self.take(2)?;
    Ok(usize::from(u16::from_le_bytes([b[0], b[1]])))
  }

  fn read_u32(&mut self) -> Result<usize, String> {
    let b = self.take(4)?;
    usize::try_from(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
      .map_err(|err| format!("compact codec: u32 overflows usize: {err}"))
  }

  fn read_val(&mut self) -> Result<Val, String> {
    let b = self.take(8)?;
    let raw = u64::from_le_bytes(b.try_into().expect("8 bytes"));
    if raw >= Val::ORDER_U64 {
      return Err(format!("compact codec: noncanonical Goldilocks word {raw}"));
    }
    Ok(Val::new(raw))
  }

  fn read_ext3(&mut self) -> Result<ExtVal3, String> {
    let c0 = self.read_val()?;
    let c1 = self.read_val()?;
    let c2 = self.read_val()?;
    ExtVal3::from_basis_coefficients_slice(&[c0, c1, c2])
      .ok_or_else(|| "compact codec: ExtVal3 basis error".into())
  }

  fn read_hash(&mut self) -> Result<[u8; 32], String> {
    let b = self.take(32)?;
    Ok(b.try_into().expect("32 bytes"))
  }

  fn read_salt(&mut self) -> Result<[u8; ZK_LEAF_SALT_BYTES], String> {
    let b = self.take(ZK_LEAF_SALT_BYTES)?;
    Ok(b.try_into().expect("16 bytes"))
  }

  fn read_cap(&mut self, expected_roots: usize) -> Result<Commitment, String> {
    let mut roots = Vec::with_capacity(expected_roots);
    for _ in 0..expected_roots {
      roots.push(self.read_hash()?);
    }
    Ok(Commitment::new(roots))
  }

  fn read_ood_round(
    &mut self,
    shapes: &[(usize, usize)],
  ) -> Result<Vec<Vec<Vec<ExtVal3>>>, String> {
    let mut round = Vec::with_capacity(shapes.len());
    for &(pts, width) in shapes {
      let mut mat = Vec::with_capacity(pts);
      for _ in 0..pts {
        let mut row = Vec::with_capacity(width);
        for _ in 0..width {
          row.push(self.read_ext3()?);
        }
        mat.push(row);
      }
      round.push(mat);
    }
    Ok(round)
  }

  fn read_pruned_hashes(
    &mut self,
  ) -> Result<PrunedMerklePaths<u8, 32>, String> {
    let count = self.read_u32()?;
    let remaining = self.bytes.len().saturating_sub(self.pos);
    if count > remaining / 32 {
      return Err(
        "compact codec: sibling hash count exceeds input size".into(),
      );
    }
    let mut sibling_hashes = Vec::with_capacity(count);
    for _ in 0..count {
      sibling_hashes.push(self.read_hash()?);
    }
    Ok(PrunedMerklePaths { sibling_hashes })
  }

  fn read_hiding_multi(&mut self) -> Result<HidingMultiProof, String> {
    let groups = self.read_u16()?;
    if groups > 64 {
      return Err("compact codec: excessive salt height groups".into());
    }
    let mut salts = Vec::with_capacity(groups);
    for _ in 0..groups {
      let count = self.read_u32()?;
      let remaining = self.bytes.len().saturating_sub(self.pos);
      if count > remaining / ZK_LEAF_SALT_BYTES {
        return Err("compact codec: salt count exceeds input size".into());
      }
      let mut group = Vec::with_capacity(count);
      for _ in 0..count {
        group.push(self.read_salt()?);
      }
      salts.push(group);
    }
    let pruned = self.read_pruned_hashes()?;
    Ok(HidingMultiProof { salts, pruned })
  }

  fn finish(&self) -> Result<(), String> {
    if self.pos != self.bytes.len() {
      return Err(format!(
        "compact codec: {} trailing bytes",
        self.bytes.len() - self.pos
      ));
    }
    Ok(())
  }
}

fn encode_active_bits(out: &mut Vec<u8>, active: &[bool]) {
  let num_bytes = active.len().div_ceil(8);
  let start = out.len();
  out.resize(start + num_bytes, 0u8);
  for (i, &bit) in active.iter().enumerate() {
    if bit {
      out[start + (i / 8)] |= 1u8 << (i % 8);
    }
  }
}

fn decode_active_bits(
  cur: &mut Cursor<'_>,
  num_circuits: usize,
) -> Result<Vec<bool>, String> {
  let num_bytes = num_circuits.div_ceil(8);
  let bytes = cur.take(num_bytes)?;
  // Reject non-zero unused padding bits to guarantee a single canonical encoding.
  let used_in_last = num_circuits % 8;
  if used_in_last != 0 {
    let mask = !((1u8 << used_in_last) - 1);
    if bytes[num_bytes - 1] & mask != 0 {
      return Err("compact codec: noncanonical active bitmap padding".into());
    }
  }
  let mut active = Vec::with_capacity(num_circuits);
  for i in 0..num_circuits {
    active.push((bytes[i / 8] & (1u8 << (i % 8))) != 0);
  }
  Ok(active)
}

fn encode_header_and_ood<SC>(
  out: &mut Vec<u8>,
  system: &System<SC>,
  cap_height: usize,
  fri: FriParameters,
  proof: &Proof<SC>,
) -> Result<ProofLayout, String>
where
  SC: ProofConfig<Challenge = ExtVal3>,
  SC::Pcs: Pcs<F = Val, Commitment = Commitment>,
{
  let layout =
    compute_layout(system, cap_height, fri, &proof.active, &proof.log_degrees)?;
  out.push(CODEC_VERSION);
  encode_active_bits(out, &proof.active);
  out.extend_from_slice(&proof.log_degrees);
  if proof.intermediate_accumulators.len() != layout.active_indices.len() {
    return Err(
      "compact codec: intermediate_accumulators count mismatch".into(),
    );
  }
  for &acc in &proof.intermediate_accumulators {
    write_ext3(out, acc);
  }
  let cap_roots = expected_cap_roots(layout.cap_height, layout.max_log_lde);
  write_cap(out, &proof.commitments.stage_1_trace, cap_roots)?;
  write_cap(out, &proof.commitments.stage_2_trace, cap_roots)?;
  write_cap(out, &proof.commitments.quotient_chunks, cap_roots)?;

  write_ood_round(out, &proof.stage_1_opened_values, &layout.ood_shapes[0])?;
  write_ood_round(out, &proof.stage_2_opened_values, &layout.ood_shapes[1])?;
  write_ood_round(out, &proof.quotient_opened_values, &layout.ood_shapes[2])?;
  match (&proof.preprocessed_opened_values, layout.has_preprocessed) {
    (Some(prep), true) => write_ood_round(out, prep, &layout.ood_shapes[3])?,
    (None, false) => {},
    _ => {
      return Err("compact codec: preprocessed_opened_values mismatch".into());
    },
  }
  Ok(layout)
}

fn write_input_rows(
  out: &mut Vec<u8>,
  opened_values: &[Vec<Vec<Val>>],
  num_queries: usize,
  widths: &[usize],
) -> Result<(), String> {
  if opened_values.len() != num_queries {
    return Err(format!(
      "compact codec: input batch query count {} != {num_queries}",
      opened_values.len()
    ));
  }
  for q_rows in opened_values {
    if q_rows.len() != widths.len() {
      return Err(format!(
        "compact codec: input batch matrix count {} != {}",
        q_rows.len(),
        widths.len()
      ));
    }
    for (row, &w) in q_rows.iter().zip(widths) {
      if row.len() != w {
        return Err(format!(
          "compact codec: input batch row width {} != {w}",
          row.len()
        ));
      }
      for &val in row {
        write_val(out, val);
      }
    }
  }
  Ok(())
}

fn read_input_rows(
  cur: &mut Cursor<'_>,
  num_queries: usize,
  widths: &[usize],
) -> Result<Vec<Vec<Vec<Val>>>, String> {
  let mut opened_values = Vec::with_capacity(num_queries);
  for _ in 0..num_queries {
    let mut q_rows = Vec::with_capacity(widths.len());
    for &w in widths {
      let mut row = Vec::with_capacity(w);
      for _ in 0..w {
        row.push(cur.read_val()?);
      }
      q_rows.push(row);
    }
    opened_values.push(q_rows);
  }
  Ok(opened_values)
}

/// Canonical fixed-shape compact encoding of a transparent Protocol `v6` proof.
pub fn encode_v6(
  system: &System<GoldilocksBlake3V6Config>,
  proof: &Proof<GoldilocksBlake3V6Config>,
) -> Result<Vec<u8>, String> {
  let mut out = Vec::with_capacity(256 * 1024);
  let layout = encode_header_and_ood(
    &mut out,
    system,
    system.config.cap_height(),
    system.config.fri_parameters(),
    proof,
  )?;
  let fri = &proof.opening_proof;
  let num_rounds = fri.commit_phase_openings.len();
  if fri.commit_phase_commits.len() != num_rounds
    || fri.commit_pow_witnesses.len() != num_rounds
  {
    return Err("compact codec: FRI commit phase length mismatch".into());
  }
  let num_rounds_u8 = u8::try_from(num_rounds).map_err(|err| {
    format!("compact codec: FRI round count exceeds u8: {err}")
  })?;
  out.push(num_rounds_u8);
  for step in &fri.commit_phase_openings {
    out.push(step.log_arity);
  }

  let mut cur_log_h = layout.max_log_lde;
  for (comm, step) in
    fri.commit_phase_commits.iter().zip(&fri.commit_phase_openings)
  {
    let la = usize::from(step.log_arity);
    if la == 0 || la > layout.max_log_arity || la > cur_log_h {
      return Err("compact codec: invalid FRI log_arity".into());
    }
    cur_log_h -= la;
    write_cap(
      &mut out,
      comm,
      expected_cap_roots(layout.cap_height, cur_log_h),
    )?;
  }
  if cur_log_h != layout.log_blowup + layout.log_final_poly_len {
    return Err("compact codec: FRI total log reduction mismatch".into());
  }
  let log_arities: Vec<u8> =
    fri.commit_phase_openings.iter().map(|s| s.log_arity).collect();
  if log_arities != layout.expected_log_arities {
    return Err(
      "compact codec: FRI log_arity schedule is not canonical".into(),
    );
  }
  for &w in &fri.commit_pow_witnesses {
    write_val(&mut out, w);
  }
  write_val(&mut out, fri.query_pow_witness);

  let expected_final = 1usize << layout.log_final_poly_len;
  if fri.final_poly.len() != expected_final {
    return Err("compact codec: final_poly length mismatch".into());
  }
  for &c in &fri.final_poly {
    write_ext3(&mut out, c);
  }

  if fri.input_openings.len() != layout.batch_widths.len() {
    return Err("compact codec: input_openings batch count mismatch".into());
  }
  for (opening, widths) in fri.input_openings.iter().zip(&layout.batch_widths) {
    write_input_rows(
      &mut out,
      &opening.opened_values,
      layout.num_queries,
      widths,
    )?;
    write_pruned_hashes(&mut out, &opening.opening_proof)?;
  }

  for step in &fri.commit_phase_openings {
    let expected_sibs = (1usize << usize::from(step.log_arity)) - 1;
    if step.sibling_values.len() != layout.num_queries {
      return Err("compact codec: FRI sibling query count mismatch".into());
    }
    for sibs in &step.sibling_values {
      if sibs.len() != expected_sibs {
        return Err("compact codec: FRI sibling arity mismatch".into());
      }
      for &val in sibs {
        write_ext3(&mut out, val);
      }
    }
    write_pruned_hashes(&mut out, &step.opening_proof)?;
  }

  Ok(out)
}

/// Fail-closed canonical fixed-shape decoder for a transparent Protocol `v6` proof.
pub fn decode_v6(
  system: &System<GoldilocksBlake3V6Config>,
  bytes: &[u8],
) -> Result<Proof<GoldilocksBlake3V6Config>, String> {
  let mut cur = Cursor::new(bytes);
  let proof = decode_v6_from_cursor(system, &mut cur)?;
  cur.finish()?;
  Ok(proof)
}

/// Fail-closed transparent Protocol `v6` compact decoder enforcing
/// `max_active_log_degree <= max_log_degree`.
pub fn decode_v6_with_log_degree_cap(
  system: &System<GoldilocksBlake3V6Config>,
  bytes: &[u8],
  max_log_degree: u8,
) -> Result<Proof<GoldilocksBlake3V6Config>, String> {
  check_compact_log_degree_cap(bytes, system.circuits.len(), max_log_degree)?;
  decode_v6(system, bytes)
}

/// Fail-closed transparent Protocol `v6` compact decoder enforcing the exact
/// per-preset 64.0-bit PQ QROM active trace log-degree cap derived from
/// `system.config` (`balanced <= 22`, `fast <= 24`, `compact <= 19`). Fails
/// closed if `system.config` does not match a proved 8-ary outer preset.
pub fn decode_v6_qrom64(
  system: &System<GoldilocksBlake3V6Config>,
  bytes: &[u8],
) -> Result<Proof<GoldilocksBlake3V6Config>, String> {
  let fri = system.config.fri_parameters();
  let cap = outer_qrom64_max_log_degree_for_fri(
    false,
    system.config.log_blowup(),
    system.config.cap_height(),
    &fri,
  )
  .ok_or_else(|| {
    "compact codec: system FRI parameters do not match a proved 64.0b outer preset"
      .to_string()
  })?;
  decode_v6_with_log_degree_cap(system, bytes, cap)
}

/// Canonical fixed-shape compact encoding of a 1-shard transparent Protocol `v6`
/// pinned `BatchProof` (proof followed by its fixed-shape `ShardPins`).
pub fn encode_v6_pinned(
  system: &System<GoldilocksBlake3V6Config>,
  batch: &BatchProof<GoldilocksBlake3V6Config>,
) -> Result<Vec<u8>, String> {
  if batch.proofs.len() != 1
    || batch.preamble.headers.len() != 1
    || !batch.preamble.messages.is_empty()
    || batch.pinned.len() != 1
  {
    return Err(
      "compact codec: pinned v6 batch must have 1 shard and no messages".into(),
    );
  }
  let proof = &batch.proofs[0];
  let shard_pins = &batch.pinned[0];
  let active_indices: Vec<usize> = proof
    .active
    .iter()
    .enumerate()
    .filter_map(|(ci, &a)| a.then_some(ci))
    .collect();
  if shard_pins.len() != active_indices.len() {
    return Err("compact codec: pinned circuit count mismatch".into());
  }
  let mut out = encode_v6(system, proof)?;
  for (&ci, row) in active_indices.iter().zip(shard_pins) {
    let expected = system.pinned_width(ci);
    if row.len() != expected {
      return Err(format!(
        "compact codec: circuit {ci} pinned width {} != expected {expected}",
        row.len()
      ));
    }
    for &val in row {
      write_ext3(&mut out, val);
    }
  }
  Ok(out)
}

/// Fail-closed canonical fixed-shape decoder for a 1-shard transparent Protocol
/// `v6` pinned `BatchProof`. Reconstructs the single-shard preamble from the
/// decoded proof header and the caller-supplied `claims`.
pub fn decode_v6_pinned(
  system: &System<GoldilocksBlake3V6Config>,
  claims: &[Vec<Val>],
  bytes: &[u8],
) -> Result<BatchProof<GoldilocksBlake3V6Config>, String> {
  let mut cur = Cursor::new(bytes);
  let proof = decode_v6_from_cursor(system, &mut cur)?;
  let active_indices: Vec<usize> = proof
    .active
    .iter()
    .enumerate()
    .filter_map(|(ci, &a)| a.then_some(ci))
    .collect();
  let mut shard_pins = Vec::with_capacity(active_indices.len());
  for &ci in &active_indices {
    let expected = system.pinned_width(ci);
    let mut row = Vec::with_capacity(expected);
    for _ in 0..expected {
      row.push(cur.read_ext3()?);
    }
    shard_pins.push(row);
  }
  cur.finish()?;
  let header = ShardHeader {
    active: proof.active.clone(),
    stage_1_trace: proof.commitments.stage_1_trace.clone(),
    log_degrees: proof.log_degrees.clone(),
    claims: claims.to_vec(),
  };
  Ok(BatchProof {
    preamble: BatchPreamble { headers: vec![header], messages: Vec::new() },
    proofs: vec![proof],
    pinned: vec![shard_pins],
  })
}

/// Fail-closed 1-shard transparent Protocol `v6` pinned compact decoder
/// enforcing `max_active_log_degree <= max_log_degree` (use
/// [`QROM64_MAX_LOG_DEGREE`] = `23` for 64.0-bit post-quantum QROM mode).
pub fn decode_v6_pinned_with_log_degree_cap(
  system: &System<GoldilocksBlake3V6Config>,
  claims: &[Vec<Val>],
  bytes: &[u8],
  max_log_degree: u8,
) -> Result<BatchProof<GoldilocksBlake3V6Config>, String> {
  check_compact_log_degree_cap(bytes, system.circuits.len(), max_log_degree)?;
  decode_v6_pinned(system, claims, bytes)
}

fn decode_v6_from_cursor(
  system: &System<GoldilocksBlake3V6Config>,
  cur: &mut Cursor<'_>,
) -> Result<Proof<GoldilocksBlake3V6Config>, String> {
  let version = cur.read_u8()?;
  if version != CODEC_VERSION {
    return Err(format!("compact codec: unsupported version {version}"));
  }
  let active = decode_active_bits(cur, system.circuits.len())?;
  let num_active = active.iter().filter(|&&a| a).count();
  let log_degrees = cur.take(num_active)?.to_vec();
  let layout = compute_layout(
    system,
    system.config.cap_height(),
    system.config.fri_parameters(),
    &active,
    &log_degrees,
  )?;

  let mut intermediate_accumulators = Vec::with_capacity(num_active);
  for _ in 0..num_active {
    intermediate_accumulators.push(cur.read_ext3()?);
  }
  let cap_roots = expected_cap_roots(layout.cap_height, layout.max_log_lde);
  let commitments = Commitments {
    stage_1_trace: cur.read_cap(cap_roots)?,
    stage_2_trace: cur.read_cap(cap_roots)?,
    quotient_chunks: cur.read_cap(cap_roots)?,
  };
  let stage_1_opened_values = cur.read_ood_round(&layout.ood_shapes[0])?;
  let stage_2_opened_values = cur.read_ood_round(&layout.ood_shapes[1])?;
  let quotient_opened_values = cur.read_ood_round(&layout.ood_shapes[2])?;
  let preprocessed_opened_values = if layout.has_preprocessed {
    Some(cur.read_ood_round(&layout.ood_shapes[3])?)
  } else {
    None
  };

  let num_rounds = usize::from(cur.read_u8()?);
  let log_arities = cur.take(num_rounds)?.to_vec();
  let mut commit_phase_commits = Vec::with_capacity(num_rounds);
  let mut cur_log_h = layout.max_log_lde;
  for &la_u8 in &log_arities {
    let la = usize::from(la_u8);
    if la == 0 || la > layout.max_log_arity || la > cur_log_h {
      return Err("compact codec: invalid FRI log_arity".into());
    }
    cur_log_h -= la;
    commit_phase_commits
      .push(cur.read_cap(expected_cap_roots(layout.cap_height, cur_log_h))?);
  }
  if cur_log_h != layout.log_blowup + layout.log_final_poly_len {
    return Err("compact codec: FRI total log reduction mismatch".into());
  }
  if log_arities != layout.expected_log_arities {
    return Err(
      "compact codec: FRI log_arity schedule is not canonical".into(),
    );
  }

  let mut commit_pow_witnesses = Vec::with_capacity(num_rounds);
  for _ in 0..num_rounds {
    commit_pow_witnesses.push(cur.read_val()?);
  }
  let query_pow_witness = cur.read_val()?;

  let expected_final = 1usize << layout.log_final_poly_len;
  let mut final_poly = Vec::with_capacity(expected_final);
  for _ in 0..expected_final {
    final_poly.push(cur.read_ext3()?);
  }

  let mut input_openings = Vec::with_capacity(layout.batch_widths.len());
  for widths in &layout.batch_widths {
    let opened_values = read_input_rows(cur, layout.num_queries, widths)?;
    let opening_proof = cur.read_pruned_hashes()?;
    input_openings.push(BatchMultiOpening { opened_values, opening_proof });
  }

  let mut commit_phase_openings = Vec::with_capacity(num_rounds);
  for &la_u8 in &log_arities {
    let expected_sibs = (1usize << usize::from(la_u8)) - 1;
    let mut sibling_values = Vec::with_capacity(layout.num_queries);
    for _ in 0..layout.num_queries {
      let mut sibs = Vec::with_capacity(expected_sibs);
      for _ in 0..expected_sibs {
        sibs.push(cur.read_ext3()?);
      }
      sibling_values.push(sibs);
    }
    let opening_proof = cur.read_pruned_hashes()?;
    commit_phase_openings.push(CommitPhaseMultiStep {
      log_arity: la_u8,
      sibling_values,
      opening_proof,
    });
  }

  Ok(Proof {
    active,
    commitments,
    intermediate_accumulators,
    log_degrees,
    opening_proof: FriProof {
      commit_phase_commits,
      commit_pow_witnesses,
      input_openings,
      commit_phase_openings,
      final_poly,
      query_pow_witness,
    },
    quotient_opened_values,
    preprocessed_opened_values,
    stage_1_opened_values,
    stage_2_opened_values,
  })
}

/// Canonical fixed-shape compact encoding of a hiding Protocol `v6-zk` proof.
pub fn encode_v6_zk(
  system: &System<GoldilocksBlake3V6ZkConfig>,
  proof: &Proof<GoldilocksBlake3V6ZkConfig>,
) -> Result<Vec<u8>, String> {
  let mut out = Vec::with_capacity(256 * 1024);
  let layout = encode_header_and_ood(
    &mut out,
    system,
    system.config.cap_height(),
    system.config.fri_parameters(),
    proof,
  )?;
  let fri = &proof.opening_proof;
  let num_rounds = fri.commit_phase_openings.len();
  if fri.commit_phase_commits.len() != num_rounds
    || fri.commit_pow_witnesses.len() != num_rounds
  {
    return Err("compact codec: FRI commit phase length mismatch".into());
  }
  let num_rounds_u8 = u8::try_from(num_rounds).map_err(|err| {
    format!("compact codec: FRI round count exceeds u8: {err}")
  })?;
  out.push(num_rounds_u8);
  for step in &fri.commit_phase_openings {
    out.push(step.log_arity);
  }

  let mut cur_log_h = layout.max_log_lde;
  for (comm, step) in
    fri.commit_phase_commits.iter().zip(&fri.commit_phase_openings)
  {
    let la = usize::from(step.log_arity);
    if la == 0 || la > layout.max_log_arity || la > cur_log_h {
      return Err("compact codec: invalid FRI log_arity".into());
    }
    cur_log_h -= la;
    write_cap(
      &mut out,
      comm,
      expected_cap_roots(layout.cap_height, cur_log_h),
    )?;
  }
  if cur_log_h != layout.log_blowup + layout.log_final_poly_len {
    return Err("compact codec: FRI total log reduction mismatch".into());
  }
  let log_arities: Vec<u8> =
    fri.commit_phase_openings.iter().map(|s| s.log_arity).collect();
  if log_arities != layout.expected_log_arities {
    return Err(
      "compact codec: FRI log_arity schedule is not canonical".into(),
    );
  }
  for &w in &fri.commit_pow_witnesses {
    write_val(&mut out, w);
  }
  write_val(&mut out, fri.query_pow_witness);

  let expected_final = 1usize << layout.log_final_poly_len;
  if fri.final_poly.len() != expected_final {
    return Err("compact codec: final_poly length mismatch".into());
  }
  for &c in &fri.final_poly {
    write_ext3(&mut out, c);
  }

  if fri.input_openings.len() != layout.batch_widths.len() {
    return Err("compact codec: input_openings batch count mismatch".into());
  }
  for (opening, widths) in fri.input_openings.iter().zip(&layout.batch_widths) {
    write_input_rows(
      &mut out,
      &opening.opened_values,
      layout.num_queries,
      widths,
    )?;
    write_hiding_multi(&mut out, &opening.opening_proof)?;
  }

  for step in &fri.commit_phase_openings {
    let expected_sibs = (1usize << usize::from(step.log_arity)) - 1;
    if step.sibling_values.len() != layout.num_queries {
      return Err("compact codec: FRI sibling query count mismatch".into());
    }
    for sibs in &step.sibling_values {
      if sibs.len() != expected_sibs {
        return Err("compact codec: FRI sibling arity mismatch".into());
      }
      for &val in sibs {
        write_ext3(&mut out, val);
      }
    }
    write_hiding_multi(&mut out, &step.opening_proof)?;
  }

  Ok(out)
}

/// Fail-closed canonical fixed-shape decoder for a hiding Protocol `v6-zk` proof.
pub fn decode_v6_zk(
  system: &System<GoldilocksBlake3V6ZkConfig>,
  bytes: &[u8],
) -> Result<Proof<GoldilocksBlake3V6ZkConfig>, String> {
  let mut cur = Cursor::new(bytes);
  let version = cur.read_u8()?;
  if version != CODEC_VERSION {
    return Err(format!("compact codec: unsupported version {version}"));
  }
  let active = decode_active_bits(&mut cur, system.circuits.len())?;
  let num_active = active.iter().filter(|&&a| a).count();
  let log_degrees = cur.take(num_active)?.to_vec();
  let layout = compute_layout(
    system,
    system.config.cap_height(),
    system.config.fri_parameters(),
    &active,
    &log_degrees,
  )?;

  let mut intermediate_accumulators = Vec::with_capacity(num_active);
  for _ in 0..num_active {
    intermediate_accumulators.push(cur.read_ext3()?);
  }
  let cap_roots = expected_cap_roots(layout.cap_height, layout.max_log_lde);
  let commitments = Commitments {
    stage_1_trace: cur.read_cap(cap_roots)?,
    stage_2_trace: cur.read_cap(cap_roots)?,
    quotient_chunks: cur.read_cap(cap_roots)?,
  };
  let stage_1_opened_values = cur.read_ood_round(&layout.ood_shapes[0])?;
  let stage_2_opened_values = cur.read_ood_round(&layout.ood_shapes[1])?;
  let quotient_opened_values = cur.read_ood_round(&layout.ood_shapes[2])?;
  let preprocessed_opened_values = if layout.has_preprocessed {
    Some(cur.read_ood_round(&layout.ood_shapes[3])?)
  } else {
    None
  };

  let num_rounds = usize::from(cur.read_u8()?);
  let log_arities = cur.take(num_rounds)?.to_vec();
  let mut commit_phase_commits = Vec::with_capacity(num_rounds);
  let mut cur_log_h = layout.max_log_lde;
  for &la_u8 in &log_arities {
    let la = usize::from(la_u8);
    if la == 0 || la > layout.max_log_arity || la > cur_log_h {
      return Err("compact codec: invalid FRI log_arity".into());
    }
    cur_log_h -= la;
    commit_phase_commits
      .push(cur.read_cap(expected_cap_roots(layout.cap_height, cur_log_h))?);
  }
  if cur_log_h != layout.log_blowup + layout.log_final_poly_len {
    return Err("compact codec: FRI total log reduction mismatch".into());
  }
  if log_arities != layout.expected_log_arities {
    return Err(
      "compact codec: FRI log_arity schedule is not canonical".into(),
    );
  }

  let mut commit_pow_witnesses = Vec::with_capacity(num_rounds);
  for _ in 0..num_rounds {
    commit_pow_witnesses.push(cur.read_val()?);
  }
  let query_pow_witness = cur.read_val()?;

  let expected_final = 1usize << layout.log_final_poly_len;
  let mut final_poly = Vec::with_capacity(expected_final);
  for _ in 0..expected_final {
    final_poly.push(cur.read_ext3()?);
  }

  let mut input_openings = Vec::with_capacity(layout.batch_widths.len());
  for widths in &layout.batch_widths {
    let opened_values = read_input_rows(&mut cur, layout.num_queries, widths)?;
    let opening_proof = cur.read_hiding_multi()?;
    input_openings.push(BatchMultiOpening { opened_values, opening_proof });
  }

  let mut commit_phase_openings = Vec::with_capacity(num_rounds);
  for &la_u8 in &log_arities {
    let expected_sibs = (1usize << usize::from(la_u8)) - 1;
    let mut sibling_values = Vec::with_capacity(layout.num_queries);
    for _ in 0..layout.num_queries {
      let mut sibs = Vec::with_capacity(expected_sibs);
      for _ in 0..expected_sibs {
        sibs.push(cur.read_ext3()?);
      }
      sibling_values.push(sibs);
    }
    let opening_proof = cur.read_hiding_multi()?;
    commit_phase_openings.push(CommitPhaseMultiStep {
      log_arity: la_u8,
      sibling_values,
      opening_proof,
    });
  }

  cur.finish()?;
  Ok(Proof {
    active,
    commitments,
    intermediate_accumulators,
    log_degrees,
    opening_proof: FriProof {
      commit_phase_commits,
      commit_pow_witnesses,
      input_openings,
      commit_phase_openings,
      final_poly,
      query_pow_witness,
    },
    quotient_opened_values,
    preprocessed_opened_values,
    stage_1_opened_values,
    stage_2_opened_values,
  })
}

/// Fail-closed hiding Protocol `v6-zk` compact decoder enforcing
/// `max_active_log_degree <= max_log_degree`.
pub fn decode_v6_zk_with_log_degree_cap(
  system: &System<GoldilocksBlake3V6ZkConfig>,
  bytes: &[u8],
  max_log_degree: u8,
) -> Result<Proof<GoldilocksBlake3V6ZkConfig>, String> {
  check_compact_log_degree_cap(bytes, system.circuits.len(), max_log_degree)?;
  decode_v6_zk(system, bytes)
}

/// Fail-closed hiding Protocol `v6-zk` compact decoder enforcing the exact
/// per-preset 64.0-bit PQ QROM active trace log-degree cap derived from
/// `system.config` (`balanced <= 21`, `fast <= 23`, `compact <= 18`). Fails
/// closed if `system.config` does not match a proved 8-ary outer preset.
pub fn decode_v6_zk_qrom64(
  system: &System<GoldilocksBlake3V6ZkConfig>,
  bytes: &[u8],
) -> Result<Proof<GoldilocksBlake3V6ZkConfig>, String> {
  let fri = system.config.fri_parameters();
  let cap = outer_qrom64_max_log_degree_for_fri(
    true,
    system.config.log_blowup(),
    system.config.cap_height(),
    &fri,
  )
  .ok_or_else(|| {
    "compact codec: system FRI parameters do not match a proved 64.0b outer ZK preset"
      .to_string()
  })?;
  decode_v6_zk_with_log_degree_cap(system, bytes, cap)
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::params::OuterFriParams;
  use multi_stark::{
    expr::Expr,
    lookup::Lookup,
    p3_adapter::zk::ZK_RANDOMIZER_WIDTH,
    p3_field::PrimeCharacteristicRing,
    p3_matrix::dense::RowMajorMatrix,
    system::{CircuitInputs, System},
    types::FriBatching,
  };

  const PARAMS: OuterFriParams = OuterFriParams {
    log_blowup: 3,
    num_queries: 8,
    commit_proof_of_work_bits: 0,
    query_proof_of_work_bits: 0,
    // `multi-stark`'s CUDA backend requires `cap_height = 0`; keep `cap_height = 2`
    // on CPU builds to continue exercising multi-root cap round-trips.
    cap_height: if cfg!(feature = "cuda") { 0 } else { 2 },
    max_log_arity: 1,
    log_final_poly_len: 0,
  };

  /// A square check `x^2 = y` pulling the claim `[1, 0, x, y]`, and a circuit
  /// with a fixed table of `2^fixed_log` rows.
  fn circuits(fixed_log: usize) -> Vec<CircuitInputs<Val>> {
    let x = Expr::main(0);
    let y = Expr::main(1);
    let square = CircuitInputs {
      main_width: 3,
      constraints: vec![x.clone() * x.clone() - y.clone()],
      lookups: vec![Lookup::pull(
        Expr::main(2),
        vec![Expr::constant(Val::ONE), Expr::constant(Val::ZERO), x, y],
      )],
      ..Default::default()
    };
    let table = CircuitInputs {
      main_width: 1,
      preprocessed: Some(RowMajorMatrix::new(
        (0..1usize << fixed_log).map(Val::from_usize).collect(),
        1,
      )),
      constraints: vec![Expr::main(0) - Expr::preprocessed(0)],
      ..Default::default()
    };
    vec![square, table]
  }

  /// Stage-1 traces: the square circuit at `2^active_log` rows and the table
  /// circuit empty, hence inactive.
  fn traces(active_log: usize) -> Vec<RowMajorMatrix<Val>> {
    let mut square = Val::zero_vec(3 << active_log);
    square[0] = Val::from_u64(5);
    square[1] = Val::from_u64(25);
    square[2] = Val::ONE;
    vec![RowMajorMatrix::new(square, 3), RowMajorMatrix::new(vec![], 1)]
  }

  fn claim() -> Vec<Val> {
    vec![Val::ONE, Val::ZERO, Val::from_u64(5), Val::from_u64(25)]
  }

  fn prove_v6(
    active_log: usize,
    fixed_log: usize,
  ) -> (System<GoldilocksBlake3V6Config>, Proof<GoldilocksBlake3V6Config>) {
    let config = GoldilocksBlake3V6Config::with_device(
      PARAMS.commitment(),
      PARAMS.fri(),
      FriBatching::Tensor,
      None,
    );
    let (system, key) = System::new(config, circuits(fixed_log));
    let stage_1 = system.prove_stage_1_streaming(traces(active_log));
    let proof = system.prove_committed(&key, &[claim().as_slice()], stage_1);
    (system, proof)
  }

  /// A hiding proof with the active circuit at the minimum height and the
  /// inactive fixed table `fixed_extra` log rows taller than it.
  fn prove_v6_zk(
    fixed_extra: usize,
  ) -> (System<GoldilocksBlake3V6ZkConfig>, Proof<GoldilocksBlake3V6ZkConfig>)
  {
    let config = GoldilocksBlake3V6ZkConfig::with_options(
      PARAMS.commitment(),
      PARAMS.fri(),
      FriBatching::Tensor,
      ZK_RANDOMIZER_WIDTH,
      None,
    );
    let active_log = config.min_log_degree();
    let (system, key) = System::new(config, circuits(active_log + fixed_extra));
    let stage_1 = system.prove_stage_1_streaming(traces(active_log));
    let proof = system.prove_committed(&key, &[claim().as_slice()], stage_1);
    (system, proof)
  }

  fn assert_tall_inactive_fixed_error(err: &str) {
    assert!(
      err.contains("inactive circuit 1 has a fixed trace"),
      "unexpected error: {err}"
    );
  }

  /// An honest proof whose inactive fixed table is taller than every active
  /// trace verifies, and the compact codec refuses it with the explicit
  /// precondition error.
  #[test]
  fn tall_inactive_fixed_trace_is_rejected_explicitly() {
    let (system, proof) = prove_v6(3, 6);
    assert_eq!(proof.active, [true, false]);
    system.verify(&claim(), &proof).expect("v6 proof verifies");
    assert_tall_inactive_fixed_error(&encode_v6(&system, &proof).unwrap_err());

    let (system, proof) = prove_v6_zk(2);
    assert_eq!(proof.active, [true, false]);
    system.verify(&claim(), &proof).expect("v6-zk proof verifies");
    assert_tall_inactive_fixed_error(
      &encode_v6_zk(&system, &proof).unwrap_err(),
    );
  }

  /// An inactive fixed table no taller than the tallest active trace stays
  /// inside the layout: the encoding decodes to a verifying proof and
  /// re-encodes to the same bytes.
  #[test]
  fn inactive_fixed_trace_round_trips() {
    for fixed_log in [2, 3] {
      let (system, proof) = prove_v6(3, fixed_log);
      assert_eq!(proof.active, [true, false]);
      let bytes = encode_v6(&system, &proof).unwrap();
      let decoded = decode_v6(&system, &bytes).unwrap();
      system.verify(&claim(), &decoded).expect("decoded v6 proof verifies");
      assert_eq!(encode_v6(&system, &decoded).unwrap(), bytes);
    }

    let (system, proof) = prove_v6_zk(0);
    assert_eq!(proof.active, [true, false]);
    let bytes = encode_v6_zk(&system, &proof).unwrap();
    let decoded = decode_v6_zk(&system, &bytes).unwrap();
    system.verify(&claim(), &decoded).expect("decoded v6-zk proof verifies");
    assert_eq!(encode_v6_zk(&system, &decoded).unwrap(), bytes);
  }

  /// Lowering the active circuit's declared log degree below the inactive
  /// fixed table's height is refused by the decoder's precondition check.
  #[test]
  fn decoder_rejects_tampered_log_degree_below_inactive_fixed_trace() {
    let (system, proof) = prove_v6(3, 3);
    let mut bytes = encode_v6(&system, &proof).unwrap();
    // Version byte, one bitmap byte for two circuits, then `log_degrees`.
    assert_eq!(bytes[2], 3);
    bytes[2] = 2;
    let Err(err) = decode_v6(&system, &bytes) else {
      panic!("tampered log degree decoded");
    };
    assert_tall_inactive_fixed_error(&err);
  }

  /// Three circuits (so `num_circuits % 8 == 3`, exposing 5 unused active
  /// bitmap padding bits) with fast 128-bit `mla=3, lfp=8, qpow=16` parameters.
  fn test_circuits() -> Vec<CircuitInputs<Val>> {
    let one = Expr::constant(Val::ONE);
    let c0 = CircuitInputs {
      main_width: 3,
      constraints: vec![Expr::main(0) * Expr::main(0) - Expr::main(1)],
      lookups: vec![Lookup::pull(
        Expr::main(2),
        vec![
          one.clone(),
          Expr::constant(Val::ZERO),
          Expr::main(0),
          Expr::main(1),
        ],
      )],
      ..Default::default()
    };
    let c1 = CircuitInputs {
      main_width: 2,
      constraints: vec![Expr::main(0) - Expr::main(1)],
      lookups: vec![Lookup::push(
        Expr::constant(Val::ZERO),
        vec![
          one.clone(),
          Expr::constant(Val::ZERO),
          Expr::main(0),
          Expr::main(1),
        ],
      )],
      ..Default::default()
    };
    let c2 = CircuitInputs {
      main_width: 2,
      constraints: vec![Expr::main(0) - Expr::main(1)],
      lookups: vec![Lookup::push(
        Expr::constant(Val::ZERO),
        vec![one, Expr::constant(Val::ZERO), Expr::main(0), Expr::main(1)],
      )],
      ..Default::default()
    };
    vec![c0, c1, c2]
  }

  fn test_traces(rows: usize) -> Vec<RowMajorMatrix<Val>> {
    let mut t0 = Val::zero_vec(rows * 3);
    t0[0] = Val::from_u64(5);
    t0[1] = Val::from_u64(25);
    t0[2] = Val::ONE;
    let mut t1 = Val::zero_vec(rows * 2);
    t1[0] = Val::from_u64(7);
    t1[1] = Val::from_u64(7);
    let mut t2 = Val::zero_vec(rows * 2);
    t2[0] = Val::from_u64(9);
    t2[1] = Val::from_u64(9);
    vec![
      RowMajorMatrix::new(t0, 3),
      RowMajorMatrix::new(t1, 2),
      RowMajorMatrix::new(t2, 2),
    ]
  }

  fn test_params() -> OuterFriParams {
    OuterFriParams {
      log_blowup: 4,
      num_queries: 66,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 20,
      cap_height: 0,
      max_log_arity: 3,
      log_final_poly_len: 8,
    }
  }

  #[test]
  fn compact_codec_v6_and_v6_zk_negative_tamper_controls() {
    let params = test_params();
    let rows = 1usize << 11;
    let claim = vec![Val::ONE, Val::ZERO, Val::from_u64(5), Val::from_u64(25)];

    let (sys_v6, pk_v6) = System::new_without_preprocessed(
      GoldilocksBlake3V6Config::with_device(
        params.commitment(),
        params.fri(),
        FriBatching::Tensor,
        None,
      ),
      test_circuits(),
    );
    let stage1_v6 = sys_v6.prove_stage_1_streaming(test_traces(rows));
    let proof_v6 =
      sys_v6.prove_committed(&pk_v6, &[claim.as_slice()], stage1_v6);
    let bytes_v6 = encode_v6(&sys_v6, &proof_v6).unwrap();

    let (sys_zk, pk_zk) = System::new_without_preprocessed(
      GoldilocksBlake3V6ZkConfig::with_options(
        params.commitment(),
        params.fri(),
        FriBatching::Tensor,
        ZK_RANDOMIZER_WIDTH,
        None,
      ),
      test_circuits(),
    );
    let stage1_zk = sys_zk.prove_stage_1_streaming(test_traces(rows));
    let proof_zk =
      sys_zk.prove_committed(&pk_zk, &[claim.as_slice()], stage1_zk);
    let bytes_zk = encode_v6_zk(&sys_zk, &proof_zk).unwrap();

    // Baseline roundtrip verifies cleanly.
    sys_v6
      .verify(&claim, &decode_v6(&sys_v6, &bytes_v6).unwrap())
      .expect("v6 roundtrip");
    sys_zk
      .verify(&claim, &decode_v6_zk(&sys_zk, &bytes_zk).unwrap())
      .expect("v6-zk roundtrip");

    // 1. Empty, unsupported version, trailing byte, and structural truncations.
    fn expect_err<T>(res: Result<T, String>) -> String {
      match res {
        Ok(_) => panic!("expected decode error"),
        Err(e) => e,
      }
    }
    assert!(decode_v6(&sys_v6, &[]).is_err());
    assert!(decode_v6_zk(&sys_zk, &[]).is_err());

    for bad_ver in [0u8, 2, 0xff] {
      let mut b = bytes_v6.clone();
      b[0] = bad_ver;
      assert!(expect_err(decode_v6(&sys_v6, &b)).contains("version"));

      let mut b = bytes_zk.clone();
      b[0] = bad_ver;
      assert!(expect_err(decode_v6_zk(&sys_zk, &b)).contains("version"));
    }

    let mut ext_v6 = bytes_v6.clone();
    ext_v6.push(0);
    assert!(expect_err(decode_v6(&sys_v6, &ext_v6)).contains("trailing"));
    let mut ext_zk = bytes_zk.clone();
    ext_zk.push(0);
    assert!(expect_err(decode_v6_zk(&sys_zk, &ext_zk)).contains("trailing"));

    for cut in [
      1usize,
      2,
      5,
      32,
      128,
      bytes_v6.len() / 2,
      bytes_v6.len() - 32,
      bytes_v6.len() - 1,
    ] {
      assert!(decode_v6(&sys_v6, &bytes_v6[..cut]).is_err(), "v6 cut {cut}");
    }
    for cut in [
      1usize,
      2,
      5,
      32,
      128,
      bytes_zk.len() / 2,
      bytes_zk.len() - 32,
      bytes_zk.len() - 1,
    ] {
      assert!(decode_v6_zk(&sys_zk, &bytes_zk[..cut]).is_err(), "zk cut {cut}");
    }

    // 2. Non-canonical active bitmap padding bits (3 circuits => bits 3..7 unused)
    //    and all-zero active bitmap (no active circuits).
    for (label, is_zk) in [("v6", false), ("v6-zk", true)] {
      let mut bad_pad = if is_zk { bytes_zk.clone() } else { bytes_v6.clone() };
      bad_pad[1] |= 0x80; // unused top padding bit
      let err = if is_zk {
        expect_err(decode_v6_zk(&sys_zk, &bad_pad))
      } else {
        expect_err(decode_v6(&sys_v6, &bad_pad))
      };
      assert!(err.contains("padding"), "{label}: {err}");

      let mut zero_active =
        if is_zk { bytes_zk.clone() } else { bytes_v6.clone() };
      zero_active[1] = 0;
      let err = if is_zk {
        expect_err(decode_v6_zk(&sys_zk, &zero_active))
      } else {
        expect_err(decode_v6(&sys_v6, &zero_active))
      };
      assert!(err.contains("no active"), "{label}: {err}");
    }

    // 3. Non-canonical Goldilocks field element (>= Val::ORDER_U64) in
    //    intermediate_accumulators (immediately after version + 1B active + 3B log_degrees).
    let acc_off = 1 + 1 + 3;
    for (label, is_zk) in [("v6", false), ("v6-zk", true)] {
      for bad_word in [Val::ORDER_U64, u64::MAX] {
        let mut bad = if is_zk { bytes_zk.clone() } else { bytes_v6.clone() };
        bad[acc_off..acc_off + 8].copy_from_slice(&bad_word.to_le_bytes());
        let err = if is_zk {
          expect_err(decode_v6_zk(&sys_zk, &bad))
        } else {
          expect_err(decode_v6(&sys_v6, &bad))
        };
        assert!(err.contains("noncanonical"), "{label}: {err}");
      }
    }

    // 4. Invalid FRI log_arity (0 and > max_log_arity) & OOM DoS count guards.
    //    Header layout before num_rounds:
    //    1 (ver) + 1 (active) + 3 (log_deg) + 3*24 (acc) + 3*32 (caps) + OOD.
    let v6_layout = compute_layout(
      &sys_v6,
      sys_v6.config.cap_height(),
      sys_v6.config.fri_parameters(),
      &proof_v6.active,
      &proof_v6.log_degrees,
    )
    .unwrap();
    let v6_ood_bytes: usize = v6_layout
      .ood_shapes
      .iter()
      .flat_map(|r| r.iter())
      .map(|&(pts, w)| pts * w * 24)
      .sum();
    let v6_rounds_off = 1 + 1 + 3 + 3 * 24 + 3 * 32 + v6_ood_bytes;
    let v6_num_rounds = usize::from(bytes_v6[v6_rounds_off]);
    assert!(v6_num_rounds >= 1);
    for bad_arity in [0u8, 4u8] {
      let mut bad = bytes_v6.clone();
      bad[v6_rounds_off + 1] = bad_arity;
      assert!(
        expect_err(decode_v6(&sys_v6, &bad)).contains("log_arity"),
        "arity {bad_arity}"
      );
    }
    // Change first round arity from 3 to 1 (total reduction mismatch).
    {
      let mut bad = bytes_v6.clone();
      bad[v6_rounds_off + 1] = 1;
      assert!(decode_v6(&sys_v6, &bad).is_err());
    }

    // Excessive sibling hash count / excessive salt group count OOM guard.
    let mut cur = Cursor::new(&[0xff, 0xff, 0xff, 0x7f, 0, 0, 0, 0]);
    assert!(cur.read_pruned_hashes().unwrap_err().contains("exceeds"));
    let mut cur = Cursor::new(&[65, 0]); // groups = 65 > 64
    assert!(cur.read_hiding_multi().unwrap_err().contains("excessive"));
    let mut cur = Cursor::new(&[1, 0, 0xff, 0xff, 0xff, 0x7f]);
    assert!(cur.read_hiding_multi().unwrap_err().contains("exceeds"));

    // 5. Targeted component bit-flips across commitments, OOD, final_poly,
    //    query PoW witness, Merkle sibling hashes, and ZK salts must NEVER pass
    //    decode + verify!
    let v6_cap_off = 1 + 1 + 3 + 3 * 24;
    let v6_ood_off = v6_cap_off + 3 * 32;
    let v6_qpow_off = v6_rounds_off
      + 1
      + v6_num_rounds
      + v6_num_rounds * 32
      + v6_num_rounds * 8;
    let v6_final_off = v6_qpow_off + 8;
    for (name, off) in [
      ("stage1_cap", v6_cap_off),
      ("stage2_cap", v6_cap_off + 32),
      ("quotient_cap", v6_cap_off + 64),
      ("ood_eval", v6_ood_off),
      ("query_pow", v6_qpow_off),
      ("final_poly", v6_final_off),
      ("merkle_tail", bytes_v6.len() - 16),
    ] {
      let mut bad = bytes_v6.clone();
      bad[off] ^= 0x01;
      if let Ok(decoded) = decode_v6(&sys_v6, &bad) {
        assert!(
          sys_v6.verify(&claim, &decoded).is_err(),
          "v6 accepted mutated {name}"
        );
      }
    }

    let zk_cap_off = 1 + 1 + 3 + 3 * 24;
    let zk_ood_off = zk_cap_off + 3 * 32;
    for (name, off) in [
      ("zk_stage1_cap", zk_cap_off),
      ("zk_stage2_cap", zk_cap_off + 32),
      ("zk_quotient_cap", zk_cap_off + 64),
      ("zk_ood_eval", zk_ood_off),
      ("zk_mid_payload", bytes_zk.len() / 2),
      ("zk_tail_merkle_or_salt", bytes_zk.len() - 16),
    ] {
      let mut bad = bytes_zk.clone();
      bad[off] ^= 0x01;
      if let Ok(decoded) = decode_v6_zk(&sys_zk, &bad) {
        assert!(
          sys_zk.verify(&claim, &decoded).is_err(),
          "v6-zk accepted mutated {name}"
        );
      }
    }
  }

  #[test]
  fn compact_codec_v6_pinned_roundtrip_and_negative_controls() {
    use multi_stark::{batch::ShardInput, system::SystemWitness};

    let params = test_params();
    let rows = 1usize << 11;
    let claim = vec![Val::ONE, Val::ZERO, Val::from_u64(5), Val::from_u64(25)];

    let (sys, pk) = System::new_without_preprocessed(
      GoldilocksBlake3V6Config::with_device(
        params.commitment(),
        params.fri(),
        FriBatching::Tensor,
        None,
      )
      .with_stage_1_pinning(true),
      test_circuits(),
    );
    let witness = SystemWitness::from_stage_1(test_traces(rows), &sys);
    let batch = sys.prove_batch(
      &pk,
      vec![ShardInput { claims: vec![claim.clone()], witness }],
      vec![],
    );
    sys.verify_one_shard(&[claim.as_slice()], &batch).expect("pinned native");

    let wire = encode_v6_pinned(&sys, &batch).unwrap();
    let decoded =
      decode_v6_pinned(&sys, std::slice::from_ref(&claim), &wire).unwrap();
    assert_eq!(encode_v6_pinned(&sys, &decoded).unwrap(), wire);
    sys
      .verify_one_shard(&[claim.as_slice()], &decoded)
      .expect("pinned compact roundtrip");

    // Unpinned compact-v1 payload (lacking the ShardPins trailer) must fail.
    let unpinned_wire = encode_v6(&sys, &batch.proofs[0]).unwrap();
    assert!(
      decode_v6_pinned(&sys, std::slice::from_ref(&claim), &unpinned_wire)
        .is_err(),
      "decode_v6_pinned accepted unpinned compact-v1 payload"
    );

    // Trailing byte and truncated pinned trailer must fail.
    let mut ext = wire.clone();
    ext.push(0);
    assert!(
      decode_v6_pinned(&sys, std::slice::from_ref(&claim), &ext).is_err()
    );
    assert!(
      decode_v6_pinned(
        &sys,
        std::slice::from_ref(&claim),
        &wire[..wire.len() - 1]
      )
      .is_err()
    );
    assert!(
      decode_v6_pinned(
        &sys,
        std::slice::from_ref(&claim),
        &wire[..wire.len() - 24]
      )
      .is_err()
    );

    // Noncanonical Goldilocks word in the pinned trailer must fail decode.
    let mut noncanon_pin = wire.clone();
    let last_word = noncanon_pin.len() - 8;
    noncanon_pin[last_word..].copy_from_slice(&Val::ORDER_U64.to_le_bytes());
    let err =
      match decode_v6_pinned(&sys, std::slice::from_ref(&claim), &noncanon_pin)
      {
        Ok(_) => panic!("expected noncanonical error"),
        Err(e) => e,
      };
    assert!(err.contains("noncanonical"), "{err}");

    // 1-bit flip in the pinned trailer must fail verification.
    let mut bad_pin = wire.clone();
    let pin_off = bad_pin.len() - 16;
    bad_pin[pin_off] ^= 0x01;
    if let Ok(decoded_bad) =
      decode_v6_pinned(&sys, std::slice::from_ref(&claim), &bad_pin)
    {
      assert!(
        sys.verify_one_shard(&[claim.as_slice()], &decoded_bad).is_err(),
        "pinned v6 verifier accepted mutated ShardPins value"
      );
    }

    // Wrong claim supplied to decode_v6_pinned must fail verification.
    let mut wrong_claim = claim;
    wrong_claim[3] += Val::ONE;
    let decoded_wrong =
      decode_v6_pinned(&sys, &[wrong_claim.clone()], &wire).unwrap();
    assert!(
      sys.verify_one_shard(&[wrong_claim.as_slice()], &decoded_wrong).is_err()
    );
  }

  #[test]
  fn batch_log_degree_cap_qrom64_positive_and_negative_controls() {
    assert_eq!(QROM64_MAX_LOG_DEGREE, 23);

    // Positive controls: <= 23 passes and reports max active log_degree.
    assert_eq!(
      check_batch_log_degree_cap(&[0], QROM64_MAX_LOG_DEGREE).unwrap(),
      0
    );
    assert_eq!(
      check_batch_log_degree_cap(&[12, 16, 23], QROM64_MAX_LOG_DEGREE).unwrap(),
      23
    );
    assert_eq!(
      check_batch_log_degree_cap(&[23], QROM64_MAX_LOG_DEGREE).unwrap(),
      23
    );

    // Negative controls: empty and > 23 (24, 30, 255) fail closed.
    assert!(
      check_batch_log_degree_cap(&[], QROM64_MAX_LOG_DEGREE)
        .unwrap_err()
        .contains("no active")
    );
    for bad in [&[24u8][..], &[23, 24], &[16, 30, 12], &[255]] {
      let err =
        check_batch_log_degree_cap(bad, QROM64_MAX_LOG_DEGREE).unwrap_err();
      assert!(
        err.contains("exceeds max_log_degree cap 23"),
        "unexpected error for {bad:?}: {err}"
      );
    }
  }

  #[test]
  fn compact_log_degree_cap_qrom64_positive_and_negative_controls() {
    // Header-only parity vectors matching `Ix.Cert.MultiStark.BatchLogDeg23`:
    // 3 circuits, active bitmap 0x05 (circuits 0 and 2 active), 2 log_degree bytes.
    assert_eq!(
      check_compact_log_degree_cap_qrom64(&[1, 0x05, 16, 23], 3).unwrap(),
      23
    );
    assert_eq!(
      check_compact_log_degree_cap_qrom64(&[1, 0x05, 23, 23, 0xaa, 0xbb], 3)
        .unwrap(),
      23
    );
    let err_24 =
      check_compact_log_degree_cap_qrom64(&[1, 0x05, 23, 24], 3).unwrap_err();
    assert!(err_24.contains("log_degree 24 exceeds max_log_degree cap 23"));

    // Structural fail-closed header rejections.
    assert!(check_compact_log_degree_cap_qrom64(&[], 3).is_err());
    assert!(
      check_compact_log_degree_cap_qrom64(&[2, 0x05, 16, 23], 3)
        .unwrap_err()
        .contains("version")
    );
    assert!(
      check_compact_log_degree_cap_qrom64(&[1, 0x85, 16, 23], 3)
        .unwrap_err()
        .contains("padding")
    );
    assert!(
      check_compact_log_degree_cap_qrom64(&[1, 0x00], 3)
        .unwrap_err()
        .contains("no active")
    );
    assert!(
      check_compact_log_degree_cap_qrom64(&[1, 0x05, 16], 3)
        .unwrap_err()
        .contains("EOF")
    );

    // Real transparent v6 proof (active_log = 3 <= 23).
    let (sys_v6, proof_v6) = prove_v6(3, 3);
    let bytes_v6 = encode_v6(&sys_v6, &proof_v6).unwrap();
    assert_eq!(
      check_compact_log_degree_cap_qrom64(&bytes_v6, sys_v6.circuits.len())
        .unwrap(),
      3
    );
    let decoded_v6 =
      decode_v6_with_log_degree_cap(&sys_v6, &bytes_v6, QROM64_MAX_LOG_DEGREE)
        .unwrap();
    sys_v6.verify(&claim(), &decoded_v6).expect("capped v6 verifies");
    // Exact boundary cap == 3 passes, cap == 2 fails closed.
    assert!(decode_v6_with_log_degree_cap(&sys_v6, &bytes_v6, 3).is_ok());
    assert!(
      decode_v6_with_log_degree_cap(&sys_v6, &bytes_v6, 2)
        .err()
        .unwrap()
        .contains("exceeds max_log_degree cap 2")
    );
    // Tampering declared log_degree to 24 fails closed under QROM64 cap.
    let mut over_v6 = bytes_v6.clone();
    over_v6[2] = 24;
    assert!(
      decode_v6_with_log_degree_cap(&sys_v6, &over_v6, QROM64_MAX_LOG_DEGREE)
        .err()
        .unwrap()
        .contains("log_degree 24 exceeds max_log_degree cap 23")
    );

    // Real hiding v6-zk proof.
    let (sys_zk, proof_zk) = prove_v6_zk(0);
    let bytes_zk = encode_v6_zk(&sys_zk, &proof_zk).unwrap();
    let zk_log = proof_zk.log_degrees[0];
    assert!(zk_log <= QROM64_MAX_LOG_DEGREE);
    let decoded_zk = decode_v6_zk_with_log_degree_cap(
      &sys_zk,
      &bytes_zk,
      QROM64_MAX_LOG_DEGREE,
    )
    .unwrap();
    sys_zk.verify(&claim(), &decoded_zk).expect("capped v6-zk verifies");
    assert!(
      decode_v6_zk_with_log_degree_cap(&sys_zk, &bytes_zk, zk_log - 1).is_err()
    );
    let mut over_zk = bytes_zk.clone();
    over_zk[2] = 24;
    assert!(
      decode_v6_zk_with_log_degree_cap(
        &sys_zk,
        &over_zk,
        QROM64_MAX_LOG_DEGREE
      )
      .err()
      .unwrap()
      .contains("log_degree 24 exceeds max_log_degree cap 23")
    );

    // Real 1-shard pinned batch proof: check both compact decoder cap and BatchProof cap.
    use multi_stark::{batch::ShardInput, system::SystemWitness};
    let params = test_params();
    let rows = 1usize << 11;
    let c = vec![Val::ONE, Val::ZERO, Val::from_u64(5), Val::from_u64(25)];
    let (sys_pin, pk_pin) = System::new_without_preprocessed(
      GoldilocksBlake3V6Config::with_device(
        params.commitment(),
        params.fri(),
        FriBatching::Tensor,
        None,
      )
      .with_stage_1_pinning(true),
      test_circuits(),
    );
    let witness = SystemWitness::from_stage_1(test_traces(rows), &sys_pin);
    let mut batch = sys_pin.prove_batch(
      &pk_pin,
      vec![ShardInput { claims: vec![c.clone()], witness }],
      vec![],
    );
    assert_eq!(
      check_batch_proof_log_degree_cap(&batch, QROM64_MAX_LOG_DEGREE).unwrap(),
      11
    );
    let pin_wire = encode_v6_pinned(&sys_pin, &batch).unwrap();
    let decoded_pin = decode_v6_pinned_with_log_degree_cap(
      &sys_pin,
      std::slice::from_ref(&c),
      &pin_wire,
      QROM64_MAX_LOG_DEGREE,
    )
    .unwrap();
    sys_pin
      .verify_one_shard(&[c.as_slice()], &decoded_pin)
      .expect("capped pinned batch verifies");
    assert!(
      decode_v6_pinned_with_log_degree_cap(
        &sys_pin,
        std::slice::from_ref(&c),
        &pin_wire,
        10,
      )
      .is_err()
    );
    // Mutating a shard header log_degree to 24 fails closed.
    batch.preamble.headers[0].log_degrees[1] = 24;
    assert!(
      check_batch_proof_log_degree_cap(&batch, QROM64_MAX_LOG_DEGREE)
        .unwrap_err()
        .contains("log_degree 24 exceeds max_log_degree cap 23")
    );
  }

  #[test]
  fn outer_qrom64_per_preset_log_degree_caps_parity_and_boundaries() {
    let cases = [
      (false, "balanced", OuterFriParams::COMPACT_400KB_BALANCED, 22u8),
      (false, "fast", OuterFriParams::COMPACT_400KB_FAST, 24u8),
      (false, "compact", OuterFriParams::ULTRA_COMPACT_400KB_ZK, 19u8),
      (true, "balanced", OuterFriParams::COMPACT_400KB_BALANCED, 21u8),
      (true, "fast", OuterFriParams::COMPACT_400KB_FAST, 23u8),
      (true, "compact", OuterFriParams::ULTRA_COMPACT_400KB_ZK, 18u8),
    ];
    for (zk, profile, params, expected_cap) in cases {
      let fri = params.fri();
      assert_eq!(
        outer_qrom64_max_log_degree_for_fri(
          zk,
          params.log_blowup,
          params.cap_height,
          &fri
        ),
        Some(expected_cap),
        "fri cap mismatch for zk={zk} profile={profile}"
      );
      assert_eq!(
        outer_qrom64_max_log_degree_for_profile(zk, profile),
        Some(expected_cap),
        "profile cap mismatch for zk={zk} profile={profile}"
      );
      // Header boundary: cap passes, cap + 1 fails closed.
      assert_eq!(
        check_compact_log_degree_cap(&[1, 0x01, expected_cap], 1, expected_cap)
          .unwrap(),
        expected_cap
      );
      let err = check_compact_log_degree_cap(
        &[1, 0x01, expected_cap + 1],
        1,
        expected_cap,
      )
      .unwrap_err();
      assert!(
        err.contains(&format!(
          "log_degree {} exceeds max_log_degree cap {expected_cap}",
          expected_cap + 1
        )),
        "unexpected boundary error: {err}"
      );
    }

    // Regression check: uniform cap 23 exceeds balanced (22/21) and compact (19/18).
    assert!(check_compact_log_degree_cap(&[1, 0x01, 23], 1, 22).is_err());
    assert!(check_compact_log_degree_cap(&[1, 0x01, 23], 1, 21).is_err());
    assert!(check_compact_log_degree_cap(&[1, 0x01, 23], 1, 19).is_err());
    assert!(check_compact_log_degree_cap(&[1, 0x01, 23], 1, 18).is_err());

    // Unknown profiles / non-compact FRI params fail closed (None).
    assert_eq!(outer_qrom64_max_log_degree_for_profile(false, "unknown"), None);
    assert_eq!(
      outer_qrom64_max_log_degree_for_fri(
        false,
        PARAMS.log_blowup,
        PARAMS.cap_height,
        &PARAMS.fri()
      ),
      None
    );
    let (sys_v6, proof_v6) = prove_v6(3, 3);
    let bytes_v6 = encode_v6(&sys_v6, &proof_v6).unwrap();
    assert!(decode_v6_qrom64(&sys_v6, &bytes_v6).is_err());
    let (sys_zk, proof_zk) = prove_v6_zk(0);
    let bytes_zk = encode_v6_zk(&sys_zk, &proof_zk).unwrap();
    assert!(decode_v6_zk_qrom64(&sys_zk, &bytes_zk).is_err());
  }

  #[test]
  fn canonical_log_arities_and_non_canonical_schedule_rejected() {
    // Unit checks for canonical_log_arities.
    assert_eq!(canonical_log_arities(vec![], 10, 3).unwrap(), Vec::<u8>::new());
    assert_eq!(canonical_log_arities(vec![15], 12, 3).unwrap(), vec![3]);
    assert_eq!(canonical_log_arities(vec![17], 12, 3).unwrap(), vec![3, 2]);
    // Must stop at intermediate distinct height 15 before folding further.
    assert_eq!(
      canonical_log_arities(vec![14, 17, 15, 17], 12, 3).unwrap(),
      vec![2, 1, 2]
    );
    assert!(canonical_log_arities(vec![11], 12, 3).is_err());

    // Build real v6 and v6-zk proofs whose canonical schedule is a single step
    // of log_arity >= 2, then split that step into a non-canonical schedule
    // with the same total reduction and verify both encoder and decoder reject.
    let params = test_params();
    let rows = 1usize << 11;
    let claim = vec![Val::ONE, Val::ZERO, Val::from_u64(5), Val::from_u64(25)];

    let (sys_v6, pk_v6) = System::new_without_preprocessed(
      GoldilocksBlake3V6Config::with_device(
        params.commitment(),
        params.fri(),
        FriBatching::Tensor,
        None,
      ),
      test_circuits(),
    );
    let stage1_v6 = sys_v6.prove_stage_1_streaming(test_traces(rows));
    let proof_v6 =
      sys_v6.prove_committed(&pk_v6, &[claim.as_slice()], stage1_v6);
    let bytes_v6 = encode_v6(&sys_v6, &proof_v6).unwrap();

    // Encoder rejects non-canonical [2, 1] schedule where canonical is [3].
    let mut bad_v6 = proof_v6.clone();
    assert_eq!(bad_v6.opening_proof.commit_phase_openings.len(), 1);
    assert_eq!(bad_v6.opening_proof.commit_phase_openings[0].log_arity, 3);
    let mut s1 = bad_v6.opening_proof.commit_phase_openings[0].clone();
    s1.log_arity = 2;
    let mut s2 = bad_v6.opening_proof.commit_phase_openings[0].clone();
    s2.log_arity = 1;
    bad_v6.opening_proof.commit_phase_openings = vec![s1, s2];
    let extra_comm = bad_v6.opening_proof.commit_phase_commits[0].clone();
    bad_v6.opening_proof.commit_phase_commits.push(extra_comm);
    bad_v6.opening_proof.commit_pow_witnesses.push(Val::ZERO);
    let enc_err = encode_v6(&sys_v6, &bad_v6).unwrap_err();
    assert!(
      enc_err.contains("FRI log_arity schedule is not canonical"),
      "unexpected encode_v6 error: {enc_err}"
    );

    // Wire-level decoder rejects non-canonical [2, 1] schedule for v6.
    let mut hdr_v6 = Vec::new();
    encode_header_and_ood(
      &mut hdr_v6,
      &sys_v6,
      sys_v6.config.cap_height(),
      sys_v6.config.fri_parameters(),
      &proof_v6,
    )
    .unwrap();
    let rounds_off_v6 = hdr_v6.len();
    assert_eq!(bytes_v6[rounds_off_v6], 1);
    assert_eq!(bytes_v6[rounds_off_v6 + 1], 3);
    let mut tampered_v6 = Vec::with_capacity(bytes_v6.len() + 33);
    tampered_v6.extend_from_slice(&bytes_v6[..rounds_off_v6]);
    tampered_v6.push(2); // num_rounds = 2
    tampered_v6.extend_from_slice(&[2, 1]); // non-canonical schedule summing to 3
    tampered_v6.extend_from_slice(&[0u8; 32]); // extra commit cap root
    tampered_v6.extend_from_slice(&bytes_v6[rounds_off_v6 + 2..]);
    let dec_err = decode_v6(&sys_v6, &tampered_v6)
      .err()
      .expect("decode_v6 must reject non-canonical schedule");
    assert!(
      dec_err.contains("FRI log_arity schedule is not canonical"),
      "unexpected decode_v6 error: {dec_err}"
    );

    // Same for v6-zk: canonical schedule is [3, 1] (total reduction 4);
    // mutating to [2, 2] keeps num_rounds=2 and total reduction=4.
    let (sys_zk, pk_zk) = System::new_without_preprocessed(
      GoldilocksBlake3V6ZkConfig::with_options(
        params.commitment(),
        params.fri(),
        FriBatching::Tensor,
        ZK_RANDOMIZER_WIDTH,
        None,
      ),
      test_circuits(),
    );
    let stage1_zk = sys_zk.prove_stage_1_streaming(test_traces(rows));
    let proof_zk =
      sys_zk.prove_committed(&pk_zk, &[claim.as_slice()], stage1_zk);
    let bytes_zk = encode_v6_zk(&sys_zk, &proof_zk).unwrap();

    let mut bad_zk = proof_zk.clone();
    assert_eq!(bad_zk.opening_proof.commit_phase_openings.len(), 2);
    assert_eq!(bad_zk.opening_proof.commit_phase_openings[0].log_arity, 3);
    assert_eq!(bad_zk.opening_proof.commit_phase_openings[1].log_arity, 1);
    bad_zk.opening_proof.commit_phase_openings[0].log_arity = 2;
    bad_zk.opening_proof.commit_phase_openings[1].log_arity = 2;
    let enc_zk_err = encode_v6_zk(&sys_zk, &bad_zk).unwrap_err();
    assert!(
      enc_zk_err.contains("FRI log_arity schedule is not canonical"),
      "unexpected encode_v6_zk error: {enc_zk_err}"
    );

    let mut hdr_zk = Vec::new();
    encode_header_and_ood(
      &mut hdr_zk,
      &sys_zk,
      sys_zk.config.cap_height(),
      sys_zk.config.fri_parameters(),
      &proof_zk,
    )
    .unwrap();
    let rounds_off_zk = hdr_zk.len();
    assert_eq!(bytes_zk[rounds_off_zk], 2);
    assert_eq!(&bytes_zk[rounds_off_zk + 1..rounds_off_zk + 3], &[3, 1]);
    let mut tampered_zk = bytes_zk.clone();
    tampered_zk[rounds_off_zk + 1] = 2;
    tampered_zk[rounds_off_zk + 2] = 2;
    let dec_zk_err = decode_v6_zk(&sys_zk, &tampered_zk)
      .err()
      .expect("decode_v6_zk must reject non-canonical schedule");
    assert!(
      dec_zk_err.contains("FRI log_arity schedule is not canonical"),
      "unexpected decode_v6_zk error: {dec_zk_err}"
    );
  }

  /// Both `decode_v6` (shared with `decode_v6_pinned`) and `decode_v6_zk`
  /// accept the canonical greedy FRI `log_arity` schedule matching CertiFRI's
  /// `scheduleOfShape` and reject every non-canonical schedule with the same
  /// total log reduction (both same-length reorderings and longer splits).
  #[test]
  fn compact_codec_rejects_noncanonical_fri_log_arities() {
    const NONCANON_ERR: &str =
      "compact codec: FRI log_arity schedule is not canonical";

    // Direct unit vectors for `canonical_log_arities`.
    assert_eq!(canonical_log_arities(vec![9, 8], 2, 3).unwrap(), vec![1, 3, 3]);
    assert_eq!(
      canonical_log_arities(vec![8, 9, 9], 2, 3).unwrap(),
      vec![1, 3, 3]
    );
    assert_eq!(canonical_log_arities(vec![9], 2, 3).unwrap(), vec![3, 3, 1]);
    assert_eq!(
      canonical_log_arities(vec![9, 7, 5], 2, 3).unwrap(),
      vec![2, 2, 3]
    );
    assert_eq!(
      canonical_log_arities(vec![10, 9], 3, 3).unwrap(),
      vec![1, 3, 3]
    );
    assert_eq!(canonical_log_arities(vec![2], 2, 3).unwrap(), Vec::<u8>::new());
    assert_eq!(canonical_log_arities(vec![], 2, 3).unwrap(), Vec::<u8>::new());
    assert!(
      canonical_log_arities(vec![1], 2, 3)
        .unwrap_err()
        .contains("below FRI final height")
    );
    assert!(
      canonical_log_arities(vec![9], 2, 0)
        .unwrap_err()
        .contains("zero canonical FRI log_arity")
    );

    fn expect_err<T>(res: Result<T, String>, ctx: &str) -> String {
      match res {
        Ok(_) => panic!("expected decode error for {ctx}"),
        Err(e) => e,
      }
    }

    // Rewrite `num_rounds` and `log_arities` (and pad extra zero cap roots
    // when `new_arities.len() > old_len`, valid because `cap_height == 0` uses
    // one 32-byte root per commit-phase round) so decoding passes arity-bound
    // and total-reduction checks and reaches the canonicality check.
    fn rewrite_log_arities(
      bytes: &[u8],
      rounds_off: usize,
      expected_old: &[u8],
      new_arities: &[u8],
    ) -> Vec<u8> {
      let old_len = expected_old.len();
      assert_eq!(usize::from(bytes[rounds_off]), old_len);
      assert_eq!(
        &bytes[rounds_off + 1..rounds_off + 1 + old_len],
        expected_old
      );
      let commits_start = rounds_off + 1 + old_len;
      let commits_end = commits_start + old_len * 32;
      let mut out = Vec::with_capacity(bytes.len() + 64);
      out.extend_from_slice(&bytes[..rounds_off]);
      out.push(u8::try_from(new_arities.len()).unwrap());
      out.extend_from_slice(new_arities);
      if new_arities.len() <= old_len {
        out.extend_from_slice(
          &bytes[commits_start..commits_start + new_arities.len() * 32],
        );
      } else {
        out.extend_from_slice(&bytes[commits_start..commits_end]);
        out.resize(out.len() + (new_arities.len() - old_len) * 32, 0u8);
      }
      out.extend_from_slice(&bytes[commits_end..]);
      out
    }

    fn pair_traces(log0: usize, log1: usize) -> Vec<RowMajorMatrix<Val>> {
      let mut t0 = Val::zero_vec(3 << log0);
      t0[0] = Val::from_u64(5);
      t0[1] = Val::from_u64(25);
      t0[2] = Val::ONE;
      let mut t1 = Val::zero_vec(2 << log1);
      t1[0] = Val::from_u64(7);
      t1[1] = Val::from_u64(7);
      vec![RowMajorMatrix::new(t0, 3), RowMajorMatrix::new(t1, 2)]
    }

    let c = claim();
    let two_circuits = test_circuits()[..2].to_vec();

    // Transparent v6: `lb=3, mla=3, lfp=0, cap=0`.
    // - Heights `[7, 6]` -> LDE `[10, 9] -> 3` -> canonical `[1, 3, 3]`.
    // - Heights `[7, 7]` -> LDE `[10] -> 3` -> canonical `[3, 3, 1]`.
    let v6_params = OuterFriParams {
      log_blowup: 3,
      num_queries: 4,
      commit_proof_of_work_bits: 0,
      query_proof_of_work_bits: 0,
      cap_height: 0,
      max_log_arity: 3,
      log_final_poly_len: 0,
    };
    let (sys_v6, pk_v6) = System::new_without_preprocessed(
      GoldilocksBlake3V6Config::with_device(
        v6_params.commitment(),
        v6_params.fri(),
        FriBatching::Tensor,
        None,
      ),
      two_circuits.clone(),
    );
    let schedule_cases: [(usize, usize, &[u8], &[&[u8]]); 2] = [
      (1, 0, &[1, 3, 3], &[&[3, 3, 1], &[3, 1, 3], &[2, 2, 3], &[1, 1, 2, 3]]),
      (1, 1, &[3, 3, 1], &[&[1, 3, 3], &[3, 1, 3], &[2, 2, 3], &[3, 1, 1, 2]]),
    ];
    for (d0, d1, canonical, noncanon_list) in schedule_cases {
      let s1 = sys_v6.prove_stage_1_streaming(pair_traces(6 + d0, 6 + d1));
      let proof = sys_v6.prove_committed(&pk_v6, &[c.as_slice()], s1);
      let bytes = encode_v6(&sys_v6, &proof).unwrap();
      let decoded = decode_v6(&sys_v6, &bytes).unwrap();
      sys_v6.verify(&c, &decoded).expect("canonical v6 proof verifies");
      let mut hdr = Vec::new();
      encode_header_and_ood(
        &mut hdr,
        &sys_v6,
        sys_v6.config.cap_height(),
        sys_v6.config.fri_parameters(),
        &proof,
      )
      .unwrap();
      let rounds_off = hdr.len();
      for &bad_sched in noncanon_list {
        let tampered =
          rewrite_log_arities(&bytes, rounds_off, canonical, bad_sched);
        let err = expect_err(
          decode_v6(&sys_v6, &tampered),
          &format!("v6 {bad_sched:?} vs canonical {canonical:?}"),
        );
        assert_eq!(err, NONCANON_ERR);
      }
    }

    // Transparent v6 with a shorter inactive preprocessed table (`fixed_log=6`,
    // `active_log=7`) also forces `[1, 3, 3]` and rejects `[3, 3, 1]`.
    {
      let (sys_prep, pk_prep) = System::new(
        GoldilocksBlake3V6Config::with_device(
          v6_params.commitment(),
          v6_params.fri(),
          FriBatching::Tensor,
          None,
        ),
        circuits(6),
      );
      let s1 = sys_prep.prove_stage_1_streaming(traces(7));
      let proof = sys_prep.prove_committed(&pk_prep, &[c.as_slice()], s1);
      let bytes = encode_v6(&sys_prep, &proof).unwrap();
      let decoded = decode_v6(&sys_prep, &bytes).unwrap();
      sys_prep.verify(&c, &decoded).expect("canonical v6 prep proof verifies");
      let mut hdr = Vec::new();
      encode_header_and_ood(
        &mut hdr,
        &sys_prep,
        sys_prep.config.cap_height(),
        sys_prep.config.fri_parameters(),
        &proof,
      )
      .unwrap();
      let tampered =
        rewrite_log_arities(&bytes, hdr.len(), &[1, 3, 3], &[3, 3, 1]);
      assert_eq!(
        expect_err(decode_v6(&sys_prep, &tampered), "v6 prep [3, 3, 1]"),
        NONCANON_ERR
      );
    }

    // Hiding v6-zk (`zk_shift = 1`): pick `lo >= min_log_degree().max(6)`,
    // `hi = lo + 1`, and `lfp = hi - 6` so total log reduction is 7 and
    // `[hi, lo]` yields `[1, 3, 3]` while `[hi, hi]` yields `[3, 3, 1]`.
    let zk_probe = GoldilocksBlake3V6ZkConfig::with_options(
      v6_params.commitment(),
      v6_params.fri(),
      FriBatching::Tensor,
      ZK_RANDOMIZER_WIDTH,
      None,
    );
    let zk_lo = zk_probe.min_log_degree().max(6);
    let zk_params =
      OuterFriParams { log_final_poly_len: zk_lo + 1 - 6, ..v6_params };
    let (sys_zk, pk_zk) = System::new_without_preprocessed(
      GoldilocksBlake3V6ZkConfig::with_options(
        zk_params.commitment(),
        zk_params.fri(),
        FriBatching::Tensor,
        ZK_RANDOMIZER_WIDTH,
        None,
      ),
      two_circuits,
    );
    assert!(zk_lo >= sys_zk.config.min_log_degree());
    for (d0, d1, canonical, noncanon_list) in schedule_cases {
      let s1 =
        sys_zk.prove_stage_1_streaming(pair_traces(zk_lo + d0, zk_lo + d1));
      let proof = sys_zk.prove_committed(&pk_zk, &[c.as_slice()], s1);
      let bytes = encode_v6_zk(&sys_zk, &proof).unwrap();
      let decoded = decode_v6_zk(&sys_zk, &bytes).unwrap();
      sys_zk.verify(&c, &decoded).expect("canonical v6-zk proof verifies");
      let mut hdr = Vec::new();
      encode_header_and_ood(
        &mut hdr,
        &sys_zk,
        sys_zk.config.cap_height(),
        sys_zk.config.fri_parameters(),
        &proof,
      )
      .unwrap();
      let rounds_off = hdr.len();
      for &bad_sched in noncanon_list {
        let tampered =
          rewrite_log_arities(&bytes, rounds_off, canonical, bad_sched);
        let err = expect_err(
          decode_v6_zk(&sys_zk, &tampered),
          &format!("v6-zk {bad_sched:?} vs canonical {canonical:?}"),
        );
        assert_eq!(err, NONCANON_ERR);
      }
    }
  }
}
