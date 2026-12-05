//! Untrusted witness preparation for the fixed Protocol v6 (`F_p^3`) verifier.
//! Decompression and native arithmetic here supply hints only; all openings,
//! paths, challenges, and folds are independently constrained by the verifier
//! circuit.

use std::collections::{BTreeMap, BTreeSet};

use p3_challenger::{
  CanObserve, CanSampleBits, FieldChallenger, GrindingChallenger,
};
use p3_field::{
  BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField64, TwoAdicField,
};
use p3_util::reverse_bits_len;

use super::Blake3Domain;
use super::CubicValue;
use super::FixedPcsShape;
use super::FixedVerifierInputs;
use multi_stark::config::StarkGenericConfig;
use multi_stark::p3_adapter::challenger::DomainChallenger;
use multi_stark::p3_adapter::fri_batching::{
  FriBatching, tensor_num_challenges, tensor_weights,
};
use multi_stark::plonkish::Witness;
use multi_stark::prover::Proof;
use multi_stark::prover::observe_claims;
use multi_stark::prover::sample_lookup_challenges;
use multi_stark::system::{System, compute_vk_digest};
use multi_stark::types::{ExtVal3, GoldilocksBlake3V6Config, Val};

type Digest = [u8; 32];
type Path = Vec<Digest>;

#[derive(Clone)]
pub struct ExpandedPcsWitness {
  pub proof: Proof<GoldilocksBlake3V6Config>,
  pub claims: Vec<Vec<Val>>,
  pub challenges: [ExtVal3; 4],
  /// Native diagnostic values only; the circuit derives its own PCS
  /// challenges and indices, and `assign` does not assign these fields.
  pub pcs_col_challenges: Vec<ExtVal3>,
  pub pcs_open_challenges: Vec<ExtVal3>,
  pub fri_betas: Vec<ExtVal3>,
  pub query_indices: Vec<usize>,
  /// Query-major, then the four input batches.
  pub input_paths: Vec<[Path; 4]>,
  /// Query-major, then FRI round.
  pub fri_paths: Vec<Vec<Path>>,
  /// Under stage-1 pinning, claimed values at `z₀` (active circuit -> columns).
  pub pinned: Vec<Vec<ExtVal3>>,
}

fn validate(
  shape: &FixedPcsShape,
  proof: &Proof<GoldilocksBlake3V6Config>,
) -> Result<(), String> {
  let matrices = shape.widths[0].len();
  let rounds = shape.fri_rounds();
  let p = &proof.opening_proof;
  if proof.active != shape.active
    || proof.log_degrees != shape.log_degrees
    || proof.intermediate_accumulators.len() != matrices
    || p.commit_phase_commits.len() != rounds
    || p.commit_phase_openings.len() != rounds
    || p.commit_pow_witnesses.len() != rounds
    || p.final_poly.len() != shape.final_poly_len()
    || p.input_openings.len() != 4
    || proof.stage_1_opened_values.len() != matrices
    || proof.stage_2_opened_values.len() != matrices
    || proof.quotient_opened_values.len() != matrices
    || proof.preprocessed_opened_values.as_ref().map(Vec::len)
      != Some(shape.preprocessed.len())
  {
    return Err("proof does not match fixed verifier shape".into());
  }
  for root in [
    &proof.commitments.stage_1_trace,
    &proof.commitments.stage_2_trace,
    &proof.commitments.quotient_chunks,
  ]
  .into_iter()
  .chain(&p.commit_phase_commits)
  {
    if root.roots().len() != 1 {
      return Err("cap height must be zero".into());
    }
  }
  for batch in 0..4 {
    let openings = &p.input_openings[batch].opened_values;
    if openings.len() != shape.queries {
      return Err("query count mismatch".into());
    }
    for query in openings {
      if query.len() != shape.widths[batch].len()
        || query
          .iter()
          .zip(&shape.widths[batch])
          .any(|(row, &width)| row.len() != width)
      {
        return Err("input row shape mismatch".into());
      }
    }
    for matrix in 0..shape.widths[batch].len() {
      let rows =
        native_rows(proof, batch, matrix).ok_or("OOD matrix shape mismatch")?;
      if rows.len() != if batch == 2 { 1 } else { 2 }
        || rows.iter().any(|row| row.len() != shape.widths[batch][matrix])
      {
        return Err("OOD row shape mismatch".into());
      }
    }
  }
  for (opening, &expected_log_arity) in
    p.commit_phase_openings.iter().zip(&shape.fri_log_arities)
  {
    let expected_siblings = (1usize << expected_log_arity) - 1;
    if usize::from(opening.log_arity) != expected_log_arity
      || opening.sibling_values.len() != shape.queries
      || opening.sibling_values.iter().any(|row| row.len() != expected_siblings)
    {
      return Err("FRI opening shape mismatch".into());
    }
  }
  Ok(())
}

fn native_rows(
  proof: &Proof<GoldilocksBlake3V6Config>,
  batch: usize,
  matrix: usize,
) -> Option<&[Vec<ExtVal3>]> {
  let matrices = match batch {
    0 => &proof.stage_1_opened_values,
    1 => &proof.stage_2_opened_values,
    2 => &proof.quotient_opened_values,
    3 => proof.preprocessed_opened_values.as_ref()?,
    _ => return None,
  };
  matrices.get(matrix).map(Vec::as_slice)
}

fn native_rows_pinned<'a>(
  proof: &'a Proof<GoldilocksBlake3V6Config>,
  shape: &FixedPcsShape,
  pinned: Option<&'a [Vec<ExtVal3>]>,
  batch: usize,
  matrix: usize,
) -> Option<Vec<&'a [ExtVal3]>> {
  let mut rows: Vec<&'a [ExtVal3]> =
    native_rows(proof, batch, matrix)?.iter().map(Vec::as_slice).collect();
  if let Some(pins) = pinned {
    match batch {
      0 => {
        let pin_row = pins.get(matrix)?;
        let main_w = *shape.widths[0].get(matrix)?;
        let fixed_w = pin_row.len().checked_sub(main_w)?;
        rows.push(&pin_row[fixed_w..]);
      },
      3 => {
        let active_pos = *shape.preprocessed.get(matrix)?;
        let pin_row = pins.get(active_pos)?;
        let fixed_w = *shape.widths[3].get(matrix)?;
        if pin_row.len() < fixed_w {
          return None;
        }
        rows.push(&pin_row[..fixed_w]);
      },
      _ => {},
    }
  }
  Some(rows)
}

fn hash_fields(values: impl IntoIterator<Item = Val>) -> Digest {
  let bytes: Vec<u8> = values
    .into_iter()
    .flat_map(|v| v.as_canonical_u64().to_le_bytes())
    .collect();
  Blake3Domain::MerkleLeaf.hash_bytes(&bytes)
}

fn fold_fri_group_native(
  mut cur: Vec<ExtVal3>,
  cur_log_height: usize,
  log_arity: usize,
  group_index: usize,
  beta: ExtVal3,
) -> ExtVal3 {
  let log_folded_height = cur_log_height - log_arity;
  let rev_group = if log_folded_height == 0 {
    0u64
  } else {
    u64::try_from(reverse_bits_len(group_index, log_folded_height)).unwrap()
  };
  let mut inv_s_pow =
    Val::two_adic_generator(cur_log_height).inverse().exp_u64(rev_group);
  let mut beta_step = beta;
  let half_val = Val::ONE.halve();
  for step in 0..log_arity {
    let rem = log_arity - step;
    let half = 1usize << (rem - 1);
    let omega_inv = Val::two_adic_generator(rem).inverse();
    let beta_scaled = beta_step * inv_s_pow;
    let mut next = Vec::with_capacity(half);
    for j in 0..half {
      let lo = cur[2 * j];
      let hi = cur[2 * j + 1];
      let twiddle = if rem == 1 {
        half_val
      } else {
        omega_inv.exp_u64(u64::try_from(reverse_bits_len(j, rem - 1)).unwrap())
          * half_val
      };
      next.push((lo + hi).halve() + (lo - hi) * (beta_scaled * twiddle));
    }
    cur = next;
    if step + 1 < log_arity {
      inv_s_pow = inv_s_pow.square();
      beta_step = beta_step.square();
    }
  }
  cur[0]
}

fn compress_pair(left: Digest, right: Digest) -> Digest {
  let mut block = [0u8; 64];
  block[..32].copy_from_slice(&left);
  block[32..].copy_from_slice(&right);
  Blake3Domain::MerkleCompress.hash_bytes(&block)
}

/// Expand the native binary frontier wire order. Shared children are
/// recomputed from queried leaves; every resulting full path is later
/// checked in-circuit. No serialized proof identity is claimed.
fn expand_paths(
  indices: &[usize],
  leaves: &[Digest],
  log_height: usize,
  supplied: &[Digest],
  injections: &BTreeMap<usize, Vec<Digest>>,
) -> Result<Vec<Path>, String> {
  let mut current = BTreeMap::new();
  for (&index, &leaf) in indices.iter().zip(leaves) {
    if index >= 1 << log_height {
      return Err("query index out of range".into());
    }
    if let Some(previous) = current.insert(index, leaf)
      && previous != leaf
    {
      return Err("inconsistent duplicate query".into());
    }
  }
  let mut levels = Vec::with_capacity(log_height);
  let mut cursor = 0;
  for level in 0..log_height {
    let parents: BTreeSet<_> = current.keys().map(|i| i >> 1).collect();
    let mut next = BTreeMap::new();
    for parent in parents {
      for child in [2 * parent, 2 * parent + 1] {
        if let std::collections::btree_map::Entry::Vacant(entry) =
          current.entry(child)
        {
          entry
            .insert(*supplied.get(cursor).ok_or("truncated Merkle frontier")?);
          cursor += 1;
        }
      }
      let left = current[&(2 * parent)];
      let right = current[&(2 * parent + 1)];
      next.insert(parent, compress_pair(left, right));
    }
    if let Some(rows) = injections.get(&(log_height - level - 1)) {
      let mut seen = BTreeMap::new();
      for (&index, &row) in indices.iter().zip(rows) {
        let parent = index >> (level + 1);
        if let Some(previous) = seen.insert(parent, row) {
          if previous != row {
            return Err("inconsistent injected row for shared query".into());
          }
        } else {
          let digest = next.get_mut(&parent).unwrap();
          *digest = compress_pair(*digest, row);
        }
      }
    }
    levels.push(current);
    current = next;
  }
  if cursor != supplied.len() {
    return Err("extra Merkle frontier digests".into());
  }
  Ok(
    indices
      .iter()
      .map(|index| {
        levels
          .iter()
          .enumerate()
          .map(|(level, nodes)| nodes[&((index >> level) ^ 1)])
          .collect()
      })
      .collect(),
  )
}

/// Normalize an existing native proof without trusting native acceptance.
/// Invalid algebra/Merkle data may still produce an assignment; the circuit
/// must reject it. Malformed dimensions/frontiers return an error here.
pub fn expand_pcs_witness(
  system: &System<GoldilocksBlake3V6Config>,
  shape: &FixedPcsShape,
  proof: &Proof<GoldilocksBlake3V6Config>,
  claims: &[&[Val]],
) -> Result<ExpandedPcsWitness, String> {
  if system.config.fri_batching() != FriBatching::Tensor {
    return Err("Protocol v6 verifier requires FriBatching::Tensor".into());
  }
  if system.vk_digest != compute_vk_digest::<Val, ExtVal3>(&system.circuits) {
    return Err("system vk_digest mismatch".into());
  }
  system
    .verify_shape(proof)
    .map_err(|e| format!("invalid native proof shape: {e:?}"))?;
  validate(shape, proof)?;
  let mut challenger = system.config.initialise_challenger();
  system.observe_shape(&mut challenger);
  for &active in &proof.active {
    challenger.observe(Val::from_bool(active));
  }
  if let Some(root) = &system.preprocessed_commit {
    challenger.observe(root.clone());
  }
  challenger.observe(proof.commitments.stage_1_trace.clone());
  for &height in &proof.log_degrees {
    challenger.observe(Val::from_u8(height));
  }
  observe_claims::<GoldilocksBlake3V6Config>(&mut challenger, claims);
  if system.config.stage_1_pinning() {
    return Err(
      "ordinary witness expansion does not support stage-1 pinning".into(),
    );
  }
  let (beta, gamma) =
    sample_lookup_challenges::<GoldilocksBlake3V6Config>(&mut challenger);
  expand_after_lookup(system, shape, proof, claims, challenger, beta, gamma, None)
}

/// Shared untrusted PCS normalization after the caller replays its protocol's
/// lookup transcript. Both single-proof and batch transcripts use this path.
#[allow(clippy::too_many_arguments)]
pub(super) fn expand_after_lookup(
  system: &System<GoldilocksBlake3V6Config>,
  shape: &FixedPcsShape,
  proof: &Proof<GoldilocksBlake3V6Config>,
  claims: &[&[Val]],
  mut challenger: DomainChallenger<ExtVal3>,
  beta: ExtVal3,
  gamma: ExtVal3,
  pin: Option<(ExtVal3, &[Vec<ExtVal3>])>,
) -> Result<ExpandedPcsWitness, String> {
  if system.config.fri_batching() != FriBatching::Tensor {
    return Err("Protocol v6 verifier requires FriBatching::Tensor".into());
  }
  if system.vk_digest != compute_vk_digest::<Val, ExtVal3>(&system.circuits) {
    return Err("system vk_digest mismatch".into());
  }
  if pin.is_some() != shape.stage_1_pinning {
    return Err("stage-1 pinning presence mismatch".into());
  }
  if let Some((_, pin_rows)) = pin {
    let active_indices: Vec<usize> = shape
      .active
      .iter()
      .enumerate()
      .filter_map(|(ci, &a)| a.then_some(ci))
      .collect();
    if pin_rows.len() != active_indices.len()
      || active_indices
        .iter()
        .zip(pin_rows)
        .any(|(&ci, row)| row.len() != system.pinned_width(ci))
    {
      return Err("pinned values shape mismatch".into());
    }
  }
  system
    .verify_shape(proof)
    .map_err(|e| format!("invalid proof shape: {e:?}"))?;
  validate(shape, proof)?;
  let pinned_rows = pin.map(|(_, rows)| rows);
  challenger.observe(proof.commitments.stage_2_trace.clone());
  for &acc in &proof.intermediate_accumulators {
    challenger.observe_algebra_element(acc);
  }
  let alpha = challenger.sample_algebra_element();
  challenger.observe(proof.commitments.quotient_chunks.clone());
  let zeta: ExtVal3 = challenger.sample_algebra_element();
  for batch in 0..4 {
    for matrix in 0..shape.widths[batch].len() {
      for row in native_rows_pinned(proof, shape, pinned_rows, batch, matrix)
        .ok_or("pinned OOD row shape mismatch")?
      {
        challenger.observe_algebra_slice(row);
      }
    }
  }
  let (max_width, max_openings_per_height) = shape.tensor_dimensions();
  let k_col = tensor_num_challenges(max_width);
  let pcs_col_challenges: Vec<ExtVal3> =
    (0..k_col).map(|_| challenger.sample_algebra_element()).collect();
  let k_open = tensor_num_challenges(max_openings_per_height);
  let pcs_open_challenges: Vec<ExtVal3> =
    (0..k_open).map(|_| challenger.sample_algebra_element()).collect();
  let col_weights = tensor_weights(&pcs_col_challenges, max_width);
  let open_weights =
    tensor_weights(&pcs_open_challenges, max_openings_per_height);

  let p = &proof.opening_proof;
  let fri_betas: Vec<ExtVal3> = p
    .commit_phase_commits
    .iter()
    .zip(&p.commit_pow_witnesses)
    .map(|(root, &pow)| {
      challenger.observe(root.clone());
      // Ignore acceptance here: these computations are untrusted hints.
      let _ = challenger.check_witness(
        system.config.fri_parameters().commit_proof_of_work_bits,
        pow,
      );
      challenger.sample_algebra_element()
    })
    .collect();
  challenger.observe_algebra_slice(&p.final_poly);
  for &log_arity in &shape.fri_log_arities {
    challenger.observe(Val::from_usize(log_arity));
  }
  let _ = challenger.check_witness(
    system.config.fri_parameters().query_proof_of_work_bits,
    p.query_pow_witness,
  );
  let query_indices: Vec<_> =
    (0..shape.queries).map(|_| challenger.sample_bits(shape.log_lde)).collect();
  let mut input_paths: Vec<[Path; 4]> =
    (0..shape.queries).map(|_| std::array::from_fn(|_| vec![])).collect();
  for (batch, opening) in p.input_openings.iter().enumerate() {
    let mut hashes: BTreeMap<usize, Vec<Digest>> = BTreeMap::new();
    for matrices in &opening.opened_values {
      let mut rows: BTreeMap<usize, Vec<Val>> = BTreeMap::new();
      for (&height, row) in shape.heights[batch].iter().zip(matrices) {
        rows.entry(height).or_default().extend(row);
      }
      for (height, row) in rows {
        hashes.entry(height).or_default().push(hash_fields(row));
      }
    }
    let (height, leaves) = hashes.pop_last().unwrap();
    let indices: Vec<_> =
      query_indices.iter().map(|i| i >> (shape.log_lde - height)).collect();
    let paths = expand_paths(
      &indices,
      &leaves,
      height,
      &opening.opening_proof.sibling_hashes,
      &hashes,
    )?;
    for (query, path) in paths.into_iter().enumerate() {
      input_paths[query][batch] = path;
    }
  }
  let rounds = shape.fri_rounds();
  let mut fri_paths: Vec<Vec<Path>> = vec![vec![vec![]; rounds]; shape.queries];
  let mut folded = Vec::new();
  let mut reductions = Vec::new();
  for (query, &index) in query_indices.iter().enumerate() {
    let mut reduced_by_height: BTreeMap<usize, (usize, ExtVal3)> =
      BTreeMap::new();
    for batch in 0..4 {
      for (matrix, row) in
        p.input_openings[batch].opened_values[query].iter().enumerate()
      {
        let height = shape.heights[batch][matrix];
        let x = Val::GENERATOR
          * Val::two_adic_generator(height).exp_u64(
            u64::try_from(reverse_bits_len(
              index >> (shape.log_lde - height),
              height,
            ))
            .unwrap(),
          );
        let next =
          zeta * Val::two_adic_generator(height - system.config.log_blowup());
        let mut points = vec![zeta, next];
        if let Some((z0, _)) = pin {
          points.push(z0);
        }
        let denominators: Vec<_> = points
          .into_iter()
          .map(|z| {
            (z - x).try_inverse().ok_or("opening point equals query point")
          })
          .collect::<Result<_, _>>()?;
        let (opening_idx, reduced) =
          reduced_by_height.entry(height).or_insert((0usize, ExtVal3::ZERO));
        for (point, opened) in
          native_rows_pinned(proof, shape, pinned_rows, batch, matrix)
            .ok_or("pinned OOD row shape mismatch")?
            .into_iter()
            .enumerate()
        {
          let mut col_acc = ExtVal3::ZERO;
          for ((&w_col, &at_x), &at_z) in
            col_weights.iter().zip(row.iter()).zip(opened.iter())
          {
            col_acc += w_col * (at_z - at_x);
          }
          let w_open = open_weights[*opening_idx];
          *opening_idx += 1;
          *reduced += w_open * col_acc * denominators[point];
        }
      }
    }
    folded.push(reduced_by_height[&shape.log_lde].1);
    reductions.push(reduced_by_height);
  }
  let mut bit_offset = 0usize;
  let mut cur_log_height = shape.log_lde;
  for (round, (&beta, &log_arity)) in
    fri_betas.iter().zip(&shape.fri_log_arities).enumerate()
  {
    let arity = 1usize << log_arity;
    let log_folded_height = cur_log_height - log_arity;
    let next_bit_offset = bit_offset + log_arity;
    let indices: Vec<_> =
      query_indices.iter().map(|i| i >> next_bit_offset).collect();
    let mut leaves = Vec::with_capacity(shape.queries);
    let beta_inject = beta.exp_power_of_2(log_arity);
    for query in 0..shape.queries {
      let index_in_group = (query_indices[query] >> bit_offset) & (arity - 1);
      let siblings = &p.commit_phase_openings[round].sibling_values[query];
      let mut evals = vec![ExtVal3::ZERO; arity];
      evals[index_in_group] = folded[query];
      let mut sib_idx = 0usize;
      for (j, slot) in evals.iter_mut().enumerate() {
        if j != index_in_group {
          *slot = siblings[sib_idx];
          sib_idx += 1;
        }
      }
      leaves.push(hash_fields(
        evals
          .iter()
          .flat_map(
            <ExtVal3 as BasedVectorSpace<Val>>::as_basis_coefficients_slice,
          )
          .copied(),
      ));
      folded[query] = fold_fri_group_native(
        evals,
        cur_log_height,
        log_arity,
        indices[query],
        beta,
      );
      if let Some((_, reduced)) = reductions[query].get(&log_folded_height) {
        folded[query] += beta_inject * *reduced;
      }
    }
    let paths = expand_paths(
      &indices,
      &leaves,
      log_folded_height,
      &p.commit_phase_openings[round].opening_proof.sibling_hashes,
      &BTreeMap::new(),
    )?;
    for (query, path) in paths.into_iter().enumerate() {
      fri_paths[query][round] = path;
    }
    bit_offset = next_bit_offset;
    cur_log_height = log_folded_height;
  }
  Ok(ExpandedPcsWitness {
    proof: proof.clone(),
    claims: claims.iter().map(|c| c.to_vec()).collect(),
    challenges: [beta, gamma, alpha, zeta],
    pcs_col_challenges,
    pcs_open_challenges,
    fri_betas,
    query_indices,
    input_paths,
    fri_paths,
    pinned: pinned_rows.map(|rows| rows.to_vec()).unwrap_or_default(),
  })
}

impl ExpandedPcsWitness {
  pub fn assign(
    &self,
    witness: &mut Witness<'_, Val>,
    inputs: &FixedVerifierInputs,
  ) -> Result<(), String> {
    self.assign_inner(witness, inputs, true)
  }

  /// Assign only proof wires. Caller-owned/derived claim wires must be
  /// supplied by the enclosing statement gadget, not by the adapter.
  pub fn assign_proof(
    &self,
    witness: &mut Witness<'_, Val>,
    inputs: &FixedVerifierInputs,
  ) -> Result<(), String> {
    self.assign_inner(witness, inputs, false)
  }

  fn assign_inner(
    &self,
    witness: &mut Witness<'_, Val>,
    inputs: &FixedVerifierInputs,
    assign_claims: bool,
  ) -> Result<(), String> {
    validate(&inputs.shape, &self.proof)?;
    let mut set =
      |wire, value| witness.set(wire, value).map_err(|e| e.to_string());
    fn extension(
      set: &mut impl FnMut(multi_stark::plonkish::Value, Val) -> Result<(), String>,
      wire: CubicValue,
      value: ExtVal3,
    ) -> Result<(), String> {
      for (wire, &value) in wire.0.into_iter().zip(
        <ExtVal3 as BasedVectorSpace<Val>>::as_basis_coefficients_slice(&value),
      ) {
        set(wire, value)?;
      }
      Ok(())
    }
    fn digest(
      set: &mut impl FnMut(multi_stark::plonkish::Value, Val) -> Result<(), String>,
      wires: &super::pcs::Digest,
      values: Digest,
    ) -> Result<(), String> {
      for (wire, value) in wires.iter().zip(values) {
        set(wire.value(), Val::from_u8(value))?;
      }
      Ok(())
    }
    if inputs.algebra.claims.len() != self.claims.len() {
      return Err("claim count mismatch".into());
    }
    for (wires, claim) in inputs.algebra.claims.iter().zip(&self.claims) {
      if wires.len() != claim.len() {
        return Err("claim length mismatch".into());
      }
      if assign_claims {
        for (&wire, &value) in wires.iter().zip(claim) {
          set(wire, value)?;
        }
      }
    }
    let c = inputs.algebra.challenges;
    for (wire, value) in
      [c.beta, c.gamma, c.alpha, c.zeta].into_iter().zip(self.challenges)
    {
      extension(&mut set, wire, value)?;
    }
    for (matrix, o) in inputs.algebra.openings.iter().enumerate() {
      for (batch, wires) in [
        o.main.as_slice(),
        o.stage2.as_slice(),
        std::slice::from_ref(&o.quotient),
        o.preprocessed.as_slice(),
      ]
      .into_iter()
      .enumerate()
      {
        let matrix = if batch == 3 {
          match inputs.shape.preprocessed.iter().position(|&i| i == matrix) {
            Some(slot) => slot,
            None => continue,
          }
        } else {
          matrix
        };
        for (wires, values) in
          wires.iter().zip(native_rows(&self.proof, batch, matrix).unwrap())
        {
          for (&wire, &value) in wires.iter().zip(values) {
            extension(&mut set, wire, value)?;
          }
        }
      }
      extension(
        &mut set,
        o.accumulator,
        self.proof.intermediate_accumulators[matrix],
      )?;
    }
    if inputs.pinned.len() != self.pinned.len() {
      return Err("pinned circuit count mismatch".into());
    }
    for (wires, values) in inputs.pinned.iter().zip(&self.pinned) {
      if wires.len() != values.len() {
        return Err("pinned column count mismatch".into());
      }
      for (&wire, &value) in wires.iter().zip(values) {
        extension(&mut set, wire, value)?;
      }
    }
    for (wires, root) in [
      (&inputs.commitments.stage1, &self.proof.commitments.stage_1_trace),
      (&inputs.commitments.stage2, &self.proof.commitments.stage_2_trace),
      (&inputs.commitments.quotient, &self.proof.commitments.quotient_chunks),
    ] {
      digest(&mut set, wires, root.roots()[0])?;
    }
    let p = &self.proof.opening_proof;
    for (&wire, &value) in
      inputs.pcs.commit_pow.iter().zip(&p.commit_pow_witnesses)
    {
      set(wire, value)?;
    }
    set(inputs.pcs.query_pow, p.query_pow_witness)?;
    for (wires, root) in inputs.pcs.roots.iter().zip(&p.commit_phase_commits) {
      digest(&mut set, wires, root.roots()[0])?;
    }
    if inputs.pcs.final_poly.len() != p.final_poly.len() {
      return Err("final polynomial length mismatch".into());
    }
    for (&wire, &value) in inputs.pcs.final_poly.iter().zip(&p.final_poly) {
      extension(&mut set, wire, value)?;
    }
    if self.input_paths.len() != inputs.shape.queries
      || self.fri_paths.len() != inputs.shape.queries
    {
      return Err("path query count mismatch".into());
    }
    for (offset, wires) in inputs.pcs.queries.iter().enumerate() {
      let query = inputs.pcs.query_start + offset;
      for batch in 0..4 {
        for (wires, values) in wires.input_rows[batch]
          .iter()
          .zip(&p.input_openings[batch].opened_values[query])
        {
          for (&wire, &value) in wires.iter().zip(values) {
            set(wire, value)?;
          }
        }
        if self.input_paths[query][batch].len()
          != wires.input_paths[batch].len()
        {
          return Err("input path length mismatch".into());
        }
        for (wires, &value) in
          wires.input_paths[batch].iter().zip(&self.input_paths[query][batch])
        {
          digest(&mut set, wires, value)?;
        }
      }
      if self.fri_paths[query].len() != wires.fri_paths.len() {
        return Err("FRI path round count mismatch".into());
      }
      for round in 0..wires.fri_siblings.len() {
        let siblings = &p.commit_phase_openings[round].sibling_values[query];
        if wires.fri_siblings[round].len() != siblings.len() {
          return Err("FRI sibling count mismatch".into());
        }
        for (&wire, &value) in wires.fri_siblings[round].iter().zip(siblings) {
          extension(&mut set, wire, value)?;
        }
        if self.fri_paths[query][round].len() != wires.fri_paths[round].len() {
          return Err("FRI path length mismatch".into());
        }
        for (wires, &value) in
          wires.fri_paths[round].iter().zip(&self.fri_paths[query][round])
        {
          digest(&mut set, wires, value)?;
        }
      }
    }
    Ok(())
  }
}
