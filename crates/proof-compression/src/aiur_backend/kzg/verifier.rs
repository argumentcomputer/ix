//! Authenticated, portable verification data for compiler-generated KZG proofs.
//! Proving powers and fixed matrices are excluded. Circuit activation and trace
//! heights remain proof data subject to the same bounds as in-process checking.

use super::{AiurCurve, AiurField, Backend, Proof, check_shape};
use crate::kzg::{
  CurveScalar, KzgCommitment, KzgConfig, KzgCurve, TranscriptKind,
  VerifierParams,
};
use multi_stark::{
  config::ProofConfig,
  expr::Source,
  graph::{MAX_TRACE_LOG, Node},
  lookup::{MAX_LOOKUP_GROUP, logup_constraint_count, stage2_width},
  system::{Circuit, System},
  traits::{Field, TwoAdicField},
};
use serde::{Deserialize, Serialize, de::DeserializeOwned};

const KEY_MAGIC: &[u8; 8] = b"IXAUBK02";
const PROOF_MAGIC: &[u8; 8] = b"IXAUBP01";
const MAX_BYTES: usize = 64 << 20;

#[derive(Serialize, Deserialize)]
#[serde(bound(
  serialize = "Circuits: Serialize, KzgCommitment<C>: Serialize",
  deserialize = "Circuits: Deserialize<'de>, KzgCommitment<C>: Deserialize<'de>"
))]
struct EncodedKey<
  C: KzgCurve = crate::kzg::Bn254,
  Circuits = Vec<Circuit<CurveScalar<C>>>,
> {
  parameters: Vec<u8>,
  transcript: u8,
  quotient_budget: usize,
  circuits: Circuits,
  preprocessing: Option<KzgCommitment<C>>,
  indices: Vec<Option<usize>>,
  key_bound: bool,
}

#[derive(Serialize, Deserialize)]
struct EncodedProof {
  active: Vec<bool>,
  log_degrees: Vec<u8>,
  body: Vec<u8>,
}

pub struct VerifyingKey<C: AiurCurve = crate::kzg::Bn254> {
  system: System<KzgConfig<C>>,
}

impl<F: AiurField> Backend<'_, '_, F> {
  pub fn verifying_key(&self) -> Result<VerifyingKey<F::Curve>, String> {
    VerifyingKey::from_system(self.system())
  }
}

impl<C: AiurCurve> VerifyingKey<C> {
  /// Derive verification data from a system built from trusted compiler output
  /// and setup. Fixed commitments are retained; fixed witness matrices are not.
  pub fn from_system(source: &System<KzgConfig<C>>) -> Result<Self, String> {
    let parameters = source.config.pcs().verifier_params().clone();
    let circuits = source.circuits.iter().map(copy_circuit).collect();
    let mut config = KzgConfig::<C>::verifier_only(
      parameters,
      source.config.max_quotient_degree(),
    )
    .with_transcript(source.config.transcript_kind());
    if let Some(digest) = source.config.key_digest() {
      config = config.with_key_digest(*digest);
    }
    let system = System {
      config,
      circuits,
      preprocessed_commit: source.preprocessed_commit.clone(),
      preprocessed_indices: source.preprocessed_indices.clone(),
      vk_digest: source.vk_digest,
      vk_digest_64: source.vk_digest_64,
    };
    let key = Self { system };
    key.validate()?;
    Ok(key)
  }

  pub fn system(&self) -> &System<KzgConfig<C>> {
    &self.system
  }

  pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
    self.encode_key(self.is_key_bound())
  }

  pub fn is_key_bound(&self) -> bool {
    self.system.config.key_digest().is_some()
  }

  /// Bind a KZG system's Fiat-Shamir transcript seed to its canonical encoded
  /// verifying-key digest before proving.
  pub fn bind_system(system: &mut System<KzgConfig<C>>) -> Result<(), String> {
    bind_system(system)
  }

  fn encode_key(&self, key_bound: bool) -> Result<Vec<u8>, String> {
    encode(
      KEY_MAGIC,
      &EncodedKey::<C, _> {
        parameters: self
          .system
          .config
          .pcs()
          .verifier_params()
          .to_bytes()
          .map_err(|error| error.to_string())?,
        transcript: match self.system.config.transcript_kind() {
          TranscriptKind::Blake3 => 0,
          TranscriptKind::Keccak256 => 1,
        },
        quotient_budget: self.system.config.max_quotient_degree(),
        circuits: &self.system.circuits,
        preprocessing: self.system.preprocessed_commit.clone(),
        indices: self.system.preprocessed_indices.clone(),
        key_bound,
      },
    )
  }

  /// Authenticate the complete key before decoding for curve `C`.
  pub fn from_bytes_for(
    bytes: &[u8],
    expected_digest: &[u8; 32],
  ) -> Result<Self, String> {
    if blake3::hash(bytes).as_bytes() != expected_digest {
      return Err("Aiur KZG verifying key digest mismatch".into());
    }
    let encoded: EncodedKey<C> = decode(KEY_MAGIC, bytes)?;
    if !encoded.quotient_budget.is_power_of_two()
      || encoded.quotient_budget.ilog2() as usize
        > CurveScalar::<C>::TWO_ADICITY
    {
      return Err("invalid KZG quotient budget".into());
    }
    let parameters = VerifierParams::<C>::from_bytes(&encoded.parameters)
      .map_err(|error| error.to_string())?;
    let transcript = match encoded.transcript {
      0 => TranscriptKind::Blake3,
      1 => TranscriptKind::Keccak256,
      _ => return Err("unsupported KZG transcript".into()),
    };
    if !encoded.key_bound {
      return Err(
        "Aiur KZG verifying key must bind its transcript to the key digest"
          .into(),
      );
    }
    let config =
      KzgConfig::<C>::verifier_only(parameters, encoded.quotient_budget)
        .with_transcript(transcript)
        .with_key_digest(*blake3::hash(bytes).as_bytes());
    let vk_digest = multi_stark::system::compute_vk_digest::<
      CurveScalar<C>,
      CurveScalar<C>,
    >(&encoded.circuits);
    let key = Self {
      system: System {
        config,
        circuits: encoded.circuits,
        preprocessed_commit: encoded.preprocessing,
        preprocessed_indices: encoded.indices,
        vk_digest,
        vk_digest_64: [0u8; 64],
      },
    };
    key.validate()?;
    Ok(key)
  }

  /// `claim` is the independently expected native call message, including its
  /// CALL namespace, compiler callable ID, typed inputs and outputs.
  pub fn verify(
    &self,
    claim: &[CurveScalar<C>],
    proof: &Proof<C>,
  ) -> Result<(), String> {
    check_shape(&self.system, &proof.active, &proof.log_degrees)?;
    self
      .system
      .verify(claim, proof)
      .map_err(|error| format!("Aiur KZG verification failed: {error:?}"))
  }

  pub fn encode_proof(&self, proof: &Proof<C>) -> Result<Vec<u8>, String> {
    check_shape(&self.system, &proof.active, &proof.log_degrees)?;
    let codec = crate::kzg::compact::FixedProofCodec::<C>::new_active(
      &self.system,
      &proof.active,
      &proof.log_degrees,
    )
    .map_err(|error| error.to_string())?;
    encode(
      PROOF_MAGIC,
      &EncodedProof {
        active: proof.active.clone(),
        log_degrees: proof.log_degrees.clone(),
        body: codec.encode(proof).map_err(|error| error.to_string())?,
      },
    )
  }

  pub fn verify_bytes(
    &self,
    claim: &[CurveScalar<C>],
    bytes: &[u8],
  ) -> Result<(), String> {
    self.verify(claim, &self.decode_proof(bytes)?)
  }

  /// Decode canonical transport against this authenticated key's dimensions.
  /// Verification still requires an independently expected public claim.
  pub fn decode_proof(&self, bytes: &[u8]) -> Result<Proof<C>, String> {
    let encoded: EncodedProof = decode(PROOF_MAGIC, bytes)?;
    check_shape(&self.system, &encoded.active, &encoded.log_degrees)?;
    let codec = crate::kzg::compact::FixedProofCodec::<C>::new_active(
      &self.system,
      &encoded.active,
      &encoded.log_degrees,
    )
    .map_err(|error| error.to_string())?;
    codec.decode(&encoded.body).map_err(|error| error.to_string())
  }

  fn validate(&self) -> Result<(), String> {
    let system = &self.system;
    if let Some(digest) = system.config.key_digest()
      && blake3::hash(&self.encode_key(true)?).as_bytes() != digest
    {
      return Err("Aiur KZG transcript is bound to a different key".into());
    }
    if system.circuits.is_empty()
      || system.preprocessed_indices.len() != system.circuits.len()
    {
      return Err("invalid Aiur KZG circuit dimensions".into());
    }
    let fixed =
      system.preprocessed_commit.as_ref().map(|commitment| &commitment.0);
    let mut next_fixed = 0;
    for (circuit, index) in
      system.circuits.iter().zip(&system.preprocessed_indices)
    {
      validate_circuit(circuit, 1)?;
      if circuit.preprocessed.is_some()
        || circuit.quotient_degree() > system.config.max_quotient_degree()
        || u32::try_from(circuit.main_width).is_err()
        || u32::try_from(circuit.preprocessed_width).is_err()
      {
        return Err("invalid Aiur KZG circuit metadata".into());
      }
      if circuit.preprocessed_width == 0 {
        if index.is_some() || circuit.preprocessed_height != 0 {
          return Err("unexpected fixed preprocessing".into());
        }
      } else {
        let height = circuit.preprocessed_height;
        if !height.is_power_of_two()
          || height > system.config.pcs().verifier_params().max_trace_len()
          || height.ilog2() as usize
            + circuit.quotient_degree().ilog2() as usize
            > CurveScalar::<C>::TWO_ADICITY
          || *index != Some(next_fixed)
          || fixed
            .and_then(|commitments| commitments.get(next_fixed))
            .map(Vec::len)
            != Some(circuit.preprocessed_width)
        {
          return Err("invalid fixed preprocessing dimensions".into());
        }
        next_fixed += 1;
      }
    }
    if (next_fixed == 0 && fixed.is_some())
      || (next_fixed != 0 && fixed.map(Vec::len) != Some(next_fixed))
    {
      return Err("unused fixed preprocessing commitments".into());
    }
    Ok(())
  }
}

pub(super) fn bind_system<C: AiurCurve>(
  system: &mut System<KzgConfig<C>>,
) -> Result<(), String> {
  let key = VerifyingKey::from_system(system)?;
  let digest = *blake3::hash(&key.encode_key(true)?).as_bytes();
  system.config = system.config.clone().with_key_digest(digest);
  Ok(())
}

fn copy_circuit<C: KzgCurve>(
  source: &Circuit<CurveScalar<C>>,
) -> Circuit<CurveScalar<C>> {
  Circuit {
    graph: source.graph.clone(),
    main_width: source.main_width,
    preprocessed: None,
    preprocessed_width: source.preprocessed_width,
    preprocessed_height: source.preprocessed_height,
    num_lookups: source.num_lookups,
    stage_2_width: source.stage_2_width,
    num_publics: source.num_publics,
    lookup_group_size: source.lookup_group_size,
    constraint_count: source.constraint_count,
    max_constraint_degree: source.max_constraint_degree,
  }
}

fn encode<T: Serialize>(magic: &[u8; 8], value: &T) -> Result<Vec<u8>, String> {
  let mut bytes = magic.to_vec();
  bytes.extend(
    bincode::serde::encode_to_vec(value, bincode::config::standard())
      .map_err(|error| error.to_string())?,
  );
  if bytes.len() > MAX_BYTES {
    return Err("Aiur KZG encoding exceeds 64 MiB".into());
  }
  Ok(bytes)
}

fn decode<T: Serialize + DeserializeOwned>(
  magic: &[u8; 8],
  bytes: &[u8],
) -> Result<T, String> {
  if bytes.len() > MAX_BYTES || !bytes.starts_with(magic) {
    return Err("invalid Aiur KZG encoding tag or size".into());
  }
  let (value, used) = bincode::serde::decode_from_slice(
    &bytes[8..],
    bincode::config::standard().with_limit::<67108864>(),
  )
  .map_err(|error| error.to_string())?;
  if used != bytes.len() - 8 || encode(magic, &value)? != bytes {
    return Err("noncanonical Aiur KZG encoding".into());
  }
  Ok(value)
}

impl VerifyingKey<crate::kzg::Bn254> {
  /// Authenticate the complete key before decoding. The expected digest must
  /// come from trusted compilation or verifier configuration, not the proof.
  pub fn from_bytes(
    bytes: &[u8],
    expected_digest: &[u8; 32],
  ) -> Result<Self, String> {
    Self::from_bytes_for(bytes, expected_digest)
  }
}

/// Longest prefix of graph nodes reading neither a stage-2 column nor a public
/// value (mirrors `CertiFri.Stark.Admissible.plainPrefixLen`).
fn plain_prefix_len<F>(nodes: &[Node<F>]) -> usize {
  nodes
    .iter()
    .position(|n| match n {
      Node::Var(col) => col.source == Source::Stage2,
      Node::Public(_) => true,
      _ => false,
    })
    .unwrap_or(nodes.len())
}

/// Structural validation of a decoded circuit: non-empty main trace, lookup
/// grouping and widths, graph topology, node degrees, plain-prefix admission
/// (`lookupsPlainOk`, `constraintsPlainOk`), quotient-degree fit over trace
/// heights `2^0..=2^32`, and the constraint metadata derived from them.
fn validate_circuit<F: Field>(
  c: &Circuit<F>,
  dimension: usize,
) -> Result<(), &'static str> {
  if c.main_width == 0 {
    return Err("empty main trace");
  }
  if !(1..=MAX_LOOKUP_GROUP).contains(&c.lookup_group_size) {
    return Err("lookup group size");
  }
  if c.num_lookups != c.graph.lookups.len()
    || c.stage_2_width
      != stage2_width(c.num_lookups, c.lookup_group_size, dimension)
    || c.num_publics != 4 * dimension
  {
    return Err("lookup/public widths");
  }
  let g = &c.graph;
  if g.nodes.len() != g.degrees.len() || g.lookup_prefix_len > g.nodes.len() {
    return Err("graph dimensions");
  }
  for (i, n) in g.nodes.iter().enumerate() {
    let degree = |id: multi_stark::graph::NodeId| {
      g.degrees
        .get(id.index())
        .filter(|_| id.index() < i)
        .copied()
        .ok_or("graph topology")
    };
    let d = match *n {
      Node::Const(_) | Node::IsTransition => 0,
      Node::Public(p) => {
        if p as usize >= c.num_publics {
          return Err("public index");
        }
        0
      },
      Node::IsFirstRow | Node::IsLastRow => 1,
      Node::Var(col) => {
        let width = match col.source {
          Source::Main => c.main_width,
          Source::Stage2 => c.stage_2_width,
          Source::Preprocessed => c.preprocessed_width,
        };
        if col.index as usize >= width {
          return Err("column index");
        }
        1
      },
      Node::Add(a, b) | Node::Sub(a, b) => degree(a)?.max(degree(b)?),
      Node::Mul(a, b) => {
        degree(a)?.checked_add(degree(b)?).ok_or("degree overflow")?
      },
      Node::Neg(a) => degree(a)?,
    };
    if g.degrees[i] != d {
      return Err("node degree");
    }
  }
  // Lookup expressions are compiled in `Context::Lookup`, which reads only
  // preprocessed and main columns: no public values, stage-2 columns, or row
  // selectors may appear anywhere in the lookup prefix.
  if g.nodes[..g.lookup_prefix_len].iter().any(|n| {
    matches!(
      n,
      Node::Public(_)
        | Node::IsFirstRow
        | Node::IsLastRow
        | Node::IsTransition
    ) || matches!(n, Node::Var(col) if col.source == Source::Stage2)
  }) {
    return Err("non-plain lookup prefix");
  }
  let plain_len = plain_prefix_len(&g.nodes);
  if g.zeros.iter().any(|n| n.index() >= g.nodes.len())
    || g.lookups.iter().any(|l| {
      l.args
        .iter()
        .chain(std::iter::once(&l.multiplicity))
        .any(|n| n.index() >= g.lookup_prefix_len)
    })
  {
    return Err("graph roots");
  }
  // `CertiFri.Stark.Admissible.lookupsPlainOk`: every lookup multiplicity and
  // argument root lies strictly inside the plain prefix.
  if g.lookups.iter().any(|l| {
    l.multiplicity.index() >= plain_len
      || l.args.iter().any(|n| n.index() >= plain_len)
  }) {
    return Err("lookup outside plain prefix");
  }
  // `CertiFri.Stark.Admissible.constraintsPlainOk`: every zero root lies
  // strictly inside the plain prefix (rejecting Public/Stage2 in zeros and
  // any unused Public/Stage2 node preceding a zero root).
  if g.zeros.iter().any(|z| z.index() >= plain_len) {
    return Err("constraint outside plain prefix");
  }
  let mut lookup_degree = 1u64;
  for group in g.lookups.chunks(c.lookup_group_size) {
    let degrees: Vec<_> = group
      .iter()
      .map(|l| {
        l.args
          .iter()
          .map(|n| u64::from(g.degrees[n.index()]))
          .max()
          .unwrap_or(0)
      })
      .collect();
    let sum = degrees
      .iter()
      .try_fold(0u64, |acc, &d| acc.checked_add(d))
      .ok_or("lookup degree overflow")?;
    lookup_degree =
      lookup_degree.max(sum.checked_add(1).ok_or("lookup degree overflow")?);
    for (l, &degree) in group.iter().zip(&degrees) {
      let mult = u64::from(g.degrees[l.multiplicity.index()]);
      let term = sum
        .checked_sub(degree)
        .and_then(|rest| mult.checked_add(rest))
        .ok_or("lookup degree overflow")?;
      lookup_degree = lookup_degree.max(term);
    }
  }
  let lookup_degree = u32::try_from(lookup_degree)
    .map_err(|_overflow| "lookup degree overflow")?;
  let max = g.zeros.iter().map(|n| g.degrees[n.index()]).max().unwrap_or(0);
  if g.max_constraint_degree != max
    || c.max_constraint_degree != max.max(lookup_degree) as usize
    || c.max_constraint_degree > (u32::MAX as usize) >> 2
    || c.constraint_count
      != g.zeros.len()
        + logup_constraint_count(c.num_lookups, c.lookup_group_size, dimension)
  {
    return Err("constraint metadata");
  }
  if g
    .quotient_fits(c.quotient_degree(), c.lookup_group_size, MAX_TRACE_LOG)
    .is_err()
  {
    return Err("quotient degree");
  }
  Ok(())
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::{aiur_backend::Bn254, kzg::Srs};
  use aiur::field::FieldBackend;
  use multi_stark::{
    expr::{ColRef, Expr, RowOffset},
    graph::NodeId,
    lookup::Lookup,
    system::CircuitInputs,
  };
  use p3_matrix::dense::RowMajorMatrix;
  use std::sync::Arc;

  fn system() -> (System<KzgConfig>, multi_stark::system::ProverKey<KzgConfig>)
  {
    let config =
      KzgConfig::new(Arc::new(Srs::unsafe_dev_setup(32, b"aiur-key-codec")), 8);
    let circuits: Vec<_> = (0..3)
      .map(|index| CircuitInputs {
        main_width: 1,
        preprocessed: (index == 2)
          .then(|| RowMajorMatrix::new(vec![Bn254.zero(); 2], 1)),
        constraints: vec![if index == 0 {
          Expr::main(0) - Expr::IsFirstRow
        } else {
          Expr::main(0)
        }],
        lookups: if index == 0 {
          vec![Lookup::pull(Expr::main(0), vec![])]
        } else {
          vec![]
        },
        ..Default::default()
      })
      .collect();
    let (mut system, pk) = System::new(config, circuits);
    bind_system(&mut system).unwrap();
    (system, pk)
  }

  #[test]
  fn authenticated_key_still_requires_valid_metadata_and_setup() {
    let (system, _) = system();
    let key = VerifyingKey::from_system(&system).unwrap();
    let bytes = key.to_bytes().unwrap();
    for mutate in [
      |key: &mut EncodedKey| key.key_bound = false,
      |key: &mut EncodedKey| key.indices[2] = Some(1),
      |key: &mut EncodedKey| key.circuits[0].stage_2_width += 1,
      |key: &mut EncodedKey| key.circuits[2].preprocessed_height = 3,
      |key: &mut EncodedKey| {
        key.circuits[2].preprocessed =
          Some(RowMajorMatrix::new(vec![Bn254.zero(); 2], 1))
      },
      |key: &mut EncodedKey| key.preprocessing = None,
      |key: &mut EncodedKey| key.transcript = 255,
      |key: &mut EncodedKey| key.quotient_budget = 3,
      |key: &mut EncodedKey| key.parameters.push(0),
      |key: &mut EncodedKey| key.circuits[0].main_width = usize::MAX,
    ] {
      let mut bad: EncodedKey = decode(KEY_MAGIC, &bytes).unwrap();
      mutate(&mut bad);
      let bad = encode(KEY_MAGIC, &bad).unwrap();
      assert!(
        VerifyingKey::from_bytes(&bad, blake3::hash(&bad).as_bytes()).is_err()
      );
    }
  }

  #[test]
  fn equal_shapes_with_different_constraints_have_distinct_transcripts() {
    let make = |value| {
      let config =
        KzgConfig::new(Arc::new(Srs::unsafe_dev_setup(32, b"key-binding")), 8);
      let (mut system, _) = System::new(
        config,
        [CircuitInputs {
          main_width: 1,
          constraints: vec![
            Expr::main(0) - Expr::constant(Bn254.from_u64(value)),
          ],
          ..Default::default()
        }],
      );
      bind_system(&mut system).unwrap();
      system
    };
    let first = make(7);
    let second = make(8);
    assert_eq!(first.circuits[0].main_width, second.circuits[0].main_width);
    assert_eq!(
      first.circuits[0].constraint_count,
      second.circuits[0].constraint_count
    );
    assert_ne!(first.config.transcript_seed(), second.config.transcript_seed());
    for system in [&first, &second] {
      let key = VerifyingKey::from_system(system).unwrap();
      let bytes = key.to_bytes().unwrap();
      assert!(key.is_key_bound());
      assert_eq!(
        system.config.key_digest().unwrap(),
        blake3::hash(&bytes).as_bytes()
      );
      let decoded =
        VerifyingKey::from_bytes(&bytes, blake3::hash(&bytes).as_bytes())
          .unwrap();
      assert_eq!(
        decoded.system().config.transcript_seed(),
        system.config.transcript_seed()
      );
    }
  }

  fn roundtrip_key_mutated(
    mutate: impl FnOnce(&mut EncodedKey),
  ) -> Result<VerifyingKey, String> {
    let (system, _) = system();
    let key = VerifyingKey::from_system(&system).unwrap();
    let bytes = key.to_bytes().unwrap();
    let mut bad: EncodedKey = decode(KEY_MAGIC, &bytes).unwrap();
    mutate(&mut bad);
    let encoded = encode(KEY_MAGIC, &bad).unwrap();
    VerifyingKey::from_bytes(&encoded, blake3::hash(&encoded).as_bytes())
  }

  #[test]
  fn validate_circuit_enforces_certifri_admission_checks() {
    let (system, _) = system();
    let key = VerifyingKey::from_system(&system).unwrap();
    let bytes = key.to_bytes().unwrap();
    // Positive: honest verifying key passes both direct validation and decode.
    for c in &system.circuits {
      assert!(validate_circuit(c, 1).is_ok());
    }
    assert!(
      VerifyingKey::from_bytes(&bytes, blake3::hash(&bytes).as_bytes()).is_ok()
    );

    let main0 = ColRef {
      source: Source::Main,
      offset: RowOffset::Current,
      index: 0,
    };
    let stage2_0 = ColRef {
      source: Source::Stage2,
      offset: RowOffset::Current,
      index: 0,
    };

    // 1. `Public(0)` directly in `zeros` (violates `constraintsPlainOk`).
    let mut c_public_zero = copy_circuit(&system.circuits[1]);
    c_public_zero.graph.nodes = vec![Node::Public(0)];
    c_public_zero.graph.degrees = vec![0];
    c_public_zero.graph.zeros = vec![NodeId(0)];
    c_public_zero.graph.lookup_prefix_len = 0;
    c_public_zero.graph.max_constraint_degree = 0;
    c_public_zero.max_constraint_degree = 1;
    c_public_zero.constraint_count = 1 + logup_constraint_count(0, 1, 1);
    assert_eq!(
      validate_circuit(&c_public_zero, 1),
      Err("constraint outside plain prefix")
    );
    assert!(
      roundtrip_key_mutated(|k| k.circuits[1] = copy_circuit(&c_public_zero))
        .is_err()
    );

    // 2. Unused `Stage2` node before a zero root (violates `constraintsPlainOk`).
    let mut c_unused_stage2 = copy_circuit(&system.circuits[1]);
    c_unused_stage2.graph.nodes = vec![Node::Var(stage2_0), Node::Var(main0)];
    c_unused_stage2.graph.degrees = vec![1, 1];
    c_unused_stage2.graph.zeros = vec![NodeId(1)];
    c_unused_stage2.graph.lookup_prefix_len = 0;
    c_unused_stage2.graph.max_constraint_degree = 1;
    c_unused_stage2.max_constraint_degree = 1;
    c_unused_stage2.constraint_count = 1 + logup_constraint_count(0, 1, 1);
    assert_eq!(
      validate_circuit(&c_unused_stage2, 1),
      Err("constraint outside plain prefix")
    );
    assert!(
      roundtrip_key_mutated(|k| k.circuits[1] = copy_circuit(&c_unused_stage2))
        .is_err()
    );

    // 3. Unused `Public(0)` node before a zero root (violates `constraintsPlainOk`).
    let mut c_unused_public = copy_circuit(&system.circuits[1]);
    c_unused_public.graph.nodes = vec![Node::Public(0), Node::Var(main0)];
    c_unused_public.graph.degrees = vec![0, 1];
    c_unused_public.graph.zeros = vec![NodeId(1)];
    c_unused_public.graph.lookup_prefix_len = 0;
    c_unused_public.graph.max_constraint_degree = 1;
    c_unused_public.max_constraint_degree = 1;
    c_unused_public.constraint_count = 1 + logup_constraint_count(0, 1, 1);
    assert_eq!(
      validate_circuit(&c_unused_public, 1),
      Err("constraint outside plain prefix")
    );
    assert!(
      roundtrip_key_mutated(|k| k.circuits[1] = copy_circuit(&c_unused_public))
        .is_err()
    );

    // 4. Lookup arg outside plain prefix (`Stage2` and `Public` in lookup prefix).
    let mut c_lookup_stage2 = copy_circuit(&system.circuits[0]);
    c_lookup_stage2.graph.nodes = vec![Node::Var(main0), Node::Var(stage2_0)];
    c_lookup_stage2.graph.degrees = vec![1, 1];
    c_lookup_stage2.graph.zeros = vec![];
    c_lookup_stage2.graph.lookups = vec![Lookup {
      multiplicity: NodeId(0),
      args: vec![NodeId(1)],
    }];
    c_lookup_stage2.graph.lookup_prefix_len = 2;
    c_lookup_stage2.graph.max_constraint_degree = 0;
    c_lookup_stage2.max_constraint_degree = 2;
    c_lookup_stage2.constraint_count = logup_constraint_count(1, 1, 1);
    assert_eq!(
      validate_circuit(&c_lookup_stage2, 1),
      Err("non-plain lookup prefix")
    );
    assert!(
      roundtrip_key_mutated(|k| k.circuits[0] = copy_circuit(&c_lookup_stage2))
        .is_err()
    );

    let mut c_lookup_public = copy_circuit(&c_lookup_stage2);
    c_lookup_public.graph.nodes[1] = Node::Public(0);
    c_lookup_public.graph.degrees[1] = 0;
    c_lookup_public.max_constraint_degree = 1;
    assert_eq!(
      validate_circuit(&c_lookup_public, 1),
      Err("non-plain lookup prefix")
    );
    assert!(
      roundtrip_key_mutated(|k| k.circuits[0] = copy_circuit(&c_lookup_public))
        .is_err()
    );

    // 5. Quotient-not-fitting `IsTransition^2 * Var(Main, 0)^2` constraint:
    //    recorded degree is 2 (`quotient_degree() == 1`), but true polynomial
    //    degree on a trace of `n = 2^k` rows is `2*(n - 1) + 2 = 2*n >= (1 + 1)*n`.
    let mut c_transition_sq = copy_circuit(&system.circuits[1]);
    c_transition_sq.graph.nodes = vec![
      Node::Var(main0),
      Node::IsTransition,
      Node::Mul(NodeId(0), NodeId(0)),
      Node::Mul(NodeId(1), NodeId(1)),
      Node::Mul(NodeId(2), NodeId(3)),
    ];
    c_transition_sq.graph.degrees = vec![1, 0, 2, 0, 2];
    c_transition_sq.graph.zeros = vec![NodeId(4)];
    c_transition_sq.graph.lookup_prefix_len = 0;
    c_transition_sq.graph.max_constraint_degree = 2;
    c_transition_sq.max_constraint_degree = 2;
    c_transition_sq.constraint_count = 1 + logup_constraint_count(0, 1, 1);
    assert_eq!(validate_circuit(&c_transition_sq, 1), Err("quotient degree"));
    assert!(
      roundtrip_key_mutated(|k| k.circuits[1] = copy_circuit(&c_transition_sq))
        .is_err()
    );

    // 6. Empty main trace (`main_width == 0`), even with an empty graph.
    let mut c_empty_main = copy_circuit(&system.circuits[1]);
    c_empty_main.main_width = 0;
    c_empty_main.graph.nodes = vec![];
    c_empty_main.graph.degrees = vec![];
    c_empty_main.graph.zeros = vec![];
    c_empty_main.graph.lookup_prefix_len = 0;
    c_empty_main.graph.max_constraint_degree = 0;
    c_empty_main.max_constraint_degree = 1;
    c_empty_main.constraint_count = logup_constraint_count(0, 1, 1);
    assert_eq!(validate_circuit(&c_empty_main, 1), Err("empty main trace"));
    assert!(
      roundtrip_key_mutated(|k| k.circuits[1] = copy_circuit(&c_empty_main))
        .is_err()
    );
  }
}
