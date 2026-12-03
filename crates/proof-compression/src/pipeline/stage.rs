//! The FRI and KZG compression stages of aggregated Ix certificates: a
//! prepared circuit is proved into a stage proof and the trusted verifier it
//! checks under, or that verifier is derived from the circuit alone, without
//! a proof or witness.
//!
//! The caller supplies the trusted aggregate key, expected outer claim and
//! proving parameters. No certificate, filesystem layout or development SRS
//! is built into these stages. Verifiers returned by local construction must
//! be authenticated before use elsewhere; a prover-supplied key is not trusted.
//! Verifier transport carries no prover data, and its bytes must likewise be
//! authenticated by the caller: decoding a key supplied alongside a proof does
//! not establish trust.
#[cfg(test)]
mod tests;

use crate::fri::{self, VerifierKey};
use crate::kzg::{
  KzgCommitment, KzgConfig, Scalar, Srs, TranscriptKind, VerifierParams,
  curve::{Bn254, KzgCurve},
  field::CurveScalar,
};
use multi_stark::config::ProofConfig;
use multi_stark::plonkish::{Assignment, Circuit};
use multi_stark::prover::Proof;
use multi_stark::system::System;
#[cfg(test)]
use multi_stark::system::SystemWitness;
#[cfg(test)]
use multi_stark::traits::Algebra;
use multi_stark::traits::{Field, TwoAdicField};
use multi_stark::types::{GoldilocksBlake3V6Config, Val};
use p3_field::PrimeField64;
use serde::{Serialize, de::DeserializeOwned};
use std::sync::Arc;

use super::{
  Result,
  claims::ClaimTemplate,
  lowering,
  prover::{self, validate_config},
};

/// A checked circuit and its witness, ready for lowering and proving.
/// Keeping preparation separate lets callers inspect costs and choose an SRS
/// and partition height before allocating prover data.
pub struct Prepared<F: Field> {
  pub(in crate::pipeline) circuit: Circuit<F>,
  pub(in crate::pipeline) assignment: Assignment<F>,
}

impl<F: Field> Prepared<F> {
  pub fn circuit(&self) -> &Circuit<F> {
    &self.circuit
  }

  pub fn public_values(&self) -> &[F] {
    self.assignment.public_values()
  }

  pub fn into_parts(self) -> (Circuit<F>, Assignment<F>) {
    (self.circuit, self.assignment)
  }
}

/// Trusted verifier for the first, FRI-compressed stage.
pub struct FriVerifier {
  pub(in crate::pipeline) key: VerifierKey,
  pub(in crate::pipeline) statement: ClaimTemplate<Val>,
}

impl FriVerifier {
  pub fn verify(
    &self,
    proof: &Proof<GoldilocksBlake3V6Config>,
    expected: &[Val],
  ) -> Result<()> {
    let claims = self.statement.claims(expected)?;
    let system = self.key.system();
    stark_key::security::check_shard_htensor_cap(
      system,
      &proof.active,
      &proof.log_degrees,
      system.config.log_blowup(),
      stark_key::security::DEFAULT_HTENSOR_CAP,
    )
    .map_err(|e| format!("FRI compression proof htensor cap: {e}"))?;
    system
      .verify_multiple_claims(
        &claims.iter().map(Vec::as_slice).collect::<Vec<_>>(),
        proof,
      )
      .map_err(|e| format!("FRI compression proof: {e:?}"))?;
    Ok(())
  }
}

impl Prepared<Val> {
  /// Prove the root-verifier circuit using caller-selected FRI parameters.
  pub fn prove_fri(
    self,
    config: GoldilocksBlake3V6Config,
    max_height: usize,
  ) -> Result<(FriVerifier, Proof<GoldilocksBlake3V6Config>)> {
    use multi_stark::config::StarkGenericConfig;
    fri::validate_parameters(
      multi_stark::types::CommitmentParameters {
        log_blowup: config.log_blowup(),
        cap_height: config.cap_height(),
      },
      config.fri_parameters(),
    )?;
    let compiled = lowering::lower_fri(self.circuit, max_height)?;
    let statement = ClaimTemplate::from_lowered(
      &compiled,
      self.assignment.public_values().len(),
    )?;
    let claims = statement.claims(self.assignment.public_values())?;
    let definitions = lowering::fri_definitions(&compiled);
    validate_config(&config, &definitions)?;
    let mut config = config;
    if let Some(spill_dir) =
      KzgConfig::<Bn254>::resolve_disk_spill_dir(&std::env::temp_dir())?
    {
      config = config.with_disk_spill(spill_dir);
    }
    let (mut system, key) = tracing::info_span!("compression/setup")
      .in_scope(|| System::new_without_preprocessed(config, definitions));
    // Stream each circuit's main trace directly into stage-1 commitment (with
    // CPU disk-backed LDE spilling when enabled) and drop frontend state
    // (`compiled` and `assignment`) before stage-2 lookups and quotient work so
    // all traces, lookup buffers, and 4x LDE matrices are never co-resident.
    let count = system.circuits.len();
    let mut trace_err: Option<Box<dyn std::error::Error + Send + Sync>> = None;
    let stage_1 =
      tracing::info_span!("compression/trace_stage1").in_scope(|| {
        let shards = match compiled.trace_shards(&self.assignment) {
          Ok(shards) => shards,
          Err(err) => {
            trace_err = Some(err.into());
            return None;
          },
        };
        let iter = (0..count).map(|ci| match shards.trace(ci) {
          Ok(trace) => trace,
          Err(err) => {
            if trace_err.is_none() {
              trace_err = Some(err.into());
            }
            p3_matrix::dense::RowMajorMatrix::new(
              Vec::new(),
              system.circuits[ci].main_width,
            )
          },
        });
        Some(system.prove_stage_1_streaming(iter))
      });
    if let Some(err) = trace_err {
      return Err(err);
    }
    let stage_1 = stage_1.expect("trace_err handled above");
    drop(compiled);
    drop(self.assignment);
    let refs: Vec<_> = claims.iter().map(Vec::as_slice).collect();
    let proof = tracing::info_span!("compression/prove")
      .in_scope(|| system.prove_committed(&key, &refs, stage_1));
    drop(key);
    system.config = system.config.without_disk_spill();
    tracing::info_span!("compression/verify")
      .in_scope(|| system.verify_multiple_claims(&refs, &proof))
      .map_err(|e| format!("new FRI proof: {e:?}"))?;
    Ok((FriVerifier { key: VerifierKey::new(system), statement }, proof))
  }
}

/// Prepare a FRI verifier over the BN254 KZG scalar field.
pub fn prepare_kzg(
  verifier: &FriVerifier,
  proof: &Proof<GoldilocksBlake3V6Config>,
  expected: &[Val],
  limits: fri::VerifierLimits,
) -> Result<Prepared<Scalar>> {
  prepare_kzg_for::<Bn254>(verifier, proof, expected, limits)
}

/// Prepare a FRI verifier over the selected KZG curve's scalar field. The
/// statement and all activation anchors come from the trusted previous stage's
/// verifier.
pub fn prepare_kzg_for<C: KzgCurve>(
  verifier: &FriVerifier,
  proof: &Proof<GoldilocksBlake3V6Config>,
  expected: &[Val],
  limits: fri::VerifierLimits,
) -> Result<Prepared<CurveScalar<C>>> {
  verifier.verify(proof, expected)?;
  let claims = verifier.statement.claims(expected)?;
  let profile = lowering::fri_profile(&verifier.key, &claims)?;
  if proof.active != profile.active || proof.log_degrees != profile.log_degrees
  {
    return Err("compressed proof profile differs from the key".into());
  }
  let plan = fri::VerifierPlan::validate(&verifier.key, profile, limits)?;
  let source =
    lowering::FriConstruction::build(&plan, verifier.statement.schema())?
      .assign(&plan, proof, claims)?;
  drop(plan);
  let foreign = lowering::translate::<C>(&source.circuit);
  drop(source.circuit);
  let assignment = lowering::assign_foreign(
    &foreign.inputs,
    &foreign.circuit,
    &source.assignment,
  )?;
  drop(source.assignment);
  drop(foreign.inputs);
  Ok(Prepared { circuit: foreign.circuit, assignment })
}

/// Trusted verifier for a scalar-field compression stage. It retains only
/// verification parameters, never the SRS proving powers or fixed matrices.
pub struct KzgVerifier<C: KzgCurve = Bn254> {
  pub(in crate::pipeline) system: System<KzgConfig<C>>,
  pub(in crate::pipeline) params: VerifierParams<C>,
  pub(in crate::pipeline) statement: ClaimTemplate<CurveScalar<C>>,
  pub(in crate::pipeline) codec: crate::kzg::compact::FixedProofCodec<C>,
}

impl<C: KzgCurve> KzgVerifier<C> {
  pub(in crate::pipeline) fn new(
    system: System<KzgConfig<C>>,
    statement: ClaimTemplate<CurveScalar<C>>,
  ) -> Result<Self> {
    use multi_stark::config::ProofConfig;
    let params = system.config.pcs().verifier_params().clone();
    statement.validate()?;
    let commitment =
      system.preprocessed_commit.as_ref().ok_or("missing fixed commitment")?;
    if system.circuits.is_empty()
      || commitment.0.len() != system.circuits.len()
      || system
        .preprocessed_indices
        .iter()
        .copied()
        .ne((0..system.circuits.len()).map(Some))
    {
      return Err("invalid fixed commitment dimensions".into());
    }
    for (i, c) in system.circuits.iter().enumerate() {
      crate::circuit_metadata::validate_circuit(c, 1)?;
      if c.preprocessed.is_some()
        || c.preprocessed_width == 0
        || !c.preprocessed_height.is_power_of_two()
        || c.preprocessed_height > params.max_trace_len()
        || c.quotient_degree() > 2
        || commitment.0[i].len() != c.preprocessed_width
      {
        return Err("invalid KZG compression circuit metadata".into());
      }
    }
    let logs = system
      .circuits
      .iter()
      .map(|c| u8::try_from(c.preprocessed_height.ilog2()))
      .collect::<std::result::Result<Vec<_>, _>>()?;
    let codec = crate::kzg::compact::FixedProofCodec::new(&system, &logs)?;
    Ok(Self { system, params, statement, codec })
  }

  /// Fixed-shape transport under this trusted key; encoding is not verification.
  pub fn encode_proof(&self, proof: &Proof<KzgConfig<C>>) -> Result<Vec<u8>> {
    Ok(self.codec.encode(proof)?)
  }

  pub fn verify_bytes(
    &self,
    bytes: &[u8],
    expected: &[CurveScalar<C>],
  ) -> Result<()> {
    self.verify(&self.codec.decode(bytes)?, expected)
  }

  pub fn verify(
    &self,
    proof: &Proof<KzgConfig<C>>,
    expected: &[CurveScalar<C>],
  ) -> Result<()> {
    let claims = self.statement.claims(expected)?;
    self
      .system
      .verify_multiple_claims(
        &claims.iter().map(Vec::as_slice).collect::<Vec<_>>(),
        proof,
      )
      .map_err(|e| format!("KZG compression proof: {e:?}"))?;
    Ok(())
  }
}

impl<C: KzgCurve> Prepared<CurveScalar<C>> {
  /// Parameters must have trusted provenance and pass Srs::validate before
  /// use. Partitioning is bounded by both max_height and the supplied SRS.
  pub fn prove_kzg(
    self,
    srs: Arc<Srs<C>>,
    max_height: usize,
  ) -> Result<(KzgVerifier<C>, Proof<KzgConfig<C>>)> {
    if srs.max_len() < 2
      || !srs.max_len().is_power_of_two()
      || srs.public_setup.max_degree < srs.max_len() - 1
      || srs.public_setup.max_degree.checked_add(1).is_none()
    {
      return Err("invalid SRS shape".into());
    }
    if max_height < 2
      || !max_height.is_power_of_two()
      || max_height > srs.max_len()
    {
      return Err(
        "partition height must be a power of two within the SRS range".into(),
      );
    }
    if max_height.ilog2() as usize + 1 > CurveScalar::<C>::TWO_ADICITY {
      return Err("quotient domain exceeds scalar field two-adicity".into());
    }
    let compiled = lowering::lower_first(self.circuit, max_height, max_height)?;
    let height = lowering::max_height(&compiled)?;
    if height > srs.max_len() {
      return Err("compression trace exceeds the SRS range".into());
    }
    let mut config = KzgConfig::with_max_trace_len(srs, height, 2)
      .with_streaming_lookups()
      .with_streaming_quotient();
    if let Some(spill_dir) =
      KzgConfig::<C>::resolve_disk_spill_dir(&std::env::temp_dir())?
    {
      config = config.with_disk_spill(spill_dir);
    }
    prove_lowered(
      lowering::Lowered { compiled, assignment: self.assignment },
      config,
    )
  }
}

pub(in crate::pipeline) fn scalar_statement<C: KzgCurve>(
  expected: &[Val],
) -> Vec<CurveScalar<C>> {
  expected
    .iter()
    .map(|v| CurveScalar::<C>::from_u64(v.as_canonical_u64()))
    .collect()
}

pub(in crate::pipeline) fn prove_lowered<C: KzgCurve>(
  lowered: lowering::Lowered<C>,
  config: KzgConfig<C>,
) -> Result<(KzgVerifier<C>, Proof<KzgConfig<C>>)> {
  use multi_stark::config::ProofConfig;
  let statement = ClaimTemplate::from_lowered(
    &lowered.compiled,
    lowered.assignment.public_values().len(),
  )?;
  let claims = statement.claims(lowered.assignment.public_values())?;
  let params = config.pcs().verifier_params().clone();
  let transcript = config.transcript_kind();
  let committed = lowered.commit(config, None, 0)?;
  let prover::Proved { mut system, proof, .. } = committed.prove(&claims)?;
  let mut verifier_config =
    KzgConfig::verifier_only(params, 2).with_transcript(transcript);
  if let Some(digest) = system.config.key_digest().copied() {
    verifier_config = verifier_config.with_key_digest(digest);
  }
  system.config = verifier_config;
  crate::kzg::config::bind_system_key(&mut system);
  Ok((KzgVerifier::new(system, statement)?, proof))
}

pub(in crate::pipeline) fn encode_key(
  tag: &[u8; 8],
  value: impl Serialize,
) -> Result<Vec<u8>> {
  let mut bytes = tag.to_vec();
  bytes
    .extend(bincode::serde::encode_to_vec(value, bincode::config::standard())?);
  Ok(bytes)
}

pub(in crate::pipeline) fn decode_key<T: DeserializeOwned + Serialize>(
  tag: &[u8; 8],
  bytes: &[u8],
) -> Result<T> {
  if !bytes.starts_with(tag) || bytes.len() > 64 * 1024 * 1024 {
    return Err("invalid compression key tag or size".into());
  }
  let (value, used): (T, usize) = bincode::serde::decode_from_slice(
    &bytes[8..],
    bincode::config::standard().with_limit::<67108864>(),
  )?;
  if used != bytes.len() - 8 || encode_key(tag, &value)? != bytes {
    return Err("noncanonical compression key".into());
  }
  Ok(value)
}

impl FriVerifier {
  /// The verifier for `circuit`, with the commitments `Prepared::prove_fri`
  /// derives, built without a witness.
  pub(in crate::pipeline) fn derive(
    circuit: Circuit<Val>,
    config: GoldilocksBlake3V6Config,
    height: usize,
  ) -> Result<Self> {
    use multi_stark::config::StarkGenericConfig;
    fri::validate_parameters(
      multi_stark::types::CommitmentParameters {
        log_blowup: config.log_blowup(),
        cap_height: config.cap_height(),
      },
      config.fri_parameters(),
    )?;
    let public_count = circuit.public_values().len();
    let compiled = lowering::lower_fri(circuit, height)?;
    let statement = ClaimTemplate::from_lowered(&compiled, public_count)?;
    let definitions = lowering::fri_definitions(&compiled);
    drop(compiled);
    validate_config(&config, &definitions)?;
    let (system, _) = System::new_without_preprocessed(config, definitions);
    Ok(Self { key: VerifierKey::new(system), statement })
  }

  /// Encode the verifier, including its public statement schema. No prover
  /// matrices are included. Authenticate the complete encoding on transport.
  pub fn to_bytes(&self) -> Result<Vec<u8>> {
    encode_key(b"IXFRIV02", (self.key.to_bytes()?, &self.statement))
  }

  /// Decode an independently trusted verifier with a 64 MiB decoding budget.
  pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
    let (key, statement): (Vec<u8>, ClaimTemplate<Val>) =
      decode_key(b"IXFRIV02", bytes)?;
    statement.validate()?;
    Ok(Self { key: VerifierKey::from_bytes(&key)?, statement })
  }
}

impl<C: KzgCurve> KzgVerifier<C> {
  /// The verifier `Prepared::prove_kzg` returns for `circuit`, built without
  /// a witness.
  #[cfg(test)]
  pub(in crate::pipeline) fn derive(
    circuit: Circuit<CurveScalar<C>>,
    srs: Arc<Srs<C>>,
    height: usize,
  ) -> Result<Self> {
    use multi_stark::config::ProofConfig;
    if height < 2 || !height.is_power_of_two() || height > srs.max_len() {
      return Err(
        "partition height must be a power of two within the SRS range".into(),
      );
    }
    if height.ilog2() as usize + 1 > CurveScalar::<C>::TWO_ADICITY {
      return Err("quotient domain exceeds scalar field two-adicity".into());
    }
    let public_count = circuit.public_values().len();
    let compiled = lowering::lower_first(circuit, height, height)?;
    let height = lowering::max_height(&compiled)?;
    if height > srs.max_len() {
      return Err("compression trace exceeds the SRS range".into());
    }
    let config = KzgConfig::with_max_trace_len(srs, height, 2)
      .with_streaming_lookups()
      .with_streaming_quotient();
    let statement = ClaimTemplate::from_lowered(&compiled, public_count)?;
    let params = config.pcs().verifier_params().clone();
    let transcript = config.transcript_kind();
    let mut system = prover::setup(config, &compiled)?;
    drop(compiled);
    let mut verifier_config =
      KzgConfig::verifier_only(params, 2).with_transcript(transcript);
    if let Some(digest) = system.config.key_digest().copied() {
      verifier_config = verifier_config.with_key_digest(digest);
    }
    system.config = verifier_config;
    crate::kzg::config::bind_system_key(&mut system);
    Self::new(system, statement)
  }

  /// Encode verifier parameters, compiled constraints, fixed commitments and
  /// the public statement schema. Proving powers and matrices are excluded.
  pub fn to_bytes(&self) -> Result<Vec<u8>> {
    encode_key(
      C::KZG_VERIFIER_MAGIC,
      (
        self.params.to_bytes()?,
        match self.system.config.transcript_kind() {
          TranscriptKind::Blake3 => 0u8,
          TranscriptKind::Keccak256 => 1u8,
        },
        &self.system.circuits,
        &self.system.preprocessed_commit,
        &self.statement,
      ),
    )
  }

  /// Decode an independently trusted verifier with a 64 MiB decoding budget.
  pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
    let (params, transcript, circuits, preprocessing, statement): (
      Vec<u8>,
      u8,
      Vec<multi_stark::system::Circuit<CurveScalar<C>>>,
      Option<KzgCommitment<C>>,
      ClaimTemplate<CurveScalar<C>>,
    ) = decode_key(C::KZG_VERIFIER_MAGIC, bytes)?;
    let params = VerifierParams::<C>::from_bytes(&params)?;
    if params.max_trace_len().ilog2() as usize + 1
      > CurveScalar::<C>::TWO_ADICITY
    {
      return Err("quotient domain exceeds scalar field two-adicity".into());
    }
    let transcript = match transcript {
      0 => TranscriptKind::Blake3,
      1 => TranscriptKind::Keccak256,
      _ => return Err("unsupported KZG transcript".into()),
    };
    let indices = (0..circuits.len()).map(Some).collect();
    let mut system = System {
      config: KzgConfig::verifier_only(params, 2).with_transcript(transcript),
      circuits,
      preprocessed_commit: preprocessing,
      preprocessed_indices: indices,
      vk_digest: [0u8; 32],
      vk_digest_64: [0u8; 64],
    };
    crate::kzg::config::bind_system_key(&mut system);
    Self::new(system, statement)
  }
}
