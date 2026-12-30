//! Export an existing Pure Protocol `v7` aggregate root without executing or
//! normalizing it. Artifact pins authorize the proving systems; an
//! independently reconstructed Ix claim determines the expected public
//! statement of the raw `V7BatchProof`.
use aggregate_controller::{
  Identity,
  protocol::{ChildKind, WordIdentity},
  store::{decode_wrapper, read_store},
};
use ix_common::address::Address;
use ix_prover::{
  aggregate::AGGR_V7_MAGIC,
  request::Environment,
  v7::{DEFAULT_E2E_V7_PARAMETERS, V7System},
};
use ixon::{Claim, shard::ShardManifest};
use serde_json::json;
use stark_verifier::v7::V7_AGGR_ENTRY;
use std::{error::Error, fs, path::Path, time::Instant};

const USAGE: &str = "usage:\n  export_root expected ENV MANIFEST OUTPUT [STRUCTURAL_ABOVE]\n  export_root extract IXVM_PACKAGE IXVM_ARTIFACT_BLAKE3 AGGR_PACKAGE AGGR_ARTIFACT_BLAKE3 PROOF EXPECTED_IX_CLAIM OUTPUT [STORE_DIR]\nPROOF is an Ixon proof file, or its content address when STORE_DIR is supplied.";

fn new_directory(path: &Path) -> Result<(), Box<dyn Error>> {
  fs::create_dir_all(path)?;
  if fs::read_dir(path)?.next().transpose()?.is_some() {
    return Err(
      format!("output directory is not empty: {}", path.display()).into(),
    );
  }
  Ok(())
}

fn pinned_v7_system(
  path: &str,
  expected: &str,
) -> Result<V7System, Box<dyn Error>> {
  let pin = blake3::Hash::from_hex(expected)?;
  let (bytes, digest) = aiur::artifact::read(path.as_ref())?;
  if &digest.0 != pin.as_bytes() {
    return Err(
      format!("artifact differs from the independently expected pin: {path}")
        .into(),
    );
  }
  let package = aiur::artifact::Package::decode(&bytes)?;
  let (program, trace) = package.traced()?;
  let program = ix_prover::system::Program::new(program, trace, digest)?;
  Ok(V7System::prepare_batch(&program, DEFAULT_E2E_V7_PARAMETERS)?)
}

fn expected(args: &[String]) -> Result<(), Box<dyn Error>> {
  if !(3..=4).contains(&args.len()) {
    return Err(USAGE.into());
  }
  let environment = Environment::open(args[0].as_ref())?;
  let manifest_bytes = fs::read(&args[1])?;
  let manifest = ShardManifest::from_bytes(&manifest_bytes)?;
  let structural_above =
    args.get(3).map(|v| v.parse()).transpose()?.unwrap_or(0);
  let context = aggregate_controller::claim_context(environment.env(), false)?;
  let (statement, constants) = aggregate_controller::expected_from_manifest(
    &context,
    environment.env(),
    &manifest,
    structural_above,
  )?;
  let out = Path::new(&args[2]);
  new_directory(out)?;
  fs::write(out.join("ix-claim.bin"), &statement.claim_bytes)?;
  let report = json!({
    "format": "ix-expected-root-v7",
    "claim_b2m16": Address::hash(&statement.claim_bytes).hex(),
    "manifest_b2m16": Address::hash(&manifest_bytes).hex(),
    "constants": constants,
    "shards": manifest.shards.len(),
    "structural_above": structural_above,
    "assume_binding": false,
  });
  fs::write(out.join("identity.json"), serde_json::to_vec_pretty(&report)?)?;
  println!("{report}");
  Ok(())
}

fn proof_bytes(
  source: &str,
  store: Option<&String>,
) -> Result<Vec<u8>, Box<dyn Error>> {
  if let Some(store) = store {
    let address = Address::from_hex(source)
      .ok_or("proof address must be 128 lowercase/uppercase hex digits")?;
    let bytes = read_store(store.as_ref(), &address)?;
    if Address::hash(&bytes) != address {
      return Err("proof store object differs from its content address".into());
    }
    Ok(bytes)
  } else {
    Ok(fs::read(source)?)
  }
}

fn decode_expected_root(
  encoded: &[u8],
  expected_claim: &[u8],
) -> Result<ixon::Proof, Box<dyn Error>> {
  let expected = Claim::from_bytes(expected_claim)?;
  if expected.commit().1 != expected_claim {
    return Err("expected Ix claim is not canonically encoded".into());
  }
  let wrapper = decode_wrapper(encoded)?;
  if wrapper.commit().1 != encoded {
    return Err("Ixon proof wrapper is not canonically encoded".into());
  }
  if wrapper.claim.commit().1 != expected_claim {
    return Err(
      "aggregate root differs from the independently expected Ix claim".into(),
    );
  }
  if !wrapper.proof.starts_with(AGGR_V7_MAGIC) {
    return Err(
      "proof is not a Pure Protocol v7 (IXV7AG0\\0) aggregate root".into(),
    );
  }
  Ok(wrapper)
}

fn extract(args: &[String]) -> Result<(), Box<dyn Error>> {
  if !(7..=8).contains(&args.len()) {
    return Err(USAGE.into());
  }
  let start = Instant::now();
  let ixvm = pinned_v7_system(&args[0], &args[1])?;
  let aggr = pinned_v7_system(&args[2], &args[3])?;
  let expected_claim = fs::read(&args[5])?;
  let encoded = proof_bytes(&args[4], args.get(7))?;
  let wrapper = decode_expected_root(&encoded, &expected_claim)?;
  let raw = wrapper
    .proof
    .strip_prefix(AGGR_V7_MAGIC)
    .ok_or("proof is not a Pure Protocol v7 (IXV7AG0\\0) aggregate root")?;
  let ixvm_identity = ixvm.identity(ix_prover::protocol::Kind::Ixvm)?;
  let aggr_identity = aggr.identity(ix_prover::protocol::Kind::Recursion)?;
  if ixvm_identity.call_channel != aggr_identity.call_channel {
    return Err(
      "IxVM and aggregation artifacts use different claim channels".into(),
    );
  }
  let p = aggr.parameters();
  let fri_bytes = aggregate_controller::protocol::v7_fri_parameter_bytes(
    p.log_blowup,
    0,
    p.log_final_poly_len,
    p.max_log_arity,
    p.num_queries,
    p.commit_proof_of_work_bits,
    p.query_proof_of_work_bits,
  );
  let identity = WordIdentity::new(
    aggr_identity.call_channel,
    &ixvm_identity.key,
    ixvm_identity.function_index,
    &aggr_identity.key,
    aggr_identity.function_index,
    fri_bytes,
  );
  let outer = identity.outer_claim(ChildKind::Aggr, &expected_claim);
  let shards = aggr.verify_cli_proof(V7_AGGR_ENTRY, &outer[2..], raw)?;
  let claims = identity.claims_bytes(&outer);
  let aggr_vk = aggr.vk_bytes()?;
  let out = Path::new(&args[6]);
  new_directory(out)?;
  fs::write(out.join("root-vk.bin"), &aggr_vk)?;
  fs::write(out.join("root-claims.bin"), &claims)?;
  fs::write(out.join("root-proof.bin"), raw)?;
  fs::write(out.join("ix-claim.bin"), &expected_claim)?;
  fs::write(out.join("backend-allowed.bin"), &identity.allowed)?;
  fs::write(out.join("ixon-proof.bin"), &encoded)?;
  let report = json!({
    "format": "ix-raw-root-export-v7",
    "protocol": "v7",
    "ixvm_artifact_blake3": blake3::Hash::from(*ixvm.program().identity()).to_hex().to_string(),
    "aggr_artifact_blake3": blake3::Hash::from(*aggr.program().identity()).to_hex().to_string(),
    "ixon_proof_b2m16": Address::hash(&encoded).hex(),
    "ix_claim_b2m16": Address::hash(&expected_claim).hex(),
    "key_b2m16": Address::hash(&aggr_vk).hex(),
    "claims_b2m16": Address::hash(&claims).hex(),
    "proof_b2m16": Address::hash(raw).hex(),
    "claim_words": outer,
    "shards": shards,
    "proof_bytes": raw.len(),
    "normalization_performed": false,
    "verified": true,
    "elapsed_seconds": start.elapsed().as_secs_f64(),
  });
  fs::write(out.join("identity.json"), serde_json::to_vec_pretty(&report)?)?;
  println!("{report}");
  Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
  let args = std::env::args().skip(1).collect::<Vec<_>>();
  match args.first().map(String::as_str) {
    Some("expected") => expected(&args[1..]),
    Some("extract") => extract(&args[1..]),
    _ => Err(USAGE.into()),
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  fn claim(name: &[u8]) -> Claim {
    Claim::Catalog { members: Address::hash(name) }
  }

  #[test]
  fn root_extraction_keeps_the_original_payload_and_claim() {
    let claim = claim(b"members");
    let expected = claim.commit().1;
    let raw = [1, 2, 3, 4];
    let mut payload = AGGR_V7_MAGIC.to_vec();
    payload.extend_from_slice(&raw);
    let encoded = ixon::Proof::new(claim, payload.clone()).commit().1;
    let decoded = decode_expected_root(&encoded, &expected).unwrap();
    assert_eq!(decoded.proof, payload);
    assert_eq!(decoded.claim.commit().1, expected);
    assert_eq!(decoded.proof.strip_prefix(AGGR_V7_MAGIC).unwrap(), raw);
  }

  #[test]
  fn root_extraction_rejects_a_different_expected_claim_and_retired_v6_kind() {
    let expected = claim(b"members").commit().1;
    let encoded =
      ixon::Proof::new(claim(b"other"), AGGR_V7_MAGIC.to_vec()).commit().1;
    assert!(decode_expected_root(&encoded, &expected).is_err());
    let retired_v6_leaf =
      ixon::Proof::new(claim(b"members"), b"IXAIUR2\0".to_vec()).commit().1;
    assert!(decode_expected_root(&retired_v6_leaf, &expected).is_err());
    let retired_v6_aggr =
      ixon::Proof::new(claim(b"members"), b"IXAGGR2\0".to_vec()).commit().1;
    assert!(decode_expected_root(&retired_v6_aggr, &expected).is_err());
  }

  #[test]
  fn root_extraction_rejects_trailing_envelope_or_expected_claim_bytes() {
    let expected = claim(b"members").commit().1;
    let encoded =
      ixon::Proof::new(claim(b"members"), AGGR_V7_MAGIC.to_vec()).commit().1;
    let mut trailing_proof = encoded.clone();
    trailing_proof.push(0);
    assert!(decode_expected_root(&trailing_proof, &expected).is_err());
    let mut trailing_claim = expected;
    trailing_claim.push(0);
    assert!(decode_expected_root(&encoded, &trailing_claim).is_err());
  }
}
