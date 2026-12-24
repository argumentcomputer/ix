//! Wrapping a terminal BN254 PLONK proof in Groth16 and exporting the
//! verification bundle the Solidity and Lean verifiers consume.

use super::{
  Groth16Accelerator, Proof, ProvingKey, SetupProvenance, VerifyingKey,
  claim_digest_to_public_inputs, export_solidity_with_provenance,
  plonk_wrapper_assignment, prove_with_accel, solidity_filename,
  verify_compressed_bytes, verify_evm_bytes,
};
use crate::aiur_backend::plonk::native::{
  NativeProof as PlonkNativeProof, VerifyingKey as PlonkVerifyingKey,
};
use crate::kzg::curve::Bn254;
use std::fs;
use std::path::{Path, PathBuf};

/// Verbatim `IxGroth16Verifier.sol` facade contract accepting 256-byte plain
/// Groth16 proofs (`commitments = 0`) and 32-byte `expectedClaimDigest`.
pub const IX_GROTH16_VERIFIER_SOL: &str =
  include_str!("../../../../../contracts/groth16/src/IxGroth16Verifier.sol");

/// Paths produced by [`export_groth16_bundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportedGroth16Bundle {
  pub proof_evm_path: PathBuf,
  pub proof_compressed_path: PathBuf,
  pub vk_path: PathBuf,
  pub claim_path: PathBuf,
  pub verifier_sol_path: PathBuf,
  pub ix_wrapper_sol_path: PathBuf,
}

/// Wrap a terminal BN254 `NativeProof<Bn254>` for `claim_digest` into a sound
/// 256-byte uncompressed EVM / 128-byte compressed BN254 Groth16 proof
/// (`commitments = 0`, 2 public inputs `[pub_hi, pub_lo]`).
pub fn wrap_bn254_plonk_proof(
  plonk_vk: &PlonkVerifyingKey<Bn254>,
  plonk_proof: &PlonkNativeProof<Bn254>,
  claim_digest: &[u8; 32],
  groth16_pk: &ProvingKey,
  accel: Groth16Accelerator,
) -> Result<Proof, String> {
  let public_inputs = claim_digest_to_public_inputs(claim_digest);
  let assignment =
    plonk_wrapper_assignment(plonk_vk, plonk_proof, &public_inputs)?;
  let proof = prove_with_accel(groth16_pk, &assignment, accel)?;
  verify_evm_bytes(&groth16_pk.vk, &public_inputs, &proof.to_evm_bytes())?;
  verify_compressed_bytes(
    &groth16_pk.vk,
    &public_inputs,
    &proof.to_compressed_bytes(),
  )?;
  Ok(proof)
}

/// Verify and export a complete 256-byte Groth16 verification bundle to
/// `out_dir`:
/// - `proof.bin`: exact 256-byte uncompressed EIP-196/197 proof
/// - `proof.compressed.bin`: exact 128-byte canonical compressed proof
/// - `vk.bin`: canonical 640-byte EVM verifying key (compatible with
///   `IxCCAiur/IxCCAiur/Compression/Groth16X86.lean`)
/// - `claim.bin`: exact 32-byte `expectedClaimDigest`
/// - `Groth16Verifier.sol` or `Groth16Verifier.DEV_INSECURE.sol` (per `provenance`)
/// - `IxGroth16Verifier.sol`: facade contract enforcing `_reverse128` claim binding.
pub fn export_groth16_bundle(
  out_dir: &Path,
  vk: &VerifyingKey,
  proof: &Proof,
  claim_digest: &[u8; 32],
  provenance: &SetupProvenance,
) -> Result<ExportedGroth16Bundle, String> {
  if vk.num_public_inputs() != 2 {
    return Err(format!(
      "export_groth16_bundle requires 2 public inputs ([pub_hi, pub_lo]), got {}",
      vk.num_public_inputs()
    ));
  }
  let public_inputs = claim_digest_to_public_inputs(claim_digest);
  let evm_bytes = proof.to_evm_bytes();
  let compressed_bytes = proof.to_compressed_bytes();
  verify_evm_bytes(vk, &public_inputs, &evm_bytes)?;
  verify_compressed_bytes(vk, &public_inputs, &compressed_bytes)?;

  let vk_bytes = vk.to_evm_bytes()?;
  let verifier_sol = export_solidity_with_provenance(vk, provenance)?;
  let verifier_filename = solidity_filename(provenance.is_development());

  let proof_evm_path = out_dir.join("proof.bin");
  let proof_compressed_path = out_dir.join("proof.compressed.bin");
  let vk_path = out_dir.join("vk.bin");
  let claim_path = out_dir.join("claim.bin");
  let verifier_sol_path = out_dir.join(verifier_filename);
  let ix_wrapper_sol_path = out_dir.join("IxGroth16Verifier.sol");

  let write = |path: &Path, bytes: &[u8]| {
    fs::write(path, bytes)
      .map_err(|error| format!("write {}: {error}", path.display()))
  };
  fs::create_dir_all(out_dir)
    .map_err(|error| format!("create {}: {error}", out_dir.display()))?;
  write(&proof_evm_path, &evm_bytes)?;
  write(&proof_compressed_path, &compressed_bytes)?;
  write(&vk_path, &vk_bytes)?;
  write(&claim_path, claim_digest)?;
  write(&verifier_sol_path, verifier_sol.as_bytes())?;
  write(&ix_wrapper_sol_path, IX_GROTH16_VERIFIER_SOL.as_bytes())?;

  Ok(ExportedGroth16Bundle {
    proof_evm_path,
    proof_compressed_path,
    vk_path,
    claim_path,
    verifier_sol_path,
    ix_wrapper_sol_path,
  })
}
