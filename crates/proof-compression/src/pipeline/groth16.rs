//! Legacy pipeline Groth16 proof tags and packet bounds for BN254 and
//! BLS12-381.
//!
//! Go/gnark proving and verification in this legacy pipeline module have been
//! retired and removed; use the pure-Rust Groth16 backend in
//! `crate::aiur_backend::groth16`.

use super::{Result, setup::SetupClass, statement, verifying_keys};
use crate::aiur_backend::{
  groth16::{
    Groth16Accelerator, Proof as Groth16Proof, ProvingKey as Groth16ProvingKey,
    SetupProvenance, VerifyingKey as Groth16VerifyingKey,
    claim_digest_to_public_inputs, export_solidity_with_provenance,
    plonk_wrapper_assignment, prove_with_accel, solidity_filename,
    verify_compressed_bytes, verify_evm_bytes,
  },
  plonk::native::{
    NativeProof as PlonkNativeProof, VerifyingKey as PlonkVerifyingKey,
  },
};
#[cfg(feature = "groth16")]
use crate::kzg::curve::Curve;
use crate::kzg::curve::{Bls12381, Bn254, KzgCurve};
use std::fs;
use std::path::{Path, PathBuf};

/// Verbatim `IxGroth16Verifier.sol` facade contract accepting 256-byte plain
/// Groth16 proofs (`commitments = 0`) and 32-byte `expectedClaimDigest`.
pub const IX_GROTH16_VERIFIER_SOL: &str =
  include_str!("../../../../contracts/groth16/src/IxGroth16Verifier.sol");

/// Release-pinned Aztec Ignition BN254 verifier parameters (crate-internal
/// helper for Groth16 Phase-1 SRS anchor binding).
pub(crate) fn release_ignition_parameters() -> Result<crate::kzg::VerifierParams>
{
  verifying_keys::ignition_parameters()
}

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
  groth16_pk: &Groth16ProvingKey,
  accel: Groth16Accelerator,
) -> Result<Groth16Proof> {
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
///   `IxCCAiur/Compression/Groth16X86.lean`)
/// - `claim.bin`: exact 32-byte `expectedClaimDigest`
/// - `Groth16Verifier.sol` or `Groth16Verifier.DEV_INSECURE.sol` (per `provenance`)
/// - `IxGroth16Verifier.sol`: facade contract enforcing `_reverse128` claim binding.
pub fn export_groth16_bundle(
  out_dir: &Path,
  vk: &Groth16VerifyingKey,
  proof: &Groth16Proof,
  claim_digest: &[u8; 32],
  provenance: &SetupProvenance,
) -> Result<ExportedGroth16Bundle> {
  if vk.num_public_inputs() != 2 {
    return Err(
      format!(
        "export_groth16_bundle requires 2 public inputs ([pub_hi, pub_lo]), got {}",
        vk.num_public_inputs()
      )
      .into(),
    );
  }
  let public_inputs = claim_digest_to_public_inputs(claim_digest);
  let evm_bytes = proof.to_evm_bytes();
  let compressed_bytes = proof.to_compressed_bytes();
  verify_evm_bytes(vk, &public_inputs, &evm_bytes)?;
  verify_compressed_bytes(vk, &public_inputs, &compressed_bytes)?;

  let vk_bytes = vk.to_evm_bytes()?;
  let verifier_sol = export_solidity_with_provenance(vk, provenance)?;
  let verifier_filename = solidity_filename(provenance.is_development());

  fs::create_dir_all(out_dir)?;
  let proof_evm_path = out_dir.join("proof.bin");
  let proof_compressed_path = out_dir.join("proof.compressed.bin");
  let vk_path = out_dir.join("vk.bin");
  let claim_path = out_dir.join("claim.bin");
  let verifier_sol_path = out_dir.join(verifier_filename);
  let ix_wrapper_sol_path = out_dir.join("IxGroth16Verifier.sol");

  fs::write(&proof_evm_path, evm_bytes)?;
  fs::write(&proof_compressed_path, compressed_bytes)?;
  fs::write(&vk_path, vk_bytes)?;
  fs::write(&claim_path, claim_digest)?;
  fs::write(&verifier_sol_path, verifier_sol.as_bytes())?;
  fs::write(&ix_wrapper_sol_path, IX_GROTH16_VERIFIER_SOL.as_bytes())?;

  Ok(ExportedGroth16Bundle {
    proof_evm_path,
    proof_compressed_path,
    vk_path,
    claim_path,
    verifier_sol_path,
    ix_wrapper_sol_path,
  })
}

pub(super) const PROOF_TAG: &[u8; 8] = Bn254::GROTH16_PROOF_TAG;
pub(super) const BLS12_381_PROOF_TAG: &[u8; 8] = Bls12381::GROTH16_PROOF_TAG;

const RETIRED_ERROR: &str = "legacy Go/gnark pipeline Groth16 has been retired \
  and removed; use the pure-Rust Groth16 backend in aiur_backend::groth16";

pub(super) fn retired_error() -> Box<dyn std::error::Error> {
  RETIRED_ERROR.into()
}

fn check_length_for<C: KzgCurve>(packet: &[u8]) -> Result<()> {
  if packet.len() != C::GROTH16_PROOF_BYTES_NO_COMMIT + 32
    && packet.len() != C::GROTH16_PROOF_BYTES_WITH_COMMIT + 32
  {
    return Err("invalid Groth16 packet length".into());
  }
  Ok(())
}

pub(super) fn verify(
  packet: &[u8],
  _claim: &[u8],
  _allow_development: bool,
) -> Result<SetupClass> {
  check_length_for::<Bn254>(packet)?;
  Err(retired_error())
}

pub(super) fn verify_bls12_381(
  packet: &[u8],
  _claim: &[u8],
  _allow_development: bool,
) -> Result<SetupClass> {
  check_length_for::<Bls12381>(packet)?;
  Err(retired_error())
}

#[allow(clippy::extra_unused_type_parameters)]
pub(super) fn check_stage_for<C: KzgCurve>(
  _dir: &Path,
  _expected: &statement::Statement,
  _allow_development: bool,
  _bundled: bool,
  _verifier: &Path,
  _setup: &super::SetupConfig,
  _cache_root: &Path,
) -> Result<()> {
  Err(retired_error())
}

/// Retired legacy Go/gnark Groth16 compilation; use `aiur_backend::groth16`.
#[cfg(feature = "groth16")]
pub fn compile(_schema: &Path, _out: &Path) -> Result<()> {
  Err(retired_error())
}

/// Retired legacy Go/gnark Groth16 compilation; use `aiur_backend::groth16`.
#[cfg(feature = "groth16")]
pub fn compile_for_curve(
  _curve: Curve,
  _schema: &Path,
  _out: &Path,
) -> Result<()> {
  Err(retired_error())
}

/// Retired legacy Go/gnark Groth16 development setup; use
/// `aiur_backend::groth16`.
#[cfg(feature = "groth16")]
pub fn setup_development(_dir: &Path) -> Result<()> {
  Err(retired_error())
}

/// Retired legacy Go/gnark Groth16 development setup; use
/// `aiur_backend::groth16`.
#[cfg(feature = "groth16")]
pub fn setup_development_for_curve(_curve: Curve, _dir: &Path) -> Result<()> {
  Err(retired_error())
}

/// Retired legacy Go/gnark Groth16 MPC setup; use `aiur_backend::groth16`.
#[cfg(feature = "groth16")]
pub fn setup_mpc(_dir: &Path, _descriptor: &Path, _pin: &str) -> Result<()> {
  Err(retired_error())
}

/// Retired legacy Go/gnark Groth16 MPC setup; use `aiur_backend::groth16`.
#[cfg(feature = "groth16")]
pub fn setup_mpc_for_curve(
  _curve: Curve,
  _dir: &Path,
  _descriptor: &Path,
  _pin: &str,
) -> Result<()> {
  Err(retired_error())
}

/// Retired legacy Go/gnark Groth16 key import; use `aiur_backend::groth16`.
#[cfg(feature = "groth16")]
pub fn import(_dir: &Path, _descriptor: &Path, _pin: &str) -> Result<()> {
  Err(retired_error())
}

/// Retired legacy Go/gnark Groth16 key import; use `aiur_backend::groth16`.
#[cfg(feature = "groth16")]
pub fn import_for_curve(
  _curve: Curve,
  _dir: &Path,
  _descriptor: &Path,
  _pin: &str,
) -> Result<()> {
  Err(retired_error())
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn malformed_envelopes_fail_before_key_access() {
    assert_eq!(PROOF_TAG, b"IXBN\0\0\0\x03");
    assert_eq!(BLS12_381_PROOF_TAG, b"IXCMP\0\0\x06");
    for length in [0, 32, 195, 197, 227, 229, 1 << 20] {
      assert!(
        verify(&vec![0; length], b"claim", false)
          .unwrap_err()
          .to_string()
          .contains("packet length")
      );
    }
    for length in [0, 32, 275, 277, 323, 325, 1 << 20] {
      assert!(
        verify_bls12_381(&vec![0; length], b"claim", false)
          .unwrap_err()
          .to_string()
          .contains("packet length")
      );
    }
    for length in [
      Bn254::GROTH16_PROOF_BYTES_NO_COMMIT + 32,
      Bn254::GROTH16_PROOF_BYTES_WITH_COMMIT + 32,
    ] {
      let err =
        verify(&vec![0; length], b"claim", false).unwrap_err().to_string();
      assert!(
        err.contains("retired") && err.contains("aiur_backend::groth16"),
        "{err}"
      );
    }
    for length in [
      Bls12381::GROTH16_PROOF_BYTES_NO_COMMIT + 32,
      Bls12381::GROTH16_PROOF_BYTES_WITH_COMMIT + 32,
    ] {
      let err = verify_bls12_381(&vec![0; length], b"claim", false)
        .unwrap_err()
        .to_string();
      assert!(
        err.contains("retired") && err.contains("aiur_backend::groth16"),
        "{err}"
      );
    }
  }
}
