//! Pure-Rust (+ optional Ix-CUDA `sppark`) BN254 Groth16 prover, verifier,
//! Solidity verifier generator, and 256-byte Fermat's Last Theorem Margin Note
//! demonstration circuit.
//!
//! Compiles and runs under default features with zero Go, CGo, or `bindgen`
//! dependencies.
//!
//! # Security Notice
//! - **Legacy / retired pairing endpoint (unsupported in production):** BN254
//!   provides only `~100` bits classical security (exTNFS) and `0` bits
//!   post-quantum security (Shor). `ix verify` unconditionally refuses Groth16
//!   envelopes; this module is retained only for academic demonstration
//!   (`docs/legacy-pairing.md`).
//! - [`setup_dev`] uses a deterministic BLAKE3 XOF trapdoor derivation and is
//!   explicitly **DEV / UNSAFE** (no trusted setup ceremony).

pub mod bundle;
pub mod fermat_demo;
pub mod nonnative_bn254;
pub mod plonk_wrapper_r1cs;
pub mod prover;
pub mod r1cs;
pub mod r1cs_builder;
pub mod setup;
pub mod solidity;
pub mod verifier;

#[cfg(test)]
mod tests;

pub use bundle::{
  ExportedGroth16Bundle, IX_GROTH16_VERIFIER_SOL, export_groth16_bundle,
  wrap_bn254_plonk_proof,
};
pub use fermat_demo::{
  FERMAT_DEMO_DEV_SEED, FERMAT_MARGIN_NOTE, FERMAT_VECTOR_FORMAT,
  FermatDemoVector, G1Decimal, G2Decimal, ProofDecimal, VerifyingKeyDecimal,
  claim_digest_to_public_inputs, default_fermat_claim_digest,
  export_fermat_vector, fermat_demo_assignment, fermat_demo_r1cs,
  public_inputs_to_claim_digest,
};
pub use plonk_wrapper_r1cs::{
  build_plonk_wrapper_both, build_plonk_wrapper_r1cs, plonk_wrapper_assignment,
  synthesize_plonk_wrapper,
};
pub use prover::{
  Groth16Accelerator, Proof, prove, prove_with_accel, prove_with_blinding,
  prove_with_blinding_accel,
};
pub use r1cs::{Constraint, LinearCombination, R1cs};
pub use setup::{
  IgnitionPhase1Prefix, Phase1Powers, Phase2Contribution, Phase2Transcript,
  ProvingKey, SetupProvenance, VerifyingKey, load_aztec_ignition_phase1_prefix,
  load_release_aztec_ignition_phase1_prefix, setup_dev,
  setup_dev_phase1_initial_pk, setup_dev_with_provenance,
  setup_from_phase1_phase2, specialize_phase1_to_initial_pk,
  verify_external_phase2_ceremony,
};
pub use solidity::{
  export_solidity, export_solidity_with_provenance, export_solidity_with_setup,
  solidity_filename,
};
pub use verifier::{
  decode_fq_be_canonical, decode_fr_be_canonical, decode_g1_evm, decode_g2_evm,
  verify, verify_compressed_bytes, verify_evm_bytes,
  verify_evm_bytes_raw_publics,
};
