//! Integration tests of the KZG backend, as one test binary.
mod kzg;
mod kzg_sharding;
mod kzg_streaming;

use ix_proof_compression::{aiur_backend::kzg::lookup_group_size, kzg::Scalar};
use multi_stark::{plonkish::MultiStarkCircuit, system::CircuitInputs};

/// The circuit inputs of `circuit`, each with the cheapest lookup group size
/// whose quotient stays within `quotient_budget`.
pub(crate) fn kzg_circuit_inputs(
  circuit: &MultiStarkCircuit<Scalar>,
  quotient_budget: usize,
) -> Vec<CircuitInputs<Scalar>> {
  circuit
    .circuit_inputs()
    .into_iter()
    .map(|mut input| {
      input.lookup_group_size =
        lookup_group_size(&input, Some(quotient_budget)).unwrap();
      input
    })
    .collect()
}
