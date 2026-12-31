//! Small real proofs for testing recursive statement bindings. These systems
//! intentionally accept arbitrary digest arguments; they are not IxVM keys.
//! They use the production FRI parameters, as `stark-verifier fixture` does:
//! the recursive verifier refuses a child key below its security floors
//! (`StarkVerifier::verify_shard`, `aggr_assert_security_envelope`).
use aggregate_controller::protocol::encode_v7_range_statement;
use aiur::trace::stark::V7Parameters;
use multi_stark::{
  batch::ShardInput,
  expr::Expr,
  lookup::Lookup,
  p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64},
  p3_matrix::dense::RowMajorMatrix,
  system::{CircuitInputs, System, SystemWitness},
  types::{GoldilocksBlake2b512V7Config, Val},
};
use std::{error::Error, path::Path};

fn main() -> Result<(), Box<dyn Error>> {
  let cli: Vec<_> = std::env::args().collect();
  // The digest arguments, as an Ixon invocation (`aiur::artifact`).
  let args = aiur::library::io::Invocation::load(
    cli.get(1).ok_or("expected a digest-argument invocation")?.as_ref(),
  )?
  .args;
  if ![16, 32].contains(&args.len())
    || args.iter().any(|&x| x > u64::from(u32::MAX))
  {
    return Err("expected 16 or 32 canonical u32 digest words".into());
  }
  let out = Path::new(cli.get(2).ok_or("missing output directory")?);
  std::fs::create_dir_all(out)?;
  let params = V7Parameters::INNER_ARITY16_DEFAULT;
  let one = Expr::constant(Val::ONE);
  let mut lookup = vec![one.clone(), Expr::constant(Val::ZERO)];
  lookup.extend((0..u32::try_from(args.len())?).map(Expr::main));
  // The active row carries the single public lookup. Pad the remaining
  // rows so the codeword can fold to the production final polynomial.
  let width = args.len() + 1;
  let active = Expr::main(u32::try_from(args.len())?);
  let inputs = vec![CircuitInputs {
    main_width: width,
    constraints: vec![
      active.clone() * (active.clone() - one.clone()),
      Expr::IsFirstRow * (active.clone() - one),
      Expr::IsTransition * Expr::main_next(u32::try_from(args.len())?),
    ],
    lookups: vec![Lookup::pull(active, lookup)],
    ..Default::default()
  }];
  let (system, pk) = System::new(
    GoldilocksBlake2b512V7Config::new(params.commitment(), params.fri()),
    inputs,
  );
  let args: Vec<_> = args.into_iter().map(Val::from_u64).collect();
  let mut claim = vec![Val::ONE, Val::ZERO];
  claim.extend(&args);
  let claims = vec![claim];
  let mut trace = args;
  trace.push(Val::ONE);
  trace.resize(width << (params.log_final_poly_len + 1), Val::ZERO);
  let witness = SystemWitness::from_stage_1(
    vec![RowMajorMatrix::new(trace, width)],
    &system,
  );
  let proof = system.prove_batch(
    &pk,
    vec![ShardInput { claims: claims.clone(), witness }],
    vec![],
  );
  system
    .verify_batch(&proof)
    .map_err(|e| format!("fixture verification failed: {e:?}"))?;
  std::fs::write(
    out.join("key.bin"),
    stark_verifier::v7::v7_vk_to_bytes(&system, params)?,
  )?;
  std::fs::write(out.join("proof.bin"), proof.to_bytes()?)?;
  std::fs::write(
    out.join("claims.bin"),
    stark_verifier::claims_bytes(&claims),
  )?;
  // The range challenge commits to the headers, messages and claimed
  // values at z0. The individual proofs are supplied separately.
  let config =
    bincode::config::standard().with_little_endian().with_fixed_int_encoding();
  let preamble =
    bincode::serde::encode_to_vec((&proof.preamble, &proof.pinned), config)?;
  std::fs::write(out.join("preamble.bin"), &preamble)?;
  let digest = ix_common::address::Address::hash(&preamble);
  let [shard] = proof.proofs.as_slice() else {
    return Err("expected a one-shard fixture".into());
  };
  let total =
    shard.intermediate_accumulators.last().ok_or("missing residual")?;
  let coeffs: &[Val] = total.as_basis_coefficients_slice();
  let residual = <[Val; 5]>::try_from(coeffs)?.map(|v| v.as_canonical_u64());
  for hi in [0u64, 1] {
    let mut bytes = hi.to_le_bytes().to_vec();
    if hi == 1 {
      bytes.extend(shard.to_bytes()?);
    }
    std::fs::write(out.join(format!("range-{hi}.bin")), bytes)?;
    std::fs::write(
      out.join(format!("statement-{hi}.bin")),
      encode_v7_range_statement(
        digest.as_bytes(),
        0,
        hi,
        if hi == 1 { residual } else { [0; 5] },
      ),
    )?;
  }
  Ok(())
}
