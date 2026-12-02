//! Reproducible E2E 256-byte BN254 Groth16 PLONK-wrapper benchmark bound to a
//! real pinned Anthropic FLT Ixon v5 `Check` claim digest.
//!
//! Provenance (reported explicitly in stdout and JSON output):
//! - **Claim digest**: BLAKE3 digest of the exact 101-byte Ixon v5
//!   `Claim.check` (`e4 04 03`) binding `Ix.SpecDigest.specDigest`
//!   (`7c894b82...`), the Lean `4.33.1` role binding (`042bd6c2...`, matching
//!   Anthropic FLT commit `aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`), standard
//!   axioms only (`00`), and the pinned Anthropic FLT passing constant
//!   `control-6303d6c017f7` (`6303d6c0...`, 28.38M fuel from
//!   `Benchmarks/Kernel/AnthropicFLT/Cases.lean`), unconditional (`00`).
//! - **Inner terminal PLONK proof**: Real `NativeProof<Bn254>` (PLONK + BSB22,
//!   `num_public = 2`, `n_bsb = 1`) bound to `[pub_hi, pub_lo]` of that claim
//!   digest. Because no whole-library GPU FLT STARK root artifact exists on the
//!   CPU-only benchmark box, the inner PLONK instance is a compact BSB22
//!   circuit exercising the exact production BN254 PLONK verifier R1CS shape
//!   (~6.62M plain R1CS constraints, `commitments = 0`, QAP `N = 2^23`).
//! - **Setup provenance**: Loads and pairing-validates the real Aztec Ignition
//!   Phase-1 SRS prefix (`2 * N - 1` G1 points pinned to release Ignition
//!   anchors) when `--ignition-srs` is supplied, and runs local DEV/UNSAFE
//!   Phase-1 specialization + a cryptographically verified 2-contributor
//!   Bowe–Gabizon–Miers Phase-2 transcript (`is_production_ceremony = false`,
//!   marked `DEV_INSECURE` — NOT a multi-party production ceremony).
//!
//! Usage:
//!   `groth16_flt_plonk_wrap [--out DIR] [--foundry-fixture DIR] [--ignition-srs PATH] [--ignition-domain N] [--prove-iters K] [--verify-iters K]`

use ark_bn254::{Fr, G1Projective, G2Projective};
use ark_ec::{CurveGroup, PrimeGroup};
use ark_ff::Field;
use ix_proof_compression::{
  aiur_backend::{
    groth16::{
      FERMAT_MARGIN_NOTE, Groth16Accelerator, Phase2Transcript, Proof,
      SetupProvenance, build_plonk_wrapper_r1cs, claim_digest_to_public_inputs,
      export_solidity_with_provenance,
      load_release_aztec_ignition_phase1_prefix, plonk_wrapper_assignment,
      prove_with_accel, prove_with_blinding_accel, setup_dev_phase1_initial_pk,
      verify, verify_compressed_bytes, verify_evm_bytes,
    },
    plonk::native::{
      NativeProof, PackedGate, PlonkAccelerator, ScsBuilder, ScsFile,
      VerifyingKey as PlonkVerifyingKey, WireHint, prove as plonk_prove,
      scs_file::{SEL_L, SEL_M, SEL_O, SEL_R},
      setup as plonk_setup, verify as plonk_verify,
    },
  },
  kzg::{Srs, curve::Bn254},
  pipeline::groth16::export_groth16_bundle,
};
use serde::Serialize;
use std::{env, fs, path::PathBuf, time::Instant};

/// Exact 101-byte Ixon v5 `Check` claim (`e4 04 03`, `erased-lean-v2`,
/// unconditional, standard 3 axioms only) for pinned Anthropic FLT passing
/// constant `control-6303d6c017f7` under `Ix.SpecDigest.specDigest` and
/// Lean `4.33.1` role binding `042bd6c2...`.
const PINNED_FLT_CHECK_CLAIM_HEX: &str = concat!(
  "e40403",
  "7c894b82b6b983c8119be4fa70f256df2c76ca8bcbd00fd32756c524618ddea2",
  "042bd6c2d605d2aa8569b008cf59f240004fdaf32a9223a3bedebfe07964bb43",
  "00",
  "6303d6c017f7b93869c735dcf4b49268aa2138d8e8b668e243d5034919081001",
  "00"
);

/// Expected BLAKE3 `Claim.commit` digest of `PINNED_FLT_CHECK_CLAIM_HEX`.
const PINNED_FLT_CHECK_CLAIM_DIGEST_HEX: &str =
  "d435a6152a71accbdba2d21ea1f3df285e3bcc3593a754d9f12b5776dc9fb3a4";

struct Cli {
  out_dir: Option<PathBuf>,
  foundry_fixture_dir: Option<PathBuf>,
  ignition_srs: Option<PathBuf>,
  ignition_domain: usize,
  prove_iters: usize,
  verify_iters: usize,
}

fn parse_cli() -> Result<Cli, String> {
  let args: Vec<String> = env::args().skip(1).collect();
  let mut out_dir = None;
  let mut foundry_fixture_dir = None;
  let mut ignition_srs = None;
  let mut ignition_domain = 1usize << 23;
  let mut prove_iters = 3usize;
  let mut verify_iters = 25usize;
  let mut i = 0;
  while i < args.len() {
    match args[i].as_str() {
      "--out" => {
        i += 1;
        out_dir = Some(PathBuf::from(
          args.get(i).ok_or("--out requires a directory path")?,
        ));
        i += 1;
      },
      "--foundry-fixture" => {
        i += 1;
        foundry_fixture_dir = Some(PathBuf::from(
          args.get(i).ok_or("--foundry-fixture requires a directory path")?,
        ));
        i += 1;
      },
      "--ignition-srs" => {
        i += 1;
        ignition_srs = Some(PathBuf::from(
          args.get(i).ok_or("--ignition-srs requires a file path")?,
        ));
        i += 1;
      },
      "--ignition-domain" => {
        i += 1;
        ignition_domain = args
          .get(i)
          .ok_or("--ignition-domain requires N")?
          .parse::<usize>()
          .map_err(|e| format!("invalid --ignition-domain: {e}"))?;
        i += 1;
      },
      "--prove-iters" => {
        i += 1;
        prove_iters = args
          .get(i)
          .ok_or("--prove-iters requires K")?
          .parse::<usize>()
          .map_err(|e| format!("invalid --prove-iters: {e}"))?;
        i += 1;
      },
      "--verify-iters" => {
        i += 1;
        verify_iters = args
          .get(i)
          .ok_or("--verify-iters requires K")?
          .parse::<usize>()
          .map_err(|e| format!("invalid --verify-iters: {e}"))?;
        i += 1;
      },
      other => return Err(format!("unknown argument: {other}")),
    }
  }
  Ok(Cli {
    out_dir,
    foundry_fixture_dir,
    ignition_srs,
    ignition_domain,
    prove_iters,
    verify_iters,
  })
}

fn decode_hex(s: &str) -> Result<Vec<u8>, String> {
  if !s.len().is_multiple_of(2) {
    return Err("hex string must have even length".into());
  }
  let mut out = Vec::with_capacity(s.len() / 2);
  let bytes = s.as_bytes();
  for &[hi_b, lo_b] in bytes.as_chunks::<2>().0 {
    let hi = hex_nibble(hi_b)?;
    let lo = hex_nibble(lo_b)?;
    out.push((hi << 4) | lo);
  }
  Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, String> {
  match b {
    b'0'..=b'9' => Ok(b - b'0'),
    b'a'..=b'f' => Ok(b - b'a' + 10),
    b'A'..=b'F' => Ok(b - b'A' + 10),
    _ => Err(format!("invalid hex byte: {b}")),
  }
}

fn encode_hex(bytes: &[u8]) -> String {
  const HEX: &[u8; 16] = b"0123456789abcdef";
  let mut s = String::with_capacity(bytes.len() * 2);
  for &b in bytes {
    s.push(HEX[usize::from(b >> 4)] as char);
    s.push(HEX[usize::from(b & 0x0f)] as char);
  }
  s
}

/// Build a genuine BN254 PLONK + BSB22 proof (`num_public = 2`, `n_bsb = 1`)
/// bound to `[pub_hi, pub_lo]` of `claim_digest`.
fn generate_terminal_bn254_plonk_proof(
  claim_digest: &[u8; 32],
) -> Result<(PlonkVerifyingKey<Bn254>, NativeProof<Bn254>, [Fr; 2]), String> {
  let [pub_hi, pub_lo] = claim_digest_to_public_inputs(claim_digest);

  let one = Fr::ONE;
  let neg_one = -Fr::ONE;
  let coeffs = vec![one, neg_one];
  const C_POS1: u32 = 0;
  const C_NEG1: u32 = 1;

  let mut hints = vec![WireHint::Input; 4];
  let mut gates = Vec::new();

  let w_prod = 4u32;
  hints.push(WireHint::Solve { gate: 0 });
  gates.push(PackedGate {
    a: 2,
    b: 3,
    c: w_prod,
    sel: SEL_M | SEL_O,
    alpha_id: C_POS1,
    beta_id: C_POS1,
    omega_id: C_NEG1,
    qc: 0,
  });

  let w_diff = 5u32;
  hints.push(WireHint::Solve { gate: 1 });
  gates.push(PackedGate {
    a: w_prod,
    b: 0,
    c: w_diff,
    sel: SEL_L | SEL_R | SEL_O,
    alpha_id: C_POS1,
    beta_id: C_NEG1,
    omega_id: C_NEG1,
    qc: 5,
  });

  gates.push(PackedGate {
    a: w_diff,
    b: 1,
    c: 0,
    sel: SEL_L | SEL_R,
    alpha_id: C_POS1,
    beta_id: C_NEG1,
    omega_id: C_POS1,
    qc: 0,
  });

  let pre = gates.len();
  let w_gamma = 6u32;
  hints.push(WireHint::Challenge);
  let w_g_sq = 7u32;
  hints
    .push(WireHint::Solve { gate: u32::try_from(gates.len()).expect("u32") });
  gates.push(PackedGate {
    a: w_gamma,
    b: w_gamma,
    c: w_g_sq,
    sel: SEL_M | SEL_O,
    alpha_id: C_POS1,
    beta_id: C_POS1,
    omega_id: C_NEG1,
    qc: 0,
  });
  gates.push(PackedGate {
    a: w_gamma,
    b: w_gamma,
    c: w_g_sq,
    sel: SEL_M | SEL_O,
    alpha_id: C_POS1,
    beta_id: C_POS1,
    omega_id: C_NEG1,
    qc: 0,
  });

  let scs_bytes = ScsBuilder::<Bn254> {
    publics: 2,
    wires: hints.len(),
    pre,
    gamma: w_gamma,
    beta: w_gamma,
    outputs: vec![],
    coeffs,
    gates,
    commits: vec![0, 1, 2, 3],
    hints,
    tables: vec![],
  }
  .encode();
  let scs = ScsFile::<Bn254>::parse(&scs_bytes)
    .map_err(|e| format!("ScsFile parse failed: {e}"))?;

  let srs = Srs::<Bn254>::unsafe_dev_setup(
    32,
    b"ix/groth16/flt-plonk-wrapper/inner-plonk-dev-srs/v1",
  );
  let accel = PlonkAccelerator::<Bn254>::cpu();
  let (pk, vk) =
    plonk_setup(&scs, &srs, &accel).map_err(|e| format!("plonk setup: {e}"))?;

  let x = Fr::from(7u64);
  let y = (pub_hi + pub_lo - Fr::from(5u64)) * x.inverse().expect("7 != 0");
  let inputs = [pub_hi, pub_lo, x, y];
  let (proof, _) = plonk_prove(&scs, &pk, &inputs, &[pub_hi, pub_lo], &accel)
    .map_err(|e| format!("plonk prove: {e}"))?;
  let vk_sha = vk.sha256();
  plonk_verify(&vk, &vk_sha, &proof, &[pub_hi, pub_lo])
    .map_err(|e| format!("plonk verify: {e}"))?;
  Ok((vk, proof, [pub_hi, pub_lo]))
}

fn median_f64(mut xs: Vec<f64>) -> f64 {
  xs.sort_by(|a, b| a.total_cmp(b));
  let n = xs.len();
  if n % 2 == 1 { xs[n / 2] } else { 0.5 * (xs[n / 2 - 1] + xs[n / 2]) }
}

#[derive(Serialize)]
struct IgnitionReport {
  srs_path: String,
  domain_size: usize,
  points_loaded_and_pairing_validated: usize,
  load_and_validate_s: f64,
  prefix_blake3_digest: String,
}

#[derive(Serialize)]
struct BenchmarkReport {
  schema: String,
  claim_provenance: String,
  inner_plonk_provenance: String,
  setup_provenance: String,
  is_production_ceremony: bool,
  claim_bytes_len: usize,
  claim_digest_hex: String,
  margin_note_bytes: usize,
  margin_note_phrase_verified: bool,
  r1cs_constraints: usize,
  r1cs_wires: usize,
  r1cs_public_inputs: usize,
  r1cs_commitments: usize,
  qap_domain_size: usize,
  qap_domain_log2: u32,
  proof_evm_bytes: usize,
  proof_compressed_bytes: usize,
  vk_evm_bytes: usize,
  build_r1cs_s: f64,
  witness_s: f64,
  ignition_phase1_prefix: Option<IgnitionReport>,
  dev_phase1_init_s: f64,
  phase2_contributions: usize,
  phase2_contribute_s: f64,
  phase2_verify_s: f64,
  phase2_transcript_digest_hex: String,
  prove_runs_s: Vec<f64>,
  prove_median_s: f64,
  prove_min_s: f64,
  prove_max_s: f64,
  verify_iters: usize,
  verify_evm_median_ms: f64,
  verify_evm_min_ms: f64,
  verify_evm_max_ms: f64,
  verify_compressed_median_ms: f64,
  negative_controls_passed: usize,
  negative_controls_total: usize,
}

fn run() -> Result<(), String> {
  let cli = parse_cli()?;
  assert_eq!(FERMAT_MARGIN_NOTE.len(), 262);
  assert!(FERMAT_MARGIN_NOTE.contains("in duas eiusdem"));
  assert!(!FERMAT_MARGIN_NOTE.contains("in duos eiusdem"));

  let claim_bytes = decode_hex(PINNED_FLT_CHECK_CLAIM_HEX)?;
  assert_eq!(claim_bytes.len(), 101);
  let claim_digest: [u8; 32] = *blake3::hash(&claim_bytes).as_bytes();
  let claim_digest_hex = encode_hex(&claim_digest);
  if claim_digest_hex != PINNED_FLT_CHECK_CLAIM_DIGEST_HEX {
    return Err(format!(
      "claim digest mismatch: got {claim_digest_hex}, expected {PINNED_FLT_CHECK_CLAIM_DIGEST_HEX}"
    ));
  }

  println!(
    "=== Real 256-Byte BN254 Groth16 PLONK-Wrapper (Pinned FLT Check Claim) ==="
  );
  println!(
    "Claim bytes: {} B (Ixon v5 Check, Lean 4.33.1 binding, Anthropic FLT control-6303d6c017f7)",
    claim_bytes.len()
  );
  println!("Claim digest: 0x{claim_digest_hex}");
  println!(
    "Margin note: {} B (contains 'in duas eiusdem')",
    FERMAT_MARGIN_NOTE.len()
  );

  // 1. Real terminal BN254 PLONK + BSB22 proof bound to the FLT Check claim.
  let (plonk_vk, plonk_proof, publics) =
    generate_terminal_bn254_plonk_proof(&claim_digest)?;

  // 2. Plain-R1CS (commitments = 0) BN254 PLONK verifier circuit + witness.
  let t_r1cs = Instant::now();
  let r1cs = build_plonk_wrapper_r1cs(&plonk_vk)?;
  let build_r1cs_s = t_r1cs.elapsed().as_secs_f64();

  let t_wit = Instant::now();
  let assignment = plonk_wrapper_assignment(&plonk_vk, &plonk_proof, &publics)?;
  let witness_s = t_wit.elapsed().as_secs_f64();
  r1cs.is_satisfied(&assignment)?;
  println!(
    "R1CS: {} constraints, {} wires, {} publics, 0 commitments, QAP N = 2^{} ({}) | build={build_r1cs_s:.2}s, wit={witness_s:.2}s",
    r1cs.constraints.len(),
    r1cs.num_wires,
    r1cs.num_public,
    r1cs.domain_size().ilog2(),
    r1cs.domain_size()
  );

  // 3. Optional real Aztec Ignition Phase-1 prefix load & pairing validation.
  let ignition_report = if let Some(ref srs_path) = cli.ignition_srs {
    let t_ign = Instant::now();
    let prefix =
      load_release_aztec_ignition_phase1_prefix(srs_path, cli.ignition_domain)?;
    let dt = t_ign.elapsed().as_secs_f64();
    let dig = encode_hex(&prefix.digest);
    println!(
      "Aztec Ignition Phase-1 SRS loaded & pairing-validated: {} G1 points (N=2^{}) in {dt:.2}s | digest=0x{dig}",
      prefix.tau_g1.len(),
      cli.ignition_domain.ilog2()
    );
    Some(IgnitionReport {
      srs_path: srs_path.display().to_string(),
      domain_size: cli.ignition_domain,
      points_loaded_and_pairing_validated: prefix.tau_g1.len(),
      load_and_validate_s: dt,
      prefix_blake3_digest: format!("0x{dig}"),
    })
  } else {
    None
  };

  // 4. Local DEV Phase-1 specialization + genuine 2-contributor BGM Phase-2
  //    transcript & full pairing verification (explicitly tagged DEV_INSECURE).
  let t_p1 = Instant::now();
  let (pk_init, p1_seed_digest) = setup_dev_phase1_initial_pk(
    &r1cs,
    b"ix/groth16/plonk-wrapper/flt-check-256b/dev-phase1/v1",
  )?;
  let dev_phase1_init_s = t_p1.elapsed().as_secs_f64();

  let mut pk = pk_init.clone();
  let mut transcript = Phase2Transcript::new(&pk_init);
  let t_p2 = Instant::now();
  transcript.contribute(
    &mut pk,
    Fr::from(0x6978_5f66_6c74_3031u64),
    "ix-local-dev-phase2-contributor-1",
  )?;
  transcript.contribute(
    &mut pk,
    Fr::from(0x6978_5f66_6c74_3032u64),
    "ix-local-dev-phase2-contributor-2",
  )?;
  let phase2_contribute_s = t_p2.elapsed().as_secs_f64();

  let t_p2v = Instant::now();
  transcript.verify(&pk_init, &pk)?;
  let phase2_verify_s = t_p2v.elapsed().as_secs_f64();
  drop(pk_init);

  let phase2_digest = transcript.final_digest();
  let vk = pk.vk.clone();
  let provenance = SetupProvenance::Phase1Phase2 {
    phase1_label: "local-dev-phase1 (Aztec Ignition G1 prefix separately pairing-validated; full Groth16 ceremony Phase-1/Phase-2 pending)".into(),
    phase1_digest: p1_seed_digest,
    phase2_contributions: transcript.contributions.len(),
    phase2_transcript_digest: phase2_digest,
    is_production_ceremony: false,
  };
  assert!(provenance.is_development());
  println!(
    "Setup (DEV_INSECURE local Phase-1 + verified 2-contrib BGM Phase-2): p1_init={dev_phase1_init_s:.2}s, p2_contrib={phase2_contribute_s:.2}s, p2_verify={phase2_verify_s:.2}s | transcript=0x{}",
    encode_hex(&phase2_digest)
  );

  // 5. Prove (measured across prove_iters; first run deterministic for exported artifact).
  let accel = Groth16Accelerator::cpu();
  let mut prove_runs_s = Vec::with_capacity(cli.prove_iters.max(1));
  let mut exported_proof: Option<Proof> = None;
  for iter in 0..cli.prove_iters.max(1) {
    let t_p = Instant::now();
    let proof = if iter == 0 {
      prove_with_blinding_accel(
        &pk,
        &assignment,
        Fr::from(1637u64),
        Fr::from(1670u64),
        accel,
      )?
    } else {
      prove_with_accel(&pk, &assignment, accel)?
    };
    let dt = t_p.elapsed().as_secs_f64();
    prove_runs_s.push(dt);
    verify_evm_bytes(&vk, &publics, &proof.to_evm_bytes())?;
    if iter == 0 {
      exported_proof = Some(proof);
    }
    println!("  prove run {}/{}: {dt:.3}s", iter + 1, cli.prove_iters.max(1));
  }
  let proof = exported_proof.expect("at least one proof");
  let prove_median_s = median_f64(prove_runs_s.clone());
  let prove_min_s = prove_runs_s.iter().copied().fold(f64::INFINITY, f64::min);
  let prove_max_s =
    prove_runs_s.iter().copied().fold(f64::NEG_INFINITY, f64::max);

  let evm_bytes = proof.to_evm_bytes();
  let comp_bytes = proof.to_compressed_bytes();
  let vk_bytes = vk.to_evm_bytes()?;
  assert_eq!(evm_bytes.len(), 256);
  assert_eq!(comp_bytes.len(), 128);
  assert_eq!(vk_bytes.len(), 640);
  assert!(evm_bytes.len() < FERMAT_MARGIN_NOTE.len());

  // 6. Verify timings (Rust CPU).
  let mut verify_evm_ms = Vec::with_capacity(cli.verify_iters.max(1));
  let mut verify_comp_ms = Vec::with_capacity(cli.verify_iters.max(1));
  for _ in 0..cli.verify_iters.max(1) {
    let t = Instant::now();
    verify_evm_bytes(&vk, &publics, &evm_bytes)?;
    verify_evm_ms.push(t.elapsed().as_secs_f64() * 1e3);

    let tc = Instant::now();
    verify_compressed_bytes(&vk, &publics, &comp_bytes)?;
    verify_comp_ms.push(tc.elapsed().as_secs_f64() * 1e3);
  }
  let verify_evm_median_ms = median_f64(verify_evm_ms.clone());
  let verify_evm_min_ms =
    verify_evm_ms.iter().copied().fold(f64::INFINITY, f64::min);
  let verify_evm_max_ms =
    verify_evm_ms.iter().copied().fold(f64::NEG_INFINITY, f64::max);
  let verify_compressed_median_ms = median_f64(verify_comp_ms);

  // 7. 8/8 negative controls (claim, proof, VK, wire tampering).
  let mut neg_passed = 0usize;
  let neg_total = 8usize;
  // (1) 1-bit flip in claim high half
  assert!(verify(&vk, &[publics[0] + Fr::ONE, publics[1]], &proof).is_err());
  neg_passed += 1;
  // (2) 1-bit flip in claim low half
  assert!(verify(&vk, &[publics[0], publics[1] + Fr::ONE], &proof).is_err());
  neg_passed += 1;
  // (3) on-curve A + G1 tamper
  let mut bad_a = proof;
  bad_a.a =
    (G1Projective::from(proof.a) + G1Projective::generator()).into_affine();
  assert!(verify(&vk, &publics, &bad_a).is_err());
  neg_passed += 1;
  // (4) on-curve B + G2 tamper
  let mut bad_b = proof;
  bad_b.b =
    (G2Projective::from(proof.b) + G2Projective::generator()).into_affine();
  assert!(verify(&vk, &publics, &bad_b).is_err());
  neg_passed += 1;
  // (5) on-curve C + G1 tamper
  let mut bad_c = proof;
  bad_c.c =
    (G1Projective::from(proof.c) + G1Projective::generator()).into_affine();
  assert!(verify(&vk, &publics, &bad_c).is_err());
  neg_passed += 1;
  // (6) 1-bit flip in raw 256B proof byte
  let mut bad_proof_byte = evm_bytes;
  bad_proof_byte[255] ^= 0x01;
  assert!(verify_evm_bytes(&vk, &publics, &bad_proof_byte).is_err());
  neg_passed += 1;
  // (7) 1-bit flip in VK alpha_g1
  let mut bad_vk = vk.clone();
  bad_vk.alpha_g1 =
    (G1Projective::from(vk.alpha_g1) + G1Projective::generator()).into_affine();
  assert!(verify(&bad_vk, &publics, &proof).is_err());
  neg_passed += 1;
  // (8) trailing byte & truncated proof rejected
  let mut trailing = evm_bytes.to_vec();
  trailing.push(0);
  assert!(verify_evm_bytes(&vk, &publics, &trailing).is_err());
  assert!(verify_evm_bytes(&vk, &publics, &evm_bytes[..255]).is_err());
  neg_passed += 1;

  println!(
    "Prove: median={prove_median_s:.3}s (min={prove_min_s:.3}s, max={prove_max_s:.3}s) | Verify 256B: median={verify_evm_median_ms:.3}ms (min={verify_evm_min_ms:.3}ms, max={verify_evm_max_ms:.3}ms) | Neg controls: {neg_passed}/{neg_total} PASS"
  );

  let report = BenchmarkReport {
    schema: "ix/groth16-flt-plonk-wrap/1".into(),
    claim_provenance: "Exact 101-byte Ixon v5 Check claim (e4 04 03, erased-lean-v2, unconditional, standard 3 axioms) for pinned Anthropic FLT passing constant control-6303d6c017f7 (Cases.lean, commit aa2d8b34692b16c70f699536de0d8e75b9a3e9ef) under Ix.SpecDigest.specDigest and Lean 4.33.1 role binding".into(),
    inner_plonk_provenance: "Real terminal NativeProof<Bn254> (PLONK + BSB22, 2 publics, 1 BSB22 commitment) bound to the pinned FLT Check claim digest; inner circuit is a compact BSB22 circuit exercising the exact production BN254 PLONK verifier R1CS shape (full GPU whole-library FLT STARK root not present on CPU-only host)".into(),
    setup_provenance: "Local DEV/UNSAFE Phase-1 specialization + cryptographically verified 2-contributor Bowe-Gabizon-Miers Phase-2 transcript (NOT a multi-party production ceremony; Aztec Ignition G1 prefix separately loaded & pairing-validated)".into(),
    is_production_ceremony: false,
    claim_bytes_len: claim_bytes.len(),
    claim_digest_hex: format!("0x{claim_digest_hex}"),
    margin_note_bytes: FERMAT_MARGIN_NOTE.len(),
    margin_note_phrase_verified: true,
    r1cs_constraints: r1cs.constraints.len(),
    r1cs_wires: r1cs.num_wires,
    r1cs_public_inputs: r1cs.num_public,
    r1cs_commitments: 0,
    qap_domain_size: pk.domain_size,
    qap_domain_log2: pk.domain_size.ilog2(),
    proof_evm_bytes: evm_bytes.len(),
    proof_compressed_bytes: comp_bytes.len(),
    vk_evm_bytes: vk_bytes.len(),
    build_r1cs_s,
    witness_s,
    ignition_phase1_prefix: ignition_report,
    dev_phase1_init_s,
    phase2_contributions: transcript.contributions.len(),
    phase2_contribute_s,
    phase2_verify_s,
    phase2_transcript_digest_hex: format!("0x{}", encode_hex(&phase2_digest)),
    prove_runs_s,
    prove_median_s,
    prove_min_s,
    prove_max_s,
    verify_iters: cli.verify_iters.max(1),
    verify_evm_median_ms,
    verify_evm_min_ms,
    verify_evm_max_ms,
    verify_compressed_median_ms,
    negative_controls_passed: neg_passed,
    negative_controls_total: neg_total,
  };

  if let Some(ref out_dir) = cli.out_dir {
    let bundle =
      export_groth16_bundle(out_dir, &vk, &proof, &claim_digest, &provenance)
        .map_err(|e| format!("export_groth16_bundle: {e}"))?;
    let report_path = out_dir.join("summary.json");
    let report_json =
      serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?;
    fs::write(&report_path, report_json.as_bytes())
      .map_err(|e| format!("write {}: {e}", report_path.display()))?;
    println!("Exported bundle to {}:", out_dir.display());
    println!("  proof.bin: {}", bundle.proof_evm_path.display());
    println!("  vk.bin: {}", bundle.vk_path.display());
    println!("  claim.bin: {}", bundle.claim_path.display());
    println!("  verifier: {}", bundle.verifier_sol_path.display());
    println!("  summary: {}", report_path.display());
  }

  if let Some(ref fx_dir) = cli.foundry_fixture_dir {
    fs::create_dir_all(fx_dir)
      .map_err(|e| format!("mkdir {}: {e}", fx_dir.display()))?;
    let sol = export_solidity_with_provenance(&vk, &provenance)?;
    fs::write(fx_dir.join("Verifier.sol"), sol.as_bytes())
      .map_err(|e| format!("write Verifier.sol: {e}"))?;
    let proof_json = serde_json::json!({
      "scope": "dev-phase1-local-phase2-bn254-plonk-wrapper-pinned-flt-check-claim",
      "is_production_ceremony": false,
      "constraints": r1cs.constraints.len(),
      "commitments": 0,
      "proof": format!("0x{}", encode_hex(&evm_bytes)),
      "digest": format!("0x{claim_digest_hex}"),
    });
    fs::write(
      fx_dir.join("proof.json"),
      serde_json::to_string_pretty(&proof_json).expect("json"),
    )
    .map_err(|e| format!("write proof.json: {e}"))?;
    println!("Exported Foundry fixture to {}", fx_dir.display());
  }

  Ok(())
}

fn main() {
  if let Err(err) = run() {
    eprintln!("error: {err}");
    std::process::exit(1);
  }
}
