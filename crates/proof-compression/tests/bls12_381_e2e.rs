//! CPU tests for individual stages of BLS12-381 proof compression.
//!
//! 1. **GL Stage (`PackedShplonkConfig<Bls12381>`)**: Aiur `TracePlan<Bls12381>`
//!    compiled, proved, and verified over BLS12-381 packed-SHPLONK with
//!    `IXAUSK02` / `IXAUSP01` / `IXAUCL01` wire serialization and tampered
//!    claim/proof negative controls.
//! 2. **Narrow Stage (`template::v2::Backend<Bls12381>` + `IXAUKG01` Policy +
//!    Bowe Subgroup Check)**: narrow-template `Backend<Bls12381>` proved and
//!    verified with `PackedShplonkConfig<Bls12381>`, authenticated `IXAUKG01`
//!    `PackedPolicy<Bls12381>` round-trip & anchor binding, and Bowe
//!    `[x^2]P = -psi(P)` prime-order G1 subgroup enforcement rejecting `(0, 2)`
//!    and `(4, y)` torsion points.
//! 3. **Terminal PLONK-SCS Stage (`NativeProver<Bls12381>`, `outputs == 0`) &
//!    `Bls12381PlonkVerifier.sol` Export**: normalized 32-byte root claim digest
//!    carried from the narrow stage into a self-contained BLS12-381 `WidePackage`
//!    and `ScsFile<Bls12381>`, proved and verified on CPU under both a dev SRS and
//!    the checked-in Filecoin `challenge_19` SRS fixture, asserting exact proof
//!    sizes (`749 B` native / `1,184 B` EVM EIP-2537), exporting
//!    `Bls12381PlonkVerifier.sol`, and rejecting tampered statements, tampered
//!    proofs, wrong VK digests, and BLS12-381 torsion points `(0, 2)`.
//! 4. **Filecoin SRS Loader Config & Exact Cheon `q`-SDH Pin**: verifies
//!    `load_filecoin_cache`, `FILECOIN_PUBLIC_MAX_DEGREE = 2^28 - 2`,
//!    `FILECOIN_CHEON_MAX_DIVISOR = 265_113_024` (`113.44b`), `FILECOIN_TAU_G1`
//!    / `FILECOIN_TAU_G2` pairing consistency, and fail-closed manifest pins.

use aiur::{
  FieldWord,
  artifact::WidePackage,
  bytecode::{
    Binary, CheckedProgram, Entry, Function, Instruction as I, Program, Type,
  },
  field::FieldBackend,
  trace::{
    Chip, ChipDepth, ColumnWrite, FunctionPlan, Polynomial, TraceArtifact,
    TracePlan,
  },
  value::IoType,
};
use ark_bls12_381::{Bls12_381, Fq, Fr, G1Affine, G1Projective, G2Affine};
use ark_ec::{AffineRepr, CurveGroup, PrimeGroup, pairing::Pairing};
use ark_ff::{BigInteger, Field, One, PrimeField, Zero};
use ark_serialize::CanonicalDeserialize;
use ix_proof_compression::{
  aiur_backend::{
    Bls12381, Bn254, bls12_381,
    compress_bn::PackedPolicy,
    g1,
    kzg::{Compiler, circuit_inputs},
    kzg_advice as wire, kzg_packed_advice as packed_wire,
    plonk::{
      native::{
        NativeProver, PackedGate, PlonkAccelerator, ScsBuilder, ScsFile,
        WireHint, domain_size_for_scs, export_solidity, prepare_to_dir,
        scs_file::{SEL_L, SEL_M, SEL_O, SEL_R},
        solidity::{DEV_SOLIDITY_CONTRACT, DEV_SOLIDITY_HEADER},
        solidity_filename_for_vk, verify_native_bytes, verify_solidity_bytes,
      },
      scs,
    },
    template::{
      fixed_slots, system_with_slots,
      v2::{Backend, Config},
    },
  },
  kzg::setup::SetupClass,
  kzg::{
    Srs, VerifierParams,
    curve::Bls12381 as Bls12381Curve,
    field::Bls12381Scalar,
    packed_shplonk::PackedShplonkConfig,
    srs::filecoin::{
      FILECOIN_CHEON_MAX_DIVISOR, FILECOIN_PREFIX_2P8_FIXTURE,
      FILECOIN_PREFIX_2P8_MANIFEST_BLAKE3, FILECOIN_PUBLIC_MAX_DEGREE,
      FILECOIN_TAU_G1, FILECOIN_TAU_G2, load_filecoin_cache,
    },
  },
};
use multi_stark::{
  config::ProofConfig,
  system::{System, SystemWitness},
};
use num_bigint::BigUint;
use sha2::{Digest, Sha256};
use std::{
  fs,
  path::{Path, PathBuf},
  sync::{
    Arc,
    atomic::{AtomicU64, Ordering},
  },
  time::Instant,
};

const TRACE_ENTRY: &str = "BN254Trace::run";
const TERMINAL_ENTRY: &str = "TerminalBLS::verify_root_claim";

/// Exact compressed native BLS12-381 PLONK + BSB22 (`k = 1`) proof byte length:
/// `8B magic + 1B curve + 4B bsb22_len + 10 * 48B G1 + 8 * 32B Fr = 749 B`.
const BLS12_381_NATIVE_PROOF_BYTES: usize = 749;
/// Exact uncompressed EVM EIP-2537 BLS12-381 PLONK + BSB22 (`k = 1`) proof byte
/// length: `10 * 96B G1 + 7 * 32B Fr = 1,184 B`.
const BLS12_381_EVM_PROOF_BYTES: usize = 1_184;

fn temp_dir(label: &str) -> PathBuf {
  static COUNTER: AtomicU64 = AtomicU64::new(0);
  let id = COUNTER.fetch_add(1, Ordering::Relaxed);
  let dir = std::env::temp_dir()
    .join(format!("ix-bls12381-e2e-{label}-{}-{id}", std::process::id()));
  let _ = fs::remove_dir_all(&dir);
  fs::create_dir_all(&dir).unwrap();
  dir
}

fn map_small_signed_word(w: FieldWord) -> FieldWord {
  let bn_neg1 = Bn254.to_word(Bn254.neg(Bn254.one()));
  let bls_neg1 = Bls12381.to_word(Bls12381.neg(Bls12381.one()));
  if w == bn_neg1 {
    return bls_neg1;
  }
  let limbs = w.limbs_le();
  assert!(
    limbs[1] == 0 && limbs[2] == 0 && limbs[3] == 0,
    "unexpected large BN254 constant in trace fixture: {limbs:?}"
  );
  w
}

fn map_poly(p: &mut Polynomial<FieldWord>) {
  match p {
    Polynomial::Const(w) => *w = map_small_signed_word(*w),
    Polynomial::Var(_) => {},
    Polynomial::Add(pair) | Polynomial::Sub(pair) | Polynomial::Mul(pair) => {
      map_poly(&mut pair[0]);
      map_poly(&mut pair[1]);
    },
  }
}

fn load_bls_trace_plan(clear_groups: bool) -> TracePlan<'static, Bls12381> {
  let mut package = WidePackage::decode(include_bytes!(
    "../../aiur/tests/fixtures/bn254-trace.ixa"
  ))
  .unwrap();
  package.program.modulus = Bls12381.modulus();
  for func in &mut package.program.functions {
    for instr in &mut func.code {
      if let I::Literal { value, .. } = instr {
        *value = map_small_signed_word(*value);
      }
    }
  }
  for table in &mut package.program.tables {
    for row in &mut table.rows {
      for cell in row {
        *cell = map_small_signed_word(*cell);
      }
    }
  }
  let mut trace = package.trace.unwrap();
  trace.modulus = Bls12381.modulus();
  for func in &mut trace.functions {
    for w in &mut func.writes {
      map_poly(&mut w.guard);
    }
  }
  for chip in &mut trace.chips {
    for c in &mut chip.constraints {
      map_poly(c);
    }
    for s in &mut chip.sends {
      map_poly(&mut s.enable);
      for arg in &mut s.args {
        map_poly(arg);
      }
    }
    for m in &mut chip.memory {
      map_poly(&mut m.enable);
      map_poly(&mut m.address);
      for val in &mut m.values {
        map_poly(val);
      }
    }
  }
  if clear_groups {
    trace.groups.clear();
  }
  let mut checked: CheckedProgram<Bls12381> =
    package.program.check_with(Bls12381).unwrap();
  checked.track_depth(&trace).unwrap();
  TracePlan::new(Arc::new(checked), trace).unwrap()
}

/// Construct an authentic on-curve BLS12-381 non-subgroup torsion point:
/// `(4, sqrt(4^3 + 4))` where `y^2 = 68 = 4^3 + 4 (mod q)` has non-trivial
/// cofactor component (`r * P != O`).
fn bls_torsion_point_4() -> G1Affine {
  let x = Fq::from(4u64);
  let rhs = x * x * x + Fq::from(4u64);
  let y = rhs.sqrt().expect("68 is a quadratic residue mod BLS12-381 Fq");
  let pt = G1Affine::new_unchecked(x, y);
  assert!(pt.is_on_curve());
  assert!(!pt.is_in_correct_subgroup_assuming_on_curve());
  pt
}

/// Construct the canonical BLS12-381 3-torsion point `(0, 2)`:
/// `2^2 = 4 = 0^3 + 4 (mod q)`, `3 * (0, 2) = O`, outside the `r`-subgroup.
fn bls_torsion_point_02() -> G1Affine {
  let pt = G1Affine::new_unchecked(Fq::from(0u64), Fq::from(2u64));
  assert!(pt.is_on_curve());
  assert!(!pt.is_in_correct_subgroup_assuming_on_curve());
  pt
}

/// Build a self-contained (`outputs == 0`) BLS12-381 `WidePackage` whose public
/// inputs are the two 128-bit statement limbs `[stmt_lo, stmt_hi]` of a
/// normalized 32-byte root claim digest.
fn build_terminal_bls_wide_package(
  expected_sum: Bls12381Scalar,
) -> WidePackage {
  let entry_name = TERMINAL_ENTRY.to_string();
  let program = Program {
    version: aiur::bytecode::VERSION,
    modulus: Bls12381.modulus(),
    functions: vec![Function {
      name: entry_name.clone(),
      params: vec![Type::Field, Type::Field],
      result: Type::Tuple { items: vec![] },
      registers: 4,
      code: vec![
        I::Literal { dest: 3, value: Bls12381.to_word(expected_sum) },
        I::Binary { dest: 2, operator: Binary::Add, left: 0, right: 1 },
        I::AssertEq {
          left: vec![2],
          right: vec![3],
          message: Some("root claim digest limb sum mismatch".into()),
          runtime_check: true,
        },
        I::Ret { value: vec![] },
      ],
    }],
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries: vec![Entry {
      name: entry_name.clone(),
      function: 0,
      inputs: vec![IoType::Field, IoType::Field],
      output: Some(IoType::Tuple { items: vec![] }),
    }],
  };
  let trace = TraceArtifact {
    version: 3,
    modulus: Bls12381.modulus(),
    limbs: vec![],
    functions: vec![FunctionPlan {
      name: entry_name.clone(),
      chip: entry_name.clone(),
      witnesses: 2,
      inputs: vec![0, 1],
      output: vec![],
      steps: vec![],
      writes: vec![
        ColumnWrite {
          column: 0,
          source: 0,
          guard: Polynomial::Const(FieldWord::from(1u64)),
        },
        ColumnWrite {
          column: 1,
          source: 1,
          guard: Polynomial::Const(FieldWord::from(1u64)),
        },
      ],
    }],
    chips: vec![Chip {
      name: entry_name,
      width: 3,
      activation: 2,
      inputs: vec![0, 1],
      output: vec![],
      constraints: vec![],
      sends: vec![],
      memory: vec![],
      depth: ChipDepth::default(),
    }],
    groups: vec![],
    vectorized: vec![],
  };
  WidePackage { program, trace: Some(trace) }
}

/// Build a self-contained (`outputs == 0`, `k = 1` BSB22 commitment) BLS12-381
/// `ix-aiur-scs-v1` circuit matching `build_terminal_bls_wide_package`, tying
/// the two public statement limbs `[pub0, pub1]` (encoding the normalized root
/// claim digest) to the active Aiur table row and post-commitment BSB22 +
/// challenge + boolean decomposition + LogUp quotient gates.
fn build_terminal_bls_scs(expected_sum: Fr, table_rows: u32) -> Vec<u8> {
  let publics = 2usize;
  let table_width = 4u32; // [stmt_lo, stmt_hi, activation, multiplicity]
  let cells = publics + (table_rows as usize) * (table_width as usize);
  let coeffs = vec![Fr::one(), -Fr::one(), expected_sum, Fr::from(2u64)];
  const C_POS1: u32 = 0;
  const C_NEG1: u32 = 1;
  const C_SUM: u32 = 2;
  const C_POS2: u32 = 3;

  let mut hints = vec![WireHint::Input; cells];
  let mut gates = Vec::new();
  let mut add_wire = |hint: WireHint| -> u32 {
    let id = u32::try_from(hints.len()).expect("wire fits u32");
    hints.push(hint);
    id
  };

  // Pre-commitment gate 0: pub0 == cell[2] (row 0 col 0).
  gates.push(PackedGate {
    a: 0,
    b: 2,
    c: 0,
    sel: SEL_L | SEL_R,
    alpha_id: C_POS1,
    beta_id: C_NEG1,
    omega_id: C_POS1,
    qc: 0,
  });
  // Pre-commitment gate 1: pub1 == cell[3] (row 0 col 1).
  gates.push(PackedGate {
    a: 1,
    b: 3,
    c: 0,
    sel: SEL_L | SEL_R,
    alpha_id: C_POS1,
    beta_id: C_NEG1,
    omega_id: C_POS1,
    qc: 0,
  });
  // Pre-commitment gate 2: w_sum = cell[2] + cell[3].
  let g_sum = u32::try_from(gates.len()).expect("gate fits u32");
  let w_sum = add_wire(WireHint::Solve { gate: g_sum });
  gates.push(PackedGate {
    a: 2,
    b: 3,
    c: w_sum,
    sel: SEL_L | SEL_R | SEL_O,
    alpha_id: C_POS1,
    beta_id: C_POS1,
    omega_id: C_NEG1,
    qc: 0,
  });
  // Pre-commitment gate 3: w_sum == expected_sum * activation (cell[4] == 1).
  gates.push(PackedGate {
    a: w_sum,
    b: 4,
    c: 0,
    sel: SEL_L | SEL_R,
    alpha_id: C_NEG1,
    beta_id: C_SUM,
    omega_id: C_POS1,
    qc: 0,
  });
  let pre = gates.len();

  // Post-commitment BSB22 challenge wire + 2-bit decomposition + check gate.
  let w_gamma = add_wire(WireHint::Challenge);
  let w_b0 = add_wire(WireHint::Bit { wire: w_gamma, bit: 0 });
  let w_b1 = add_wire(WireHint::Bit { wire: w_gamma, bit: 1 });
  for wb in [w_b0, w_b1] {
    gates.push(PackedGate {
      a: wb,
      b: wb,
      c: wb,
      sel: SEL_M | SEL_O,
      alpha_id: C_POS1,
      beta_id: C_POS1,
      omega_id: C_NEG1,
      qc: 0,
    });
  }
  let g_beta = u32::try_from(gates.len()).expect("gate fits u32");
  let w_beta = add_wire(WireHint::Solve { gate: g_beta });
  gates.push(PackedGate {
    a: w_b0,
    b: w_b1,
    c: w_beta,
    sel: SEL_L | SEL_R | SEL_O,
    alpha_id: C_POS1,
    beta_id: C_POS2,
    omega_id: C_NEG1,
    qc: 0,
  });
  // Quadratic relation over post-commitment challenge: (w_beta + 1) * q = 1.
  let g_den = u32::try_from(gates.len()).expect("gate fits u32");
  let w_den = add_wire(WireHint::Solve { gate: g_den });
  gates.push(PackedGate {
    a: w_beta,
    b: 0,
    c: w_den,
    sel: SEL_L | SEL_O,
    alpha_id: C_POS1,
    beta_id: C_POS1,
    omega_id: C_NEG1,
    qc: 1,
  });
  let g_inv = u32::try_from(gates.len()).expect("gate fits u32");
  let w_inv = add_wire(WireHint::Solve { gate: g_inv });
  gates.push(PackedGate {
    a: w_den,
    b: w_inv,
    c: 0,
    sel: SEL_M,
    alpha_id: C_POS1,
    beta_id: C_POS1,
    omega_id: C_POS1,
    qc: -1,
  });

  ScsBuilder::<Bls12381Curve> {
    publics,
    wires: hints.len(),
    pre,
    gamma: w_gamma,
    beta: w_beta,
    outputs: vec![],
    coeffs,
    gates,
    commits: (0..u32::try_from(cells).unwrap()).collect(),
    hints,
    tables: vec![
      scs::Table { name: "root".into(), cell_base: 0, rows: 1, width: 2 },
      scs::Table {
        name: TERMINAL_ENTRY.into(),
        cell_base: 2,
        rows: table_rows,
        width: table_width,
      },
    ],
  }
  .encode()
}

/// Inject the BLS12-381 3-torsion point `(0, 2)` (96-byte big-endian EIP-2537
/// encoding) at byte `offset` in a 1,184-byte Solidity proof.
fn inject_bls_torsion_02(proof: &[u8], offset: usize) -> Vec<u8> {
  let mut out = proof.to_vec();
  for b in &mut out[offset..offset + 96] {
    *b = 0;
  }
  out[offset + 95] = 2;
  out
}

#[test]
fn bls12_381_gl_stage_packed_shplonk_prove_verify_and_wire_binding() {
  let plan = load_bls_trace_plan(false);
  let compiler = Compiler::new(&plan).unwrap();
  let srs = Arc::new(Srs::<Bls12381Curve>::unsafe_dev_setup(
    256,
    b"bls12381-gl-packed-shplonk-e2e",
  ));
  let (system, key) = System::new(
    PackedShplonkConfig::<Bls12381Curve>::new(srs, 8),
    circuit_inputs(&plan).unwrap(),
  );

  let f = |v: u64| Bls12381.from_u64(v);
  let args = [f(3), Bls12381.neg(Bls12381.one())];
  let record = plan.program().execute(TRACE_ENTRY, args.to_vec()).unwrap();
  assert_eq!(record.output, [f(9)]);
  let public = plan.public_args(&record, TRACE_ENTRY, &args).unwrap();
  let claim = plan.public_claim(TRACE_ENTRY, &public, &record.output).unwrap();
  let traces = compiler.generate(&record, TRACE_ENTRY, &args).unwrap();

  let prove_start = Instant::now();
  let proof =
    system.prove(&key, &claim, SystemWitness::from_stage_1(traces, &system));
  let prove_ms = prove_start.elapsed().as_secs_f64() * 1_000.0;

  let verify_start = Instant::now();
  system.verify(&claim, &proof).unwrap();
  let verify_ms = verify_start.elapsed().as_secs_f64() * 1_000.0;

  // Canonical BLS12-381 wire encodings (`IXAUSK02`, `IXAUSP01`, `IXAUCL01`).
  let key_bytes = packed_wire::key_bytes_for::<Bls12381Curve>(&system).unwrap();
  let proof_bytes =
    packed_wire::proof_bytes_for::<Bls12381Curve>(&proof).unwrap();
  let claims_bytes =
    wire::claims_bytes_for::<Bls12381Curve>(std::slice::from_ref(&claim))
      .unwrap();
  assert!(key_bytes.starts_with(b"IXAUSK02"));
  assert!(proof_bytes.starts_with(b"IXAUSP01"));
  assert!(claims_bytes.starts_with(b"IXAUCL01"));

  eprintln!(
    "[BLS12-381 GL packed-SHPLONK] circuits={} key={}B proof={}B claims={}B prove={prove_ms:.2}ms verify={verify_ms:.2}ms",
    system.circuits.len(),
    key_bytes.len(),
    proof_bytes.len(),
    claims_bytes.len(),
  );

  // Negative control 1: tampered claim rejected.
  let mut bad_claim = claim.clone();
  *bad_claim.last_mut().unwrap() += f(1);
  assert!(system.verify(&bad_claim, &proof).is_err());

  // Negative control 2: tampered stage-1 commitment rejected.
  let mut bad_proof = proof.clone();
  let first_pack = &mut bad_proof.commitments.stage_1_trace.packs[0];
  *first_pack =
    (G1Projective::from(*first_pack) + G1Projective::generator()).into_affine();
  assert!(system.verify(&claim, &bad_proof).is_err());
}

#[test]
fn bls12_381_narrow_stage_template_v2_packed_shplonk_policy_and_bowe_subgroup()
{
  let plan = load_bls_trace_plan(true);
  let compiler = Compiler::new(&plan).unwrap();
  let f = |v: u64| Bls12381.from_u64(v);
  let args = [f(3), Bls12381.neg(Bls12381.one())];
  let record = plan.program().execute(TRACE_ENTRY, args.to_vec()).unwrap();
  assert_eq!(record.output, [f(9)]);

  let raw = compiler.raw_row_counts(&record).unwrap();
  let nf = compiler.function_circuits();
  let roms = compiler.names().iter().filter(|n| n.starts_with("<ROM:")).count();
  let config = Config {
    width: 8,
    capacities: raw[..nf].iter().map(|&n| n + 2).collect(),
    rom_capacities: raw[raw.len() - roms..].iter().map(|&n| n + 1).collect(),
    log_shard_rows: 10,
    shards: Some(1),
    lookup_budget: 2,
    unroll_compress: true,
    shard_offsets: true,
    entry: Some(TRACE_ENTRY.into()),
  };

  let backend = Backend::<Bls12381>::new(&compiler, &plan, config).unwrap();
  let (inputs, shared) = backend.circuit_inputs();
  let max_height = inputs
    .iter()
    .filter_map(|i| i.preprocessed.as_ref())
    .map(p3_matrix::Matrix::height)
    .max()
    .unwrap();
  let srs_len = (4 * max_height).next_power_of_two();
  let srs = Arc::new(Srs::<Bls12381Curve>::unsafe_dev_setup(
    srs_len,
    b"bls12381-narrow-v2-packed-e2e",
  ));
  let (system, key) = system_with_slots(
    PackedShplonkConfig::<Bls12381Curve>::new(Arc::clone(&srs), 8),
    inputs,
    &shared,
    true,
  )
  .unwrap();
  assert_eq!(fixed_slots(&system), 1 + backend.stacked().len());

  let public = plan.public_args(&record, TRACE_ENTRY, &args).unwrap();
  let wide_claim =
    plan.public_claim(TRACE_ENTRY, &public, &record.output).unwrap();
  let (traces, entry_key) =
    backend.witness(&record, TRACE_ENTRY, &args).unwrap();
  let narrow_claims = backend.claims(&wide_claim, entry_key);
  let claim_refs: Vec<&[Bls12381Scalar]> =
    narrow_claims.iter().map(Vec::as_slice).collect();

  let prove_start = Instant::now();
  let witness = SystemWitness::from_stage_1(traces, &system);
  let proof = system.prove_multiple_claims(&key, &claim_refs, witness);
  let prove_ms = prove_start.elapsed().as_secs_f64() * 1_000.0;

  let verify_start = Instant::now();
  system.verify_multiple_claims(&claim_refs, &proof).unwrap();
  let verify_ms = verify_start.elapsed().as_secs_f64() * 1_000.0;

  // Bind GL & narrow key digests into an authenticated BLS12-381 `IXAUKG01` policy.
  let narrow_key_bytes =
    packed_wire::key_bytes_for::<Bls12381Curve>(&system).unwrap();
  let narrow_proof_bytes =
    packed_wire::proof_bytes_for::<Bls12381Curve>(&proof).unwrap();
  let narrow_claims_bytes =
    wire::claims_bytes_for::<Bls12381Curve>(&narrow_claims).unwrap();
  let params = system.config.pcs().parameters();
  let gl_digest = *blake3::hash(b"bls12381-gl-key-pin").as_bytes();
  let narrow_digest = *blake3::hash(&narrow_key_bytes).as_bytes();
  let policy = PackedPolicy::<Bls12381Curve>::chain(
    params,
    (gl_digest, 0),
    (narrow_digest, 0),
  )
  .unwrap();
  let policy_bytes = policy.to_bytes();
  assert!(policy_bytes.starts_with(b"IXAUKG01"));
  assert_eq!(policy_bytes.len(), 8 + 192 + 2 * 36);
  let roundtrip =
    PackedPolicy::<Bls12381Curve>::from_chain_bytes(params, &policy_bytes)
      .unwrap();
  assert_eq!(roundtrip.digest(), policy.digest());
  assert_eq!(roundtrip.bn(), (narrow_digest, 0));

  // Negative control: wrong SRS anchors rejected by `PackedPolicy::from_chain_bytes`.
  let other_srs =
    Srs::<Bls12381Curve>::unsafe_dev_setup(16, b"bls12381-other-srs");
  let other_params = VerifierParams::from_srs(&other_srs);
  assert!(
    PackedPolicy::<Bls12381Curve>::from_chain_bytes(
      &other_params,
      &policy_bytes,
    )
    .is_err()
  );

  // Negative control: tampered narrow claim & tampered narrow proof rejected.
  let mut bad_claims = narrow_claims.clone();
  bad_claims[0][1] += f(1);
  let bad_refs: Vec<&[Bls12381Scalar]> =
    bad_claims.iter().map(Vec::as_slice).collect();
  assert!(system.verify_multiple_claims(&bad_refs, &proof).is_err());

  let mut bad_proof = proof.clone();
  let pack0 = &mut bad_proof.commitments.stage_1_trace.packs[0];
  *pack0 =
    (G1Projective::from(*pack0) + G1Projective::generator()).into_affine();
  assert!(system.verify_multiple_claims(&claim_refs, &bad_proof).is_err());

  // Bowe `[x^2]P = -psi(P)` prime-order G1 subgroup checks: accept valid G1
  // points (generator + Filecoin `tau*G1`) and reject both `(0, 2)` and `(4, y)`
  // non-subgroup torsion points!
  let g1_gen = G1Affine::generator();
  let tau_g1 =
    G1Affine::deserialize_uncompressed_unchecked(&FILECOIN_TAU_G1[..]).unwrap();
  assert!(g1::subgroup_inv_for::<Bls12381Curve>(g1_gen).is_ok());
  assert!(g1::subgroup_inv_for::<Bls12381Curve>(tau_g1).is_ok());
  assert_eq!(
    bls12_381::decode_g1(&bls12_381::encode_g1(g1_gen)).unwrap(),
    g1_gen
  );
  assert_eq!(
    bls12_381::decode_g1(&bls12_381::encode_g1(tau_g1)).unwrap(),
    tau_g1
  );
  assert_eq!(
    bls12_381::decode_g1(&bls12_381::encode_g1(G1Affine::identity())).unwrap(),
    G1Affine::identity()
  );

  for torsion in [bls_torsion_point_02(), bls_torsion_point_4()] {
    assert!(
      g1::subgroup_inv_for::<Bls12381Curve>(torsion).is_err(),
      "Bowe subgroup_inv accepted torsion point {torsion:?}"
    );
    let words = bls12_381::encode_g1(torsion);
    assert!(
      bls12_381::decode_g1(&words).is_err(),
      "bls12_381::decode_g1 accepted torsion point {torsion:?}"
    );
  }

  eprintln!(
    "[BLS12-381 Narrow v2 packed-SHPLONK] height={max_height} circuits={} key={}B proof={}B claims={}B policy={}B prove={prove_ms:.2}ms verify={verify_ms:.2}ms",
    system.circuits.len(),
    narrow_key_bytes.len(),
    narrow_proof_bytes.len(),
    narrow_claims_bytes.len(),
    policy_bytes.len(),
  );
}

#[test]
fn bls12_381_terminal_plonk_scs_e2e_filecoin_and_dev_srs_and_solidity_export() {
  // Fixed input to this standalone terminal backend test.
  let statement: [u8; 32] =
    *blake3::hash(b"ix/bls12-381/e2e/normalized-root-claim/v1").as_bytes();
  let args = bls12_381::statement_arguments(&statement);
  let pub_lo = args[0].0;
  let pub_hi = args[1].0;
  let expected_sum = pub_lo + pub_hi;
  let public_inputs = vec![pub_lo, pub_hi];

  let pkg = build_terminal_bls_wide_package(Bls12381Scalar::new(expected_sum));
  let pkg_bytes = pkg.encode().unwrap();
  let plan = bls12_381::load_trace_plan(&pkg_bytes).unwrap();
  let record =
    bls12_381::execute_plan(&plan, TERMINAL_ENTRY, args.to_vec(), None)
      .unwrap();
  assert!(record.output.is_empty());

  let scs_bytes = build_terminal_bls_scs(expected_sum, 4);
  let scs_parsed = ScsFile::<Bls12381Curve>::parse(&scs_bytes).unwrap();
  assert_eq!(scs_parsed.publics, 2);
  assert!(scs_parsed.outputs.is_empty());
  let gate_count = scs_parsed.gates_count;
  let domain_size = domain_size_for_scs(&scs_parsed).unwrap();

  let run_with_srs = |label: &str,
                      srs: &Srs<Bls12381Curve>,
                      expected_class: SetupClass| {
    let dir = temp_dir(label);
    let scs_path = dir.join("terminal_bls12381.ixscs");
    fs::write(&scs_path, &scs_bytes).unwrap();
    let accel = PlonkAccelerator::<Bls12381Curve>::cpu();
    let manifest = prepare_to_dir(&scs_path, srs, label, &dir, &accel).unwrap();
    assert_eq!(manifest.curve, "bls12-381");
    assert_eq!(manifest.outputs, 0);
    assert_eq!(manifest.gates, gate_count);
    assert_eq!(manifest.domain, domain_size);

    let prover =
      NativeProver::<Bls12381Curve>::open(&dir, &scs_path, &manifest, accel)
        .unwrap();
    assert_eq!(prover.vk().setup_class(), expected_class);

    // Export and inspect Solidity verifier (`Bls12381PlonkVerifier.sol` vs
    // `.DEV_INSECURE.sol`).
    let sol_source = export_solidity(prover.vk()).unwrap();
    assert_eq!(sol_source, export_solidity(prover.vk()).unwrap());
    let sol_filename = solidity_filename_for_vk(prover.vk());
    assert_eq!(manifest.solidity_file, sol_filename);
    match expected_class {
      SetupClass::Filecoin => {
        assert_eq!(sol_filename, "Bls12381PlonkVerifier.sol");
        assert!(sol_source.contains("contract PlonkVerifier {"));
        assert!(!sol_source.contains("DEV_INSECURE"));
      },
      SetupClass::Development => {
        assert_eq!(sol_filename, "Bls12381PlonkVerifier.DEV_INSECURE.sol");
        assert!(sol_source.starts_with(DEV_SOLIDITY_HEADER));
        assert!(
          sol_source.contains(&format!("contract {DEV_SOLIDITY_CONTRACT} {{"))
        );
        assert!(!sol_source.contains("contract PlonkVerifier {"));
      },
      other => panic!("unexpected BLS12-381 setup class {other:?}"),
    }
    // Verify EIP-2537 precompile ABI & safety invariants in exported Solidity.
    assert!(sol_source.contains("BLS12_MSM_G1 = 0x0c"));
    assert!(sol_source.contains("BLS12_PAIR = 0x0f"));
    assert!(sol_source.contains("VK_COSET_SHIFT = 7;"));
    assert!(sol_source.contains("eq(returndatasize(), 0x80)"));
    assert!(sol_source.contains("eq(returndatasize(), 0x20)"));

    // Build witness from Aiur execution and prove on CPU.
    let inputs = prover.scs().to_inputs();
    let witness = scs::Bls12381Witness::new(&plan, TERMINAL_ENTRY, inputs)
      .unwrap()
      .binary(&record, &args)
      .unwrap();

    let prove_start = Instant::now();
    let bundle = prover.prove_binary(&witness, &public_inputs).unwrap();
    let prove_ms = prove_start.elapsed().as_secs_f64() * 1_000.0;

    // Exact proof size assertions: 749 B native / 1,184 B EVM EIP-2537.
    assert_eq!(
      bundle.native.len(),
      BLS12_381_NATIVE_PROOF_BYTES,
      "BLS12-381 native PLONK proof size must be exactly 749 B"
    );
    assert_eq!(
      bundle.solidity.len(),
      BLS12_381_EVM_PROOF_BYTES,
      "BLS12-381 EIP-2537 Solidity proof size must be exactly 1,184 B"
    );

    let vk_sha: [u8; 32] =
      Sha256::digest(prover.vk().to_bytes().unwrap()).into();
    let verify_native_start = Instant::now();
    verify_native_bytes(prover.vk(), &vk_sha, &bundle.native, &public_inputs)
      .unwrap();
    let verify_native_ms =
      verify_native_start.elapsed().as_secs_f64() * 1_000.0;

    let verify_sol_start = Instant::now();
    verify_solidity_bytes(
      prover.vk(),
      &vk_sha,
      &bundle.solidity,
      &public_inputs,
    )
    .unwrap();
    let verify_sol_ms = verify_sol_start.elapsed().as_secs_f64() * 1_000.0;

    // Negative control 1: tampered statement (both low & high limbs) rejected.
    let mut bad_lo = public_inputs.clone();
    bad_lo[0] += Fr::one();
    assert!(
      verify_native_bytes(prover.vk(), &vk_sha, &bundle.native, &bad_lo)
        .is_err()
    );
    assert!(
      verify_solidity_bytes(prover.vk(), &vk_sha, &bundle.solidity, &bad_lo)
        .is_err()
    );
    let mut bad_hi = public_inputs.clone();
    bad_hi[1] += Fr::one();
    assert!(
      verify_native_bytes(prover.vk(), &vk_sha, &bundle.native, &bad_hi)
        .is_err()
    );
    assert!(
      verify_solidity_bytes(prover.vk(), &vk_sha, &bundle.solidity, &bad_hi)
        .is_err()
    );

    // Negative control 2: tampered native proof & Solidity proof rejected.
    let mut bad_native = bundle.native.clone();
    *bad_native.last_mut().unwrap() ^= 0x01;
    assert!(
      verify_native_bytes(prover.vk(), &vk_sha, &bad_native, &public_inputs)
        .is_err()
    );
    let mut bad_sol = bundle.solidity.clone();
    *bad_sol.last_mut().unwrap() ^= 0x01;
    assert!(
      verify_solidity_bytes(prover.vk(), &vk_sha, &bad_sol, &public_inputs)
        .is_err()
    );

    // Negative control 3: wrong VK digest rejected.
    let mut bad_vk_sha = vk_sha;
    bad_vk_sha[0] ^= 0xff;
    assert!(
      verify_native_bytes(
        prover.vk(),
        &bad_vk_sha,
        &bundle.native,
        &public_inputs,
      )
      .is_err()
    );

    // Negative control 4: BLS12-381 torsion point `(0, 2)` injected into
    // L (0x00), Z (0x2e0), W_zeta (0x360), and BSB22 (0x440) slots rejected!
    for offset in [0x00usize, 0x2e0, 0x360, 0x440] {
      let torsion_proof = inject_bls_torsion_02(&bundle.solidity, offset);
      assert!(
        verify_solidity_bytes(
          prover.vk(),
          &vk_sha,
          &torsion_proof,
          &public_inputs,
        )
        .is_err(),
        "BLS12-381 verifier accepted torsion point (0, 2) at offset 0x{offset:x}"
      );
    }

    eprintln!(
      "[BLS12-381 Terminal PLONK-SCS {label}] gates={gate_count} domain={domain_size} \
         native={}B evm={}B solidity={sol_filename} ({}B) prove={prove_ms:.2}ms \
         verify_native={verify_native_ms:.2}ms verify_evm_rust={verify_sol_ms:.2}ms",
      bundle.native.len(),
      bundle.solidity.len(),
      sol_source.len(),
    );

    let _ = fs::remove_dir_all(&dir);
  };

  // Run with development SRS.
  let dev_srs = Srs::<Bls12381Curve>::unsafe_dev_setup(
    (domain_size + 3).next_power_of_two(),
    b"bls12381-terminal-dev-e2e",
  );
  run_with_srs("dev-srs", &dev_srs, SetupClass::Development);

  // Run with checked-in Filecoin `challenge_19` ceremony SRS fixture.
  let fixture_dir =
    Path::new(env!("CARGO_MANIFEST_DIR")).join(FILECOIN_PREFIX_2P8_FIXTURE);
  let fc_srs = load_filecoin_cache(
    &fixture_dir,
    FILECOIN_PREFIX_2P8_MANIFEST_BLAKE3,
    (domain_size + 3).next_power_of_two(),
  )
  .unwrap();
  run_with_srs("filecoin-challenge19", &fc_srs, SetupClass::Filecoin);
}

#[test]
fn bls12_381_filecoin_srs_loader_config_and_cheon_qsdh_pin() {
  let fixture_dir =
    Path::new(env!("CARGO_MANIFEST_DIR")).join(FILECOIN_PREFIX_2P8_FIXTURE);
  let srs =
    load_filecoin_cache(&fixture_dir, FILECOIN_PREFIX_2P8_MANIFEST_BLAKE3, 64)
      .unwrap();
  let vp = VerifierParams::from_srs(&srs);
  assert_eq!(SetupClass::of(&vp), SetupClass::Filecoin);
  assert_eq!(srs.g1.len(), 64);

  // Verify wrong manifest BLAKE3 pin fails closed.
  let mut bad_pin = FILECOIN_PREFIX_2P8_MANIFEST_BLAKE3;
  bad_pin[0] ^= 1;
  assert!(load_filecoin_cache(&fixture_dir, bad_pin, 64).is_err());

  // Verify Filecoin `tau*G1` / `tau*G2` anchors satisfy exact subgroup & pairing identity.
  let tau_g1 =
    G1Affine::deserialize_uncompressed_unchecked(&FILECOIN_TAU_G1[..]).unwrap();
  let tau_g2 =
    G2Affine::deserialize_uncompressed_unchecked(&FILECOIN_TAU_G2[..]).unwrap();
  assert!(
    tau_g1.is_on_curve() && tau_g1.is_in_correct_subgroup_assuming_on_curve()
  );
  assert!(
    tau_g2.is_on_curve() && tau_g2.is_in_correct_subgroup_assuming_on_curve()
  );
  assert_eq!(srs.g1[0], G1Affine::generator());
  assert_eq!(srs.g1[1], tau_g1);
  assert_eq!(srs.g2, G2Affine::generator());
  assert_eq!(srs.tau_g2, tau_g2);
  let pairing_ok = Bls12_381::multi_pairing(
    [-tau_g1, G1Affine::generator()],
    [G2Affine::generator(), tau_g2],
  )
  .0
  .is_one();
  assert!(
    pairing_ok,
    "Filecoin challenge_19 G1/G2 anchors failed pairing check"
  );

  // Verify exact Cheon q-SDH maximal divisor of (r - 1) <= 2^28 - 2:
  // D = 2^6 * 3 * 11 * 125527 = 265_113_024 => 0.5 * (log2(r) - log2(D)) = 113.44 bits.
  assert_eq!(FILECOIN_PUBLIC_MAX_DEGREE, (1usize << 28) - 2);
  assert_eq!(FILECOIN_CHEON_MAX_DIVISOR, 265_113_024);
  assert!(FILECOIN_CHEON_MAX_DIVISOR <= FILECOIN_PUBLIC_MAX_DEGREE as u64);
  let r_minus_1 =
    BigUint::from_bytes_le(&Fr::MODULUS.to_bytes_le()) - BigUint::from(1u8);
  assert!(
    (&r_minus_1 % BigUint::from(FILECOIN_CHEON_MAX_DIVISOR)).is_zero(),
    "FILECOIN_CHEON_MAX_DIVISOR must divide r - 1"
  );
  // Check exact bit security: 0.5 * (log2(r) - log2(D)) = 113.4375... (113.44b).
  let r_bits = 254.857_097_7_f64;
  let d_u32 = u32::try_from(FILECOIN_CHEON_MAX_DIVISOR)
    .expect("FILECOIN_CHEON_MAX_DIVISOR fits u32");
  let d_bits = f64::from(d_u32).log2();
  let cheon_bits = 0.5 * (r_bits - d_bits);
  assert!(
    (cheon_bits - 113.44).abs() < 0.01,
    "unexpected Cheon bits {cheon_bits:.4}"
  );
}
