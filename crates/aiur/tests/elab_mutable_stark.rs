//! End-to-end Goldilocks Multi-STARK proving, verification, negative-control
//! tampering checks, and Xeon CPU benchmarking for the Ix 0.7 Provable
//! Elaborator (`VerifyElabV2` + `MetaCore` v2 + `SimpV2` + `MetaIr` +
//! `BLAKE2b-512 B2M16`) compiled through `IxCCAiur.Mutable` (`MutPtr` +
//! `MutSlice` + Perceus/FBIP + offline sorted `<MEM_TRACE:w>` RAM).

#![cfg(feature = "stark")]

use aiur::{
  artifact::Package,
  bytecode::Type,
  hints::HintChannels,
  trace::stark::{
    MutableStarkBackend, Parameters, Proof, ram::MutableGroupConfig,
  },
};
use multi_stark::p3_matrix::Matrix;
use std::{
  path::PathBuf,
  sync::Arc,
  time::Instant,
};

fn ixcc_mutable_prim_hints() -> HintChannels<u64> {
  let mut channels = HintChannels::new();
  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  let triple = Type::Tuple { items: vec![Type::Field; 3] };
  let quad = Type::Tuple { items: vec![Type::Field; 4] };
  let quint = Type::Tuple { items: vec![Type::Field; 5] };
  let oct = Type::Tuple { items: vec![Type::Field; 8] };

  channels
    .insert_fixed::<1, 2>("prim.range16", Type::Field, pair.clone(), |[x]| {
      Ok([x & 0xffu64, (x >> 8) & 0xffu64])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 2>("prim.split16", Type::Field, pair.clone(), |[x]| {
      Ok([x & 0xffffu64, (x >> 16) & 0xffffu64])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 4>("prim.range31", Type::Field, quad.clone(), |[x]| {
      Ok([
        x & 0xffu64,
        (x >> 8) & 0xffu64,
        (x >> 16) & 0xffu64,
        (x >> 24) & 0x7fu64,
      ])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 4>("prim.range32", Type::Field, quad.clone(), |[x]| {
      Ok([
        x & 0xffu64,
        (x >> 8) & 0xffu64,
        (x >> 16) & 0xffu64,
        (x >> 24) & 0xffu64,
      ])
    })
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.sub31", pair.clone(), pair.clone(), |[a, b]| {
      if a < b { Ok([1, b - a - 1]) } else { Ok([0, a - b]) }
    })
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.blt31", pair.clone(), pair.clone(), |[a, b]| {
      if a < b { Ok([1, b - a - 1]) } else { Ok([0, a - b]) }
    })
    .unwrap();
  channels
    .insert_fixed::<1, 2>(
      "prim.u64_of_field",
      Type::Field,
      pair.clone(),
      |[x]| Ok([x & 0xffff_ffffu64, (x >> 32) & 0x7fff_ffffu64]),
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_add_c",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let s0 = u128::from(al) + u128::from(bl);
        let r_lo = (s0 & 0xffff_ffff) as u64;
        let c_lo = (s0 >> 32) as u64;
        let s1 = u128::from(ah) + u128::from(bh) + u128::from(c_lo);
        let r_hi = (s1 & 0xffff_ffff) as u64;
        let c_hi = (s1 >> 32) as u64;
        Ok([r_lo, c_lo, r_hi, c_hi])
      },
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_sub_b",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let (al, ah, bl, bh) =
          (u128::from(al), u128::from(ah), u128::from(bl), u128::from(bh));
        let br0: u128 = u128::from(al < bl);
        let r_lo = (al + (br0 << 32) - bl) as u64;
        let br1: u128 = u128::from(ah < bh + br0);
        let r_hi = (ah + (br1 << 32) - (bh + br0)) as u64;
        Ok([r_lo, br0 as u64, r_hi, br1 as u64])
      },
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_mul_w",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let (al, ah, bl, bh) =
          (u128::from(al), u128::from(ah), u128::from(bl), u128::from(bh));
        let (a0, a1, a2, a3) = (al & 0xffff, al >> 16, ah & 0xffff, ah >> 16);
        let (b0, b1, b2, b3) = (bl & 0xffff, bl >> 16, bh & 0xffff, bh >> 16);
        let s0 = a0 * b0 + ((a0 * b1 + a1 * b0) << 16);
        let r_lo = (s0 & 0xffff_ffff) as u64;
        let k1 = s0 >> 32;
        let s1 = k1
          + (a0 * b2 + a1 * b1 + a2 * b0)
          + ((a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) << 16);
        let r_hi = (s1 & 0xffff_ffff) as u64;
        let k2 = s1 >> 32;
        Ok([r_lo, k1 as u64, r_hi, k2 as u64])
      },
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_divmod",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let a = u128::from(al) + (u128::from(ah) << 32);
        let b = u128::from(bl) + (u128::from(bh) << 32);
        if let Some(q) = a.checked_div(b) {
          let r = a % b;
          Ok([
            (q & 0xffff_ffff) as u64,
            (q >> 32) as u64,
            (r & 0xffff_ffff) as u64,
            (r >> 32) as u64,
          ])
        } else {
          Ok([0, 0, al, ah])
        }
      },
    )
    .unwrap();
  channels
    .insert_fixed::<2, 4>("prim.u8_bitops", pair.clone(), quad, |[a, b]| {
      Ok([a & 0xfu64, (a >> 4) & 0xfu64, b & 0xfu64, (b >> 4) & 0xfu64])
    })
    .unwrap();
  channels
    .insert_fixed::<2, 8>("prim.u32_bitops", pair, oct, |[a, b]| {
      Ok([
        a & 0xffu64,
        (a >> 8) & 0xffu64,
        (a >> 16) & 0xffu64,
        (a >> 24) & 0xffu64,
        b & 0xffu64,
        (b >> 8) & 0xffu64,
        (b >> 16) & 0xffu64,
        (b >> 24) & 0xffu64,
      ])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 1>("prim.u64_pow2", Type::Field, Type::Field, |[k]| {
      Ok([u64::from(k >= 32)])
    })
    .unwrap();
  channels
    .insert_fixed::<3, 5>(
      "prim.u64_shr_k",
      triple.clone(),
      quint.clone(),
      |[al, ah, k]| {
        if k < 32 {
          let p = 1u64 << k;
          Ok([0, al / p, al % p, ah / p, ah % p])
        } else {
          let m = (k - 32) % 32;
          let p = 1u64 << m;
          Ok([1, 0, 0, ah / p, ah % p])
        }
      },
    )
    .unwrap();
  channels
    .insert_fixed::<3, 5>("prim.u64_shl_k", triple, quint, |[al, ah, k]| {
      if k < 32 {
        if k == 0 {
          Ok([0, al, 0, ah, 0])
        } else {
          let pc = 1u64 << (32 - k);
          Ok([0, al % pc, al / pc, ah % pc, ah / pc])
        }
      } else {
        let m = (k - 32) % 32;
        if m == 0 {
          Ok([1, al, 0, 0, 0])
        } else {
          let pc = 1u64 << (32 - m);
          Ok([1, al % pc, al / pc, 0, 0])
        }
      }
    })
    .unwrap();
  channels
    .insert_fixed::<1, 1>("prim.u32_ge64", Type::Field, Type::Field, |[b]| {
      Ok([u64::from(b >= 64)])
    })
    .unwrap();
  channels
}

fn elab_v2_hints(witness_bytes: Vec<u8>) -> HintChannels<u64> {
  let mut channels = ixcc_mutable_prim_hints();
  let wit = Arc::new(witness_bytes);
  let wit_len = wit.len() as u64;
  channels
    .insert_fixed::<1, 1>(
      "elab.witness.len",
      Type::Field,
      Type::Field,
      move |[_]| Ok([wit_len]),
    )
    .unwrap();
  channels
    .insert_fixed::<1, 1>(
      "elab.witness.byte",
      Type::Field,
      Type::Field,
      move |[idx]| {
        let b = wit.get(usize::try_from(idx).unwrap_or(usize::MAX)).copied().unwrap_or(0);
        Ok([u64::from(b)])
      },
    )
    .unwrap();
  channels
}

fn read_pub_words16(path: &std::path::Path) -> Vec<u64> {
  let bytes = std::fs::read(path)
    .unwrap_or_else(|e| panic!("failed to read pub words {}: {e}", path.display()));
  assert_eq!(bytes.len(), 64, "expected 64-byte public digest in {}", path.display());
  bytes
    .chunks_exact(4)
    .map(|c| u64::from(u32::from_le_bytes([c[0], c[1], c[2], c[3]])))
    .collect()
}

fn read_vm_hwm_kb() -> Option<u64> {
  let status = std::fs::read_to_string("/proc/self/status").ok()?;
  for line in status.lines() {
    if let Some(rest) = line.strip_prefix("VmHWM:") {
      let kb = rest.split_whitespace().next()?.parse::<u64>().ok()?;
      return Some(kb);
    }
  }
  None
}

fn resolve_paths() -> (PathBuf, PathBuf) {
  let ixa_path = std::env::var("IX07_ELAB_V2_IXA").map_or_else(
    |_| {
      PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/elab_v2/verify_elab_v2.ixa")
    },
    PathBuf::from,
  );
  let fix_dir = std::env::var("IX07_ELAB_V2_FIXTURES").map_or_else(
    |_| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/elab_v2"),
    PathBuf::from,
  );
  (ixa_path, fix_dir)
}

#[test]
fn stark_elab_v2_mutable_end_to_end_prove_verify_and_negative_controls() {
  let (ixa_path, fix_dir) = resolve_paths();
  let ixa_bytes = std::fs::read(&ixa_path).unwrap_or_else(|e| {
    panic!(
      "missing VerifyElabV2 Mutable .ixa at {} (set IX07_ELAB_V2_IXA): {e}",
      ixa_path.display()
    )
  });

  let t_load = Instant::now();
  let pkg = Package::decode(&ixa_bytes).expect("decode VerifyElabV2 v3 .ixa");
  assert_eq!(pkg.program.version, 3, "expected v3 MutSlice .ixa");
  assert!(pkg.program.no_memoize, "expected no_memoize=true");
  let checked = pkg.program.check().expect("check VerifyElabV2 Mutable program");
  let load_ms = t_load.elapsed().as_secs_f64() * 1e3;

  let num_fns = checked.program().functions.len();
  let num_maps = checked.program().maps.len();
  eprintln!(
    "[elab-stark] loaded {} ({} B) in {load_ms:.1} ms: version={}, no_memoize={}, fns={num_fns}, maps={num_maps}",
    ixa_path.display(),
    ixa_bytes.len(),
    checked.program().version,
    checked.program().no_memoize,
  );

  // 1. Execute all 10 fixtures (3 positive + 7 negative controls) in the Mutable VM.
  let fixtures: &[(&str, u64)] = &[
    ("case1_tier1_prop_def", 1),
    ("case1b_paired_checkenv", 1),
    ("case2_meta_v2_simp_metair", 1),
    ("negA_wrong_output_digest", 0),
    ("negB_tampered_witness", 0),
    ("negC_sorryAx_injection", 0),
    ("negD_by_sorry_smuggle", 0),
    ("negE_witness_on_def", 0),
    ("negF_impure_metair_extern", 0),
    ("negG_retired_flag_0x10", 0),
  ];

  let mut profile_rec = None;
  for &(name, expected) in fixtures {
    let pub_words = read_pub_words16(&fix_dir.join(format!("{name}.pub")));
    let wit_bytes = std::fs::read(fix_dir.join(format!("{name}.wit")))
      .unwrap_or_else(|e| panic!("read {name}.wit: {e}"));
    let wit_len = wit_bytes.len();
    let hints = checked
      .prepare_hint_channels(&[], &elab_v2_hints(wit_bytes))
      .expect("bind VerifyElabV2 + PrimSpec hint channels");
    let t_exec = Instant::now();
    let rec = hints
      .execute("witness_main0", pub_words)
      .unwrap_or_else(|e| panic!("execute {name}: {e}"));
    let exec_ms = t_exec.elapsed().as_secs_f64() * 1e3;

    assert_eq!(rec.output, vec![expected], "{name} expected output [{expected}]");
    assert_eq!(rec.memory.len(), 0, "{name}: 0 immutable ROM cells expected");
    assert_eq!(
      rec.queries.allocated_table_count(),
      num_maps,
      "{name}: zero function QueryTables allocated (only static maps)"
    );
    eprintln!(
      "[elab-exec] {name:<28} out={} wit={wit_len:>4}B exec={exec_ms:>7.2}ms ram_ops={:>7} ram_cells={:>6} final_clock={:>7}",
      rec.output[0],
      rec.ram.log().len(),
      rec.ram.total_cells(),
      rec.final_clock,
    );
    if name == "case2_meta_v2_simp_metair" {
      profile_rec = Some(rec);
    }
  }

  // 2. Build production 128-bit PQ Goldilocks Multi-STARK grouped backend (`Parameters::DEFAULT`).
  let prof_rec = profile_rec.expect("case2 execution profile");
  let group_cfg =
    MutableGroupConfig::default().with_execution_profile(&checked, &prof_rec);
  let t_setup = Instant::now();
  let backend =
    MutableStarkBackend::new_grouped(&checked, Parameters::DEFAULT, &group_cfg)
      .expect("build production MutableStarkBackend (Parameters::DEFAULT)");
  let setup_s = t_setup.elapsed().as_secs_f64();

  let sys = backend.system();
  let total_circuits = sys.circuits.len();
  let fn_circuits = backend.num_function_circuits();
  let total_s1_cols: usize = sys.circuits.iter().map(|c| c.main_width).sum();
  let total_s2_cols: usize = sys.circuits.iter().map(|c| c.stage_2_width).sum();
  let min_s1_cols = sys.circuits.iter().map(|c| c.main_width).min().unwrap_or(0);
  let max_s1_cols = sys.circuits.iter().map(|c| c.main_width).max().unwrap_or(0);
  let max_quot_deg = sys.circuits.iter().map(|c| c.quotient_degree()).max().unwrap_or(0);
  let total_lookups: usize = sys.circuits.iter().map(|c| c.num_lookups).sum();
  let aux_names: Vec<&str> = backend.circuit_names()[fn_circuits..]
    .iter()
    .map(String::as_str)
    .collect();

  eprintln!(
    "[elab-air] setup={setup_s:.2}s params=(blowup=2^{}, queries={}, qpow={}) \
     mutFns={num_fns} fnGroups={fn_circuits} totalChips={total_circuits} \
     stage1Cols={total_s1_cols} (min={min_s1_cols}, max={max_s1_cols}) \
     stage2Cols={total_s2_cols} maxQuotDeg={max_quot_deg} maxConstraintDeg={} \
     lookups={total_lookups} auxChips={aux_names:?}",
    Parameters::DEFAULT.log_blowup,
    Parameters::DEFAULT.num_queries,
    Parameters::DEFAULT.query_proof_of_work_bits,
    max_quot_deg + 1,
  );

  // 3. Prove + Verify ACCEPT on all 3 positive test cases (with full metrics!).
  let mut case1_proof_bundle: Option<(Vec<u64>, u64, Proof)> = None;
  for &(name, expected) in &[
    ("case1_tier1_prop_def", 1u64),
    ("case1b_paired_checkenv", 1u64),
    ("case2_meta_v2_simp_metair", 1u64),
  ] {
    let pub_words = read_pub_words16(&fix_dir.join(format!("{name}.pub")));
    let wit_bytes = std::fs::read(fix_dir.join(format!("{name}.wit"))).unwrap();
    let hints = checked
      .prepare_hint_channels(&[], &elab_v2_hints(wit_bytes))
      .unwrap();

    let t_exec = Instant::now();
    let rec = hints.execute("witness_main0", pub_words.clone()).unwrap();
    let exec_ms = t_exec.elapsed().as_secs_f64() * 1e3;
    assert_eq!(rec.output, vec![expected]);

    let t_trace = Instant::now();
    let traces = backend.build_traces(&rec).expect("build_traces");
    let trace_ms = t_trace.elapsed().as_secs_f64() * 1e3;

    let active_chips = traces.iter().filter(|t| t.height() > 0).count();
    let total_rows: usize = traces.iter().map(Matrix::height).sum();
    let total_s1_cells: usize = traces.iter().map(|t| t.values.len()).sum();
    let total_s2_cells: usize = traces
      .iter()
      .zip(&sys.circuits)
      .map(|(t, c)| t.height() * c.stage_2_width)
      .sum();
    let mem_trace_rows: usize = backend
      .circuit_names()
      .iter()
      .zip(&traces)
      .filter(|(n, _)| n.starts_with("<MEM_TRACE:"))
      .map(|(_, t)| t.height())
      .sum();
    let slice_init_rows: usize = backend
      .circuit_names()
      .iter()
      .zip(&traces)
      .filter(|(n, _)| n.starts_with("<SLICE_INIT:"))
      .map(|(_, t)| t.height())
      .sum();
    let range16_rows: usize = backend
      .range16_circuit_index()
      .map_or(0, |ci| traces[ci].height());
    let fn_rows = total_rows - mem_trace_rows - slice_init_rows - range16_rows;

    let t_prove = Instant::now();
    let proof = backend
      .prove_traces(
        "witness_main0",
        &pub_words,
        &rec.output,
        rec.final_clock,
        traces,
      )
      .expect("STARK prove");
    let prove_s = t_prove.elapsed().as_secs_f64();

    let proof_bytes = proof.to_bytes().expect("serialize MultiStark proof");
    let proof_rt = Proof::from_bytes(&proof_bytes).expect("deserialize MultiStark proof");

    let t_verify = Instant::now();
    backend
      .verify("witness_main0", &pub_words, &[expected], rec.final_clock, &proof_rt)
      .unwrap_or_else(|e| panic!("honest STARK verify failed for {name}: {e}"));
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

    let hwm_mib = read_vm_hwm_kb().map_or(0.0, |kb| kb as f64 / 1024.0);
    eprintln!(
      "[elab-stark-PROVE-OK] {name:<26} activeChips={active_chips}/{total_circuits} \
       rows={total_rows} (fn={fn_rows}, memTrace={mem_trace_rows}, sliceInit={slice_init_rows}, range16={range16_rows}) \
       s1Cells={total_s1_cells} s2Cells={total_s2_cells} \
       ramOps={} ramCells={} clock={} \
       exec={exec_ms:.1}ms trace={trace_ms:.1}ms prove={prove_s:.3}s verify={verify_ms:.2}ms \
       proofBytes={} ({:.1} KiB) peakRss={hwm_mib:.1} MiB",
      rec.ram.log().len(),
      rec.ram.total_cells(),
      rec.final_clock,
      proof_bytes.len(),
      proof_bytes.len() as f64 / 1024.0,
    );

    if name == "case1_tier1_prop_def" {
      case1_proof_bundle = Some((pub_words, rec.final_clock, proof_rt));
    }
  }

  // 4. Cryptographic Negative Controls — MUST REJECT!
  let (c1_pub, c1_clock, c1_proof) = case1_proof_bundle.unwrap();
  // 4a. 1-bit tamper on public ElabClaimV2 commitment digest
  let mut bad_pub = c1_pub.clone();
  bad_pub[0] ^= 1;
  assert!(
    backend
      .verify("witness_main0", &bad_pub, &[1], c1_clock, &c1_proof)
      .is_err(),
    "STARK verifier MUST reject 1-bit tampered ElabClaimV2 public digest"
  );
  // 4b. Wrong claimed output [0] on accepting proof
  assert!(
    backend
      .verify("witness_main0", &c1_pub, &[0], c1_clock, &c1_proof)
      .is_err(),
    "STARK verifier MUST reject wrong claimed output [0] on accepting proof"
  );
  // 4c. Perturbed final_clock
  assert!(
    backend
      .verify("witness_main0", &c1_pub, &[1], c1_clock + 1, &c1_proof)
      .is_err(),
    "STARK verifier MUST reject tampered final_clock"
  );
  eprintln!("[elab-neg-PASS] 1-bit digest tamper, wrong output, and wrong clock REJECTED");

  // 4d. Real STARK proofs on the 3 headline tampered elaborator negative controls:
  //     - negA_wrong_output_digest (wrong ElabClaimV2 output digest)
  //     - negB_tampered_witness (tampered Tier-1 proof witness)
  //     - negC_sorryAx_injection (sorryAx injection)
  //     Prove output == [0], verify [0] ACCEPTED, and verify claiming ACCEPT [1] REJECTED!
  for &neg_name in &[
    "negA_wrong_output_digest",
    "negB_tampered_witness",
    "negC_sorryAx_injection",
  ] {
    let pub_words = read_pub_words16(&fix_dir.join(format!("{neg_name}.pub")));
    let wit_bytes = std::fs::read(fix_dir.join(format!("{neg_name}.wit"))).unwrap();
    let hints = checked
      .prepare_hint_channels(&[], &elab_v2_hints(wit_bytes))
      .unwrap();
    let rec = hints.execute("witness_main0", pub_words.clone()).unwrap();
    assert_eq!(rec.output, vec![0], "{neg_name} must evaluate to REJECT (0)");

    let t_p = Instant::now();
    let proof_reject = backend
      .prove("witness_main0", &pub_words, &rec)
      .expect("prove rejecting trace");
    let p_s = t_p.elapsed().as_secs_f64();

    // Honest proof of REJECT ([0]) verifies:
    backend
      .verify("witness_main0", &pub_words, &[0], rec.final_clock, &proof_reject)
      .expect("proof of REJECT [0] must verify");
    // Attempting to verify the same proof with claimed ACCEPT ([1]) MUST FAIL:
    assert!(
      backend
        .verify("witness_main0", &pub_words, &[1], rec.final_clock, &proof_reject)
        .is_err(),
      "{neg_name}: STARK verifier MUST reject ACCEPT [1] claim!"
    );
    // Attempting to forge a fresh proof claiming ACCEPT [1] from the rejecting trace MUST FAIL:
    let forged_traces = backend.build_traces(&rec).unwrap();
    let forged_proof = backend
      .prove_traces("witness_main0", &pub_words, &[1], rec.final_clock, forged_traces)
      .expect("build forged proof with mismatched public claim");
    assert!(
      backend
        .verify("witness_main0", &pub_words, &[1], rec.final_clock, &forged_proof)
        .is_err(),
      "{neg_name}: STARK verifier MUST reject forged ACCEPT [1] proof!"
    );
    eprintln!(
      "[elab-neg-STARK-PASS] {neg_name:<26} out=0, proveReject={p_s:.3}s, verify([0])=ACCEPT, verify([1])=REJECT, forged([1])=REJECT"
    );
  }

  let final_hwm_mib = read_vm_hwm_kb().map_or(0.0, |kb| kb as f64 / 1024.0);
  eprintln!("[elab-stark] ALL E2E PROVE + VERIFY + NEGATIVE CONTROLS PASSED! Peak RSS={final_hwm_mib:.1} MiB");
}
