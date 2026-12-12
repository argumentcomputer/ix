//! End-to-end CPU benchmark comparing shipped Protocol `v6` (`Fp^3` + BLAKE3)
//! against final Protocol `v7` and `v7-zk` (`Fp^5` + RFC 7693 BLAKE2b-512 +
//! Stage-1 pinning) on real IxVM (`nat-add-comm.ixf`) and Aiur in-circuit `v7`
//! primitive workloads.
//!
//! Usage:
//!   cargo run --release --offline -p stark-verifier --features parallel \
//!     --example v7_bench -- <mode> [--ixvm PACKAGE INPUT | --v7-primitives PACKAGE]
//!
//! Modes:
//!   v6            Protocol v6 default `(2, 128, 0, 20, mla=1, lfp=0)`
//!   v7-same       Protocol v7 at v6 params `(2, 128, 0, 20)` (primitive delta)
//!   v7-inner-nopow Protocol v7 inner params without PoW `(3, 174, 0, 0)`
//!   v7-inner      Protocol v7 canonical inner `(3, 174, 0, 28, mla=1, lfp=0)`
//!   v7-ep1        Protocol v7 canonical EP1 `(4, 130, 0, 28, mla=3, lfp=8)`
//!   v7-zk-ep1     Protocol v7-zk canonical EP1 `(4, 130, 0, 28, mla=3, lfp=8)`
use aiur::{
  artifact::Package,
  field::FieldBackend,
  library::io::Invocation,
  trace::{
    TracePlan,
    stark::{Backend, Parameters, V7Backend, V7Parameters, V7ZkBackend},
  },
};
use multi_stark::{p3_field::PrimeCharacteristicRing, types::Val};
use std::{error::Error, path::Path, time::Instant};

fn peak_rss_mib() -> f64 {
  let Ok(status) = std::fs::read_to_string("/proc/self/status") else {
    return 0.0;
  };
  for line in status.lines() {
    if let Some(rest) = line.strip_prefix("VmHWM:")
      && let Some(kb_str) = rest.split_whitespace().next()
      && let Ok(kb) = kb_str.parse::<f64>()
    {
      return kb / 1024.0;
    }
  }
  0.0
}

fn main() -> Result<(), Box<dyn Error>> {
  let cli: Vec<_> = std::env::args().collect();
  if cli.len() < 4 {
    return Err(
      "usage: v7_bench <v6|v7-same|v7-inner-nopow|v7-inner|v7-ep1|v7-zk-ep1> (--ixvm PKG INPUT | --v7-primitives PKG)"
        .into(),
    );
  }
  let mode = cli[1].as_str();
  let (workload, pkg_path, input_opt) = match cli[2].as_str() {
    "--ixvm" => {
      if cli.len() < 5 {
        return Err("--ixvm requires PACKAGE INPUT".into());
      }
      ("ixvm-nat-add-comm", cli[3].as_str(), Some(cli[4].as_str()))
    },
    "--v7-primitives" => ("aiur-v7-primitives", cli[3].as_str(), None),
    other => return Err(format!("unknown workload flag: {other}").into()),
  };

  let (package, _digest) = Package::load(Path::new(pkg_path))?;
  let (program, trace) = package.traced()?;
  let mut program = program.check_field::<Val>()?;
  program.track_depth(&trace)?;

  let (entry, args, record) = if let Some(input_path) = input_opt {
    let invocation = if input_path.ends_with(".ixf") {
      ixvm::fixture::Fixture::load(Path::new(input_path))?
        .check_claim_invocation(false)?
    } else {
      Invocation::load(Path::new(input_path))?
    };
    let args = program.field().decode(&invocation.args)?;
    let hints = if invocation.entry.starts_with("IxVM::") {
      ixvm::prepare_streams(&program, &invocation.streams)?
    } else {
      stark_verifier::prepare(&program, &invocation.streams)?
    };
    let record = hints.execute(&invocation.entry, args.clone())?;
    (invocation.entry, args, record)
  } else {
    let hints = stark_verifier::prepare(
      &program,
      &aiur::library::io::Streams::default(),
    )?;
    let args: Vec<Val> = [3u64, 7, 11, 13, 17, 19, 23, 29, 31, 37]
      .into_iter()
      .map(Val::from_u64)
      .collect();
    let record = hints.execute("V7Entry::verify_v7_roundtrip", args.clone())?;
    ("V7Entry::verify_v7_roundtrip".to_string(), args, record)
  };
  let output = record.output.clone();
  let plan = TracePlan::new(&program, trace)?;

  let (setup_s, witness_s, prove_s, verify_ms, proof_bytes) = match mode {
    "v6" => {
      let t = Instant::now();
      let backend = Backend::new(&plan, Parameters::DEFAULT)?;
      let setup_s = t.elapsed().as_secs_f64();
      let t = Instant::now();
      let witness = backend.generate(&record, &entry, &args)?;
      let witness_s = t.elapsed().as_secs_f64();
      let t = Instant::now();
      let proof = backend.prove(&entry, &args, &output, witness)?;
      let prove_s = t.elapsed().as_secs_f64();
      let t = Instant::now();
      backend.verify(&entry, &args, &output, &proof)?;
      let verify_ms = t.elapsed().as_secs_f64() * 1_000.0;
      let bytes = proof.to_bytes()?.len();
      (setup_s, witness_s, prove_s, verify_ms, bytes)
    },
    "v7-same" | "v7-inner-nopow" | "v7-inner" | "v7-ep1" => {
      let (params, enforce_floor) = match mode {
        "v7-same" => (
          V7Parameters {
            log_blowup: 2,
            num_queries: 128,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 20,
            max_log_arity: 1,
            log_final_poly_len: 0,
          },
          false,
        ),
        "v7-inner-nopow" => (
          V7Parameters {
            log_blowup: 3,
            num_queries: 174,
            commit_proof_of_work_bits: 0,
            query_proof_of_work_bits: 0,
            max_log_arity: 1,
            log_final_poly_len: 0,
          },
          false,
        ),
        "v7-inner" => (V7Parameters::INNER_DEFAULT, true),
        "v7-ep1" => (V7Parameters::EP1_DEFAULT, true),
        _ => unreachable!(),
      };
      let t = Instant::now();
      let backend = if enforce_floor {
        V7Backend::new(&plan, params)?
      } else {
        V7Backend::new_below_floor(&plan, params)?
      };
      let setup_s = t.elapsed().as_secs_f64();
      let t = Instant::now();
      let witness = backend.generate(&record, &entry, &args)?;
      let witness_s = t.elapsed().as_secs_f64();
      let t = Instant::now();
      let proof = backend.prove(&entry, &args, &output, witness)?;
      let prove_s = t.elapsed().as_secs_f64();
      let t = Instant::now();
      backend.verify(&entry, &args, &output, &proof)?;
      let verify_ms = t.elapsed().as_secs_f64() * 1_000.0;
      let bytes = proof.to_bytes()?.len();
      (setup_s, witness_s, prove_s, verify_ms, bytes)
    },
    "v7-zk-ep1" => {
      let params = V7Parameters::EP1_DEFAULT;
      let t = Instant::now();
      let backend = V7ZkBackend::new(&plan, params)?;
      let setup_s = t.elapsed().as_secs_f64();
      let t = Instant::now();
      let witness = backend.generate(&record, &entry, &args)?;
      let witness_s = t.elapsed().as_secs_f64();
      let t = Instant::now();
      let proof = backend.prove(&entry, &args, &output, witness)?;
      let prove_s = t.elapsed().as_secs_f64();
      let t = Instant::now();
      backend.verify(&entry, &args, &output, &proof)?;
      let verify_ms = t.elapsed().as_secs_f64() * 1_000.0;
      let bytes = proof.to_bytes()?.len();
      (setup_s, witness_s, prove_s, verify_ms, bytes)
    },
    other => return Err(format!("unknown mode: {other}").into()),
  };

  // Round the KiB display to two decimal places, including ties to even.
  let scaled_fraction = (proof_bytes % 1024) * 100;
  let hundredths = (proof_bytes / 1024) * 100 + scaled_fraction / 1024;
  let remainder = scaled_fraction % 1024;
  let round_up = remainder > 512 || (remainder == 512 && hundredths % 2 == 1);
  let hundredths = hundredths + usize::from(round_up);
  let proof_kib = format!("{}.{:02}", hundredths / 100, hundredths % 100);
  let rss_mib = peak_rss_mib();
  println!(
    "{workload} | {mode:<14} | setup={setup_s:6.3}s | wit={witness_s:6.3}s | prove={prove_s:6.3}s | verify={verify_ms:7.2}ms | proof={proof_kib:>8} KiB ({proof_bytes} B) | rss={rss_mib:7.1} MiB"
  );
  Ok(())
}
