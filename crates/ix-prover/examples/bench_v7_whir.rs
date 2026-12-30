//! End-to-end Protocol `v7` (`F9 00`), `v7-zk` (`F9 02`), and terminal
//! `CertiWHIR` (`F9 04` transparent / `F9 05` ZOOK MSB-blinded `<500 KiB` ZK)
//! benchmark driver for `ix-prover`.
//!
//! Runs out-of-the-box with zero arguments on both CPU Xeon and CUDA GPUs:
//! - CPU Xeon:
//!   `cargo run --release -p ix-prover --example bench_v7_whir`
//! - CUDA GPU (`g7e.8xlarge`):
//!   `cargo run --release -p ix-prover --features parallel,cuda --example bench_v7_whir -- --device 0`
//!
//! Optional flags:
//! - `--device <N>`         CUDA device index (requires `--features cuda`)
//! - `--qpow <bits>`        Query PoW grinding bits (default: `28`, 128-bit PQ)
//! - `--v7-depth <D>`       Synthetic Aiur call-tree depth (`2^D` leaf rows, default: `11`)
//! - `--whir-log-n <M>`     CertiWHIR Hop-4 `log2(N)` (default: `20` -> `N = 2^20`)
//! - `--package <PATH.ixa>` Optional real Aiur `.ixa` package for `v7`/`v7-zk`
//! - `--input <PATH>`       Optional `.ixf` or `.ixi` input for `--package`
//! - `--json`               Also emit machine-readable JSON summary at the end

use std::{path::Path, time::Instant};

use aiur::{
  artifact::{Digest, Package},
  bytecode::{
    Binary, Entry, Function, Instruction, Program as RawProgram, Type, VERSION,
  },
  field::FieldBackend,
  library::io::Invocation,
  trace::{
    Action, Chip, ChipDepth, ColumnWrite, FunctionPlan, MemoryLookup,
    Polynomial, PopulationStep, Send as TraceSend, TraceArtifact,
    stark::V7Parameters,
  },
  value::IoType,
};
use ix_prover::{
  system::Program,
  v7::{V7System, V7ZkSystem},
  whir::{
    Ext5, WHIR_DEFAULT_QUERY_POW_BITS, WhirConfig, WhirDevice, WhirMode,
    WhirParams, WhirPreset, prove_whir_columns, verify_whir_columns,
  },
};
use multi_stark::{
  p3_field::{PrimeCharacteristicRing, PrimeField64},
  types::Val,
};
use serde_json::json;

#[cfg(target_os = "linux")]
fn peak_rss_mib() -> f64 {
  let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
  // SAFETY: `usage` is valid writable storage for `getrusage`.
  let rc = unsafe { libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()) };
  if rc == 0 {
    // SAFETY: `getrusage` initialized `usage` on return code 0.
    let ru = unsafe { usage.assume_init() };
    #[allow(clippy::cast_precision_loss)]
    {
      ru.ru_maxrss as f64 / 1024.0
    }
  } else {
    0.0
  }
}

#[cfg(not(target_os = "linux"))]
fn peak_rss_mib() -> f64 {
  0.0
}

fn format_kib(bytes: usize) -> f64 {
  #[allow(clippy::cast_precision_loss)]
  {
    bytes as f64 / 1024.0
  }
}

fn poly_var(i: usize) -> Polynomial {
  Polynomial::Var(i)
}

fn poly_const(v: u64) -> Polynomial {
  Polynomial::Const(v)
}

fn poly_add(a: Polynomial, b: Polynomial) -> Polynomial {
  Polynomial::Add(Box::new([a, b]))
}

fn poly_sub(a: Polynomial, b: Polynomial) -> Polynomial {
  Polynomial::Sub(Box::new([a, b]))
}

fn poly_mul(a: Polynomial, b: Polynomial) -> Polynomial {
  Polynomial::Mul(Box::new([a, b]))
}

/// Build a self-contained non-recursive binary call-tree Aiur program of depth
/// `depth` (`2^depth` distinct `leaf` evaluations, `2^(depth+1) - 1` total rows,
/// degree-2/3 constraints, cross-chip LogUp call sends, and ROM store/load).
fn build_synthetic_aiur_program(depth: usize) -> Result<Program, String> {
  if !(1..=16).contains(&depth) {
    return Err(format!("--v7-depth must be in 1..=16, got {depth}"));
  }
  let mut functions = Vec::with_capacity(depth + 1);
  let mut chips = Vec::with_capacity(depth + 1);
  let mut fn_plans = Vec::with_capacity(depth + 1);

  // Function 0: leaf(x) -> x^3 + x + 1 roundtripped through ROM store/load.
  functions.push(Function {
    name: "leaf".into(),
    params: vec![Type::Field],
    result: Type::Field,
    registers: 8,
    is_mutable: false,
    code: vec![
      Instruction::Binary {
        dest: 1,
        operator: Binary::Mul,
        left: 0,
        right: 0,
      },
      Instruction::Binary {
        dest: 2,
        operator: Binary::Mul,
        left: 1,
        right: 0,
      },
      Instruction::Binary {
        dest: 3,
        operator: Binary::Add,
        left: 2,
        right: 0,
      },
      Instruction::Literal { dest: 4, value: 1 },
      Instruction::Binary {
        dest: 5,
        operator: Binary::Add,
        left: 3,
        right: 4,
      },
      Instruction::Store { r#type: Type::Field, value: vec![5], dest: 6 },
      Instruction::Load { r#type: Type::Field, pointer: 6, dest: vec![7] },
      Instruction::Ret { value: vec![7] },
    ],
  });
  chips.push(Chip {
    name: "leaf".into(),
    width: 9,
    activation: 8,
    inputs: vec![0],
    output: vec![poly_var(7)],
    constraints: vec![
      poly_sub(poly_var(1), poly_mul(poly_var(0), poly_var(0))),
      poly_sub(poly_var(2), poly_mul(poly_var(1), poly_var(0))),
      poly_sub(poly_var(3), poly_add(poly_var(2), poly_var(0))),
      poly_sub(poly_var(4), poly_var(8)),
      poly_sub(poly_var(5), poly_add(poly_var(3), poly_var(4))),
    ],
    sends: vec![],
    memory: vec![
      MemoryLookup {
        r#type: Type::Field,
        address: poly_var(6),
        values: vec![poly_var(5)],
        enable: poly_var(8),
      },
      MemoryLookup {
        r#type: Type::Field,
        address: poly_var(6),
        values: vec![poly_var(7)],
        enable: poly_var(8),
      },
    ],
    depth: ChipDepth::default(),
  });
  fn_plans.push(FunctionPlan {
    name: "leaf".into(),
    chip: "leaf".into(),
    witnesses: 8,
    inputs: vec![0],
    output: vec![7],
    steps: vec![
      PopulationStep {
        guard: poly_const(1),
        action: Action::Assign {
          dest: vec![1],
          values: vec![poly_mul(poly_var(0), poly_var(0))],
        },
      },
      PopulationStep {
        guard: poly_const(1),
        action: Action::Assign {
          dest: vec![2],
          values: vec![poly_mul(poly_var(1), poly_var(0))],
        },
      },
      PopulationStep {
        guard: poly_const(1),
        action: Action::Assign {
          dest: vec![3],
          values: vec![poly_add(poly_var(2), poly_var(0))],
        },
      },
      PopulationStep {
        guard: poly_const(1),
        action: Action::Assign { dest: vec![4], values: vec![poly_const(1)] },
      },
      PopulationStep {
        guard: poly_const(1),
        action: Action::Assign {
          dest: vec![5],
          values: vec![poly_add(poly_var(3), poly_var(4))],
        },
      },
      PopulationStep {
        guard: poly_const(1),
        action: Action::Store {
          r#type: Type::Field,
          values: vec![poly_var(5)],
          dest: 6,
        },
      },
      PopulationStep {
        guard: poly_const(1),
        action: Action::Load {
          r#type: Type::Field,
          address: poly_var(6),
          dest: vec![7],
        },
      },
    ],
    writes: (0..8)
      .map(|col| ColumnWrite {
        column: col,
        source: col,
        guard: poly_const(1),
      })
      .collect(),
  });

  // Functions 1..=depth: node_k(x) = callee(2x) + callee(2x + 1) + x.
  for level in 1..=depth {
    let name = format!("node_{level}");
    let callee_idx = level - 1;
    let callee_name =
      if level == 1 { "leaf".to_owned() } else { format!("node_{callee_idx}") };
    functions.push(Function {
      name: name.clone(),
      params: vec![Type::Field],
      result: Type::Field,
      registers: 8,
      is_mutable: false,
      code: vec![
        Instruction::Binary {
          dest: 1,
          operator: Binary::Add,
          left: 0,
          right: 0,
        },
        Instruction::Literal { dest: 2, value: 1 },
        Instruction::Binary {
          dest: 3,
          operator: Binary::Add,
          left: 1,
          right: 2,
        },
        Instruction::Call {
          function: callee_idx,
          args: vec![1],
          dest: vec![4],
        },
        Instruction::Call {
          function: callee_idx,
          args: vec![3],
          dest: vec![5],
        },
        Instruction::Binary {
          dest: 6,
          operator: Binary::Add,
          left: 4,
          right: 5,
        },
        Instruction::Binary {
          dest: 7,
          operator: Binary::Add,
          left: 6,
          right: 0,
        },
        Instruction::Ret { value: vec![7] },
      ],
    });
    chips.push(Chip {
      name: name.clone(),
      width: 9,
      activation: 8,
      inputs: vec![0],
      output: vec![poly_var(7)],
      constraints: vec![
        poly_sub(poly_var(1), poly_add(poly_var(0), poly_var(0))),
        poly_sub(poly_var(2), poly_var(8)),
        poly_sub(poly_var(3), poly_add(poly_var(1), poly_var(2))),
        poly_sub(poly_var(6), poly_add(poly_var(4), poly_var(5))),
        poly_sub(poly_var(7), poly_add(poly_var(6), poly_var(0))),
      ],
      sends: vec![
        TraceSend {
          channel: callee_name.clone(),
          args: vec![poly_var(1)],
          result: vec![4],
          enable: poly_var(8),
        },
        TraceSend {
          channel: callee_name.clone(),
          args: vec![poly_var(3)],
          result: vec![5],
          enable: poly_var(8),
        },
      ],
      memory: vec![],
      depth: ChipDepth::default(),
    });
    fn_plans.push(FunctionPlan {
      name: name.clone(),
      chip: name,
      witnesses: 8,
      inputs: vec![0],
      output: vec![7],
      steps: vec![
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign {
            dest: vec![1],
            values: vec![poly_add(poly_var(0), poly_var(0))],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign {
            dest: vec![2],
            values: vec![poly_const(1)],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign {
            dest: vec![3],
            values: vec![poly_add(poly_var(1), poly_var(2))],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Call {
            name: callee_name.clone(),
            args: vec![poly_var(1)],
            dest: vec![4],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Call {
            name: callee_name,
            args: vec![poly_var(3)],
            dest: vec![5],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign {
            dest: vec![6],
            values: vec![poly_add(poly_var(4), poly_var(5))],
          },
        },
        PopulationStep {
          guard: poly_const(1),
          action: Action::Assign {
            dest: vec![7],
            values: vec![poly_add(poly_var(6), poly_var(0))],
          },
        },
      ],
      writes: (0..8)
        .map(|col| ColumnWrite {
          column: col,
          source: col,
          guard: poly_const(1),
        })
        .collect(),
    });
  }

  let root_name = format!("node_{depth}");
  let raw = RawProgram {
    version: VERSION,
    modulus: Val::ORDER_U64,
    no_memoize: false,
    functions,
    enums: vec![],
    tables: vec![],
    maps: vec![],
    entries: vec![Entry {
      name: root_name,
      function: depth,
      inputs: vec![IoType::Field],
      output: Some(IoType::Field),
    }],
  };
  let trace = TraceArtifact {
    version: 3,
    modulus: Val::ORDER_U64,
    limbs: vec![],
    chips,
    functions: fn_plans,
    groups: vec![],
    vectorized: vec![],
  };
  let digest = Digest::of(
    &Package { program: raw.clone(), trace: Some(trace.clone()) }.encode(),
  );
  Program::new(raw, trace, digest)
}

struct CliOpts {
  device: Option<i32>,
  qpow: usize,
  v7_depth: usize,
  whir_log_n: usize,
  package: Option<String>,
  input: Option<String>,
  json_out: bool,
}

fn parse_cli() -> Result<CliOpts, String> {
  let mut opts = CliOpts {
    device: None,
    qpow: WHIR_DEFAULT_QUERY_POW_BITS,
    v7_depth: 11,
    whir_log_n: 20,
    package: None,
    input: None,
    json_out: false,
  };
  let args: Vec<String> = std::env::args().skip(1).collect();
  let mut i = 0usize;
  while i < args.len() {
    match args[i].as_str() {
      "--device" => {
        i += 1;
        let raw = args.get(i).ok_or("--device requires an integer index")?;
        opts.device = Some(
          raw
            .parse::<i32>()
            .map_err(|e| format!("invalid --device {raw:?}: {e}"))?,
        );
      },
      "--qpow" => {
        i += 1;
        let raw = args.get(i).ok_or("--qpow requires a bit count")?;
        opts.qpow = raw
          .parse::<usize>()
          .map_err(|e| format!("invalid --qpow {raw:?}: {e}"))?;
      },
      "--v7-depth" => {
        i += 1;
        let raw = args.get(i).ok_or("--v7-depth requires a depth 1..=16")?;
        opts.v7_depth = raw
          .parse::<usize>()
          .map_err(|e| format!("invalid --v7-depth {raw:?}: {e}"))?;
      },
      "--whir-log-n" => {
        i += 1;
        let raw = args.get(i).ok_or("--whir-log-n requires a log2(N)")?;
        opts.whir_log_n = raw
          .parse::<usize>()
          .map_err(|e| format!("invalid --whir-log-n {raw:?}: {e}"))?;
      },
      "--package" => {
        i += 1;
        opts.package =
          Some(args.get(i).ok_or("--package requires a path")?.clone());
      },
      "--input" => {
        i += 1;
        opts.input =
          Some(args.get(i).ok_or("--input requires a path")?.clone());
      },
      "--json" => opts.json_out = true,
      "--help" | "-h" => {
        println!(
          "usage: bench_v7_whir [--device N] [--qpow BITS] [--v7-depth D] [--whir-log-n M] [--package PKG.ixa --input IN.ixf|.ixi] [--json]"
        );
        std::process::exit(0);
      },
      other => return Err(format!("unknown argument: {other}")),
    }
    i += 1;
  }
  Ok(opts)
}

fn build_whir_params(
  preset: WhirPreset,
  mode: WhirMode,
  whir_log_n: usize,
  qpow: usize,
) -> Result<WhirParams, String> {
  if whir_log_n == 23 {
    return Ok(preset.params(mode, qpow));
  }
  let mut p = preset.params(mode, qpow);
  if !(10..=23).contains(&whir_log_n) {
    return Err(format!("--whir-log-n must be in 10..=23, got {whir_log_n}"));
  }
  p.log_n = whir_log_n;
  let max_rounds = (whir_log_n - 4) / p.folding_factor;
  p.queries.truncate(max_rounds.max(1));
  p.final_log_len = whir_log_n - p.queries.len() * p.folding_factor;
  Ok(p)
}

fn run() -> Result<(), String> {
  let opts = parse_cli()?;
  let device = WhirDevice::from_option(opts.device);
  device.validate()?;

  let build_features = match (cfg!(feature = "parallel"), cfg!(feature = "cuda"))
  {
    (true, true) => "parallel,cuda",
    (true, false) => "parallel",
    (false, true) => "cuda",
    (false, false) => "serial",
  };
  println!("=== Ix 0.6.0 Protocol v7 / v7-zk + Terminal CertiWHIR Benchmark ===");
  println!(
    "backend={} | features=[{build_features}] | qpow={} | v7_depth={} (2^{} leaves) | whir_log_n={}\n",
    device.label(),
    opts.qpow,
    opts.v7_depth,
    opts.v7_depth,
    opts.whir_log_n
  );

  // ── Part 1: Prepare & execute Aiur program for v7 / v7-zk inner STARK ──
  let (workload_label, program, entry, args, record) = match (
    &opts.package,
    &opts.input,
  ) {
    (Some(pkg_path), Some(input_path)) => {
      let prog = ix_prover::load_program(Path::new(pkg_path))?;
      let inv = if input_path.ends_with(".ixf") {
        ixvm::fixture::Fixture::load(Path::new(input_path))?
          .check_claim_invocation(false)?
      } else {
        Invocation::load(Path::new(input_path))?
      };
      let args = prog.checked().field().decode(&inv.args)?;
      let hints = if inv.entry.starts_with("IxVM::") {
        ixvm::prepare_streams(prog.checked(), &inv.streams)?
      } else {
        stark_verifier::prepare(prog.checked(), &inv.streams)?
      };
      let rec = hints
        .execute(&inv.entry, args.clone())
        .map_err(|e| format!("execute {}: {e}", inv.entry))?;
      (format!("artifact:{pkg_path}"), prog, inv.entry, args, rec)
    },
    (None, None) => {
      let prog = build_synthetic_aiur_program(opts.v7_depth)?;
      let entry = format!("node_{}", opts.v7_depth);
      let args = vec![Val::ONE];
      let rec = prog
        .checked()
        .execute(&entry, args.clone())
        .map_err(|e| format!("execute {entry}: {e}"))?;
      (
        format!("aiur-v7-tree-2^{}", opts.v7_depth),
        prog,
        entry,
        args,
        rec,
      )
    },
    _ => {
      return Err("--package and --input must be provided together".into());
    },
  };
  let output = record.output.clone();

  let inner_params = if opts.qpow == WHIR_DEFAULT_QUERY_POW_BITS {
    V7Parameters::INNER_ARITY16_DEFAULT
  } else {
    V7Parameters {
      query_proof_of_work_bits: opts.qpow,
      ..V7Parameters::INNER_ARITY16_DEFAULT
    }
  };
  let use_floor = opts.qpow == WHIR_DEFAULT_QUERY_POW_BITS;

  // 1a. Protocol v7 Inner STARK (`F9 00`, `Fp^5` + `BLAKE2b-512` + Stage-1 pinning)
  let t_setup7 = Instant::now();
  let sys_v7 = if use_floor {
    V7System::prepare_on_device(&program, inner_params, opts.device)?
  } else {
    V7System::prepare_below_floor(&program, inner_params)?
  };
  let v7_setup_ms = t_setup7.elapsed().as_secs_f64() * 1_000.0;
  let proven_v7 = sys_v7.prove_record(&record, &entry, &args, &output)?;
  let t_ver7 = Instant::now();
  if let Some(env) = &proven_v7.envelope_bytes {
    let hdr = sys_v7.verify_envelope(&entry, &args, &output, env)?;
    assert!(!hdr.zk);
    assert_eq!(hdr.salt_bytes, 0);
    // Negative control: 1-bit flip in envelope body must fail closed.
    let mut bad = env.clone();
    let mid = bad.len() / 2;
    bad[mid] ^= 1;
    assert!(
      sys_v7.verify_envelope(&entry, &args, &output, &bad).is_err(),
      "v7 tamper control failed"
    );
  } else {
    sys_v7.verify_proof_bytes(
      &entry,
      &args,
      &output,
      &proven_v7.proof_bytes,
    )?;
  }
  let v7_verify_ms = t_ver7.elapsed().as_secs_f64() * 1_000.0;
  let v7_bytes = proven_v7
    .envelope_bytes
    .as_ref()
    .map_or(proven_v7.proof_bytes.len(), Vec::len);
  let v7_rss_mib = peak_rss_mib();
  println!(
    "[v7    F9 00 inner] {workload_label:<18} | {v7_bytes:>8} B ({:7.2} KiB) | setup={v7_setup_ms:7.1} ms | wit={:6.1} ms | prove={:8.1} ms | verify={v7_verify_ms:6.2} ms | rss={v7_rss_mib:6.1} MiB | PASS",
    format_kib(v7_bytes),
    proven_v7.witness_ms,
    proven_v7.prove_ms
  );

  // 1b. Protocol v7-zk Inner STARK (`F9 02`, `64 B` keyed `BLAKE2b-512` salt + `zk_seed.len() >= 32`)
  let t_setup7zk = Instant::now();
  let sys_v7zk = if use_floor {
    V7ZkSystem::prepare_on_device(&program, inner_params, opts.device)?
  } else {
    V7ZkSystem::prepare_below_floor(&program, inner_params)?
  };
  let v7zk_setup_ms = t_setup7zk.elapsed().as_secs_f64() * 1_000.0;
  // Negative controls: short (< 32 B) and all-zero zk_seed must be rejected fail-closed.
  assert!(
    sys_v7zk
      .prove_record(&record, &entry, &args, &output, Some(&[0x55u8; 31]))
      .is_err(),
    "v7-zk short seed control failed"
  );
  assert!(
    sys_v7zk
      .prove_record(&record, &entry, &args, &output, Some(&[0u8; 32]))
      .is_err(),
    "v7-zk all-zero seed control failed"
  );
  let zk_seed = ix_prover::whir_d2::fill_os_csprng_seed()?;
  let proven_v7zk =
    sys_v7zk.prove_record(&record, &entry, &args, &output, Some(&zk_seed))?;
  let t_ver7zk = Instant::now();
  if let Some(env) = &proven_v7zk.envelope_bytes {
    let hdr = sys_v7zk.verify_envelope(&entry, &args, &output, env)?;
    assert!(hdr.zk);
    assert!(hdr.fixed_outer_shape);
    assert_eq!(hdr.salt_bytes, 64);
    let mut bad = env.clone();
    let mid = bad.len() / 2;
    bad[mid] ^= 1;
    assert!(
      sys_v7zk.verify_envelope(&entry, &args, &output, &bad).is_err(),
      "v7-zk tamper control failed"
    );
  } else {
    sys_v7zk.verify_proof_bytes(
      &entry,
      &args,
      &output,
      &proven_v7zk.proof_bytes,
    )?;
  }
  let v7zk_verify_ms = t_ver7zk.elapsed().as_secs_f64() * 1_000.0;
  let v7zk_bytes = proven_v7zk
    .envelope_bytes
    .as_ref()
    .map_or(proven_v7zk.proof_bytes.len(), Vec::len);
  let v7zk_rss_mib = peak_rss_mib();
  println!(
    "[v7-zk F9 02 inner] {workload_label:<18} | {v7zk_bytes:>8} B ({:7.2} KiB) | setup={v7zk_setup_ms:7.1} ms | wit={:6.1} ms | prove={:8.1} ms | verify={v7zk_verify_ms:6.2} ms | rss={v7zk_rss_mib:6.1} MiB | PASS\n",
    format_kib(v7zk_bytes),
    proven_v7zk.witness_ms,
    proven_v7zk.prove_ms
  );

  // Drop STARK systems & execution before allocating 2^20 WHIR witness so RSS
  // reflects each stage cleanly.
  drop(proven_v7);
  drop(proven_v7zk);
  drop(sys_v7);
  drop(sys_v7zk);
  drop(record);
  drop(program);

  // ── Part 2: Direct Multi-Column CertiWHIR PCS (`v7-J` & `CDHZ25`, `F9 04` + `F9 05`) ──
  println!(
    "Generating CertiWHIR multi-column witness (N=2^{}, C=20, k=3, qpow={})...",
    opts.whir_log_n, opts.qpow
  );
  let n_rows = 1usize << opts.whir_log_n;
  let cols: Vec<Vec<Val>> = (0..20usize)
    .map(|c| {
      (0..n_rows)
        .map(|i| Val::from_u64(((i as u64).wrapping_mul(17) ^ ((c as u64) * 31 + 7)) % 65_537))
        .collect()
    })
    .collect();
  let eval_point: Vec<Ext5> = (0..opts.whir_log_n)
    .map(|i| Ext5::from_u64(13 + (i as u64) * 29))
    .collect();
  println!(
    "CertiWHIR witness ready (peak RSS: {:.1} MiB)\n",
    peak_rss_mib()
  );

  let mut whir_rows = Vec::new();
  for preset in [WhirPreset::V7J, WhirPreset::Cdhz25] {
    for mode in [WhirMode::Transparent, WhirMode::Zk] {
      let params = build_whir_params(preset, mode, opts.whir_log_n, opts.qpow)?;
      let cfg = WhirConfig {
        preset: Some(preset),
        mode,
        params,
        device,
        enforce_max_proof_bytes: true,
      };
      let seed_opt = if mode.is_zk() {
        // Negative control: < 32 B seed must fail closed.
        assert!(
          prove_whir_columns(&cfg, &cols, &eval_point, Some(&[0x11u8; 31])).is_err(),
          "CertiWHIR ZK short seed control failed"
        );
        Some(zk_seed.as_slice())
      } else {
        None
      };
      let proven = prove_whir_columns(&cfg, &cols, &eval_point, seed_opt)?;
      let t_v = Instant::now();
      let vr = verify_whir_columns(&cfg, &proven.proof, &eval_point, &proven.targets)?;
      let verify_ms = t_v.elapsed().as_secs_f64() * 1_000.0;
      assert_eq!(vr, proven.root0, "CertiWHIR root0 mismatch");
      let mode_cap = mode.max_envelope_bytes();
      assert!(
        proven.proof.len() < mode_cap,
        "{} {} exceeded cap {mode_cap}: {} B",
        preset.name(),
        mode.label(),
        proven.proof.len()
      );
      // Negative control: 1-bit flip in proof must fail closed.
      let mut bad = proven.proof.clone();
      if let Some(last) = bad.last_mut() {
        *last ^= 1;
      }
      assert!(
        verify_whir_columns(&cfg, &bad, &eval_point, &proven.targets).is_err(),
        "CertiWHIR tamper control failed"
      );

      let bytes = proven.stats.total_bytes;
      let kib = format_kib(bytes);
      let ws = &proven.stats;
      let tot_leaf: usize = ws.round_leaf_bytes.iter().sum();
      let tot_salt: usize = ws.round_salt_bytes.iter().sum();
      let tot_sib: usize = ws.round_sibling_count.iter().sum::<usize>() * 64;
      let rss_mib = peak_rss_mib();
      println!(
        "[WHIR {:<6} {:<11}] {:>8} B ({kib:6.2} KiB, <{mode_cap} B PASS) | prove={:8.1} ms | verify={verify_ms:6.2} ms | rss={rss_mib:6.1} MiB",
        preset.name(),
        if mode.is_zk() { "F9 05 ZK" } else { "F9 04 trans" },
        bytes,
        ws.prove_ms,
      );
      println!(
        "  breakdown: front={:.2} KiB (res={:.2} KiB), leaves={:.2} KiB, salts={:.2} KiB, siblings={:.2} KiB ({:?})",
        format_kib(ws.front_bytes),
        format_kib(ws.residual_bytes),
        format_kib(tot_leaf),
        format_kib(tot_salt),
        format_kib(tot_sib),
        ws.round_sibling_count
      );
      whir_rows.push(json!({
        "preset": preset.name(),
        "mode": mode.label(),
        "proof_bytes": bytes,
        "proof_kib": kib,
        "under_mode_cap": bytes < mode_cap,
        "prove_ms": ws.prove_ms,
        "verify_ms": verify_ms,
        "peak_rss_mib": rss_mib,
        "verified": true,
      }));
    }
    println!();
  }

  if opts.json_out {
    println!(
      "{}",
      serde_json::to_string_pretty(&json!({
        "backend": device.label(),
        "features": build_features,
        "qpow": opts.qpow,
        "v7_inner": {
          "workload": workload_label,
          "proof_bytes": v7_bytes,
          "proof_kib": format_kib(v7_bytes),
          "setup_ms": v7_setup_ms,
          "verify_ms": v7_verify_ms,
          "peak_rss_mib": v7_rss_mib,
          "verified": true,
        },
        "v7_zk_inner": {
          "workload": workload_label,
          "proof_bytes": v7zk_bytes,
          "proof_kib": format_kib(v7zk_bytes),
          "setup_ms": v7zk_setup_ms,
          "verify_ms": v7zk_verify_ms,
          "peak_rss_mib": v7zk_rss_mib,
          "verified": true,
        },
        "certiwhir_hop4": whir_rows,
        "final_peak_rss_mib": peak_rss_mib(),
      }))
      .map_err(|e| e.to_string())?
    );
  }
  Ok(())
}

fn main() {
  if let Err(err) = run() {
    eprintln!("bench_v7_whir: {err}");
    std::process::exit(1);
  }
}
