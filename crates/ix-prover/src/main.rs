//! Tools over the prover library for the check scripts.
//!
//! - `ranges PROOF OUTPUT SIZE` writes the range advice of a raw proof:
//!   `preamble.bin`, `ranges.json` and per node `N.statement`, with `N.proofs`
//!   for leaves.
//! - `wrap-check KEY.bin CLAIMS.bin PROOF.bin` verifies an IxVM proof and its
//!   `.vk`/`.claims` sidecars through `stark_verifier::compress_wrap::Input`
//!   (plus tampered-claim and tampered-proof negative controls).
//! - `codegen ARTIFACT.ixa NAME EXECUTOR OUT_DIR [--cuda]` generates the
//!   native Rust executor (`native/<NAME>.rs`) and optionally CUDA trace
//!   writers (`cuda/<NAME>/*`) for any traced `.ixa` artifact.
//! - `fft-compare COMPILED.ixa HANDWRITTEN.ixa --ixe ENV.ixe [...]` measures
//!   exact MultiSTARK v6 FFT/NTT & LDE cost across all shards of an `.ixe`
//!   environment (and optional `.ixes` manifest), with optional `--prove-sample`
//!   wall-clock calibration.
//! - `aggr-compare ...` benchmarks and cross-checks fixed-`IxVM`-VK vs
//!   dynamic-VK `MultiStark::ix_aggr` artifacts (including negative controls).
use ix_prover::{
  aggr_compare, codegen, e2e_prove, fft_compare, hop25, load_program,
  protocol::atomic_json, system::Program, tools, v7, whir,
};
use serde_json::json;
use std::path::Path;

fn ranges(proof: &Path, out: &Path, size: &str) -> Result<(), String> {
  let size: usize = size.parse().map_err(|e| format!("range size: {e}"))?;
  let bytes = std::fs::read(proof).map_err(|e| e.to_string())?;
  let (preamble, nodes) = tools::ranges(&bytes, size)?;
  std::fs::create_dir_all(out).map_err(|e| e.to_string())?;
  let write = |name: String, bytes: &[u8]| {
    std::fs::write(out.join(name), bytes).map_err(|e| e.to_string())
  };
  write("preamble.bin".into(), &preamble)?;
  for (id, node) in nodes.iter().enumerate() {
    write(format!("{id}.statement"), &node.statement)?;
    if node.children.is_empty() {
      write(format!("{id}.proofs"), &node.proofs)?;
    }
  }
  let specs: Vec<_> = nodes
    .iter()
    .map(|n| json!({"lo":n.lo, "hi":n.hi, "children":n.children}))
    .collect();
  atomic_json(&out.join("ranges.json"), &specs)
}

fn wrap_check(
  key_path: &Path,
  claims_path: &Path,
  proof_path: &Path,
  row_cap: Option<u64>,
) -> Result<(), String> {
  let key = std::fs::read(key_path).map_err(|e| e.to_string())?;
  let claims = std::fs::read(claims_path).map_err(|e| e.to_string())?;
  let proof_file = std::fs::read(proof_path).map_err(|e| e.to_string())?;
  if proof_file.starts_with(b"IXAIUR2\0")
    || proof_file.starts_with(b"IXAGGR2\0")
    || proof_file.starts_with(b"IXSTARK6\0")
    || proof_file.starts_with(&[0xF8, 0x00, 0x00, 0x06])
  {
    return Err(
      "Protocol v6 proofs (IXAIUR2/IXAGGR2/IXSTARK6/F8) were retired in Ix 0.6.0; re-prove with Pure Protocol v7"
        .into(),
    );
  }
  if proof_file.starts_with(ix_prover::aggregate::IXVM_V7_MAGIC)
    || proof_file.starts_with(ix_prover::aggregate::AGGR_V7_MAGIC)
    || proof_file.starts_with(b"IXV7VM0\0")
  {
    return Err(
      "wrap-check is a legacy v6 CompressWrap tool and does not accept Pure Protocol v7 magic prefixes (IXV7LF0/IXV7AG0/IXV7VM0); use `ix-prover v7-check`"
        .into(),
    );
  }
  let raw_proof = proof_file.as_slice();
  let key_digest = *blake3::hash(&key).as_bytes();
  let input = stark_verifier::compress_wrap::Input::from_bytes_with_row_cap(
    &key, key_digest, &claims, raw_proof, row_cap,
  )?;

  // Negative control 1: flip LSB of the last claim word; must be rejected.
  let mut bad_claims = claims;
  let last_word_lsb = bad_claims
    .len()
    .checked_sub(8)
    .ok_or("claims file shorter than one word")?;
  bad_claims[last_word_lsb] ^= 1;
  if stark_verifier::compress_wrap::Input::from_bytes_with_row_cap(
    &key,
    key_digest,
    &bad_claims,
    raw_proof,
    row_cap,
  )
  .is_ok()
  {
    return Err(
      "CONTROL FAILED: CompressWrap accepted tampered root claims".into(),
    );
  }

  // Negative control 2: wrong key pin; must be rejected.
  let mut bad_key_digest = key_digest;
  bad_key_digest[0] ^= 1;
  if stark_verifier::compress_wrap::Input::from_bytes_with_row_cap(
    &key,
    bad_key_digest,
    input.claims_bytes(),
    raw_proof,
    row_cap,
  )
  .is_ok()
  {
    return Err("CONTROL FAILED: CompressWrap accepted wrong key pin".into());
  }

  // Negative control 3: flip a byte of the raw proof; must be rejected.
  let mut bad_proof = raw_proof.to_vec();
  let mid = bad_proof.len() / 2;
  if let Some(byte) = bad_proof.get_mut(mid) {
    *byte ^= 1;
  } else {
    return Err("empty proof".into());
  }
  if stark_verifier::compress_wrap::Input::from_bytes_with_row_cap(
    &key,
    key_digest,
    input.claims_bytes(),
    &bad_proof,
    row_cap,
  )
  .is_ok()
  {
    return Err("CONTROL FAILED: CompressWrap accepted tampered proof".into());
  }

  // Negative control 4: tighter S8-04 row_cap < trace_rows must be rejected.
  let rejected_over_row_cap = if input.trace_rows() > 1 {
    let tight_cap = u64::try_from(input.trace_rows() - 1)
      .unwrap_or(ixvm::pin::GOLDILOCKS_MAX_ROW_CAP);
    if stark_verifier::compress_wrap::Input::from_bytes_with_row_cap(
      &key,
      key_digest,
      input.claims_bytes(),
      raw_proof,
      Some(tight_cap),
    )
    .is_ok()
    {
      return Err(
        "CONTROL FAILED: CompressWrap accepted proof exceeding row_cap".into(),
      );
    }
    true
  } else {
    false
  };

  let stmt = input.statement();
  println!(
    "{}",
    json!({
      "verified": true,
      "key_digest": blake3::Hash::from(stmt.key_digest).to_hex().to_string(),
      "claims_digest": blake3::Hash::from(stmt.claims_digest).to_hex().to_string(),
      "claim_rows": input.claims().len(),
      "claim_words": input.claims().first().map_or(0, Vec::len),
      "statement_args": stmt.arguments(),
      "proof_bytes": raw_proof.len(),
      "trace_rows": input.trace_rows(),
      "row_cap": row_cap.unwrap_or(ixvm::pin::GOLDILOCKS_MAX_ROW_CAP),
      "rejected_tampered_claim": true,
      "rejected_wrong_key_pin": true,
      "rejected_tampered_proof": true,
      "rejected_over_row_cap": rejected_over_row_cap,
    })
  );
  Ok(())
}

fn codegen_cmd(
  artifact: &Path,
  name: &str,
  executor: &str,
  out: &Path,
  cuda: bool,
) -> Result<(), String> {
  let (package, digest) = aiur::artifact::Package::load(artifact)?;
  let (program, trace) = package.traced()?;
  let loaded = Program::new(program, trace, digest)?;
  let files = codegen::sources_for(&loaded, name, executor, cuda)?;
  let mut written = Vec::with_capacity(files.len());
  for (rel, contents) in files {
    let dest = out.join(&rel);
    if let Some(parent) = dest.parent() {
      std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    std::fs::write(&dest, contents).map_err(|e| e.to_string())?;
    written.push(rel);
  }
  println!(
    "{}",
    json!({
      "name": name,
      "executor": executor,
      "fingerprint": loaded.native_fingerprint(),
      "cuda": cuda,
      "files": written,
    })
  );
  Ok(())
}

/// Read the production geometry from the envelope. In particular, transparent
/// M24 uses 32 bits even though the direct M23 default is 28. An explicit
/// --qpow is an expectation, never an override of the verifier parameters.
fn whir_check_qpow(bytes: &[u8], expected: Option<usize>) -> Result<usize, String> {
  let header = ix_prover::whir_d2::WhirEnvelopeHeaderV2::decode(bytes, true, true)
    .map_err(|e| e.to_string())?;
  let actual = usize::from(header.query_pow_bits);
  if let Some(want) = expected
    && want != actual
  {
    return Err(format!("--qpow expected {want} bits, envelope requires {actual}"));
  }
  Ok(actual)
}

fn whir_check(
  preset_arg: &str,
  mode_arg: &str,
  proof_path: &Path,
  expected_qpow: Option<usize>,
) -> Result<(), String> {
  let preset = whir::WhirPreset::parse(preset_arg)?;
  let mode = whir::WhirMode::parse(mode_arg)?;
  let bytes = std::fs::read(proof_path).map_err(|e| e.to_string())?;
  let qpow = whir_check_qpow(&bytes, expected_qpow)?;
  let cfg = whir::WhirConfig::from_preset(preset, mode, qpow);
  let (root0, verify_ms) = whir::verify_hop4(&cfg, &bytes)?;

  // Negative control 1: flip a bit at the end of the proof; must be rejected.
  let mut bad = bytes.clone();
  if let Some(last) = bad.last_mut() {
    *last ^= 1;
  }
  if whir::verify_hop4(&cfg, &bad).is_ok() {
    return Err("CONTROL FAILED: CertiWHIR accepted tampered proof".into());
  }

  // Negative control 2: wrong mode header; must be rejected.
  let other_mode = match mode {
    whir::WhirMode::Transparent => whir::WhirMode::Zk,
    whir::WhirMode::Zk => whir::WhirMode::Transparent,
  };
  let other_qpow =
    usize::from(preset.to_d2_preset().expected_prod_query_pow_bits(other_mode.is_zk()));
  let other_cfg = whir::WhirConfig::from_preset(preset, other_mode, other_qpow);
  if whir::verify_hop4(&other_cfg, &bytes).is_ok() {
    return Err("CONTROL FAILED: CertiWHIR accepted wrong mode header".into());
  }

  println!(
    "{}",
    json!({
      "verified": true,
      "preset": preset.name(),
      "mode": mode.label(),
      "qpow": qpow,
      "checks_external_claim": false,
      "proof_bytes": bytes.len(),
      "cap_bytes": mode.max_envelope_bytes(),
      "under_mode_cap": bytes.len() < mode.max_envelope_bytes(),
      "under_500_kib": !mode.is_zk() && bytes.len() < whir::WHIR_MAX_PROOF_BYTES,
      "verify_ms": verify_ms,
      "root0_u64": root0,
      "rejected_tampered_proof": true,
      "rejected_wrong_mode": true,
    })
  );
  Ok(())
}

/// Check a supplied key and the exact external claim rows. The decoder
/// fixes the mode and enforces canonical encoding of the pinned proof.
fn verify_v7_batch<SC: multi_stark::config::ProofConfig>(
  key: &(multi_stark::system::System<SC>, aiur::trace::stark::V7Parameters),
  claims: &[Vec<multi_stark::types::Val>],
  header: &stark_shrinker::v7::V7EnvelopeHeader,
  proof: &multi_stark::batch::BatchProof<SC>,
) -> Result<(usize, usize), String>
where
  SC::Pcs: multi_stark::traits::Pcs<F = multi_stark::types::Val>,
  multi_stark::config::Com<SC>: PartialEq,
  SC::Challenger: Clone,
{
  let (system, params) = key;
  if header.params != *params {
    return Err("v7 envelope params differ from VK".into());
  }
  if header.shrinker_vk_digest_64 != system.vk_digest_64 {
    return Err("v7 envelope vk_digest_64 mismatch".into());
  }
  if header.claim_digest_64 != stark_verifier::v7::v7_claim_digest_64(claims) {
    return Err("v7 envelope claim_digest_64 mismatch".into());
  }
  aiur::trace::stark::v7::validate_v7_decoded_preamble(system, claims, &proof.preamble)?;
  let slices: Vec<_> = claims.iter().map(Vec::as_slice).collect();
  system
    .verify_batch_statement(&slices, &proof.preamble.messages, proof)
    .map_err(|e| format!("v7 verify failed: {e:?}"))?;
  Ok((system.circuits.len(), proof.proofs.len()))
}

fn v7_check(
  zk: bool,
  vk_path: &Path,
  claims_path: &Path,
  envelope_path: &Path,
) -> Result<(), String> {
  use stark_shrinker::v7::{V7_HEADER_LEN, decode_v7_envelope, decode_v7_zk_envelope};
  use stark_verifier::v7::{V7Mode, v7_vk_from_bytes, v7_zk_vk_from_bytes};
  let vk_bytes = std::fs::read(vk_path).map_err(|e| e.to_string())?;
  let claims_raw = std::fs::read(claims_path).map_err(|e| e.to_string())?;
  let claims = stark_verifier::compress_wrap::decode_claims(&claims_raw)?;
  let mut env_bytes = std::fs::read(envelope_path).map_err(|e| e.to_string())?;
  let mode = if zk { V7Mode::Zk } else { V7Mode::Transparent };
  let verify = |bytes: &[u8]| {
    if zk {
      let key = v7_zk_vk_from_bytes(&vk_bytes)?;
      let (header, proof) = decode_v7_zk_envelope(bytes)?;
      verify_v7_batch(&key, &claims, &header, &proof)
    } else {
      let key = v7_vk_from_bytes(&vk_bytes)?;
      let (header, proof) = decode_v7_envelope(bytes)?;
      verify_v7_batch(&key, &claims, &header, &proof)
    }
  };
  let t0 = std::time::Instant::now();
  let (circuits, shards) = verify(&env_bytes)?;
  let verify_ms = t0.elapsed().as_secs_f64() * 1000.0;

  let wrong_mode = if zk {
    decode_v7_envelope(&env_bytes).is_ok()
  } else {
    decode_v7_zk_envelope(&env_bytes).is_ok()
  };
  if wrong_mode {
    return Err("CONTROL FAILED: v7 decoder accepted wrong mode".into());
  }
  let body = env_bytes.get_mut(V7_HEADER_LEN..).ok_or("missing v7 body")?;
  let mid = body.len() / 2;
  *body.get_mut(mid).ok_or("empty v7 body")? ^= 1;
  if verify(&env_bytes).is_ok() {
    return Err("CONTROL FAILED: v7 verifier accepted tampered body".into());
  }

  println!(
    "{}",
    json!({
      "verified": true,
      "verified_envelope_header": true,
      "mode": mode.label(),
      "vk_bytes": vk_bytes.len(),
      "circuits": circuits,
      "shards": shards,
      "envelope_bytes": env_bytes.len(),
      "verify_ms": verify_ms,
      "rejected_tampered_proof": true,
      "rejected_cross_mode": true,
    })
  );
  Ok(())
}

fn v7_vk_cmd(mut args: impl Iterator<Item = String>) -> Result<(), String> {
  let mut pos = Vec::new();
  let mut params = v7::configured_v7_params()?;
  while let Some(arg) = args.next() {
    match arg.as_str() {
      "--v7-arity" => {
        let s = args.next().ok_or("--v7-arity requires 16|8")?;
        params = v7::parse_v7_arity(&s)?;
      },
      "--v7-params" => {
        let s = args
          .next()
          .ok_or("--v7-params requires arity16|arity8|ep1")?;
        params = v7::parse_v7_params(&s)?;
      },
      other if other.starts_with('-') => {
        return Err(format!("unknown flag {other} for `ix-prover v7-vk`"));
      },
      other => pos.push(other.to_owned()),
    }
  }
  if pos.len() != 2 {
    return Err(
      "usage: ix-prover v7-vk ARTIFACT.ixa OUT.vk.bin [--v7-arity 16|8 | --v7-params arity16|arity8|ep1]"
        .into(),
    );
  }
  let artifact = Path::new(&pos[0]);
  let out = Path::new(&pos[1]);
  let program = load_program(artifact)?;
  let sys = v7::V7System::prepare_batch(&program, params)?;
  let vk_bytes = sys.vk_bytes()?;
  if let Some(parent) = out.parent()
    && !parent.as_os_str().is_empty()
  {
    std::fs::create_dir_all(parent).map_err(|e| e.to_string())?;
  }
  std::fs::write(out, &vk_bytes).map_err(|e| e.to_string())?;
  let vk_blake3 = blake3::hash(&vk_bytes).to_hex().to_string();
  let vk_b2m16 = ix_common::address::Address::hash(&vk_bytes).hex();
  let mut vk_digest_hex = String::with_capacity(128);
  for b in sys.vk_digest_64() {
    use std::fmt::Write as _;
    let _ = write!(vk_digest_hex, "{b:02x}");
  }
  let zk_sys = v7::V7ZkSystem::prepare(&program, params)?;
  let zk_vk_bytes = zk_sys.vk_bytes()?;
  let zk_vk_b2m16 = ix_common::address::Address::hash(&zk_vk_bytes).hex();
  let mut zk_vk_digest_hex = String::with_capacity(128);
  for b in zk_sys.vk_digest_64() {
    use std::fmt::Write as _;
    let _ = write!(zk_vk_digest_hex, "{b:02x}");
  }
  let mut pkg_blake3 = String::with_capacity(64);
  for b in program.identity() {
    use std::fmt::Write as _;
    let _ = write!(pkg_blake3, "{b:02x}");
  }
  println!(
    "{}",
    json!({
      "artifact": artifact.display().to_string(),
      "out": out.display().to_string(),
      "pkg_blake3": pkg_blake3,
      "params_label": v7::v7_params_label(params),
      "params": {
        "log_blowup": params.log_blowup,
        "max_log_arity": params.max_log_arity,
        "log_final_poly_len": params.log_final_poly_len,
        "num_queries": params.num_queries,
        "commit_pow_bits": params.commit_proof_of_work_bits,
        "query_pow_bits": params.query_proof_of_work_bits,
      },
      "circuits": sys.circuits(),
      "vk_bytes": vk_bytes.len(),
      "vk_blake3": vk_blake3,
      "vk_b2m16": vk_b2m16,
      "vk_digest_64": vk_digest_hex,
      "zk_vk_bytes": zk_vk_bytes.len(),
      "zk_vk_b2m16": zk_vk_b2m16,
      "zk_vk_digest_64": zk_vk_digest_hex,
    })
  );
  Ok(())
}

fn parse_wrap_check_row_cap(arg: Option<&str>) -> Result<Option<u64>, String> {
  match arg {
    Some(raw) => raw
      .parse::<u64>()
      .map(Some)
      .map_err(|e| format!("invalid --row-cap {raw:?}: {e}")),
    None => match std::env::var("IX_AIUR_ROW_CAP") {
      Ok(raw) if !raw.is_empty() => raw
        .parse::<u64>()
        .map(Some)
        .map_err(|e| format!("invalid IX_AIUR_ROW_CAP {raw:?}: {e}")),
      Ok(_) | Err(std::env::VarError::NotPresent) => Ok(None),
      Err(e) => Err(format!("IX_AIUR_ROW_CAP: {e}")),
    },
  }
}

fn main() {
  let args: Vec<String> = std::env::args().collect();
  let result = match args.get(1).map(String::as_str) {
    Some("ranges") if args.len() == 5 => {
      ranges(Path::new(&args[2]), Path::new(&args[3]), &args[4])
    },
    Some("wrap-check")
      if args.len() == 5
        || (args.len() == 7
          && args.get(5).map(String::as_str) == Some("--row-cap")) =>
    {
      parse_wrap_check_row_cap(args.get(6).map(String::as_str)).and_then(
        |row_cap| {
          wrap_check(
            Path::new(&args[2]),
            Path::new(&args[3]),
            Path::new(&args[4]),
            row_cap,
          )
        },
      )
    },
    Some("codegen")
      if args.len() == 6
        || (args.len() == 7 && args.get(6).map(String::as_str) == Some("--cuda")) =>
    {
      codegen_cmd(
        Path::new(&args[2]),
        &args[3],
        &args[4],
        Path::new(&args[5]),
        args.len() == 7,
      )
    },
    Some("fft-compare") => fft_compare::run(args.into_iter().skip(2)),
    Some("aggr-compare") => aggr_compare::run(args.into_iter().skip(2)),
    Some("shard") => e2e_prove::run_shard(args.into_iter().skip(2)),
    Some("submanifest") => e2e_prove::run_submanifest(args.into_iter().skip(2)),
    Some("subtree-prove") => {
      e2e_prove::run_subtree_prove(args.into_iter().skip(2))
    },
    Some("e2e-prove") => e2e_prove::run_e2e_prove(args.into_iter().skip(2)),
    Some("v7-shrink-whir") => {
      e2e_prove::run_v7_shrink_whir(args.into_iter().skip(2))
    },
    Some("hop25-size") => hop25::run_hop25_size(args.into_iter().skip(2)),
    Some("hop25-vk") => hop25::run_hop25_vk(args.into_iter().skip(2)),
    Some("bench-v7") => e2e_prove::run_bench_v7(args.into_iter().skip(2)),
    Some("bench-v6-v7") => e2e_prove::run_bench_v6_v7(args.into_iter().skip(2)),
    Some("v7-vk") => v7_vk_cmd(args.into_iter().skip(2)),
    Some("v7-check") if args.len() == 5 => v7_check(
      false,
      Path::new(&args[2]),
      Path::new(&args[3]),
      Path::new(&args[4]),
    ),
    Some("v7-check")
      if args.len() == 6 && args.get(2).map(String::as_str) == Some("--zk") =>
    {
      v7_check(
        true,
        Path::new(&args[3]),
        Path::new(&args[4]),
        Path::new(&args[5]),
      )
    },
    Some("whir-check")
      if args.len() == 5
        || (args.len() == 7
          && args.get(5).map(String::as_str) == Some("--qpow")) =>
    {
      match args.get(6) {
        Some(raw) => raw
          .parse::<usize>()
          .map(Some)
          .map_err(|e| format!("invalid --qpow {raw:?}: {e}")),
        None => Ok(None),
      }
      .and_then(|qpow| whir_check(&args[2], &args[3], Path::new(&args[4]), qpow))
    },
    _ => Err(
      "usage:\n  ix-prover ranges PROOF OUTPUT SIZE\n  ix-prover wrap-check KEY.bin CLAIMS.bin PROOF.bin [--row-cap N]\n  ix-prover v7-vk ARTIFACT.ixa OUT.vk.bin [--v7-arity 16|8 | --v7-params arity16|arity8|ep1]\n  ix-prover v7-check [--zk] VK.bin CLAIMS.bin ENVELOPE.bin\n  ix-prover whir-check <v7-j|cdhz25> <transparent|zk> PROOF.bin [--qpow N]\n  ix-prover codegen ARTIFACT.ixa NAME EXECUTOR OUT_DIR [--cuda]\n  ix-prover shard ENV.ixe OUT.ixes [--shards N | --max-ram GIB] [--balance PCT] [--ixvm-a]\n  ix-prover e2e-prove --ixe ENV.ixe --ixes MANIFEST.ixes --ixvm IXVM.ixa --aggr AGGR.ixa --out-dir DIR [--protocol v7|v7-zk] [--v7-arity 16|8] [--v7-params arity16|arity8|ep1] [--v7-max-cells N] [--quad-joins off|hybrid|full] [--lanes N] [--device D|cpu] [--max-ram-gib G] [--hop25-dir DIR | --no-hop25] [--whir-terminal zk|transparent|both|off] [--whir-preset cdhz25|v7-j|both]\n  ix-prover bench-v7 --ixe ENV.ixe --ixes MANIFEST.ixes --ixvm IXVM.ixa [--v7-arity 16|8] [--v7-params arity16|arity8|ep1] [--shards 0,1,...] [--max-shards K] [--device D|cpu] [--out-json PATH]\n  ix-prover fft-compare COMPILED.ixa HANDWRITTEN.ixa --ixe ENV.ixe [--manifest SHARDS.ixes] [--models MODELS.ixm] [--advice ADVICE.ixa] [--pin PIN.json] [--max-shards N] [--shard-id ID]... [--jobs J] [--assume-binding] [--prove-sample K] [--top N] [--dump-vk-overflow] [--continue-on-error] [--markdown-out PATH] [--report-out PATH]\n  ix-prover aggr-compare make-leaf OUT_DIR | FIXED_AGGR.ixa DYNAMIC_AGGR.ixa --vk IXVM.vk --proof LEAF.proof --claims LEAF.claims [--wrong-vk OTHER.vk --wrong-proof OTHER.proof --wrong-claims OTHER.claims] [--prove] [--check-codegen] [--top N] [--report-out PATH]"
        .into(),
    ),
  };
  if let Err(error) = result {
    eprintln!("ix-prover: {error}");
    std::process::exit(1);
  }
}

#[cfg(test)]
mod tests {
  use super::whir_check_qpow;
  use ix_prover::whir_d2::{Hop3Tier, Hop4Preset, PinnedAggrV7Vk, WhirEnvelopeHeaderV2};

  #[test]
  fn whir_cli_uses_envelope_qpow_and_rejects_conflicting_expectations() {
    let vk = PinnedAggrV7Vk::Hop25Tiling2V7A.digest64();
    for preset in [Hop4Preset::V7J, Hop4Preset::Cdhz25] {
      for (zk, tier, expected) in [
        (false, Hop3Tier::Shard1, 28),
        (false, Hop3Tier::Shards5, 32),
        (false, Hop3Tier::Shards8, 32),
        (true, Hop3Tier::Shards5, if preset == Hop4Preset::V7J { 32 } else { 34 }),
      ] {
        let header = WhirEnvelopeHeaderV2::new_prod(zk, preset, tier, vk, vk);
        let bytes = header.encode(true).unwrap();
        assert_eq!(whir_check_qpow(&bytes, None), Ok(expected));
        assert_eq!(whir_check_qpow(&bytes, Some(expected)), Ok(expected));
        for bad in [0, 28, 32, 34, usize::MAX] {
          if bad != expected {
            assert!(whir_check_qpow(&bytes, Some(bad)).is_err());
          }
        }
        assert!(whir_check_qpow(&bytes[1..], None).is_err());
      }
    }
  }
}
