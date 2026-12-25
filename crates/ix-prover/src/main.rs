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
  aggr_compare, codegen, fft_compare, protocol::atomic_json, system::Program,
  tools, whir,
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
  let raw_proof =
    proof_file.strip_prefix(tools::IXVM_MAGIC).unwrap_or(&proof_file);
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

fn whir_check(
  preset_arg: &str,
  mode_arg: &str,
  proof_path: &Path,
  qpow: usize,
) -> Result<(), String> {
  let preset = whir::WhirPreset::parse(preset_arg)?;
  let mode = whir::WhirMode::parse(mode_arg)?;
  let cfg = whir::WhirConfig::from_preset(preset, mode, qpow);
  let bytes = std::fs::read(proof_path).map_err(|e| e.to_string())?;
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
  let other_cfg = whir::WhirConfig::from_preset(preset, other_mode, qpow);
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
      "proof_bytes": bytes.len(),
      "under_500_kib": bytes.len() < whir::WHIR_MAX_PROOF_BYTES,
      "verify_ms": verify_ms,
      "root0_u64": root0,
      "rejected_tampered_proof": true,
      "rejected_wrong_mode": true,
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
    Some("whir-check")
      if args.len() == 5
        || (args.len() == 7
          && args.get(5).map(String::as_str) == Some("--qpow")) =>
    {
      match args.get(6) {
        Some(raw) => raw
          .parse::<usize>()
          .map_err(|e| format!("invalid --qpow {raw:?}: {e}")),
        None => Ok(whir::WHIR_DEFAULT_QUERY_POW_BITS),
      }
      .and_then(|qpow| whir_check(&args[2], &args[3], Path::new(&args[4]), qpow))
    },
    _ => Err(
      "usage:\n  ix-prover ranges PROOF OUTPUT SIZE\n  ix-prover wrap-check KEY.bin CLAIMS.bin PROOF.bin [--row-cap N]\n  ix-prover whir-check <v7-j|cdhz25> <transparent|zk> PROOF.bin [--qpow N]\n  ix-prover codegen ARTIFACT.ixa NAME EXECUTOR OUT_DIR [--cuda]\n  ix-prover fft-compare COMPILED.ixa HANDWRITTEN.ixa --ixe ENV.ixe [--manifest SHARDS.ixes] [--models MODELS.ixm] [--advice ADVICE.ixa] [--pin PIN.json] [--max-shards N] [--shard-id ID]... [--jobs J] [--assume-binding] [--prove-sample K] [--top N] [--dump-vk-overflow] [--continue-on-error] [--markdown-out PATH] [--report-out PATH]\n  ix-prover aggr-compare make-leaf OUT_DIR | FIXED_AGGR.ixa DYNAMIC_AGGR.ixa --vk IXVM.vk --proof LEAF.proof --claims LEAF.claims [--wrong-vk OTHER.vk --wrong-proof OTHER.proof --wrong-claims OTHER.claims] [--prove] [--check-codegen] [--top N] [--report-out PATH]"
        .into(),
    ),
  };
  if let Err(error) = result {
    eprintln!("ix-prover: {error}");
    std::process::exit(1);
  }
}
