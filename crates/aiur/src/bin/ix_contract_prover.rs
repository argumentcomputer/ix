//! Smart-contract STARK prover, executor, verifying-key inspector, and
//! zero-dependency HTTP/1.1 helper for compiled Formal Aiur `.ixa` packages.
//!
//! Subcommands:
//! - `vk`: derive and optionally check/export the canonical Protocol v6 batch
//!   verifying key of a `.ixa` package.
//! - `exec`: execute a `.ixa` package with IxCC/U32/U64/U8 host advice and
//!   print its canonical claim as JSON.
//! - `prove`: execute, prove in batch mode (`Backend::for_batch`,
//!   `Parameters::DEFAULT`), self-verify (`decode_batch_proof`,
//!   `Backend::verify_batch`, `VerifyingKey::verify`), and write proof/claims
//!   files plus JSON metadata.
//! - `http`: minimal HTTP/1.1 `GET`/`POST` client over `std::net::TcpStream`.
use aiur::{
  artifact::{EXECUTION_MAGIC, ExecutionPackage, PACKAGE_MAGIC, Package},
  bytecode::CheckedProgram,
  field::{FieldBackend, NativeField},
  hints::{HintChannels, HintEntry, PreparedHints},
  maps::MapOverrides,
  trace::{
    TraceArtifact, TracePlan,
    stark::{Backend, Parameters, VerifyingKey, decode_batch_proof, planning},
  },
};
use multi_stark::{p3_field::PrimeField64, types::Val};
use serde_json::json;
use std::{
  env,
  error::Error,
  fs,
  io::{Read, Write},
  net::TcpStream,
  path::Path,
  process::ExitCode,
  time::Instant,
};

const TOP_USAGE: &str = "\
usage: ix-contract-prover <subcommand> [options]

subcommands:
  vk     --ixa <path> [--out-vk <path>] [--expect-vk <path>]
  exec   --ixa <path> [--args <N,N,...>]
  prove  --ixa <path> [--args <N,N,...>] --out-proof <path> --out-claims <path>
         [--out-vk <path>] [--expect-vk <path>] [--out-meta <path>]
  http   --method <GET|POST> --url <http://host:port/path>
         [--body-file <path>] [--out-file <path>]";

const VK_USAGE: &str = "\
usage: ix-contract-prover vk --ixa <path> [--out-vk <path>] [--expect-vk <path>]";

const EXEC_USAGE: &str = "\
usage: ix-contract-prover exec --ixa <path> [--args <N,N,...>]";

const PROVE_USAGE: &str = "\
usage: ix-contract-prover prove --ixa <path> [--args <N,N,...>] \
--out-proof <path> --out-claims <path> [--out-vk <path>] \
[--expect-vk <path>] [--out-meta <path>]";

const HTTP_USAGE: &str = "\
usage: ix-contract-prover http --method <GET|POST> --url <http://host:port/path> \
[--body-file <path>] [--out-file <path>]";

struct LoadedPackage {
  program: CheckedProgram<NativeField<Val>>,
  trace: TraceArtifact,
  entry: String,
  embedded_hints: Vec<HintEntry>,
}

fn load_package(path: &str) -> Result<LoadedPackage, Box<dyn Error>> {
  let raw_bytes =
    fs::read(path).map_err(|e| format!("failed to read {path}: {e}"))?;
  let (package, embedded_hints) = if raw_bytes.starts_with(PACKAGE_MAGIC) {
    let pkg = Package::decode(&raw_bytes)
      .map_err(|e| format!("invalid program package {path}: {e}"))?;
    (pkg, Vec::new())
  } else if raw_bytes.starts_with(EXECUTION_MAGIC) {
    let exec = ExecutionPackage::decode(&raw_bytes)
      .map_err(|e| format!("invalid execution package {path}: {e}"))?;
    (exec.package, exec.hints)
  } else {
    return Err(
      format!(
        "unrecognized artifact magic in {path} (expected IXAIURP\\0 or IXAIURX\\0)"
      )
      .into(),
    );
  };
  let (program, trace) = package.traced()?;
  let mut program = program.check_field::<Val>()?;
  program.track_depth(&trace)?;
  let entry = program
    .program()
    .entries
    .first()
    .ok_or("no selected entrypoint in package")?
    .name
    .clone();
  Ok(LoadedPackage { program, trace, entry, embedded_hints })
}

fn prepare_hints<'a>(
  program: &'a CheckedProgram<NativeField<Val>>,
  embedded_hints: &[HintEntry],
) -> Result<PreparedHints<'a, NativeField<Val>>, String> {
  let field = program.field();
  let mut channels = HintChannels::new();
  aiur::library::u32::register(&mut channels, field)?;
  aiur::library::u64::register(&mut channels, field)?;
  aiur::library::ixcc::register(&mut channels, field)?;
  let prepared = program.prepare_hint_channels(embedded_hints, &channels)?;
  let mut maps = MapOverrides::new();
  aiur::library::u8::register_maps(program, &mut maps)?;
  prepared.with_map_overrides(&maps)
}

fn entry_callable_idx<B: FieldBackend>(
  plan: &TracePlan<'_, B>,
  entry: &str,
) -> Result<u64, String> {
  let fn_id = plan.program().entry(entry)?.function;
  let chip_idx = *plan
    .function_chips()
    .get(fn_id)
    .ok_or_else(|| format!("entry function {fn_id} has no chip"))?;
  let chip = plan
    .artifact()
    .chips
    .get(chip_idx)
    .ok_or_else(|| format!("representative chip {chip_idx} out of bounds"))?;
  let callable = plan
    .callable_id(&chip.name)
    .ok_or_else(|| format!("callable id not found for chip {}", chip.name))?;
  u64::try_from(callable)
    .map_err(|e| format!("entry callable index overflow: {e}"))
}

fn parse_u64_csv(raw: &str) -> Result<Vec<u64>, String> {
  let trimmed = raw.trim();
  if trimmed.is_empty() {
    return Ok(Vec::new());
  }
  trimmed
    .split(',')
    .map(|part| {
      part
        .trim()
        .parse::<u64>()
        .map_err(|e| format!("invalid u64 argument '{part}': {e}"))
    })
    .collect()
}

fn encode_claims(claims: &[Vec<Val>]) -> Result<Vec<u8>, String> {
  let count = u64::try_from(claims.len())
    .map_err(|e| format!("claim list length overflow: {e}"))?;
  let total_words: usize = claims.iter().map(Vec::len).sum();
  let mut bytes = Vec::with_capacity(8 + claims.len() * 8 + total_words * 8);
  bytes.extend_from_slice(&count.to_le_bytes());
  for claim in claims {
    let len = u64::try_from(claim.len())
      .map_err(|e| format!("claim length overflow: {e}"))?;
    bytes.extend_from_slice(&len.to_le_bytes());
    for word in claim {
      bytes.extend_from_slice(&word.as_canonical_u64().to_le_bytes());
    }
  }
  Ok(bytes)
}

fn write_bytes(path: &str, bytes: &[u8]) -> Result<(), Box<dyn Error>> {
  let p = Path::new(path);
  if let Some(parent) = p.parent()
    && !parent.as_os_str().is_empty()
  {
    fs::create_dir_all(parent)?;
  }
  fs::write(p, bytes)?;
  Ok(())
}

fn check_expected_vk(
  expect_path: &str,
  vk_bytes: &[u8],
  vk_digest: &str,
) -> Result<(), Box<dyn Error>> {
  let expected = fs::read(expect_path)
    .map_err(|e| format!("failed to read --expect-vk {expect_path}: {e}"))?;
  if vk_bytes != expected.as_slice() {
    let expected_digest = blake3::hash(&expected).to_hex();
    return Err(
      format!(
        "verifying key mismatch against {expect_path}: \
         computed {} bytes (blake3 {vk_digest}) != expected {} bytes (blake3 {expected_digest})",
        vk_bytes.len(),
        expected.len()
      )
      .into(),
    );
  }
  Ok(())
}

fn next_flag_value(
  args: &mut impl Iterator<Item = String>,
  flag: &str,
) -> Result<String, Box<dyn Error>> {
  args.next().ok_or_else(|| format!("{flag} requires a value").into())
}

fn run_vk(args: &[String]) -> Result<(), Box<dyn Error>> {
  let mut ixa_path: Option<String> = None;
  let mut out_vk: Option<String> = None;
  let mut expect_vk: Option<String> = None;
  let mut iter = args.iter().cloned();
  while let Some(arg) = iter.next() {
    match arg.as_str() {
      "-h" | "--help" => {
        println!("{VK_USAGE}");
        return Ok(());
      },
      "--ixa" => ixa_path = Some(next_flag_value(&mut iter, "--ixa")?),
      "--out-vk" => out_vk = Some(next_flag_value(&mut iter, "--out-vk")?),
      "--expect-vk" => {
        expect_vk = Some(next_flag_value(&mut iter, "--expect-vk")?);
      },
      other => {
        return Err(format!("unknown flag for vk: {other}\n{VK_USAGE}").into());
      },
    }
  }
  let ixa_path =
    ixa_path.ok_or_else(|| format!("missing --ixa\n{VK_USAGE}"))?;

  let loaded = load_package(&ixa_path)?;
  let plan = TracePlan::new(&loaded.program, loaded.trace)?;
  let entry_idx = entry_callable_idx(&plan, &loaded.entry)?;
  let backend = Backend::for_batch(&plan, Parameters::DEFAULT)?;
  let vk_bytes = backend.verifying_key_bytes()?;
  let vk_digest = blake3::hash(&vk_bytes).to_hex().to_string();
  let _vk = VerifyingKey::from_bytes(&vk_bytes)?;

  if let Some(expect_path) = &expect_vk {
    check_expected_vk(expect_path, &vk_bytes, &vk_digest)?;
  }
  if let Some(out_path) = &out_vk {
    write_bytes(out_path, &vk_bytes)?;
  }

  let report = json!({
    "vk_digest": vk_digest,
    "vk_bytes": vk_bytes.len(),
    "entry": loaded.entry,
    "entry_idx": entry_idx,
  });
  println!("{}", serde_json::to_string(&report)?);
  Ok(())
}

fn run_exec(args: &[String]) -> Result<(), Box<dyn Error>> {
  let mut ixa_path: Option<String> = None;
  let mut raw_args: Option<String> = None;
  let mut iter = args.iter().cloned();
  while let Some(arg) = iter.next() {
    match arg.as_str() {
      "-h" | "--help" => {
        println!("{EXEC_USAGE}");
        return Ok(());
      },
      "--ixa" => ixa_path = Some(next_flag_value(&mut iter, "--ixa")?),
      "--args" => raw_args = Some(next_flag_value(&mut iter, "--args")?),
      other => {
        return Err(
          format!("unknown flag for exec: {other}\n{EXEC_USAGE}").into(),
        );
      },
    }
  }
  let ixa_path =
    ixa_path.ok_or_else(|| format!("missing --ixa\n{EXEC_USAGE}"))?;
  let parsed_args = match raw_args.as_deref() {
    Some(raw) => parse_u64_csv(raw)?,
    None => Vec::new(),
  };

  let loaded = load_package(&ixa_path)?;
  let field = loaded.program.field();
  let hints = prepare_hints(&loaded.program, &loaded.embedded_hints)?;
  let plan = TracePlan::new(&loaded.program, loaded.trace)?;
  let entry_idx = entry_callable_idx(&plan, &loaded.entry)?;

  let address = field.decode(&parsed_args)?;
  let record = hints.execute(&loaded.entry, address.clone())?;
  let public_args = plan.public_args(&record, &loaded.entry, &address)?;
  let claim_vals =
    plan.public_claim(&loaded.entry, &public_args, &record.output)?;

  let output: Vec<u64> =
    record.output.iter().map(PrimeField64::as_canonical_u64).collect();
  let claim: Vec<u64> =
    claim_vals.iter().map(PrimeField64::as_canonical_u64).collect();

  let report = json!({
    "entry": loaded.entry,
    "entry_idx": entry_idx,
    "args": parsed_args,
    "output": output,
    "claim": claim,
  });
  println!("{}", serde_json::to_string(&report)?);
  Ok(())
}

fn run_prove(args: &[String]) -> Result<(), Box<dyn Error>> {
  let mut ixa_path: Option<String> = None;
  let mut raw_args: Option<String> = None;
  let mut out_proof: Option<String> = None;
  let mut out_claims: Option<String> = None;
  let mut out_vk: Option<String> = None;
  let mut expect_vk: Option<String> = None;
  let mut out_meta: Option<String> = None;
  let mut iter = args.iter().cloned();
  while let Some(arg) = iter.next() {
    match arg.as_str() {
      "-h" | "--help" => {
        println!("{PROVE_USAGE}");
        return Ok(());
      },
      "--ixa" => ixa_path = Some(next_flag_value(&mut iter, "--ixa")?),
      "--args" => raw_args = Some(next_flag_value(&mut iter, "--args")?),
      "--out-proof" => {
        out_proof = Some(next_flag_value(&mut iter, "--out-proof")?);
      },
      "--out-claims" => {
        out_claims = Some(next_flag_value(&mut iter, "--out-claims")?);
      },
      "--out-vk" => out_vk = Some(next_flag_value(&mut iter, "--out-vk")?),
      "--expect-vk" => {
        expect_vk = Some(next_flag_value(&mut iter, "--expect-vk")?);
      },
      "--out-meta" => {
        out_meta = Some(next_flag_value(&mut iter, "--out-meta")?);
      },
      other => {
        return Err(
          format!("unknown flag for prove: {other}\n{PROVE_USAGE}").into(),
        );
      },
    }
  }
  let ixa_path =
    ixa_path.ok_or_else(|| format!("missing --ixa\n{PROVE_USAGE}"))?;
  let out_proof =
    out_proof.ok_or_else(|| format!("missing --out-proof\n{PROVE_USAGE}"))?;
  let out_claims =
    out_claims.ok_or_else(|| format!("missing --out-claims\n{PROVE_USAGE}"))?;
  let parsed_args = match raw_args.as_deref() {
    Some(raw) => parse_u64_csv(raw)?,
    None => Vec::new(),
  };

  let loaded = load_package(&ixa_path)?;
  let field = loaded.program.field();
  let hints = prepare_hints(&loaded.program, &loaded.embedded_hints)?;
  let plan = TracePlan::new(&loaded.program, loaded.trace)?;
  let entry_idx = entry_callable_idx(&plan, &loaded.entry)?;

  let backend = Backend::for_batch(&plan, Parameters::DEFAULT)?;
  let vk_bytes = backend.verifying_key_bytes()?;
  let vk_digest = blake3::hash(&vk_bytes).to_hex().to_string();
  let vk = VerifyingKey::from_bytes(&vk_bytes)?;

  if let Some(expect_path) = &expect_vk {
    check_expected_vk(expect_path, &vk_bytes, &vk_digest)?;
  }

  let address = field.decode(&parsed_args)?;
  let record = hints.execute(&loaded.entry, address.clone())?;
  let public_args = plan.public_args(&record, &loaded.entry, &address)?;
  let output_vals = record.output.clone();

  let batch_plan =
    backend.plan_batch(&record, &planning::Options::default())?;
  if !batch_plan.fits {
    return Err(
      format!(
        "batch trace-shard plan does not fit host RAM budget \
         (generation peak {}, proving peak {})",
        batch_plan.generation_peak_bytes, batch_plan.proving_peak_bytes
      )
      .into(),
    );
  }
  let layout =
    batch_plan.layout.as_ref().ok_or("batch plan has no incremental layout")?;

  let prove_start = Instant::now();
  let proved = backend.prove_incremental_timed(
    &record,
    &loaded.entry,
    &public_args,
    &output_vals,
    layout,
    batch_plan.retention(),
    batch_plan.pipelined,
  )?;
  let prove_ms =
    u64::try_from(prove_start.elapsed().as_millis()).unwrap_or(u64::MAX);
  drop(record);

  let proof_bytes = proved.proof.to_bytes()?;
  let claim_vals = backend.claim(&loaded.entry, &public_args, &output_vals)?;
  let claims_bytes = encode_claims(std::slice::from_ref(&claim_vals))?;

  let decoded_proof = decode_batch_proof(&proof_bytes)
    .map_err(|e| format!("failed to decode serialized batch proof: {e}"))?;
  backend.verify_batch(
    &loaded.entry,
    &public_args,
    &output_vals,
    &decoded_proof,
  )?;
  vk.verify(std::slice::from_ref(&claim_vals), &decoded_proof)?;

  if let Some(out_vk_path) = &out_vk {
    write_bytes(out_vk_path, &vk_bytes)?;
  }
  write_bytes(&out_proof, &proof_bytes)?;
  write_bytes(&out_claims, &claims_bytes)?;

  let output: Vec<u64> =
    output_vals.iter().map(PrimeField64::as_canonical_u64).collect();
  let claim: Vec<u64> =
    claim_vals.iter().map(PrimeField64::as_canonical_u64).collect();
  let meta = json!({
    "entry": loaded.entry,
    "entry_idx": entry_idx,
    "vk_digest": vk_digest,
    "args": parsed_args,
    "output": output,
    "claim": claim,
    "proof_bytes": proof_bytes.len(),
    "claims_bytes": claims_bytes.len(),
    "prove_ms": prove_ms,
  });
  let meta_json = serde_json::to_string(&meta)?;
  if let Some(meta_path) = &out_meta {
    write_bytes(meta_path, format!("{meta_json}\n").as_bytes())?;
  }
  println!("{meta_json}");
  Ok(())
}

struct ParsedHttpUrl {
  host: String,
  port: u16,
  path: String,
}

fn parse_http_url(url: &str) -> Result<ParsedHttpUrl, String> {
  let rest = url
    .strip_prefix("http://")
    .ok_or_else(|| format!("only http:// URLs are supported: {url}"))?;
  let (authority, path) = match rest.find('/') {
    Some(idx) => (&rest[..idx], rest[idx..].to_owned()),
    None => (rest, "/".to_owned()),
  };
  if authority.is_empty() {
    return Err(format!("missing host in URL: {url}"));
  }
  let (host, port) = if authority.starts_with('[') {
    let close = authority
      .find(']')
      .ok_or_else(|| format!("unterminated IPv6 host in URL: {url}"))?;
    let host = authority[..=close].to_owned();
    let tail = &authority[close + 1..];
    let port = if tail.is_empty() {
      80
    } else if let Some(port_str) = tail.strip_prefix(':') {
      port_str
        .parse::<u16>()
        .map_err(|e| format!("invalid port in URL {url}: {e}"))?
    } else {
      return Err(format!("invalid authority in URL: {url}"));
    };
    (host, port)
  } else if let Some((h, p)) = authority.rsplit_once(':') {
    let port = p
      .parse::<u16>()
      .map_err(|e| format!("invalid port in URL {url}: {e}"))?;
    (h.to_owned(), port)
  } else {
    (authority.to_owned(), 80)
  };
  if host.is_empty() {
    return Err(format!("empty host in URL: {url}"));
  }
  Ok(ParsedHttpUrl { host, port, path })
}

fn find_header_end(buf: &[u8]) -> Option<usize> {
  buf.windows(4).position(|w| w == b"\r\n\r\n").map(|pos| pos + 4)
}

fn decode_chunked(mut raw: &[u8]) -> Result<Vec<u8>, String> {
  let mut out = Vec::new();
  loop {
    let Some(crlf) = raw.windows(2).position(|w| w == b"\r\n") else {
      return Err("truncated chunked transfer encoding header".into());
    };
    let size_line = std::str::from_utf8(&raw[..crlf])
      .map_err(|e| format!("non-UTF-8 chunk size line: {e}"))?;
    let size_hex = size_line.split(';').next().unwrap_or("").trim();
    let chunk_len = usize::from_str_radix(size_hex, 16)
      .map_err(|e| format!("invalid chunk size '{size_hex}': {e}"))?;
    raw = &raw[crlf + 2..];
    if chunk_len == 0 {
      return Ok(out);
    }
    if raw.len() < chunk_len + 2 {
      return Err("truncated chunked body".into());
    }
    out.extend_from_slice(&raw[..chunk_len]);
    if &raw[chunk_len..chunk_len + 2] != b"\r\n" {
      return Err("missing CRLF after chunk payload".into());
    }
    raw = &raw[chunk_len + 2..];
  }
}

fn run_http(args: &[String]) -> Result<(), Box<dyn Error>> {
  let mut method: Option<String> = None;
  let mut url: Option<String> = None;
  let mut body_file: Option<String> = None;
  let mut out_file: Option<String> = None;
  let mut iter = args.iter().cloned();
  while let Some(arg) = iter.next() {
    match arg.as_str() {
      "-h" | "--help" => {
        println!("{HTTP_USAGE}");
        return Ok(());
      },
      "--method" => method = Some(next_flag_value(&mut iter, "--method")?),
      "--url" => url = Some(next_flag_value(&mut iter, "--url")?),
      "--body-file" => {
        body_file = Some(next_flag_value(&mut iter, "--body-file")?);
      },
      "--out-file" => {
        out_file = Some(next_flag_value(&mut iter, "--out-file")?);
      },
      other => {
        return Err(
          format!("unknown flag for http: {other}\n{HTTP_USAGE}").into(),
        );
      },
    }
  }
  let method =
    method.ok_or_else(|| format!("missing --method\n{HTTP_USAGE}"))?;
  if !matches!(method.as_str(), "GET" | "POST") {
    return Err(
      format!("unsupported HTTP method '{method}' (expected GET or POST)")
        .into(),
    );
  }
  let url = url.ok_or_else(|| format!("missing --url\n{HTTP_USAGE}"))?;
  let parsed = parse_http_url(&url)?;

  let body = match &body_file {
    Some(path) => fs::read(path)
      .map_err(|e| format!("failed to read --body-file {path}: {e}"))?,
    None => Vec::new(),
  };

  let addr = format!("{}:{}", parsed.host, parsed.port);
  let mut stream = TcpStream::connect(&addr)
    .map_err(|e| format!("failed to connect to {addr}: {e}"))?;

  let header = format!(
    "{method} {} HTTP/1.1\r\n\
     Host: {addr}\r\n\
     Connection: close\r\n\
     Content-Type: application/json\r\n\
     Content-Length: {}\r\n\r\n",
    parsed.path,
    body.len()
  );
  stream.write_all(header.as_bytes())?;
  if !body.is_empty() {
    stream.write_all(&body)?;
  }
  stream.flush()?;

  let mut response = Vec::new();
  stream.read_to_end(&mut response)?;
  let header_end = find_header_end(&response)
    .ok_or("malformed HTTP response: no header end")?;
  let header_text = std::str::from_utf8(&response[..header_end])
    .map_err(|e| format!("malformed HTTP response: non-UTF-8 headers: {e}"))?;
  let mut lines = header_text.split("\r\n");
  let status_line =
    lines.next().ok_or("malformed HTTP response: missing status line")?;
  let status_code: u16 = status_line
    .split_whitespace()
    .nth(1)
    .ok_or_else(|| format!("malformed HTTP status line: {status_line}"))?
    .parse()
    .map_err(|e| format!("invalid HTTP status code in '{status_line}': {e}"))?;

  let mut is_chunked = false;
  for line in lines {
    if let Some((name, val)) = line.split_once(':')
      && name.trim().eq_ignore_ascii_case("transfer-encoding")
      && val.to_ascii_lowercase().contains("chunked")
    {
      is_chunked = true;
    }
  }

  let raw_body = &response[header_end..];
  let decoded_body =
    if is_chunked { decode_chunked(raw_body)? } else { raw_body.to_vec() };

  if (200..=299).contains(&status_code) {
    if let Some(out_path) = &out_file {
      write_bytes(out_path, &decoded_body)?;
    } else {
      let mut stdout = std::io::stdout().lock();
      stdout.write_all(&decoded_body)?;
      stdout.flush()?;
    }
    Ok(())
  } else {
    let body_preview = String::from_utf8_lossy(&decoded_body);
    Err(format!("HTTP {status_code}: {body_preview}").into())
  }
}

fn dispatch() -> Result<(), Box<dyn Error>> {
  let args: Vec<String> = env::args().skip(1).collect();
  let Some(cmd) = args.first() else {
    return Err(TOP_USAGE.into());
  };
  match cmd.as_str() {
    "-h" | "--help" | "help" => {
      println!("{TOP_USAGE}");
      Ok(())
    },
    "vk" => run_vk(&args[1..]),
    "exec" => run_exec(&args[1..]),
    "prove" => run_prove(&args[1..]),
    "http" => run_http(&args[1..]),
    other => Err(format!("unknown subcommand: {other}\n{TOP_USAGE}").into()),
  }
}

fn main() -> ExitCode {
  match dispatch() {
    Ok(()) => ExitCode::SUCCESS,
    Err(err) => {
      eprintln!("error: {err}");
      ExitCode::FAILURE
    },
  }
}
