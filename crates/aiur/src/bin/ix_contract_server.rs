//! Centralized state-consensus ledger server for certified `.ix` smart
//! contracts over `std::net::TcpListener`.
//!
//! State-mutating endpoints (`POST /publish` and
//! `POST /contracts/<id>/submit`) are serialized through a process-wide mutex
//! and commit state updates via atomic temp-file renames. Compilation and
//! STARK transition verification are delegated to the `ix-contract` Lean CLI.
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
  env,
  error::Error,
  fs,
  io::{ErrorKind, Read, Write},
  net::{TcpListener, TcpStream},
  path::{Path, PathBuf},
  process::{Command, ExitCode},
  sync::{
    Arc, Mutex,
    atomic::{AtomicU64, Ordering},
  },
  thread,
  time::{Duration, SystemTime, UNIX_EPOCH},
};

const USAGE: &str = "\
usage: ix-contract-server [options]

options:
  --listen <addr>        TCP bind address (default: 127.0.0.1:8787)
  --data-dir <dir>       Ledger storage directory (default: .ix-contract-ledger)
  --ix-contract <path>   Path to ix-contract CLI binary
                         (default: IxCCAiur/.lake/build/bin/ix-contract)
  -h, --help             Show this help message";

const MAX_HEADER_BYTES: usize = 64 * 1024;
const MAX_BODY_BYTES: usize = 64 * 1024 * 1024;
const READ_TIMEOUT: Duration = Duration::from_secs(60);
const WRITE_TIMEOUT: Duration = Duration::from_secs(60);

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Config {
  listen: String,
  data_dir: PathBuf,
  ix_contract: PathBuf,
}

struct AppState {
  data_dir: PathBuf,
  ix_contract: PathBuf,
  ledger_lock: Mutex<()>,
}

struct HttpRequest {
  method: String,
  path: String,
  body: Vec<u8>,
}

struct HttpResponse {
  status: u16,
  reason: &'static str,
  content_type: &'static str,
  body: Vec<u8>,
}

impl HttpResponse {
  fn json(status: u16, reason: &'static str, value: &Value) -> Self {
    let body =
      serde_json::to_vec(value).unwrap_or_else(|_| b"{\"ok\":false}".to_vec());
    Self { status, reason, content_type: "application/json", body }
  }

  fn ok_json(value: &Value) -> Self {
    Self::json(200, "OK", value)
  }

  fn error(status: u16, reason: &'static str, message: &str) -> Self {
    Self::json(status, reason, &json!({ "ok": false, "error": message }))
  }

  fn raw(
    status: u16,
    reason: &'static str,
    content_type: &'static str,
    body: Vec<u8>,
  ) -> Self {
    Self { status, reason, content_type, body }
  }
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
  fn create(base_tmp: &Path, prefix: &str) -> Result<Self, String> {
    let nanos =
      SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_nanos());
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let path = base_tmp.join(format!("{prefix}-{nanos}-{seq}"));
    fs::create_dir_all(&path).map_err(|e| {
      format!("failed to create temp dir {}: {e}", path.display())
    })?;
    Ok(Self(path))
  }

  fn path(&self) -> &Path {
    &self.0
  }
}

impl Drop for TempDirGuard {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.0);
  }
}

#[derive(Deserialize)]
struct PublishFunction {
  name: String,
  mode: Option<String>,
  state_slots: Option<u64>,
  accept_tag: Option<u64>,
}

#[derive(Deserialize)]
struct PublishRequest {
  source: String,
  prelude: Option<String>,
  state_slots: Option<u64>,
  initial_state: Option<Vec<u64>>,
  functions: Vec<PublishFunction>,
}

#[derive(Deserialize)]
struct SubmitRequest {
  #[serde(rename = "fn")]
  fn_name: String,
  claims_hex: String,
  proof_hex: String,
}

#[derive(Serialize, Deserialize)]
struct ContractState {
  contract_id: String,
  state: Vec<u64>,
  seq: u64,
  history: Vec<Value>,
}

#[derive(Deserialize)]
struct TransitionCheckResult {
  new_state: Vec<u64>,
  old_state: Vec<u64>,
  vk_digest: String,
  entry_idx: u64,
  action_args: Vec<u64>,
  output_kind: String,
  output_value: u64,
}

fn is_valid_contract_id(id: &str) -> bool {
  id.len() == 64 && id.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_valid_fn_name(name: &str) -> bool {
  !name.is_empty()
    && name.len() <= 128
    && !name.starts_with('.')
    && !name.contains("..")
    && name
      .bytes()
      .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
}

fn format_u64_csv(values: &[u64]) -> String {
  values.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
}

fn hex_nibble(byte: u8) -> Option<u8> {
  match byte {
    b'0'..=b'9' => Some(byte - b'0'),
    b'a'..=b'f' => Some(byte - b'a' + 10),
    b'A'..=b'F' => Some(byte - b'A' + 10),
    _ => None,
  }
}

fn decode_hex(hex: &str) -> Result<Vec<u8>, String> {
  let trimmed = hex.trim();
  if !trimmed.len().is_multiple_of(2) {
    return Err("hex string must have even length".into());
  }
  let bytes = trimmed.as_bytes();
  let (chunks, remainder) = bytes.as_chunks::<2>();
  if !remainder.is_empty() {
    return Err("hex string must have even length".into());
  }
  let mut out = Vec::with_capacity(chunks.len());
  for &[hi_byte, lo_byte] in chunks {
    let hi = hex_nibble(hi_byte)
      .ok_or_else(|| format!("invalid hex byte 0x{hi_byte:02x}"))?;
    let lo = hex_nibble(lo_byte)
      .ok_or_else(|| format!("invalid hex byte 0x{lo_byte:02x}"))?;
    out.push((hi << 4) | lo);
  }
  Ok(out)
}

fn atomic_write(path: &Path, bytes: &[u8]) -> Result<(), String> {
  if let Some(parent) = path.parent() {
    fs::create_dir_all(parent)
      .map_err(|e| format!("failed to create dir {}: {e}", parent.display()))?;
  }
  let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
  let file_name = path
    .file_name()
    .and_then(|n| n.to_str())
    .ok_or("invalid atomic write destination")?;
  let tmp_path = path.with_file_name(format!(".{file_name}.{seq}.tmp"));
  fs::write(&tmp_path, bytes).map_err(|e| {
    format!("failed to write temp file {}: {e}", tmp_path.display())
  })?;
  if let Err(err) = fs::rename(&tmp_path, path) {
    let _ = fs::remove_file(&tmp_path);
    return Err(format!(
      "failed to rename {} to {}: {err}",
      tmp_path.display(),
      path.display()
    ));
  }
  Ok(())
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> Result<(), String> {
  fs::create_dir_all(dst)
    .map_err(|e| format!("failed to create {}: {e}", dst.display()))?;
  let entries = fs::read_dir(src)
    .map_err(|e| format!("failed to read dir {}: {e}", src.display()))?;
  for entry in entries {
    let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
    let src_path = entry.path();
    let dst_path = dst.join(entry.file_name());
    let file_type =
      entry.file_type().map_err(|e| format!("file type error: {e}"))?;
    if file_type.is_dir() {
      copy_dir_recursive(&src_path, &dst_path)?;
    } else {
      fs::copy(&src_path, &dst_path).map_err(|e| {
        format!(
          "failed to copy {} to {}: {e}",
          src_path.display(),
          dst_path.display()
        )
      })?;
    }
  }
  Ok(())
}

fn move_dir(src: &Path, dst: &Path) -> Result<(), String> {
  if let Some(parent) = dst.parent() {
    fs::create_dir_all(parent)
      .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
  }
  if fs::rename(src, dst).is_ok() {
    return Ok(());
  }
  copy_dir_recursive(src, dst)?;
  let _ = fs::remove_dir_all(src);
  Ok(())
}

fn combine_cmd_output(stdout: &[u8], stderr: &[u8]) -> String {
  let err = String::from_utf8_lossy(stderr).trim().to_owned();
  let out = String::from_utf8_lossy(stdout).trim().to_owned();
  match (err.is_empty(), out.is_empty()) {
    (false, true) => err,
    (true, false) => out,
    (false, false) => format!("{err}\n{out}"),
    (true, true) => "command failed with empty output".into(),
  }
}

fn find_header_end(buf: &[u8]) -> Option<usize> {
  buf.windows(4).position(|w| w == b"\r\n\r\n").map(|pos| pos + 4)
}

fn read_http_request(
  stream: &mut TcpStream,
) -> Result<HttpRequest, HttpResponse> {
  let mut buf = Vec::with_capacity(4096);
  let mut chunk = [0u8; 4096];
  let header_end = loop {
    if let Some(end) = find_header_end(&buf) {
      break end;
    }
    if buf.len() >= MAX_HEADER_BYTES {
      return Err(HttpResponse::error(
        431,
        "Request Header Fields Too Large",
        "HTTP headers exceed 64 KiB limit",
      ));
    }
    match stream.read(&mut chunk) {
      Ok(0) => {
        return Err(HttpResponse::error(
          400,
          "Bad Request",
          "unexpected EOF while reading HTTP headers",
        ));
      },
      Ok(n) => {
        buf.extend_from_slice(&chunk[..n]);
        if buf.len() > MAX_HEADER_BYTES && find_header_end(&buf).is_none() {
          return Err(HttpResponse::error(
            431,
            "Request Header Fields Too Large",
            "HTTP headers exceed 64 KiB limit",
          ));
        }
      },
      Err(err) => {
        return Err(HttpResponse::error(
          400,
          "Bad Request",
          &format!("failed to read request: {err}"),
        ));
      },
    }
  };

  let header_text = std::str::from_utf8(&buf[..header_end]).map_err(|err| {
    HttpResponse::error(
      400,
      "Bad Request",
      &format!("non-UTF-8 HTTP headers: {err}"),
    )
  })?;
  let mut lines = header_text.split("\r\n");
  let req_line = lines.next().ok_or_else(|| {
    HttpResponse::error(400, "Bad Request", "missing HTTP request line")
  })?;
  let mut parts = req_line.split_whitespace();
  let method = parts
    .next()
    .ok_or_else(|| HttpResponse::error(400, "Bad Request", "missing method"))?
    .to_owned();
  let target = parts
    .next()
    .ok_or_else(|| HttpResponse::error(400, "Bad Request", "missing target"))?;
  let _version = parts.next().ok_or_else(|| {
    HttpResponse::error(400, "Bad Request", "missing HTTP version")
  })?;

  let path = target.split('?').next().unwrap_or(target).to_owned();
  if !path.starts_with('/') || path.contains("..") || path.contains('\\') {
    return Err(HttpResponse::error(
      400,
      "Bad Request",
      "invalid request path",
    ));
  }

  let mut content_length: usize = 0;
  let mut expect_continue = false;
  for line in lines {
    if line.is_empty() {
      break;
    }
    let Some((name, val)) = line.split_once(':') else {
      return Err(HttpResponse::error(
        400,
        "Bad Request",
        "malformed HTTP header line",
      ));
    };
    let name = name.trim();
    let val = val.trim();
    if name.eq_ignore_ascii_case("content-length") {
      content_length = val.parse::<usize>().map_err(|err| {
        HttpResponse::error(
          400,
          "Bad Request",
          &format!("invalid Content-Length header: {err}"),
        )
      })?;
      if content_length > MAX_BODY_BYTES {
        return Err(HttpResponse::error(
          413,
          "Payload Too Large",
          "request body exceeds 64 MiB limit",
        ));
      }
    } else if name.eq_ignore_ascii_case("transfer-encoding") {
      return Err(HttpResponse::error(
        400,
        "Bad Request",
        "Transfer-Encoding is not supported; send Content-Length",
      ));
    } else if name.eq_ignore_ascii_case("expect")
      && val.eq_ignore_ascii_case("100-continue")
    {
      expect_continue = true;
    }
  }

  if expect_continue {
    let _ = stream.write_all(b"HTTP/1.1 100 Continue\r\n\r\n");
    let _ = stream.flush();
  }

  let already = &buf[header_end..];
  let mut body = Vec::with_capacity(content_length);
  if already.len() >= content_length {
    body.extend_from_slice(&already[..content_length]);
  } else {
    body.extend_from_slice(already);
    let remaining = content_length - body.len();
    let mut rest = vec![0u8; remaining];
    stream.read_exact(&mut rest).map_err(|err| {
      HttpResponse::error(
        400,
        "Bad Request",
        &format!("incomplete request body: {err}"),
      )
    })?;
    body.extend_from_slice(&rest);
  }

  Ok(HttpRequest { method, path, body })
}

fn write_http_response(stream: &mut TcpStream, resp: &HttpResponse) {
  let header = format!(
    "HTTP/1.1 {} {}\r\n\
     Content-Type: {}\r\n\
     Content-Length: {}\r\n\
     Connection: close\r\n\r\n",
    resp.status,
    resp.reason,
    resp.content_type,
    resp.body.len()
  );
  if stream.write_all(header.as_bytes()).is_ok()
    && stream.write_all(&resp.body).is_ok()
  {
    let _ = stream.flush();
  }
}

fn serve_file(path: &Path, content_type: &'static str) -> HttpResponse {
  match fs::read(path) {
    Ok(bytes) => HttpResponse::raw(200, "OK", content_type, bytes),
    Err(err) if err.kind() == ErrorKind::NotFound => {
      HttpResponse::error(404, "Not Found", "resource not found")
    },
    Err(err) => HttpResponse::error(
      500,
      "Internal Server Error",
      &format!("failed to read file: {err}"),
    ),
  }
}

fn handle_list_contracts(state: &AppState) -> HttpResponse {
  let _guard = match state.ledger_lock.lock() {
    Ok(g) => g,
    Err(_) => {
      return HttpResponse::error(
        500,
        "Internal Server Error",
        "ledger lock poisoned",
      );
    },
  };
  let contracts_dir = state.data_dir.join("contracts");
  let states_dir = state.data_dir.join("states");
  let mut ids = Vec::new();
  if let Ok(entries) = fs::read_dir(&contracts_dir) {
    for entry in entries.flatten() {
      let name = entry.file_name();
      if let Some(id) = name.to_str()
        && is_valid_contract_id(id)
        && entry.path().join("manifest.json").is_file()
      {
        ids.push(id.to_owned());
      }
    }
  }
  ids.sort();
  let mut list = Vec::with_capacity(ids.len());
  for id in ids {
    let manifest_path = contracts_dir.join(&id).join("manifest.json");
    let manifest: Value = match fs::read(&manifest_path)
      .ok()
      .and_then(|b| serde_json::from_slice(&b).ok())
    {
      Some(v) => v,
      None => continue,
    };
    let state_path = states_dir.join(format!("{id}.json"));
    let state_val: Value = fs::read(&state_path)
      .ok()
      .and_then(|b| serde_json::from_slice(&b).ok())
      .unwrap_or(Value::Null);
    list.push(json!({
      "contract_id": id,
      "manifest": manifest,
      "state": state_val,
    }));
  }
  HttpResponse::ok_json(&json!({ "contracts": list }))
}

fn format_fn_spec(
  func: &PublishFunction,
  default_state_slots: u64,
) -> Result<String, String> {
  if !is_valid_fn_name(&func.name) {
    return Err(format!("invalid function name '{}'", func.name));
  }
  match func.mode.as_deref() {
    Some("predicate" | "pred") => {
      let slots = func.state_slots.unwrap_or(default_state_slots);
      let accept_tag = func.accept_tag.unwrap_or(1);
      Ok(format!("{}:pred:{slots}:{accept_tag}", func.name))
    },
    Some("direct" | "directNat") => Ok(format!("{}:direct", func.name)),
    Some("stateless") => Ok(format!("{}:stateless", func.name)),
    None => Ok(func.name.clone()),
    Some(other) => {
      Err(format!("unsupported mode '{other}' for function '{}'", func.name))
    },
  }
}

fn extract_manifest_contract_id(manifest: &Value) -> Result<String, String> {
  let id = manifest
    .get("sourceAddr")
    .or_else(|| manifest.get("source_addr"))
    .or_else(|| manifest.get("contract_id"))
    .and_then(Value::as_str)
    .ok_or("manifest.json missing 64-hex sourceAddr")?;
  if !is_valid_contract_id(id) {
    return Err(format!("manifest sourceAddr is not 64 lowercase hex: {id}"));
  }
  Ok(id.to_owned())
}

fn extract_manifest_initial_state(
  manifest: &Value,
  fallback: Option<&[u64]>,
) -> Result<Vec<u64>, String> {
  let Some(val) =
    manifest.get("initial_state").or_else(|| manifest.get("initialState"))
  else {
    return Ok(fallback.unwrap_or(&[]).to_vec());
  };
  let arr =
    val.as_array().ok_or("manifest initial_state is not a JSON array")?;
  arr
    .iter()
    .map(|item| {
      item
        .as_u64()
        .ok_or_else(|| "manifest initial_state contains non-u64 entry".into())
    })
    .collect()
}

fn handle_publish(state: &AppState, body: &[u8]) -> HttpResponse {
  let req: PublishRequest = match serde_json::from_slice(body) {
    Ok(r) => r,
    Err(err) => {
      return HttpResponse::error(
        400,
        "Bad Request",
        &format!("invalid publish JSON: {err}"),
      );
    },
  };
  if req.functions.is_empty() {
    return HttpResponse::error(
      400,
      "Bad Request",
      "functions list must be non-empty",
    );
  }
  let prelude = req.prelude.as_deref().unwrap_or("certifiedNatBool");
  let state_slots = req.state_slots.unwrap_or(0);
  let mut fn_specs = Vec::with_capacity(req.functions.len());
  for func in &req.functions {
    match format_fn_spec(func, state_slots) {
      Ok(spec) => fn_specs.push(spec),
      Err(msg) => return HttpResponse::error(400, "Bad Request", &msg),
    }
  }

  let tmp_root = state.data_dir.join(".tmp");
  let tmp_dir = match TempDirGuard::create(&tmp_root, "pub") {
    Ok(d) => d,
    Err(msg) => return HttpResponse::error(500, "Internal Server Error", &msg),
  };
  let source_path = tmp_dir.path().join("source.ix");
  if let Err(err) = fs::write(&source_path, req.source.as_bytes()) {
    return HttpResponse::error(
      500,
      "Internal Server Error",
      &format!("failed to write source.ix: {err}"),
    );
  }
  let bundle_dir = tmp_dir.path().join("bundle");

  let mut cmd = Command::new(&state.ix_contract);
  cmd
    .arg("compile")
    .arg(&source_path)
    .arg("--prelude")
    .arg(prelude)
    .arg("--state-slots")
    .arg(state_slots.to_string());
  if let Some(init) = &req.initial_state
    && !init.is_empty()
  {
    cmd.arg("--init").arg(format_u64_csv(init));
  }
  for spec in &fn_specs {
    cmd.arg("--fn").arg(spec);
  }
  cmd.arg("--out").arg(&bundle_dir);

  let output = match cmd.output() {
    Ok(out) => out,
    Err(err) => {
      return HttpResponse::error(
        500,
        "Internal Server Error",
        &format!("failed to invoke {}: {err}", state.ix_contract.display()),
      );
    },
  };
  if !output.status.success() {
    let msg = combine_cmd_output(&output.stdout, &output.stderr);
    return HttpResponse::error(400, "Bad Request", &msg);
  }

  let manifest_path = bundle_dir.join("manifest.json");
  let manifest_bytes = match fs::read(&manifest_path) {
    Ok(b) => b,
    Err(err) => {
      return HttpResponse::error(
        500,
        "Internal Server Error",
        &format!("compiled bundle missing manifest.json: {err}"),
      );
    },
  };
  let manifest_val: Value = match serde_json::from_slice(&manifest_bytes) {
    Ok(v) => v,
    Err(err) => {
      return HttpResponse::error(
        500,
        "Internal Server Error",
        &format!("invalid manifest.json: {err}"),
      );
    },
  };
  let contract_id = match extract_manifest_contract_id(&manifest_val) {
    Ok(id) => id,
    Err(msg) => return HttpResponse::error(500, "Internal Server Error", &msg),
  };
  let initial_state = match extract_manifest_initial_state(
    &manifest_val,
    req.initial_state.as_deref(),
  ) {
    Ok(s) => s,
    Err(msg) => return HttpResponse::error(500, "Internal Server Error", &msg),
  };

  let _guard = match state.ledger_lock.lock() {
    Ok(g) => g,
    Err(_) => {
      return HttpResponse::error(
        500,
        "Internal Server Error",
        "ledger lock poisoned",
      );
    },
  };

  let contract_dir = state.data_dir.join("contracts").join(&contract_id);
  let state_path =
    state.data_dir.join("states").join(format!("{contract_id}.json"));

  if contract_dir.exists() {
    let existing_manifest: Value = fs::read(contract_dir.join("manifest.json"))
      .ok()
      .and_then(|b| serde_json::from_slice(&b).ok())
      .unwrap_or(manifest_val);
    let existing_state: Value = match fs::read(&state_path)
      .ok()
      .and_then(|b| serde_json::from_slice(&b).ok())
    {
      Some(v) => v,
      None => {
        let fallback_state = json!({
          "contract_id": contract_id,
          "state": initial_state,
          "seq": 0,
          "history": [],
        });
        if let Ok(bytes) = serde_json::to_vec_pretty(&fallback_state) {
          let _ = atomic_write(&state_path, &bytes);
        }
        fallback_state
      },
    };
    return HttpResponse::ok_json(&json!({
      "ok": true,
      "already_published": true,
      "contract_id": contract_id,
      "manifest": existing_manifest,
      "state": existing_state,
    }));
  }

  if let Err(msg) = move_dir(&bundle_dir, &contract_dir) {
    return HttpResponse::error(500, "Internal Server Error", &msg);
  }
  let initial_state_doc = ContractState {
    contract_id: contract_id.clone(),
    state: initial_state,
    seq: 0,
    history: Vec::new(),
  };
  let state_val = match serde_json::to_value(&initial_state_doc) {
    Ok(v) => v,
    Err(err) => {
      return HttpResponse::error(
        500,
        "Internal Server Error",
        &format!("failed to serialize state: {err}"),
      );
    },
  };
  let state_bytes = match serde_json::to_vec_pretty(&initial_state_doc) {
    Ok(b) => b,
    Err(err) => {
      return HttpResponse::error(
        500,
        "Internal Server Error",
        &format!("failed to encode state: {err}"),
      );
    },
  };
  if let Err(msg) = atomic_write(&state_path, &state_bytes) {
    return HttpResponse::error(500, "Internal Server Error", &msg);
  }

  HttpResponse::ok_json(&json!({
    "ok": true,
    "contract_id": contract_id,
    "manifest": manifest_val,
    "state": state_val,
  }))
}

fn handle_submit(
  state: &AppState,
  contract_id: &str,
  body: &[u8],
) -> HttpResponse {
  if !is_valid_contract_id(contract_id) {
    return HttpResponse::error(400, "Bad Request", "invalid contract id");
  }
  let req: SubmitRequest = match serde_json::from_slice(body) {
    Ok(r) => r,
    Err(err) => {
      return HttpResponse::error(
        400,
        "Bad Request",
        &format!("invalid submit JSON: {err}"),
      );
    },
  };
  if !is_valid_fn_name(&req.fn_name) {
    return HttpResponse::error(400, "Bad Request", "invalid function name");
  }
  let claims_bytes = match decode_hex(&req.claims_hex) {
    Ok(b) => b,
    Err(msg) => {
      return HttpResponse::error(
        400,
        "Bad Request",
        &format!("invalid claims_hex: {msg}"),
      );
    },
  };
  let proof_bytes = match decode_hex(&req.proof_hex) {
    Ok(b) => b,
    Err(msg) => {
      return HttpResponse::error(
        400,
        "Bad Request",
        &format!("invalid proof_hex: {msg}"),
      );
    },
  };

  let _guard = match state.ledger_lock.lock() {
    Ok(g) => g,
    Err(_) => {
      return HttpResponse::error(
        500,
        "Internal Server Error",
        "ledger lock poisoned",
      );
    },
  };

  let contract_dir = state.data_dir.join("contracts").join(contract_id);
  let state_path =
    state.data_dir.join("states").join(format!("{contract_id}.json"));
  if !contract_dir.is_dir() || !state_path.is_file() {
    return HttpResponse::error(404, "Not Found", "contract not found");
  }

  let state_bytes = match fs::read(&state_path) {
    Ok(b) => b,
    Err(err) => {
      return HttpResponse::error(
        500,
        "Internal Server Error",
        &format!("failed to read state file: {err}"),
      );
    },
  };
  let mut contract_state: ContractState =
    match serde_json::from_slice(&state_bytes) {
      Ok(s) => s,
      Err(err) => {
        return HttpResponse::error(
          500,
          "Internal Server Error",
          &format!("corrupt state JSON: {err}"),
        );
      },
    };

  let tmp_root = state.data_dir.join(".tmp");
  let tmp_dir = match TempDirGuard::create(&tmp_root, "sub") {
    Ok(d) => d,
    Err(msg) => return HttpResponse::error(500, "Internal Server Error", &msg),
  };
  let claims_path = tmp_dir.path().join("claims.bin");
  let proof_path = tmp_dir.path().join("proof.bin");
  if let Err(err) = fs::write(&claims_path, &claims_bytes) {
    return HttpResponse::error(
      500,
      "Internal Server Error",
      &format!("failed to write temp claims.bin: {err}"),
    );
  }
  if let Err(err) = fs::write(&proof_path, &proof_bytes) {
    return HttpResponse::error(
      500,
      "Internal Server Error",
      &format!("failed to write temp proof.bin: {err}"),
    );
  }

  let state_csv = format_u64_csv(&contract_state.state);
  let output = match Command::new(&state.ix_contract)
    .arg("check-transition")
    .arg(&contract_dir)
    .arg(&req.fn_name)
    .arg("--state")
    .arg(&state_csv)
    .arg("--claims")
    .arg(&claims_path)
    .arg("--proof")
    .arg(&proof_path)
    .arg("--json")
    .output()
  {
    Ok(out) => out,
    Err(err) => {
      return HttpResponse::error(
        500,
        "Internal Server Error",
        &format!("failed to invoke {}: {err}", state.ix_contract.display()),
      );
    },
  };
  drop(tmp_dir);

  if !output.status.success() {
    let msg = combine_cmd_output(&output.stdout, &output.stderr);
    return HttpResponse::error(400, "Bad Request", &msg);
  }

  let checked: TransitionCheckResult =
    match serde_json::from_slice(&output.stdout) {
      Ok(res) => res,
      Err(err) => {
        let raw = String::from_utf8_lossy(&output.stdout);
        return HttpResponse::error(
          500,
          "Internal Server Error",
          &format!("invalid check-transition JSON output ({err}): {raw}"),
        );
      },
    };

  if checked.old_state != contract_state.state {
    return HttpResponse::error(
      500,
      "Internal Server Error",
      "verified transition old_state mismatch with stored ledger state",
    );
  }

  let Some(next_seq) = contract_state.seq.checked_add(1) else {
    return HttpResponse::error(
      500,
      "Internal Server Error",
      "contract sequence number overflow",
    );
  };
  let proof_digest = blake3::hash(&proof_bytes).to_hex().to_string();
  let claims_digest = blake3::hash(&claims_bytes).to_hex().to_string();
  let receipt = json!({
    "seq": next_seq,
    "fn": req.fn_name,
    "old_state": checked.old_state,
    "new_state": checked.new_state,
    "action_args": checked.action_args,
    "entry_idx": checked.entry_idx,
    "vk_digest": checked.vk_digest,
    "output_kind": checked.output_kind,
    "output_value": checked.output_value,
    "proof_digest": proof_digest,
    "claims_digest": claims_digest,
  });

  contract_state.state = checked.new_state.clone();
  contract_state.seq = next_seq;
  contract_state.history.push(receipt);

  let updated_bytes = match serde_json::to_vec_pretty(&contract_state) {
    Ok(b) => b,
    Err(err) => {
      return HttpResponse::error(
        500,
        "Internal Server Error",
        &format!("failed to serialize updated state: {err}"),
      );
    },
  };
  if let Err(msg) = atomic_write(&state_path, &updated_bytes) {
    return HttpResponse::error(500, "Internal Server Error", &msg);
  }

  HttpResponse::ok_json(&json!({
    "ok": true,
    "contract_id": contract_id,
    "fn": req.fn_name,
    "old_state": checked.old_state,
    "new_state": checked.new_state,
    "seq": next_seq,
    "vk_digest": checked.vk_digest,
    "output_kind": checked.output_kind,
    "output_value": checked.output_value,
  }))
}

fn route(state: &AppState, req: &HttpRequest) -> HttpResponse {
  let segments: Vec<&str> =
    req.path.trim_matches('/').split('/').filter(|s| !s.is_empty()).collect();

  match (req.method.as_str(), segments.as_slice()) {
    ("GET", ["health"]) => HttpResponse::ok_json(&json!({ "ok": true })),
    ("GET", ["contracts"]) => handle_list_contracts(state),
    ("POST", ["publish"]) => handle_publish(state, &req.body),
    ("GET", ["contracts", id]) => {
      if !is_valid_contract_id(id) {
        return HttpResponse::error(400, "Bad Request", "invalid contract id");
      }
      serve_file(
        &state.data_dir.join("contracts").join(id).join("manifest.json"),
        "application/json",
      )
    },
    ("GET", ["contracts", id, "source"]) => {
      if !is_valid_contract_id(id) {
        return HttpResponse::error(400, "Bad Request", "invalid contract id");
      }
      serve_file(
        &state.data_dir.join("contracts").join(id).join("source.ix"),
        "text/plain; charset=utf-8",
      )
    },
    ("GET", ["contracts", id, "state"]) => {
      if !is_valid_contract_id(id) {
        return HttpResponse::error(400, "Bad Request", "invalid contract id");
      }
      let _guard = match state.ledger_lock.lock() {
        Ok(g) => g,
        Err(_) => {
          return HttpResponse::error(
            500,
            "Internal Server Error",
            "ledger lock poisoned",
          );
        },
      };
      serve_file(
        &state.data_dir.join("states").join(format!("{id}.json")),
        "application/json",
      )
    },
    ("GET", ["contracts", id, "fn", fn_name, "ixa"]) => {
      if !is_valid_contract_id(id) {
        return HttpResponse::error(400, "Bad Request", "invalid contract id");
      }
      if !is_valid_fn_name(fn_name) {
        return HttpResponse::error(
          400,
          "Bad Request",
          "invalid function name",
        );
      }
      serve_file(
        &state
          .data_dir
          .join("contracts")
          .join(id)
          .join("fns")
          .join(format!("{fn_name}.ixa")),
        "application/octet-stream",
      )
    },
    ("GET", ["contracts", id, "fn", fn_name, "vk"]) => {
      if !is_valid_contract_id(id) {
        return HttpResponse::error(400, "Bad Request", "invalid contract id");
      }
      if !is_valid_fn_name(fn_name) {
        return HttpResponse::error(
          400,
          "Bad Request",
          "invalid function name",
        );
      }
      serve_file(
        &state
          .data_dir
          .join("contracts")
          .join(id)
          .join("fns")
          .join(format!("{fn_name}.vk")),
        "application/octet-stream",
      )
    },
    ("POST", ["contracts", id, "submit"]) => {
      handle_submit(state, id, &req.body)
    },
    (
      _,
      ["health" | "contracts" | "publish"]
      | ["contracts", _]
      | ["contracts", _, "source" | "state" | "submit"]
      | ["contracts", _, "fn", _, "ixa" | "vk"],
    ) => HttpResponse::error(405, "Method Not Allowed", "method not allowed"),
    _ => HttpResponse::error(404, "Not Found", "endpoint not found"),
  }
}

fn handle_connection(mut stream: TcpStream, state: &AppState) {
  let _ = stream.set_read_timeout(Some(READ_TIMEOUT));
  let _ = stream.set_write_timeout(Some(WRITE_TIMEOUT));
  let response = match read_http_request(&mut stream) {
    Ok(req) => route(state, &req),
    Err(err_resp) => err_resp,
  };
  write_http_response(&mut stream, &response);
}

fn parse_config() -> Result<Option<Config>, Box<dyn Error>> {
  let mut listen = String::from("127.0.0.1:8787");
  let mut data_dir = PathBuf::from(".ix-contract-ledger");
  let mut ix_contract = PathBuf::from("IxCCAiur/.lake/build/bin/ix-contract");
  let mut args = env::args().skip(1);
  while let Some(arg) = args.next() {
    match arg.as_str() {
      "-h" | "--help" => {
        println!("{USAGE}");
        return Ok(None);
      },
      "--listen" => {
        listen = args.next().ok_or("--listen requires an address")?;
      },
      "--data-dir" => {
        data_dir =
          PathBuf::from(args.next().ok_or("--data-dir requires a path")?);
      },
      "--ix-contract" => {
        ix_contract =
          PathBuf::from(args.next().ok_or("--ix-contract requires a path")?);
      },
      other => {
        return Err(format!("unknown flag: {other}\n{USAGE}").into());
      },
    }
  }
  Ok(Some(Config { listen, data_dir, ix_contract }))
}

fn run() -> Result<(), Box<dyn Error>> {
  let Some(config) = parse_config()? else {
    return Ok(());
  };
  fs::create_dir_all(config.data_dir.join("contracts"))?;
  fs::create_dir_all(config.data_dir.join("states"))?;
  fs::create_dir_all(config.data_dir.join(".tmp"))?;

  let listener = TcpListener::bind(&config.listen)?;
  let local_addr = listener.local_addr()?;
  eprintln!(
    "ix-contract-server listening on http://{local_addr} \
     (data-dir: {}, ix-contract: {})",
    config.data_dir.display(),
    config.ix_contract.display()
  );

  let state = Arc::new(AppState {
    data_dir: config.data_dir,
    ix_contract: config.ix_contract,
    ledger_lock: Mutex::new(()),
  });

  for incoming in listener.incoming() {
    match incoming {
      Ok(stream) => {
        let state = Arc::clone(&state);
        thread::spawn(move || handle_connection(stream, &state));
      },
      Err(err) => {
        eprintln!("accept error: {err}");
      },
    }
  }
  Ok(())
}

fn main() -> ExitCode {
  match run() {
    Ok(()) => ExitCode::SUCCESS,
    Err(err) => {
      eprintln!("error: {err}");
      ExitCode::FAILURE
    },
  }
}
