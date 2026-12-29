//! Minimal synchronous HTTP/1.1 + rustls TLS transport trait (`AwsTransport`)
//! and real HTTP implementation (`HttpAwsTransport`) with a fail-closed
//! live-AWS safety guard.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpStream;
use std::sync::Arc;
use std::time::Duration;

use rustls::{ClientConfig, ClientConnection, RootCertStore, StreamOwned};
use rustls_pki_types::ServerName;

use crate::error::{IxAwsError, Result};
use crate::sigv4::canonical_query_string;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HttpMethod {
  Get,
  Post,
  Put,
  Head,
  Delete,
}

impl HttpMethod {
  #[must_use]
  pub const fn as_str(self) -> &'static str {
    match self {
      Self::Get => "GET",
      Self::Post => "POST",
      Self::Put => "PUT",
      Self::Head => "HEAD",
      Self::Delete => "DELETE",
    }
  }

  pub fn parse(s: &str) -> Result<Self> {
    match s {
      "GET" => Ok(Self::Get),
      "POST" => Ok(Self::Post),
      "PUT" => Ok(Self::Put),
      "HEAD" => Ok(Self::Head),
      "DELETE" => Ok(Self::Delete),
      other => Err(IxAwsError::Transport(format!("unsupported HTTP method {other}"))),
    }
  }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HttpScheme {
  Http,
  Https,
}

impl HttpScheme {
  #[must_use]
  pub const fn default_port(self) -> u16 {
    match self {
      Self::Http => 80,
      Self::Https => 443,
    }
  }
}

/// Minimal HTTP request sent through [`AwsTransport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpRequest {
  pub method: HttpMethod,
  pub scheme: HttpScheme,
  pub host: String,
  pub port: Option<u16>,
  pub path: String,
  pub query: Vec<(String, String)>,
  pub headers: Vec<(String, String)>,
  pub body: Vec<u8>,
}

impl HttpRequest {
  #[must_use]
  pub fn new(
    method: HttpMethod,
    scheme: HttpScheme,
    host: impl Into<String>,
    port: Option<u16>,
    path: impl Into<String>,
  ) -> Self {
    Self {
      method,
      scheme,
      host: host.into(),
      port,
      path: path.into(),
      query: Vec::new(),
      headers: Vec::new(),
      body: Vec::new(),
    }
  }

  #[must_use]
  pub fn effective_port(&self) -> u16 {
    self.port.unwrap_or_else(|| self.scheme.default_port())
  }

  /// Canonical `Host` header value (omits default port 80/443 per RFC 9110 & AWS SigV4).
  #[must_use]
  pub fn host_header(&self) -> String {
    match self.port {
      Some(p) if p != self.scheme.default_port() => format!("{}:{p}", self.host),
      _ => self.host.clone(),
    }
  }

  pub fn set_header(&mut self, name: impl Into<String>, value: impl Into<String>) {
    let name_str = name.into();
    let value_str = value.into();
    for (k, v) in &mut self.headers {
      if k.eq_ignore_ascii_case(&name_str) {
        *v = value_str;
        return;
      }
    }
    self.headers.push((name_str, value_str));
  }

  pub fn remove_header(&mut self, name: &str) {
    self.headers.retain(|(k, _)| !k.eq_ignore_ascii_case(name));
  }

  #[must_use]
  pub fn header(&self, name: &str) -> Option<&str> {
    self
      .headers
      .iter()
      .find(|(k, _)| k.eq_ignore_ascii_case(name))
      .map(|(_, v)| v.as_str())
  }

  #[must_use]
  pub fn request_target(&self) -> String {
    let base = if self.path.is_empty() { "/" } else { &self.path };
    if self.query.is_empty() {
      base.to_owned()
    } else {
      format!("{base}?{}", canonical_query_string(&self.query))
    }
  }
}

/// Minimal HTTP response returned by [`AwsTransport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpResponse {
  pub status: u16,
  pub headers: Vec<(String, String)>,
  pub body: Vec<u8>,
}

impl HttpResponse {
  #[must_use]
  pub fn header(&self, name: &str) -> Option<&str> {
    self
      .headers
      .iter()
      .find(|(k, _)| k.eq_ignore_ascii_case(name))
      .map(|(_, v)| v.as_str())
  }
}

/// Transport abstraction allowing both real HTTP/TLS execution and deterministic
/// adversarial fault-injection mocks.
pub trait AwsTransport: Send + Sync {
  fn execute(&self, req: &HttpRequest) -> Result<HttpResponse>;
}

/// Minimal zero-tokio HTTP/1.1 + rustls HTTPS client.
///
/// Fails closed against live `*.amazonaws.com` hosts unless explicitly constructed
/// via [`HttpAwsTransport::live_aws`] so unit/integration tests can never make
/// accidental live AWS calls.
#[derive(Clone, Debug)]
pub struct HttpAwsTransport {
  timeout: Duration,
  allow_live_aws_endpoints: bool,
  tls_config: Arc<ClientConfig>,
}

impl HttpAwsTransport {
  /// Construct an HTTP/TLS transport restricted to non-AWS/local/custom endpoints
  /// (blocks `*.amazonaws.com` fail-closed).
  #[must_use]
  pub fn for_local_or_custom(timeout: Duration) -> Self {
    Self {
      timeout,
      allow_live_aws_endpoints: false,
      tls_config: Arc::new(build_tls_config()),
    }
  }

  /// Explicitly opt into live `*.amazonaws.com` endpoints for production CLI runs.
  #[must_use]
  pub fn live_aws(timeout: Duration) -> Self {
    Self {
      timeout,
      allow_live_aws_endpoints: true,
      tls_config: Arc::new(build_tls_config()),
    }
  }

  fn check_endpoint_policy(&self, host: &str) -> Result<()> {
    let lower = host.to_ascii_lowercase();
    let is_live_aws = lower == "amazonaws.com"
      || lower.ends_with(".amazonaws.com")
      || lower.ends_with(".amazonaws.com.cn");
    if is_live_aws && !self.allow_live_aws_endpoints {
      return Err(IxAwsError::LiveAwsEndpointBlocked(host.to_owned()));
    }
    Ok(())
  }
}

fn build_tls_config() -> ClientConfig {
  let mut roots = RootCertStore::empty();
  roots.extend(webpki_roots::TLS_SERVER_ROOTS.iter().cloned());
  // Outer AWS HTTPS transport uses lightweight ring TLS without CMake/aws-lc-sys
  // build overhead; all IxDE cryptographic custody uses PQ F9 20..22 signatures.
  #[allow(deprecated)]
  let provider = Arc::new(rustls::crypto::ring::default_provider());
  ClientConfig::builder_with_provider(provider)
    .with_safe_default_protocol_versions()
    .expect("rustls ring default protocol versions are valid")
    .with_root_certificates(roots)
    .with_no_client_auth()
}

impl AwsTransport for HttpAwsTransport {
  fn execute(&self, req: &HttpRequest) -> Result<HttpResponse> {
    self.check_endpoint_policy(&req.host)?;
    let addr = format!("{}:{}", req.host, req.effective_port());
    let stream = TcpStream::connect(&addr)
      .map_err(|e| IxAwsError::Transport(format!("TCP connect to {addr} failed: {e}")))?;
    stream
      .set_read_timeout(Some(self.timeout))
      .map_err(|e| IxAwsError::Transport(format!("set_read_timeout failed: {e}")))?;
    stream
      .set_write_timeout(Some(self.timeout))
      .map_err(|e| IxAwsError::Transport(format!("set_write_timeout failed: {e}")))?;

    match req.scheme {
      HttpScheme::Http => send_and_read_http1(stream, req),
      HttpScheme::Https => {
        let server_name = ServerName::try_from(req.host.clone()).map_err(|e| {
          IxAwsError::Transport(format!("invalid TLS server name '{}': {e}", req.host))
        })?;
        let conn = ClientConnection::new(Arc::clone(&self.tls_config), server_name)
          .map_err(|e| IxAwsError::Transport(format!("TLS handshake init failed: {e}")))?;
        let tls_stream = StreamOwned::new(conn, stream);
        send_and_read_http1(tls_stream, req)
      },
    }
  }
}

fn send_and_read_http1<S: Read + Write>(
  mut stream: S,
  req: &HttpRequest,
) -> Result<HttpResponse> {
  let mut wire = Vec::with_capacity(512 + req.body.len());
  let target = req.request_target();
  let _ = write!(wire, "{} {} HTTP/1.1\r\n", req.method.as_str(), target);

  let mut has_host = false;
  let mut has_content_len = false;
  let mut has_connection = false;
  for (k, v) in &req.headers {
    if k.eq_ignore_ascii_case("host") {
      has_host = true;
    } else if k.eq_ignore_ascii_case("content-length") {
      has_content_len = true;
    } else if k.eq_ignore_ascii_case("connection") {
      has_connection = true;
    }
    let _ = write!(wire, "{k}: {v}\r\n");
  }
  if !has_host {
    let _ = write!(wire, "host: {}\r\n", req.host_header());
  }
  if !has_content_len && (!req.body.is_empty() || matches!(req.method, HttpMethod::Post | HttpMethod::Put)) {
    let _ = write!(wire, "content-length: {}\r\n", req.body.len());
  }
  if !has_connection {
    wire.extend_from_slice(b"connection: close\r\n");
  }
  wire.extend_from_slice(b"\r\n");
  wire.extend_from_slice(&req.body);

  stream
    .write_all(&wire)
    .map_err(|e| IxAwsError::Transport(format!("HTTP write failed: {e}")))?;
  stream
    .flush()
    .map_err(|e| IxAwsError::Transport(format!("HTTP flush failed: {e}")))?;

  let mut reader = BufReader::new(stream);
  let mut status_line = String::new();
  let n = reader
    .read_line(&mut status_line)
    .map_err(|e| IxAwsError::Transport(format!("HTTP status read failed: {e}")))?;
  if n == 0 {
    return Err(IxAwsError::Transport(
      "peer closed connection before HTTP status line".into(),
    ));
  }
  let mut parts = status_line.trim_end().splitn(3, ' ');
  let _http_ver = parts
    .next()
    .ok_or_else(|| IxAwsError::Transport("malformed HTTP status line".into()))?;
  let status_str = parts
    .next()
    .ok_or_else(|| IxAwsError::Transport("missing HTTP status code".into()))?;
  let status = status_str
    .parse::<u16>()
    .map_err(|_| IxAwsError::Transport(format!("invalid HTTP status code: {status_str}")))?;

  let mut headers = Vec::new();
  let mut content_length: Option<usize> = None;
  let mut chunked = false;
  loop {
    let mut line = String::new();
    let read = reader
      .read_line(&mut line)
      .map_err(|e| IxAwsError::Transport(format!("HTTP header read failed: {e}")))?;
    if read == 0 || line == "\r\n" || line == "\n" {
      break;
    }
    if let Some((k, v)) = line.trim_end_matches(['\r', '\n']).split_once(':') {
      let name = k.trim().to_ascii_lowercase();
      let val = v.trim().to_owned();
      if name == "content-length" {
        content_length = val.parse::<usize>().ok();
      } else if name == "transfer-encoding"
        && val.to_ascii_lowercase().contains("chunked")
      {
        chunked = true;
      }
      headers.push((name, val));
    }
  }

  let body = if req.method == HttpMethod::Head {
    Vec::new()
  } else if chunked {
    read_chunked_body(&mut reader)?
  } else if let Some(len) = content_length {
    let mut buf = vec![0u8; len];
    reader
      .read_exact(&mut buf)
      .map_err(|e| IxAwsError::Transport(format!("HTTP body read_exact failed: {e}")))?;
    buf
  } else {
    let mut buf = Vec::new();
    reader
      .read_to_end(&mut buf)
      .map_err(|e| IxAwsError::Transport(format!("HTTP body read_to_end failed: {e}")))?;
    buf
  };

  Ok(HttpResponse { status, headers, body })
}

fn read_chunked_body<R: BufRead>(reader: &mut R) -> Result<Vec<u8>> {
  let mut out = Vec::new();
  loop {
    let mut size_line = String::new();
    reader
      .read_line(&mut size_line)
      .map_err(|e| IxAwsError::Transport(format!("chunked size read failed: {e}")))?;
    let hex_part = size_line
      .trim()
      .split(';')
      .next()
      .unwrap_or("")
      .trim();
    let chunk_size = usize::from_str_radix(hex_part, 16)
      .map_err(|_| IxAwsError::Transport(format!("invalid chunk size '{hex_part}'")))?;
    if chunk_size == 0 {
      // Drain trailing CRLF
      let mut crlf = String::new();
      let _ = reader.read_line(&mut crlf);
      break;
    }
    let start = out.len();
    out.resize(start + chunk_size, 0);
    reader
      .read_exact(&mut out[start..])
      .map_err(|e| IxAwsError::Transport(format!("chunk data read failed: {e}")))?;
    let mut crlf = [0u8; 2];
    reader
      .read_exact(&mut crlf)
      .map_err(|e| IxAwsError::Transport(format!("chunk trailer read failed: {e}")))?;
  }
  Ok(out)
}
