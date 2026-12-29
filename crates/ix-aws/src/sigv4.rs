//! Pure-Rust AWS Signature Version 4 (SigV4) request signer and verifier.
//!
//! Uses only `sha2::Sha256` + `base64` (zero heavy AWS SDK bloat). Includes:
//! - RFC 2104 `hmac_sha256`
//! - `sha256_hex` & `sha256_base64` (for S3 `x-amz-checksum-sha256`)
//! - UTC calendar formatting (`YYYYMMDDTHHMMSSZ` / RFC3339) from Unix epoch seconds
//! - AWS SigV4 canonicalization, signing, and cryptographic verification

use std::collections::BTreeMap;
use std::fmt;

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64_STANDARD;
use sha2::{Digest, Sha256};

use crate::error::{IxAwsError, Result};
use crate::transport::HttpRequest;
use crate::wire::hex_lower;

/// AWS IAM / STS credentials with redacted `Debug` output so secrets never leak.
#[derive(Clone, PartialEq, Eq)]
pub struct AwsCredentials {
  pub access_key_id: String,
  pub secret_access_key: String,
  pub session_token: Option<String>,
}

impl AwsCredentials {
  #[must_use]
  pub fn new(
    access_key_id: impl Into<String>,
    secret_access_key: impl Into<String>,
    session_token: Option<String>,
  ) -> Self {
    Self {
      access_key_id: access_key_id.into(),
      secret_access_key: secret_access_key.into(),
      session_token,
    }
  }
}

impl fmt::Debug for AwsCredentials {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.debug_struct("AwsCredentials")
      .field("access_key_id", &self.access_key_id)
      .field("secret_access_key", &"<redacted>")
      .field(
        "session_token",
        &self.session_token.as_ref().map(|_| "<redacted>"),
      )
      .finish()
  }
}

/// SHA-256 digest of `data`.
#[must_use]
pub fn sha256(data: &[u8]) -> [u8; 32] {
  let mut hasher = Sha256::new();
  hasher.update(data);
  hasher.finalize().into()
}

/// Lowercase 64-char hex SHA-256 digest.
#[must_use]
pub fn sha256_hex(data: &[u8]) -> String {
  hex_lower(&sha256(data))
}

/// Standard Base64-encoded SHA-256 digest (required by S3 `x-amz-checksum-sha256`).
#[must_use]
pub fn sha256_base64(data: &[u8]) -> String {
  BASE64_STANDARD.encode(sha256(data))
}

/// Pure-Rust RFC 2104 HMAC-SHA256.
#[must_use]
pub fn hmac_sha256(key: &[u8], data: &[u8]) -> [u8; 32] {
  const BLOCK_SIZE: usize = 64;
  let mut block_key = [0u8; BLOCK_SIZE];
  if key.len() > BLOCK_SIZE {
    let hashed = sha256(key);
    block_key[..32].copy_from_slice(&hashed);
  } else {
    block_key[..key.len()].copy_from_slice(key);
  }

  let mut ipad = [0x36u8; BLOCK_SIZE];
  let mut opad = [0x5Cu8; BLOCK_SIZE];
  for i in 0..BLOCK_SIZE {
    ipad[i] ^= block_key[i];
    opad[i] ^= block_key[i];
  }

  let mut inner = Sha256::new();
  inner.update(ipad);
  inner.update(data);
  let inner_digest = inner.finalize();

  let mut outer = Sha256::new();
  outer.update(opad);
  outer.update(inner_digest);
  outer.finalize().into()
}

/// UTC calendar timestamp derived purely from Unix epoch seconds (Howard Hinnant algorithm).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UtcTimestamp {
  pub year: i64,
  pub month: u32,
  pub day: u32,
  pub hour: u32,
  pub minute: u32,
  pub second: u32,
}

impl UtcTimestamp {
  /// Convert Unix epoch seconds (`>= 0`) into civil UTC date/time.
  #[must_use]
  pub fn from_unix_secs(epoch_secs: u64) -> Self {
    let days = (epoch_secs / 86_400) as i64;
    let secs_of_day = (epoch_secs % 86_400) as u32;
    let hour = secs_of_day / 3_600;
    let minute = (secs_of_day % 3_600) / 60;
    let second = secs_of_day % 60;

    // Howard Hinnant `civil_from_days` (days since 1970-01-01).
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = y + i64::from(m <= 2);

    Self { year, month: m as u32, day: d as u32, hour, minute, second }
  }

  /// AWS SigV4 `x-amz-date` format: `YYYYMMDDTHHMMSSZ`.
  #[must_use]
  pub fn amz_date(&self) -> String {
    format!(
      "{:04}{:02}{:02}T{:02}{:02}{:02}Z",
      self.year, self.month, self.day, self.hour, self.minute, self.second
    )
  }

  /// AWS SigV4 credential-scope date stamp: `YYYYMMDD`.
  #[must_use]
  pub fn date_stamp(&self) -> String {
    format!("{:04}{:02}{:02}", self.year, self.month, self.day)
  }

  /// RFC 3339 UTC timestamp: `YYYY-MM-DDTHH:MM:SSZ` (used for `ixde:ExpiresAt` & EC2 `EndDate`).
  #[must_use]
  pub fn rfc3339(&self) -> String {
    format!(
      "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}Z",
      self.year, self.month, self.day, self.hour, self.minute, self.second
    )
  }

  /// Parse an `x-amz-date` string (`YYYYMMDDTHHMMSSZ`).
  pub fn parse_amz_date(s: &str) -> Result<Self> {
    let b = s.as_bytes();
    if b.len() != 16 || b[8] != b'T' || b[15] != b'Z' {
      return Err(IxAwsError::SigV4(format!(
        "invalid x-amz-date format: {s}"
      )));
    }
    let parse_u32 = |slice: &str| -> Result<u32> {
      slice
        .parse::<u32>()
        .map_err(|_| IxAwsError::SigV4(format!("invalid x-amz-date digit: {s}")))
    };
    let year = i64::from(parse_u32(&s[0..4])?);
    let month = parse_u32(&s[4..6])?;
    let day = parse_u32(&s[6..8])?;
    let hour = parse_u32(&s[9..11])?;
    let minute = parse_u32(&s[11..13])?;
    let second = parse_u32(&s[13..15])?;
    Ok(Self { year, month, day, hour, minute, second })
  }
}

/// AWS SigV4 RFC 3986 percent-encoding (unreserved: `A-Za-z0-9-_.~`).
#[must_use]
pub fn aws_uri_encode(input: &str, encode_slash: bool) -> String {
  const HEX: &[u8; 16] = b"0123456789ABCDEF";
  let mut out = String::with_capacity(input.len());
  for &b in input.as_bytes() {
    let is_unreserved = b.is_ascii_alphanumeric()
      || matches!(b, b'-' | b'_' | b'.' | b'~')
      || (!encode_slash && b == b'/');
    if is_unreserved {
      out.push(b as char);
    } else {
      out.push('%');
      out.push(HEX[(b >> 4) as usize] as char);
      out.push(HEX[(b & 0x0F) as usize] as char);
    }
  }
  out
}

/// Build the AWS SigV4 canonical URI.
#[must_use]
pub fn canonical_uri(path: &str, service: &str) -> String {
  if path.is_empty() || path == "/" {
    return "/".to_owned();
  }
  let normalized = if path.starts_with('/') {
    path.to_owned()
  } else {
    format!("/{path}")
  };
  if service == "s3" {
    aws_uri_encode(&normalized, false)
  } else {
    let first = aws_uri_encode(&normalized, false);
    // Non-S3 services double-encode path segments per AWS SigV4 specification.
    aws_uri_encode(&first, false)
  }
}

/// Build the AWS SigV4 canonical query string (sorted by encoded key then encoded value).
#[must_use]
pub fn canonical_query_string(query: &[(String, String)]) -> String {
  let mut pairs: Vec<(String, String)> = query
    .iter()
    .map(|(k, v)| (aws_uri_encode(k, true), aws_uri_encode(v, true)))
    .collect();
  pairs.sort();
  pairs
    .into_iter()
    .map(|(k, v)| format!("{k}={v}"))
    .collect::<Vec<_>>()
    .join("&")
}

/// Normalize header value whitespace per AWS SigV4 Trimall rule.
#[must_use]
fn trim_header_value(val: &str) -> String {
  let trimmed = val.trim();
  let mut out = String::with_capacity(trimmed.len());
  let mut prev_space = false;
  for ch in trimmed.chars() {
    if ch == ' ' || ch == '\t' {
      if !prev_space {
        out.push(' ');
        prev_space = true;
      }
    } else {
      out.push(ch);
      prev_space = false;
    }
  }
  out
}

/// Derive the AWS SigV4 signing key (`kSigning`).
#[must_use]
pub fn derive_signing_key(
  secret_access_key: &str,
  date_stamp: &str,
  region: &str,
  service: &str,
) -> [u8; 32] {
  let mut k_secret = Vec::with_capacity(4 + secret_access_key.len());
  k_secret.extend_from_slice(b"AWS4");
  k_secret.extend_from_slice(secret_access_key.as_bytes());
  let k_date = hmac_sha256(&k_secret, date_stamp.as_bytes());
  let k_region = hmac_sha256(&k_date, region.as_bytes());
  let k_service = hmac_sha256(&k_region, service.as_bytes());
  hmac_sha256(&k_service, b"aws4_request")
}

/// Detailed SigV4 signing output (helpful for testing against official AWS vectors).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SigV4Artifacts {
  pub canonical_request: String,
  pub string_to_sign: String,
  pub signed_headers: String,
  pub signature: String,
  pub authorization: String,
  pub amz_date: String,
  pub payload_hash: String,
}

/// Sign an [`HttpRequest`] in place with AWS SigV4 (`host`, `x-amz-date`,
/// `x-amz-content-sha256`, optional `x-amz-security-token`, and `authorization`).
pub fn sign_request(
  req: &mut HttpRequest,
  creds: &AwsCredentials,
  region: &str,
  service: &str,
  timestamp: UtcTimestamp,
) -> SigV4Artifacts {
  let amz_date = timestamp.amz_date();
  let date_stamp = timestamp.date_stamp();
  let payload_hash = sha256_hex(&req.body);

  let host_header = req.host_header();
  req.set_header("host", host_header);
  req.set_header("x-amz-date", amz_date.clone());
  req.set_header("x-amz-content-sha256", payload_hash.clone());
  if let Some(tok) = &creds.session_token {
    req.set_header("x-amz-security-token", tok.clone());
  }

  // Exclude any pre-existing Authorization header before canonicalizing.
  req.remove_header("authorization");

  let artifacts = compute_sigv4_artifacts(req, creds, region, service, &amz_date, &date_stamp, &payload_hash);
  req.set_header("authorization", artifacts.authorization.clone());
  artifacts
}

fn compute_sigv4_artifacts(
  req: &HttpRequest,
  creds: &AwsCredentials,
  region: &str,
  service: &str,
  amz_date: &str,
  date_stamp: &str,
  payload_hash: &str,
) -> SigV4Artifacts {
  let mut header_map: BTreeMap<String, Vec<String>> = BTreeMap::new();
  for (k, v) in &req.headers {
    let lower = k.to_ascii_lowercase();
    if lower == "authorization" {
      continue;
    }
    header_map
      .entry(lower)
      .or_default()
      .push(trim_header_value(v));
  }

  let mut canonical_headers = String::new();
  let mut signed_header_names = Vec::with_capacity(header_map.len());
  for (k, vals) in &header_map {
    signed_header_names.push(k.as_str());
    canonical_headers.push_str(k);
    canonical_headers.push(':');
    canonical_headers.push_str(&vals.join(","));
    canonical_headers.push('\n');
  }
  let signed_headers = signed_header_names.join(";");

  let canon_uri = canonical_uri(&req.path, service);
  let canon_query = canonical_query_string(&req.query);
  let canonical_request = format!(
    "{}\n{}\n{}\n{}\n{}\n{}",
    req.method.as_str(),
    canon_uri,
    canon_query,
    canonical_headers,
    signed_headers,
    payload_hash
  );

  let credential_scope = format!("{date_stamp}/{region}/{service}/aws4_request");
  let canon_req_hash = sha256_hex(canonical_request.as_bytes());
  let string_to_sign = format!(
    "AWS4-HMAC-SHA256\n{amz_date}\n{credential_scope}\n{canon_req_hash}"
  );

  let signing_key =
    derive_signing_key(&creds.secret_access_key, date_stamp, region, service);
  let signature = hex_lower(&hmac_sha256(&signing_key, string_to_sign.as_bytes()));
  let authorization = format!(
    "AWS4-HMAC-SHA256 Credential={}/{}, SignedHeaders={}, Signature={}",
    creds.access_key_id, credential_scope, signed_headers, signature
  );

  SigV4Artifacts {
    canonical_request,
    string_to_sign,
    signed_headers,
    signature,
    authorization,
    amz_date: amz_date.to_owned(),
    payload_hash: payload_hash.to_owned(),
  }
}

/// Cryptographically verify the AWS SigV4 `Authorization` header on an incoming
/// [`HttpRequest`] (used by the local mock AWS HTTP server to enforce real SigV4).
pub fn verify_request_signature(
  req: &HttpRequest,
  creds: &AwsCredentials,
) -> Result<(String, String)> {
  let auth = req
    .header("authorization")
    .ok_or_else(|| IxAwsError::SigV4("missing Authorization header".into()))?;
  let rest = auth
    .strip_prefix("AWS4-HMAC-SHA256 ")
    .ok_or_else(|| IxAwsError::SigV4("unsupported Authorization scheme".into()))?;

  let mut credential = None;
  let mut signed_headers_str = None;
  let mut signature = None;
  for part in rest.split(',') {
    let part = part.trim();
    if let Some(v) = part.strip_prefix("Credential=") {
      credential = Some(v);
    } else if let Some(v) = part.strip_prefix("SignedHeaders=") {
      signed_headers_str = Some(v);
    } else if let Some(v) = part.strip_prefix("Signature=") {
      signature = Some(v);
    }
  }
  let credential =
    credential.ok_or_else(|| IxAwsError::SigV4("missing Credential".into()))?;
  let signed_headers_str = signed_headers_str
    .ok_or_else(|| IxAwsError::SigV4("missing SignedHeaders".into()))?;
  let signature =
    signature.ok_or_else(|| IxAwsError::SigV4("missing Signature".into()))?;

  let scope_parts: Vec<&str> = credential.split('/').collect();
  if scope_parts.len() != 5 || scope_parts[4] != "aws4_request" {
    return Err(IxAwsError::SigV4(format!(
      "malformed Credential scope: {credential}"
    )));
  }
  let access_key = scope_parts[0];
  let date_stamp = scope_parts[1];
  let region = scope_parts[2];
  let service = scope_parts[3];

  if access_key != creds.access_key_id {
    return Err(IxAwsError::SigV4(format!(
      "unknown access key id: {access_key}"
    )));
  }

  let amz_date = req
    .header("x-amz-date")
    .ok_or_else(|| IxAwsError::SigV4("missing x-amz-date".into()))?;
  let parsed_ts = UtcTimestamp::parse_amz_date(amz_date)?;
  if parsed_ts.date_stamp() != date_stamp {
    return Err(IxAwsError::SigV4(
      "x-amz-date does not match Credential date stamp".into(),
    ));
  }

  let expected_payload_hash = sha256_hex(&req.body);
  if let Some(hdr_hash) = req.header("x-amz-content-sha256")
    && hdr_hash != expected_payload_hash
  {
    return Err(IxAwsError::SigV4(format!(
      "x-amz-content-sha256 mismatch: header={hdr_hash}, body={expected_payload_hash}"
    )));
  }

  // Canonicalize strictly the header names named in SignedHeaders.
  let signed_names: Vec<&str> = signed_headers_str.split(';').collect();
  let mut canonical_headers = String::new();
  for name in &signed_names {
    let vals: Vec<String> = req
      .headers
      .iter()
      .filter(|(k, _)| k.eq_ignore_ascii_case(name))
      .map(|(_, v)| trim_header_value(v))
      .collect();
    if vals.is_empty() {
      return Err(IxAwsError::SigV4(format!(
        "signed header '{name}' missing from request"
      )));
    }
    canonical_headers.push_str(&name.to_ascii_lowercase());
    canonical_headers.push(':');
    canonical_headers.push_str(&vals.join(","));
    canonical_headers.push('\n');
  }

  let canon_uri = canonical_uri(&req.path, service);
  let canon_query = canonical_query_string(&req.query);
  let canonical_request = format!(
    "{}\n{}\n{}\n{}\n{}\n{}",
    req.method.as_str(),
    canon_uri,
    canon_query,
    canonical_headers,
    signed_headers_str,
    expected_payload_hash
  );
  let credential_scope = format!("{date_stamp}/{region}/{service}/aws4_request");
  let string_to_sign = format!(
    "AWS4-HMAC-SHA256\n{amz_date}\n{credential_scope}\n{}",
    sha256_hex(canonical_request.as_bytes())
  );
  let signing_key =
    derive_signing_key(&creds.secret_access_key, date_stamp, region, service);
  let expected_sig =
    hex_lower(&hmac_sha256(&signing_key, string_to_sign.as_bytes()));

  if !constant_time_eq(signature.as_bytes(), expected_sig.as_bytes()) {
    return Err(IxAwsError::SigV4(format!(
      "SigV4 signature mismatch: expected {expected_sig}, got {signature}"
    )));
  }
  Ok((region.to_owned(), service.to_owned()))
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
  if a.len() != b.len() {
    return false;
  }
  let mut diff = 0u8;
  for (&x, &y) in a.iter().zip(b.iter()) {
    diff |= x ^ y;
  }
  diff == 0
}
