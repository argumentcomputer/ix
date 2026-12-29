//! Outer HTTP adapter boundary decoder strictly for AWS Cost Explorer
//! `GetCostAndUsage` responses.
//!
//! AWS Cost Explorer only speaks HTTP JSON (`AWSInsightsIndexService.GetCostAndUsage`).
//! This module decodes the outer AWS HTTP response IMMEDIATELY into integer USD
//! cents (`u64`) using exact decimal parsing (zero `f64` rounding drift, zero
//! `serde_json` dependency), which is then immediately converted into a canonical
//! binary `E9 22` [`crate::wire::InfraReceipt`]. No JSON ever enters `IxDE`
//! persistence, wire messages, or CLI output!

use crate::error::{IxAwsError, Result};

/// Decode all `"Amount": "<decimal-usd>"` fields inside an AWS Cost Explorer
/// `GetCostAndUsage` `ResultsByTime` HTTP response and sum them into exact
/// integer USD cents (`u64`, rounded half-up to the nearest cent).
pub fn decode_cost_explorer_total_cents(body: &[u8]) -> Result<u64> {
  let text = std::str::from_utf8(body).map_err(|e| {
    IxAwsError::CostExplorerDecode(format!("response not valid UTF-8: {e}"))
  })?;
  let trimmed = text.trim();
  if !trimmed.starts_with('{') || !trimmed.ends_with('}') {
    return Err(IxAwsError::CostExplorerDecode(
      "expected AWS CostExplorer response object".into(),
    ));
  }

  let mut total_cents: u128 = 0;
  let mut found_any = false;
  let mut search_from = 0usize;

  while let Some(rel) = trimmed[search_from..].find("\"Amount\"") {
    let key_end = search_from + rel + "\"Amount\"".len();
    let rest = &trimmed[key_end..];
    let after_colon = rest
      .trim_start()
      .strip_prefix(':')
      .ok_or_else(|| {
        IxAwsError::CostExplorerDecode("malformed Amount field (missing ':')".into())
      })?
      .trim_start();
    let after_quote = after_colon.strip_prefix('"').ok_or_else(|| {
      IxAwsError::CostExplorerDecode("Amount value must be quoted decimal string".into())
    })?;
    let end_quote = after_quote.find('"').ok_or_else(|| {
      IxAwsError::CostExplorerDecode("unterminated Amount string".into())
    })?;
    let amount_str = &after_quote[..end_quote];
    let cents = parse_usd_decimal_to_cents(amount_str)?;
    total_cents = total_cents
      .checked_add(u128::from(cents))
      .ok_or_else(|| IxAwsError::CostExplorerDecode("cost total overflow".into()))?;
    found_any = true;
    search_from = key_end + (rest.len() - after_quote.len()) + end_quote + 1;
  }

  if !found_any {
    return Err(IxAwsError::CostExplorerDecode(
      "no Amount entries found in CostExplorer response".into(),
    ));
  }

  u64::try_from(total_cents)
    .map_err(|_| IxAwsError::CostExplorerDecode("total cents exceeds u64".into()))
}

/// Parse a non-negative USD decimal string (e.g. `"12.345"`, `"0"`, `"100.5"`)
/// into exact integer USD cents (`u64`), rounding half-up on the 3rd decimal digit.
pub fn parse_usd_decimal_to_cents(raw: &str) -> Result<u64> {
  let s = raw.trim();
  if s.is_empty() {
    return Err(IxAwsError::CostExplorerDecode("empty USD decimal".into()));
  }
  if s.starts_with('-') {
    // Credit / negative adjustment clamped at 0 cents only if strictly zero;
    // negative observed spend is rejected fail-closed.
    let mag = s.trim_start_matches('-');
    if mag.chars().all(|c| c == '0' || c == '.') && mag.chars().any(|c| c == '0') {
      return Ok(0);
    }
    return Err(IxAwsError::CostExplorerDecode(format!(
      "negative CostExplorer Amount rejected fail-closed: {s}"
    )));
  }

  let (whole_str, frac_str) = match s.split_once('.') {
    Some((w, f)) => (w, f),
    None => (s, ""),
  };
  if whole_str.is_empty() && frac_str.is_empty() {
    return Err(IxAwsError::CostExplorerDecode(format!("invalid decimal: {s}")));
  }
  if !whole_str.bytes().all(|b| b.is_ascii_digit())
    || !frac_str.bytes().all(|b| b.is_ascii_digit())
  {
    return Err(IxAwsError::CostExplorerDecode(format!(
      "non-digit character in USD decimal: {s}"
    )));
  }

  let whole: u128 = if whole_str.is_empty() {
    0
  } else {
    whole_str.parse::<u128>().map_err(|_| {
      IxAwsError::CostExplorerDecode(format!("whole USD overflow: {s}"))
    })?
  };

  let frac_bytes = frac_str.as_bytes();
  let d1 = u128::from(frac_bytes.first().map_or(0, |b| b - b'0'));
  let d2 = u128::from(frac_bytes.get(1).map_or(0, |b| b - b'0'));
  let d3 = frac_bytes.get(2).map_or(0, |b| b - b'0');
  let round_up = u128::from(d3 >= 5);

  let cents = whole
    .checked_mul(100)
    .and_then(|v| v.checked_add(d1 * 10 + d2 + round_up))
    .ok_or_else(|| IxAwsError::CostExplorerDecode(format!("cents overflow: {s}")))?;
  u64::try_from(cents)
    .map_err(|_| IxAwsError::CostExplorerDecode(format!("cents exceed u64: {s}")))
}

/// Format an outer AWS CostExplorer request payload strictly at the HTTP wire boundary.
#[must_use]
pub fn encode_cost_explorer_request(
  lease_id: &str,
  start_date: &str,
  end_date: &str,
) -> Vec<u8> {
  // Escape strictly valid characters for AWS CostExplorer HTTP query.
  let esc = |s: &str| -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
      match ch {
        '"' => out.push_str("\\\""),
        '\\' => out.push_str("\\\\"),
        '\n' => out.push_str("\\n"),
        '\r' => out.push_str("\\r"),
        '\t' => out.push_str("\\t"),
        c => out.push(c),
      }
    }
    out
  };
  format!(
    "{{\"TimePeriod\":{{\"Start\":\"{}\",\"End\":\"{}\"}},\"Granularity\":\"DAILY\",\"Metrics\":[\"UnblendedCost\"],\"Filter\":{{\"And\":[{{\"Tags\":{{\"Key\":\"ixde:ManagedBy\",\"Values\":[\"ixde\"]}}}},{{\"Tags\":{{\"Key\":\"ixde:LeaseId\",\"Values\":[\"{}\"]}}}}]}}}}",
    esc(start_date),
    esc(end_date),
    esc(lease_id)
  )
  .into_bytes()
}
