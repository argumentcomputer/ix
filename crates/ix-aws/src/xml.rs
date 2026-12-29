//! Minimal zero-dependency XML response decoder used strictly at the outer
//! EC2/S3 HTTP adapter boundary. Decodes AWS XML payloads immediately into
//! strongly typed Rust structs.

use crate::error::{IxAwsError, Result};

/// Unescape standard XML character entities.
#[must_use]
pub fn unescape_xml(s: &str) -> String {
  s.replace("&amp;", "&")
    .replace("&lt;", "<")
    .replace("&gt;", ">")
    .replace("&quot;", "\"")
    .replace("&apos;", "'")
}

/// Escape text for XML output (used by the local mock AWS HTTP server).
#[must_use]
pub fn escape_xml(s: &str) -> String {
  s.replace('&', "&amp;")
    .replace('<', "&lt;")
    .replace('>', "&gt;")
    .replace('"', "&quot;")
    .replace('\'', "&apos;")
}

/// Extract the text inside the first occurrence of `<tag>...</tag>` (handles
/// balanced nested tags of the same name).
#[must_use]
pub fn first_tag_body<'a>(xml: &'a str, tag: &str) -> Option<&'a str> {
  all_tag_bodies(xml, tag).into_iter().next()
}

/// Extract decoded text of the first occurrence of `<tag>...</tag>`.
#[must_use]
pub fn first_tag_text(xml: &str, tag: &str) -> Option<String> {
  first_tag_body(xml, tag).map(|s| unescape_xml(s.trim()))
}

/// Extract inner XML slices for every top-level balanced `<tag ...>...</tag>`
/// occurrence in `xml`.
#[must_use]
pub fn all_tag_bodies<'a>(xml: &'a str, tag: &str) -> Vec<&'a str> {
  let mut results = Vec::new();
  let bytes = xml.as_bytes();
  let tag_bytes = tag.as_bytes();
  let mut i = 0usize;

  while i < bytes.len() {
    let Some(rel_open) = xml[i..].find('<') else {
      break;
    };
    let open_start = i + rel_open;
    if !matches_open_tag(bytes, open_start, tag_bytes) {
      i = open_start + 1;
      continue;
    }
    let Some(rel_gt) = xml[open_start..].find('>') else {
      break;
    };
    let open_gt = open_start + rel_gt;
    // Handle self-closing `<tag/>`.
    if open_gt > open_start && bytes[open_gt - 1] == b'/' {
      results.push("");
      i = open_gt + 1;
      continue;
    }
    let content_start = open_gt + 1;
    let mut depth = 1usize;
    let mut cursor = content_start;
    let mut found_end = None;

    while cursor < bytes.len() {
      let Some(next_rel) = xml[cursor..].find('<') else {
        break;
      };
      let pos = cursor + next_rel;
      if matches_close_tag(bytes, pos, tag_bytes) {
        depth -= 1;
        if depth == 0 {
          found_end = Some(pos);
          let close_gt = xml[pos..].find('>').map_or(bytes.len(), |g| pos + g + 1);
          i = close_gt;
          break;
        }
        cursor = pos + 2 + tag_bytes.len();
      } else if matches_open_tag(bytes, pos, tag_bytes) {
        let Some(sub_gt) = xml[pos..].find('>') else {
          break;
        };
        if bytes[pos + sub_gt - 1] != b'/' {
          depth += 1;
        }
        cursor = pos + sub_gt + 1;
      } else {
        cursor = pos + 1;
      }
    }

    if let Some(end) = found_end {
      results.push(&xml[content_start..end]);
    } else {
      break;
    }
  }

  results
}

fn matches_open_tag(bytes: &[u8], pos: usize, tag: &[u8]) -> bool {
  let start = pos + 1;
  if start + tag.len() >= bytes.len() {
    return false;
  }
  if &bytes[start..start + tag.len()] != tag {
    return false;
  }
  let next = bytes[start + tag.len()];
  matches!(next, b'>' | b' ' | b'\t' | b'\n' | b'\r' | b'/')
}

fn matches_close_tag(bytes: &[u8], pos: usize, tag: &[u8]) -> bool {
  if pos + 2 + tag.len() >= bytes.len() {
    return false;
  }
  if bytes[pos] != b'<' || bytes[pos + 1] != b'/' {
    return false;
  }
  if &bytes[pos + 2..pos + 2 + tag.len()] != tag {
    return false;
  }
  let next = bytes[pos + 2 + tag.len()];
  matches!(next, b'>' | b' ' | b'\t' | b'\n' | b'\r')
}

/// Extract an AWS XML `<Error><Code>...</Code><Message>...</Message></Error>`
/// pair (works for both EC2 `<Response><Errors><Error>` and S3 `<Error>`).
#[must_use]
pub fn parse_aws_error_xml(body: &[u8]) -> Option<(String, String)> {
  let xml = std::str::from_utf8(body).ok()?;
  let err_block = first_tag_body(xml, "Error").unwrap_or(xml);
  let code = first_tag_text(err_block, "Code")?;
  let msg = first_tag_text(err_block, "Message").unwrap_or_default();
  Some((code, msg))
}

/// Decode UTF-8 XML bytes fail-closed.
pub fn body_as_xml_str(body: &[u8]) -> Result<&str> {
  std::str::from_utf8(body)
    .map_err(|e| IxAwsError::XmlDecode(format!("AWS XML body is not valid UTF-8: {e}")))
}
