//! Canonical binary `IxON` (`E9 04` / `E9 0F`) wire codecs for `ix catalog`,
//! `ix env merge`, and `rs_catalog_*_ixon` / `rs_merge_anon_ixon` FFI calls.
//!
//! Zero JSON strings cross this boundary. Every message starts with a 4-byte
//! `TagN(4)` header (`[0xE9, 0x04|0x0F, 0x00, 0x06]`), a 1-byte message kind
//! tag, and exact `TagN(0)`-prefixed fields.

use ix_common::address::Address;
use ix_common::version::IxVersion;

use crate::tag::TagN;
use crate::tag_registry::{ObjectTag, encode_header};

/// Mandatory byte-4 `ToolReportKind.catalogReport` discriminator for `E9 0F`
/// responses (`[0xE9, 0x0F, 0x00, 0x06, 0x02, sub_msg, ...]`).
pub const TOOL_REPORT_KIND_CATALOG: u8 = 0x02;

pub const MSG_CATALOG_ASSEMBLE_REQ: u8 = 0x01;
pub const MSG_CATALOG_SUMMARY_RESP: u8 = 0x02;
pub const MSG_CATALOG_VERIFY_RESP: u8 = 0x03;
pub const MSG_MERGE_ANON_REQ: u8 = 0x04;
pub const MSG_MERGE_ANON_RESP: u8 = 0x05;

fn put_str(s: &str, buf: &mut Vec<u8>) {
  let b = s.as_bytes();
  TagN::put(0, 0, b.len() as u64, buf);
  buf.extend_from_slice(b);
}

fn get_str(buf: &mut &[u8]) -> Result<String, String> {
  let len = usize::try_from(TagN::get(0, buf)?.value)
    .map_err(|e| format!("catalog_wire: string length overflow: {e}"))?;
  if buf.len() < len {
    return Err(format!(
      "catalog_wire: EOF reading string of length {len} (have {})",
      buf.len()
    ));
  }
  let (head, rest) = buf.split_at(len);
  *buf = rest;
  String::from_utf8(head.to_vec()).map_err(|e| format!("catalog_wire: invalid UTF-8: {e}"))
}

fn get_u8(buf: &mut &[u8]) -> Result<u8, String> {
  let Some((&b, rest)) = buf.split_first() else {
    return Err("catalog_wire: unexpected EOF".into());
  };
  *buf = rest;
  Ok(b)
}

fn get_bool(buf: &mut &[u8]) -> Result<bool, String> {
  match get_u8(buf)? {
    0 => Ok(false),
    1 => Ok(true),
    v => Err(format!("catalog_wire: invalid bool byte {v}")),
  }
}

fn put_opt_str(opt: &Option<String>, buf: &mut Vec<u8>) {
  match opt {
    None => buf.push(0),
    Some(s) => {
      buf.push(1);
      put_str(s, buf);
    },
  }
}

fn get_opt_str(buf: &mut &[u8]) -> Result<Option<String>, String> {
  match get_u8(buf)? {
    0 => Ok(None),
    1 => Ok(Some(get_str(buf)?)),
    v => Err(format!("catalog_wire: invalid option byte {v}")),
  }
}

fn put_addr32(a: &Address, buf: &mut Vec<u8>) {
  buf.extend_from_slice(a.as_bytes());
}

fn get_addr32(buf: &mut &[u8]) -> Result<Address, String> {
  if buf.len() < 32 {
    return Err("catalog_wire: EOF reading 32-byte address".into());
  }
  let (head, rest) = buf.split_at(32);
  *buf = rest;
  Address::from_slice(head).map_err(|e| format!("catalog_wire: invalid address: {e}"))
}

fn put_opt_addr32(opt: &Option<Address>, buf: &mut Vec<u8>) {
  match opt {
    None => buf.push(0),
    Some(a) => {
      buf.push(1);
      put_addr32(a, buf);
    },
  }
}

fn get_opt_addr32(buf: &mut &[u8]) -> Result<Option<Address>, String> {
  match get_u8(buf)? {
    0 => Ok(None),
    1 => Ok(Some(get_addr32(buf)?)),
    v => Err(format!("catalog_wire: invalid opt addr byte {v}")),
  }
}

fn check_header(
  bytes: &[u8],
  expected_tag: ObjectTag,
  expected_msg: u8,
) -> Result<&[u8], String> {
  let hdr = encode_header(expected_tag, IxVersion::CURRENT);
  if bytes.len() < 5 {
    return Err("catalog_wire: truncated header".into());
  }
  if bytes[..4] != hdr[..] {
    return Err(format!(
      "catalog_wire: bad header {:02x?}, expected {:02x?}",
      &bytes[..4],
      hdr
    ));
  }
  if bytes[4] != expected_msg {
    return Err(format!(
      "catalog_wire: bad message tag {:#04x}, expected {expected_msg:#04x}",
      bytes[4]
    ));
  }
  Ok(&bytes[5..])
}

fn check_tool_report_header(
  bytes: &[u8],
  expected_msg: u8,
) -> Result<&[u8], String> {
  let hdr = encode_header(ObjectTag::ToolReport, IxVersion::CURRENT);
  if bytes.len() < 6 {
    return Err("catalog_wire: truncated E9 0F ToolReport header".into());
  }
  if bytes[..4] != hdr[..] {
    return Err(format!(
      "catalog_wire: bad header {:02x?}, expected {:02x?}",
      &bytes[..4],
      hdr
    ));
  }
  if bytes[4] != TOOL_REPORT_KIND_CATALOG {
    return Err(format!(
      "catalog_wire: expected ToolReportKind::CatalogReport (0x02), got {:#04x}",
      bytes[4]
    ));
  }
  if bytes[5] != expected_msg {
    return Err(format!(
      "catalog_wire: bad catalog report msg {:#04x}, expected {expected_msg:#04x}",
      bytes[5]
    ));
  }
  Ok(&bytes[6..])
}

fn finish(cur: &[u8]) -> Result<(), String> {
  if cur.is_empty() {
    Ok(())
  } else {
    Err(format!("catalog_wire: trailing bytes ({})", cur.len()))
  }
}

/// Request entry for `rs_catalog_assemble_ixon`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemberSpecWire {
  pub path: String,
  pub label: String,
  pub toolchain: String,
  pub source_pin: String,
  pub deps: Vec<u32>,
}

/// Binary `E9 04` request payload for `rs_catalog_assemble_ixon`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatalogAssembleReq {
  pub members: Vec<MemberSpecWire>,
}

impl CatalogAssembleReq {
  pub fn encode(&self) -> Vec<u8> {
    let mut out = encode_header(ObjectTag::IxcCatalog, IxVersion::CURRENT);
    out.push(MSG_CATALOG_ASSEMBLE_REQ);
    TagN::put(0, 0, self.members.len() as u64, &mut out);
    for m in &self.members {
      put_str(&m.path, &mut out);
      put_str(&m.label, &mut out);
      put_str(&m.toolchain, &mut out);
      put_str(&m.source_pin, &mut out);
      TagN::put(0, 0, m.deps.len() as u64, &mut out);
      for &d in &m.deps {
        TagN::put(0, 0, u64::from(d), &mut out);
      }
    }
    out
  }

  pub fn decode(bytes: &[u8]) -> Result<Self, String> {
    let mut cur = check_header(bytes, ObjectTag::IxcCatalog, MSG_CATALOG_ASSEMBLE_REQ)?;
    let n = usize::try_from(TagN::get(0, &mut cur)?.value)
      .map_err(|e| format!("catalog_wire: member count overflow: {e}"))?;
    let mut members = Vec::with_capacity(n.min(cur.len()));
    for _ in 0..n {
      let path = get_str(&mut cur)?;
      let label = get_str(&mut cur)?;
      let toolchain = get_str(&mut cur)?;
      let source_pin = get_str(&mut cur)?;
      let dep_count = usize::try_from(TagN::get(0, &mut cur)?.value)
        .map_err(|e| format!("catalog_wire: dep count overflow: {e}"))?;
      let mut deps = Vec::with_capacity(dep_count.min(cur.len()));
      for _ in 0..dep_count {
        let d = u32::try_from(TagN::get(0, &mut cur)?.value)
          .map_err(|e| format!("catalog_wire: dep index exceeds u32: {e}"))?;
        deps.push(d);
      }
      members.push(MemberSpecWire { path, label, toolchain, source_pin, deps });
    }
    finish(cur)?;
    Ok(Self { members })
  }
}

/// Decoded member metadata returned in [`CatalogSummaryResp`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatalogMemberWire {
  pub env_root: Address,
  pub binding: Address,
  pub const_count: u64,
  pub label: String,
  pub toolchain: String,
  pub source_pin: String,
  pub deps: Vec<u32>,
  pub preimage: Option<Address>,
}

/// Binary `E9 04` response payload for `rs_catalog_assemble_ixon` and `rs_catalog_info_ixon`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatalogSummaryResp {
  pub members_root: Address,
  pub content_root: Address,
  pub manifest_bytes: u64,
  pub is_chunked: bool,
  pub out: Option<String>,
  pub members: Vec<CatalogMemberWire>,
}

impl CatalogSummaryResp {
  pub fn encode(&self) -> Vec<u8> {
    let mut out = encode_header(ObjectTag::IxcCatalog, IxVersion::CURRENT);
    out.push(MSG_CATALOG_SUMMARY_RESP);
    put_addr32(&self.members_root, &mut out);
    put_addr32(&self.content_root, &mut out);
    TagN::put(0, 0, self.manifest_bytes, &mut out);
    out.push(u8::from(self.is_chunked));
    put_opt_str(&self.out, &mut out);
    TagN::put(0, 0, self.members.len() as u64, &mut out);
    for m in &self.members {
      put_addr32(&m.env_root, &mut out);
      put_addr32(&m.binding, &mut out);
      TagN::put(0, 0, m.const_count, &mut out);
      put_str(&m.label, &mut out);
      put_str(&m.toolchain, &mut out);
      put_str(&m.source_pin, &mut out);
      TagN::put(0, 0, m.deps.len() as u64, &mut out);
      for &d in &m.deps {
        TagN::put(0, 0, u64::from(d), &mut out);
      }
      put_opt_addr32(&m.preimage, &mut out);
    }
    out
  }

  pub fn decode(bytes: &[u8]) -> Result<Self, String> {
    let mut cur = check_header(bytes, ObjectTag::IxcCatalog, MSG_CATALOG_SUMMARY_RESP)?;
    let members_root = get_addr32(&mut cur)?;
    let content_root = get_addr32(&mut cur)?;
    let manifest_bytes = TagN::get(0, &mut cur)?.value;
    let is_chunked = get_bool(&mut cur)?;
    let out = get_opt_str(&mut cur)?;
    let count = usize::try_from(TagN::get(0, &mut cur)?.value)
      .map_err(|e| format!("catalog_wire: member count overflow: {e}"))?;
    let mut members = Vec::with_capacity(count.min(cur.len()));
    for _ in 0..count {
      let env_root = get_addr32(&mut cur)?;
      let binding = get_addr32(&mut cur)?;
      let const_count = TagN::get(0, &mut cur)?.value;
      let label = get_str(&mut cur)?;
      let toolchain = get_str(&mut cur)?;
      let source_pin = get_str(&mut cur)?;
      let dep_count = usize::try_from(TagN::get(0, &mut cur)?.value)
        .map_err(|e| format!("catalog_wire: dep count overflow: {e}"))?;
      let mut deps = Vec::with_capacity(dep_count.min(cur.len()));
      for _ in 0..dep_count {
        deps.push(
          u32::try_from(TagN::get(0, &mut cur)?.value)
            .map_err(|e| format!("catalog_wire: dep index exceeds u32: {e}"))?,
        );
      }
      let preimage = get_opt_addr32(&mut cur)?;
      members.push(CatalogMemberWire {
        env_root,
        binding,
        const_count,
        label,
        toolchain,
        source_pin,
        deps,
        preimage,
      });
    }
    finish(cur)?;
    Ok(Self { members_root, content_root, manifest_bytes, is_chunked, out, members })
  }
}

/// Binary `E9 0F` response payload for `rs_catalog_verify_ixon`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatalogVerifyResp {
  pub members_root: Address,
  pub content_root: Address,
  pub members: u64,
  pub union_consts: u64,
  pub deep: bool,
  pub is_chunked: bool,
  pub proof_verified: bool,
}

impl CatalogVerifyResp {
  pub fn encode(&self) -> Vec<u8> {
    let mut out = encode_header(ObjectTag::ToolReport, IxVersion::CURRENT);
    out.push(TOOL_REPORT_KIND_CATALOG);
    out.push(MSG_CATALOG_VERIFY_RESP);
    put_addr32(&self.members_root, &mut out);
    put_addr32(&self.content_root, &mut out);
    TagN::put(0, 0, self.members, &mut out);
    TagN::put(0, 0, self.union_consts, &mut out);
    out.push(u8::from(self.deep));
    out.push(u8::from(self.is_chunked));
    out.push(u8::from(self.proof_verified));
    out
  }

  pub fn decode(bytes: &[u8]) -> Result<Self, String> {
    let mut cur = check_tool_report_header(bytes, MSG_CATALOG_VERIFY_RESP)?;
    let resp = Self {
      members_root: get_addr32(&mut cur)?,
      content_root: get_addr32(&mut cur)?,
      members: TagN::get(0, &mut cur)?.value,
      union_consts: TagN::get(0, &mut cur)?.value,
      deep: get_bool(&mut cur)?,
      is_chunked: get_bool(&mut cur)?,
      proof_verified: get_bool(&mut cur)?,
    };
    finish(cur)?;
    Ok(resp)
  }
}

/// Binary `E9 04` request payload for `rs_merge_anon_ixon`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MergeAnonReq {
  pub pieces: Vec<String>,
}

impl MergeAnonReq {
  pub fn encode(&self) -> Vec<u8> {
    let mut out = encode_header(ObjectTag::IxcCatalog, IxVersion::CURRENT);
    out.push(MSG_MERGE_ANON_REQ);
    TagN::put(0, 0, self.pieces.len() as u64, &mut out);
    for p in &self.pieces {
      put_str(p, &mut out);
    }
    out
  }

  pub fn decode(bytes: &[u8]) -> Result<Self, String> {
    let mut cur = check_header(bytes, ObjectTag::IxcCatalog, MSG_MERGE_ANON_REQ)?;
    let n = usize::try_from(TagN::get(0, &mut cur)?.value)
      .map_err(|e| format!("catalog_wire: pieces count overflow: {e}"))?;
    let mut pieces = Vec::with_capacity(n.min(cur.len()));
    for _ in 0..n {
      pieces.push(get_str(&mut cur)?);
    }
    finish(cur)?;
    Ok(Self { pieces })
  }
}

/// Binary `E9 0F` response payload for `rs_merge_anon_ixon`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MergeAnonResp {
  pub root: Address,
  pub consts: u64,
  pub blobs: u64,
  pub bytes: u64,
  pub out: String,
}

impl MergeAnonResp {
  pub fn encode(&self) -> Vec<u8> {
    let mut out = encode_header(ObjectTag::ToolReport, IxVersion::CURRENT);
    out.push(TOOL_REPORT_KIND_CATALOG);
    out.push(MSG_MERGE_ANON_RESP);
    put_addr32(&self.root, &mut out);
    TagN::put(0, 0, self.consts, &mut out);
    TagN::put(0, 0, self.blobs, &mut out);
    TagN::put(0, 0, self.bytes, &mut out);
    put_str(&self.out, &mut out);
    out
  }

  pub fn decode(bytes: &[u8]) -> Result<Self, String> {
    let mut cur = check_tool_report_header(bytes, MSG_MERGE_ANON_RESP)?;
    let resp = Self {
      root: get_addr32(&mut cur)?,
      consts: TagN::get(0, &mut cur)?.value,
      blobs: TagN::get(0, &mut cur)?.value,
      bytes: TagN::get(0, &mut cur)?.value,
      out: get_str(&mut cur)?,
    };
    finish(cur)?;
    Ok(resp)
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn binary_catalog_wire_roundtrips_and_rejects_trailing() {
    let req = CatalogAssembleReq {
      members: vec![MemberSpecWire {
        path: "a.ixe".into(),
        label: "a".into(),
        toolchain: "v4.37.1".into(),
        source_pin: "pin".into(),
        deps: vec![0, 2],
      }],
    };
    let bytes = req.encode();
    assert_eq!(&bytes[..5], &[0xE9, 0x04, 0x00, 0x06, MSG_CATALOG_ASSEMBLE_REQ]);
    assert_eq!(CatalogAssembleReq::decode(&bytes).unwrap(), req);
    let mut ext = bytes.clone();
    ext.push(0);
    assert!(CatalogAssembleReq::decode(&ext).is_err());

    let sum = CatalogSummaryResp {
      members_root: Address::hash(b"mr"),
      content_root: Address::hash(b"cr"),
      manifest_bytes: 1234,
      is_chunked: false,
      out: Some("out.ixc".into()),
      members: vec![CatalogMemberWire {
        env_root: Address::hash(b"er"),
        binding: Address::hash(b"b"),
        const_count: 500,
        label: "a".into(),
        toolchain: "v4.37.1".into(),
        source_pin: "".into(),
        deps: vec![],
        preimage: None,
      }],
    };
    let sb = sum.encode();
    assert_eq!(CatalogSummaryResp::decode(&sb).unwrap(), sum);

    let ver = CatalogVerifyResp {
      members_root: Address::hash(b"mr"),
      content_root: Address::hash(b"cr"),
      members: 2,
      union_consts: 777,
      deep: true,
      is_chunked: false,
      proof_verified: false,
    };
    let vb = ver.encode();
    assert_eq!(&vb[..6], &[0xE9, 0x0F, 0x00, 0x06, TOOL_REPORT_KIND_CATALOG, MSG_CATALOG_VERIFY_RESP]);
    assert_eq!(CatalogVerifyResp::decode(&vb).unwrap(), ver);
    for bad_kind in [0x00u8, 0x01, 0x03, 0x04, 0x4D, 0x52, 0xFF] {
      let mut bad = vb.clone();
      bad[4] = bad_kind;
      assert!(CatalogVerifyResp::decode(&bad).is_err());
    }

    let mreq = MergeAnonReq { pieces: vec!["x.ixe".into(), "y.ixe".into()] };
    assert_eq!(MergeAnonReq::decode(&mreq.encode()).unwrap(), mreq);

    let mresp = MergeAnonResp {
      root: Address::hash(b"r"),
      consts: 10,
      blobs: 2,
      bytes: 99,
      out: "m.ixe".into(),
    };
    let mb = mresp.encode();
    assert_eq!(&mb[..6], &[0xE9, 0x0F, 0x00, 0x06, TOOL_REPORT_KIND_CATALOG, MSG_MERGE_ANON_RESP]);
    assert_eq!(MergeAnonResp::decode(&mb).unwrap(), mresp);
    for bad_kind in [0x00u8, 0x01, 0x03, 0x04, 0x4D, 0x52, 0xFF] {
      let mut bad = mb.clone();
      bad[4] = bad_kind;
      assert!(MergeAnonResp::decode(&bad).is_err());
    }
  }
}
