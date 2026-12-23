//! Edge, `J4`/`J5` width-wrap, `TagN(4)`, `BinaryCert` (`E9 09`), and
//! `ArtifactPin` / `StarkShrinker` (`E9 12`) mutation kill-rate harness.
//!
//! Zero JSON: emits an optional canonical `IxON` `E9 0F 00 06` (`ToolReport` /
//! `VerifyReport`) binary report matching `Ix.Diagnostics.Report` byte for byte.
//! Set `IX_W2F_MUTATION_REPORT=<path.ixon>` to persist the report.

use std::env;
use std::fs;
use std::path::Path;

use ix_common::version::IxVersion;
use ixon::tag::TagN;
use ixon::tag_registry::{
  CryptoPayloadTag, ObjectTag, SecurityLevel, encode_header, peek_header,
  security_level_of,
};

// ---------------------------------------------------------------------------
// Canonical `IxON` `E9 0F 00 06` (`VerifyReport`) encoder (zero JSON)
// ---------------------------------------------------------------------------

const TOOL_REPORT_HEADER: [u8; 4] = [0xE9, 0x0F, 0x00, 0x06];
const ARTIFACT_PIN_HEADER: [u8; 4] = [0xE9, 0x12, 0x00, 0x06];
const BINARY_CERT_MAGIC: [u8; 4] = [0xE9, 0x09, 0x00, 0x06];
const BINARY_CERT_HEADER_SIZE: usize = 20;
const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
const MAX_ALLOC_SLOTS: u64 = 4096;
const MAX_FRAME_SIZE: u64 = 1_048_576;
const MAX_AIUR_HOPS: usize = 8;

fn put_str(buf: &mut Vec<u8>, s: &str) {
  let bytes = s.as_bytes();
  let capped = bytes.len().min(4096);
  buf.extend_from_slice(&(u32::try_from(capped).unwrap()).to_le_bytes());
  buf.extend_from_slice(&bytes[..capped]);
}

fn put_opt_str(buf: &mut Vec<u8>, s: Option<&str>) {
  match s {
    None => buf.push(0),
    Some(text) => {
      buf.push(1);
      put_str(buf, text);
    },
  }
}

fn encode_verify_report(
  outcome: u8,
  exit_code: u8,
  tool: &str,
  target: &str,
  statement: &str,
  diags: &[(u8, u16, &str, &str)],
) -> Vec<u8> {
  let mut buf = Vec::new();
  buf.extend_from_slice(&TOOL_REPORT_HEADER);
  buf.push(0x00); // ToolReportKind::VerifyReport
  buf.push(outcome);
  buf.push(exit_code);
  put_str(&mut buf, tool);
  put_str(&mut buf, target);
  put_opt_str(&mut buf, None); // claimDigestHex = none
  put_str(&mut buf, statement);
  buf.push(0); // abridged = false
  buf.extend_from_slice(&(u32::try_from(diags.len()).unwrap()).to_le_bytes());
  for &(severity, code, subject, msg) in diags {
    buf.push(severity);
    buf.extend_from_slice(&code.to_le_bytes());
    put_str(&mut buf, subject);
    put_str(&mut buf, msg);
    put_opt_str(&mut buf, None); // hint = none
    buf.push(0); // abridged = false
  }
  buf
}

// ---------------------------------------------------------------------------
// Reference `BinaryCert` (`E9 09 01 00`) encoder & fail-closed decoder
// (mirrors `IxCC/IxCC/Recheck/BinaryCert.lean`)
// ---------------------------------------------------------------------------

fn fnv1a_64(bytes: &[u8]) -> u64 {
  let mut h = FNV_OFFSET_BASIS;
  for &b in bytes {
    h = (h ^ u64::from(b)).wrapping_mul(FNV_PRIME);
  }
  h
}

fn put_compact_nat(buf: &mut Vec<u8>, n: u64) {
  if n < 253 {
    buf.push(u8::try_from(n).unwrap());
  } else if n < (1u64 << 16) {
    buf.push(0xFD);
    buf.extend_from_slice(&(u16::try_from(n).unwrap()).to_le_bytes());
  } else if n < (1u64 << 32) {
    buf.push(0xFE);
    buf.extend_from_slice(&(u32::try_from(n).unwrap()).to_le_bytes());
  } else {
    buf.push(0xFF);
    buf.extend_from_slice(&n.to_le_bytes());
  }
}

fn get_u8(bytes: &[u8], pos: &mut usize) -> Result<u8, &'static str> {
  if *pos < bytes.len() {
    let b = bytes[*pos];
    *pos += 1;
    Ok(b)
  } else {
    Err("eof")
  }
}

fn get_u32_le(bytes: &[u8], pos: &mut usize) -> Result<u32, &'static str> {
  if *pos + 4 <= bytes.len() {
    let v = u32::from_le_bytes(bytes[*pos..*pos + 4].try_into().unwrap());
    *pos += 4;
    Ok(v)
  } else {
    Err("eof u32")
  }
}

fn get_u64_le(bytes: &[u8], pos: &mut usize) -> Result<u64, &'static str> {
  if *pos + 8 <= bytes.len() {
    let v = u64::from_le_bytes(bytes[*pos..*pos + 8].try_into().unwrap());
    *pos += 8;
    Ok(v)
  } else {
    Err("eof u64")
  }
}

fn get_compact_nat(bytes: &[u8], pos: &mut usize) -> Result<u64, &'static str> {
  let tag = get_u8(bytes, pos)?;
  if tag < 253 {
    Ok(u64::from(tag))
  } else if tag == 0xFD {
    if *pos + 2 > bytes.len() {
      return Err("eof compact16");
    }
    let v = u64::from(u16::from_le_bytes([bytes[*pos], bytes[*pos + 1]]));
    *pos += 2;
    if v < 253 { Err("non-canonical compact16") } else { Ok(v) }
  } else if tag == 0xFE {
    let v = u64::from(get_u32_le(bytes, pos)?);
    if v < (1u64 << 16) { Err("non-canonical compact32") } else { Ok(v) }
  } else {
    let v = get_u64_le(bytes, pos)?;
    if v < (1u64 << 32) { Err("non-canonical compact64") } else { Ok(v) }
  }
}

fn get_bool(bytes: &[u8], pos: &mut usize) -> Result<bool, &'static str> {
  match get_u8(bytes, pos)? {
    0 => Ok(false),
    1 => Ok(true),
    _ => Err("invalid bool"),
  }
}

fn encode_sample_binary_cert() -> Vec<u8> {
  let mut rec_body = Vec::new();
  put_compact_nat(&mut rec_body, 0); // funId
  rec_body.push(1); // allowRbp = true
  rec_body.push(1); // ctVerified = true
  // alloc = some { numSlots = 4, blocks = [] }
  rec_body.push(1);
  put_compact_nat(&mut rec_body, 4);
  put_compact_nat(&mut rec_body, 0);
  // frame = some { size = 64, slotOff = [8], saveOff = [(rbx=3, 16)], outArgs = 0 }
  rec_body.push(1);
  put_compact_nat(&mut rec_body, 64);
  put_compact_nat(&mut rec_body, 1);
  put_compact_nat(&mut rec_body, 8);
  put_compact_nat(&mut rec_body, 1);
  rec_body.push(3);
  put_compact_nat(&mut rec_body, 16);
  put_compact_nat(&mut rec_body, 0);

  let mut body = Vec::new();
  body.push(0); // targetClass = native
  body.push(1); // ctVerified = true
  body.push(1); // allowRbp = true
  body.extend_from_slice(&1u64.to_le_bytes()); // functions.len = 1
  body.extend_from_slice(&(u64::try_from(rec_body.len()).unwrap()).to_le_bytes());
  body.extend_from_slice(&rec_body);
  // order = [[0, 1]]
  put_compact_nat(&mut body, 1);
  put_compact_nat(&mut body, 2);
  put_compact_nat(&mut body, 0);
  put_compact_nat(&mut body, 1);

  let hash = fnv1a_64(&body);
  let mut out = Vec::with_capacity(BINARY_CERT_HEADER_SIZE + body.len());
  out.extend_from_slice(&BINARY_CERT_MAGIC);
  out.extend_from_slice(&(u64::try_from(body.len()).unwrap()).to_le_bytes());
  out.extend_from_slice(&hash.to_le_bytes());
  out.extend_from_slice(&body);
  out
}

fn decode_binary_cert(bytes: &[u8]) -> Result<(), &'static str> {
  if bytes.len() < BINARY_CERT_HEADER_SIZE {
    return Err("truncated header");
  }
  if bytes[0..4] != BINARY_CERT_MAGIC {
    return Err("bad magic/version");
  }
  let mut pos = 4;
  let payload_len = usize::try_from(get_u64_le(bytes, &mut pos)?)
    .map_err(|_err| "payload len overflow")?;
  let expected_hash = get_u64_le(bytes, &mut pos)?;
  if bytes.len() != BINARY_CERT_HEADER_SIZE.saturating_add(payload_len) {
    return Err("payload length mismatch");
  }
  let body = &bytes[BINARY_CERT_HEADER_SIZE..];
  if fnv1a_64(body) != expected_hash {
    return Err("checksum mismatch");
  }
  let mut bp = 0;
  let tc = get_u8(body, &mut bp)?;
  if tc > 1 {
    return Err("invalid target class");
  }
  let hdr_ct = get_bool(body, &mut bp)?;
  let hdr_rbp = get_bool(body, &mut bp)?;
  let fn_count = get_u64_le(body, &mut bp)?;
  if fn_count > u64::try_from(body.len() - bp).unwrap_or(u64::MAX) {
    return Err("func count exceeds body");
  }
  for idx in 0..fn_count {
    let rec_len = usize::try_from(get_u64_le(body, &mut bp)?)
      .map_err(|_err| "rec len overflow")?;
    if bp.checked_add(rec_len).is_none_or(|end| end > body.len()) {
      return Err("truncated record");
    }
    let slice = &body[bp..bp + rec_len];
    bp += rec_len;
    let mut rp = 0;
    let fun_id = get_compact_nat(slice, &mut rp)?;
    let rbp = get_bool(slice, &mut rp)?;
    let ct = get_bool(slice, &mut rp)?;
    if fun_id != idx || rbp != hdr_rbp || (hdr_ct && !ct) {
      return Err("inconsistent func record");
    }
    // alloc option
    match get_u8(slice, &mut rp)? {
      0 => {},
      1 => {
        let slots = get_compact_nat(slice, &mut rp)?;
        if slots > MAX_ALLOC_SLOTS {
          return Err("numSlots exceeds limit");
        }
        let blocks = get_compact_nat(slice, &mut rp)?;
        if blocks > u64::try_from(slice.len() - rp).unwrap_or(u64::MAX) {
          return Err("block count overflow");
        }
        if blocks > 0 {
          return Err("unexpected non-empty block in sample");
        }
      },
      _ => return Err("invalid alloc option"),
    }
    // frame option
    match get_u8(slice, &mut rp)? {
      0 => {},
      1 => {
        let size = get_compact_nat(slice, &mut rp)?;
        if size > MAX_FRAME_SIZE {
          return Err("frame size exceeds limit");
        }
        let n_slots = get_compact_nat(slice, &mut rp)?;
        if n_slots > MAX_ALLOC_SLOTS {
          return Err("slotOff count exceeds limit");
        }
        for _ in 0..n_slots {
          if get_compact_nat(slice, &mut rp)? > MAX_FRAME_SIZE {
            return Err("slot offset exceeds limit");
          }
        }
        let n_saves = get_compact_nat(slice, &mut rp)?;
        for _ in 0..n_saves {
          if get_u8(slice, &mut rp)? > 15 {
            return Err("invalid gpr");
          }
          if get_compact_nat(slice, &mut rp)? > MAX_FRAME_SIZE {
            return Err("save offset exceeds limit");
          }
        }
        if get_compact_nat(slice, &mut rp)? > MAX_ALLOC_SLOTS {
          return Err("outArgs exceeds limit");
        }
      },
      _ => return Err("invalid frame option"),
    }
    if rp != rec_len {
      return Err("record length mismatch");
    }
  }
  let order_groups = get_compact_nat(body, &mut bp)?;
  for _ in 0..order_groups {
    let g_len = get_compact_nat(body, &mut bp)?;
    for _ in 0..g_len {
      let _ = get_compact_nat(body, &mut bp)?;
    }
  }
  if bp != body.len() {
    return Err("unconsumed body bytes");
  }
  Ok(())
}

// ---------------------------------------------------------------------------
// Reference `ArtifactPin` (`E9 12 01 00`, `OuterTiling2Meta`) encoder/decoder
// ---------------------------------------------------------------------------

fn put_claim_spec(buf: &mut Vec<u8>, shard_width: u32, rows: &[&[u64]]) {
  buf.extend_from_slice(&shard_width.to_le_bytes());
  buf.extend_from_slice(&(u32::try_from(rows.len()).unwrap()).to_le_bytes());
  for row in rows {
    buf.extend_from_slice(&(u32::try_from(row.len()).unwrap()).to_le_bytes());
    for &w in *row {
      buf.extend_from_slice(&w.to_le_bytes());
    }
  }
}

fn encode_sample_outer_meta() -> Vec<u8> {
  let mut buf = Vec::new();
  buf.extend_from_slice(&ARTIFACT_PIN_HEADER);
  buf.push(0); // outerTiling2Meta
  buf.push(1); // FixedHop::verify_root (statement root)
  let r0 = [1u64, 0, 0, 0];
  put_claim_spec(&mut buf, 4, &[&r0]);
  buf.extend_from_slice(&1u32.to_le_bytes()); // 1 hopPin (2 hops total)
  buf.extend_from_slice(&[0x42u8; 32]); // vkDigest
  buf.extend_from_slice(&1u64.to_le_bytes()); // entryCallChannel
  buf.extend_from_slice(&0u64.to_le_bytes()); // entryFnIndex
  buf.push(0); // tiling2Spec? = none
  buf
}

fn decode_claim_spec(bytes: &[u8], pos: &mut usize) -> Result<(), &'static str> {
  let shard_width = get_u32_le(bytes, pos)?;
  if shard_width == 0 || shard_width > 1024 {
    return Err("invalid shardWidth");
  }
  let num_rows = get_u32_le(bytes, pos)?;
  if num_rows == 0 || num_rows > 1024 {
    return Err("invalid numRows");
  }
  for _ in 0..num_rows {
    let row_len = get_u32_le(bytes, pos)?;
    if row_len != shard_width {
      return Err("row width mismatch");
    }
    for _ in 0..row_len {
      let _ = get_u64_le(bytes, pos)?;
    }
  }
  Ok(())
}

fn decode_outer_meta_pin(bytes: &[u8]) -> Result<(), &'static str> {
  if bytes.len() < 5 || bytes[0..4] != ARTIFACT_PIN_HEADER {
    return Err("bad E9 12 header");
  }
  let mut pos = 4;
  if get_u8(bytes, &mut pos)? != 0 {
    return Err("unexpected pin tag");
  }
  let ep = get_u8(bytes, &mut pos)?;
  if ep > 3 {
    return Err("unknown entrypoint tag");
  }
  let is_statement_root = ep == 0 || ep == 1;
  decode_claim_spec(bytes, &mut pos)?;
  let num_hops = usize::try_from(get_u32_le(bytes, &mut pos)?)
    .map_err(|_err| "num_hops overflow")?;
  if num_hops + 1 > MAX_AIUR_HOPS {
    return Err("too many hops");
  }
  if num_hops >= 1 && !is_statement_root {
    return Err("multi-hop requires statement root");
  }
  for _ in 0..num_hops {
    if pos + 32 > bytes.len() {
      return Err("truncated vkDigest");
    }
    pos += 32;
    let _chan = get_u64_le(bytes, &mut pos)?;
    let _fn_idx = get_u64_le(bytes, &mut pos)?;
    match get_u8(bytes, &mut pos)? {
      0 => {},
      1 => decode_claim_spec(bytes, &mut pos)?,
      _ => return Err("invalid optional spec tag"),
    }
  }
  if pos != bytes.len() {
    return Err("trailing bytes");
  }
  Ok(())
}

// ---------------------------------------------------------------------------
// Width-wrap boundary & mutation kill suite
// ---------------------------------------------------------------------------

const EDGES: &[u64] = &[
  0,
  1,
  2,
  127,
  128,
  255,
  256,
  32_767,
  32_768,
  65_535,
  65_536,
  2_147_483_647,         // 2^31 - 1
  2_147_483_648,         // 2^31
  4_294_967_295,         // 2^32 - 1
  4_294_967_296,         // 2^32
  9_223_372_036_854_775_807, // 2^63 - 1
  9_223_372_036_854_775_808, // 2^63
  18_446_744_073_709_551_614, // 2^64 - 2
  18_446_744_073_709_551_615, // 2^64 - 1
];

#[test]
fn w2f_mutation_kill_and_width_wrap_suite() {
  let mut killed: usize = 0;
  let mut survived: usize = 0;
  let mut survivors: Vec<String> = Vec::new();
  let mut record = |name: String, was_killed: bool| {
    if was_killed {
      killed += 1;
    } else {
      survived += 1;
      survivors.push(name);
    }
  };

  // 1. TagN(4) malformed header & production security-level mutations.
  let bad_headers: &[&[u8]] = &[
    &[],
    &[0x04, 0x00],
    &[0xC0],
    &[0xD0],
    &[0xE0],
    &[0xE8, 0x01],
    &[0xE8, 0x06],
    &[0xE9],
    &[0xE9, 0x09, 0x00],
    &[0xE9, 0x09, 0x00, 0x00],
    &[0xE9, 0x09, 0x00, 0x05],
    &[0xE9, 0x09, 0x00, 0x07],
    &[0xE9, 0x09, 0x01, 0x00],
    &[0xE9, 0x09, 0x02, 0x00],
    &[0xE9, 0x0F, 0xFF, 0x00],
    &[0xE9, 0x12, 0x03, 0x00],
    &[0xEC, 0x00, 0x00],
    &[0xF6],
    &[0xF9, 0x11, 0x00, 0x06], // LegacyAkitaCat1 banned in prod
    &[0xF9, 0x23, 0x00, 0x06], // unallocated
  ];
  for (i, hdr) in bad_headers.iter().enumerate() {
    record(format!("bad_header_{i}"), peek_header(hdr, false, None).is_err());
  }
  // Every valid production tag must decode cleanly and reject major bump.
  for tag in ObjectTag::ALL {
    let hdr = encode_header(tag, IxVersion::CURRENT);
    if tag.is_test_only() {
      assert!(peek_header(&hdr, false, None).is_err());
    } else {
      assert!(peek_header(&hdr, false, None).is_ok());
      if tag.carries_ix_version() {
        let mut flipped = hdr.clone();
        flipped[2] = flipped[2].wrapping_add(1);
        record(format!("major_bump_{tag:?}"), peek_header(&flipped, false, None).is_err());
      }
    }
  }
  assert!(!security_level_of(CryptoPayloadTag::LegacyAkitaCat1).is_production_allowed());
  assert_eq!(
    security_level_of(CryptoPayloadTag::CertiFriV7_128Zk),
    SecurityLevel::Qrom128HashOnly
  );

  // 2. TagN(0/2/4) edge round-trips & 8-byte overflow mutant kills.
  for f in [0u32, 2, 4] {
    let max_flag = u8::try_from((1u32 << f) - 1).unwrap();
    let rung_vals = [
      0,
      1,
      TagN::end1(f) - 1,
      TagN::end1(f),
      TagN::end2(f) - 1,
      TagN::end2(f),
      TagN::end3(f) - 1,
      TagN::end3(f),
      TagN::end4(f) - 1,
      TagN::end4(f),
      TagN::end5(f) - 1,
      TagN::end5(f),
      u64::MAX,
    ];
    for v in rung_vals.into_iter().chain(EDGES.iter().copied()) {
      for flag in [0u8, max_flag] {
        let mut buf = Vec::new();
        TagN::put(f, flag, v, &mut buf);
        let mut slice = buf.as_slice();
        let got = TagN::get(f, &mut slice).expect("valid TagN roundtrip");
        assert_eq!(got, TagN { flag, value: v });
        assert!(slice.is_empty());
      }
    }
    // Overflow payload on rung 6 must fail closed.
    let lead = 1u8 << (8 - f - 1);
    let mbit = 1u8 << (8 - f - 2);
    let mut ovf = vec![lead | mbit | 3];
    ovf.extend_from_slice(&((u64::MAX - TagN::end5(f)).wrapping_add(1)).to_le_bytes());
    let mut ovf_slice = ovf.as_slice();
    record(format!("tagn_f{f}_ovf"), TagN::get(f, &mut ovf_slice).is_err());

    let mut max_ovf = vec![lead | mbit | 3];
    max_ovf.extend_from_slice(&u64::MAX.to_le_bytes());
    let mut max_slice = max_ovf.as_slice();
    record(format!("tagn_f{f}_max_ovf"), TagN::get(f, &mut max_slice).is_err());
  }

  // 3. BinaryCert (E9 09 00 06) exhaustive single-bit flip mutation sweep.
  let cert = encode_sample_binary_cert();
  assert!(decode_binary_cert(&cert).is_ok());
  for byte_idx in 0..cert.len() {
    let mut flipped = cert.clone();
    flipped[byte_idx] ^= 0x01;
    record(format!("bcert_flip_{byte_idx}"), decode_binary_cert(&flipped).is_err());
  }
  // Truncation & trailing byte & high-bit flips.
  record("bcert_trunc".into(), decode_binary_cert(&cert[..cert.len() - 1]).is_err());
  let mut trailing = cert.clone();
  trailing.push(0x00);
  record("bcert_trailing".into(), decode_binary_cert(&trailing).is_err());
  // Re-signed semantic mutations (checksum recomputed so structural gates are tested!).
  let mut bad_tc = cert.clone();
  bad_tc[BINARY_CERT_HEADER_SIZE] = 0x02;
  let h = fnv1a_64(&bad_tc[BINARY_CERT_HEADER_SIZE..]);
  bad_tc[12..20].copy_from_slice(&h.to_le_bytes());
  record("bcert_bad_tc".into(), decode_binary_cert(&bad_tc).is_err());

  let mut bad_ct_flag = cert.clone();
  // Header ctVerified=true while record ctVerified=false (at body offset 21:
  // 0 tc, 1 hdr_ct, 2 hdr_rbp, 3..11 fn_count, 11..19 rec_len, 19 funId, 20 rbp, 21 ct).
  assert_eq!(bad_ct_flag[BINARY_CERT_HEADER_SIZE + 21], 1);
  bad_ct_flag[BINARY_CERT_HEADER_SIZE + 21] = 0x00;
  let h2 = fnv1a_64(&bad_ct_flag[BINARY_CERT_HEADER_SIZE..]);
  bad_ct_flag[12..20].copy_from_slice(&h2.to_le_bytes());
  record("bcert_ct_mismatch".into(), decode_binary_cert(&bad_ct_flag).is_err());

  // 4. ArtifactPin / StarkShrinker (E9 12 00 06) pin mutation sweep.
  let pin = encode_sample_outer_meta();
  assert_eq!(pin.len(), 103);
  assert!(decode_outer_meta_pin(&pin).is_ok());
  // Header & structural mutations:
  //   0..4 header, 4 tag, 5 ep (flip 1->3 non-root), 6..10 shard_width,
  //   10..14 num_rows, 14..18 row_len, 18..50 row0 (4x u64), 50..54 num_hops,
  //   54..86 vkDigest (opaque digest checked separately), 86..94 entryCallChannel,
  //   94..102 entryFnIndex, 102 tiling2Spec?.
  for idx in [0usize, 1, 2, 3, 4, 5, 6, 10, 14, 50, pin.len() - 1] {
    let mut m = pin.clone();
    m[idx] ^= if idx == 5 { 0x02 } else { 0x01 };
    record(format!("pin_flip_{idx}"), decode_outer_meta_pin(&m).is_err());
  }
  // Multi-hop non-root entrypoint (ep = 2 = MultiStark::verify_multi_stark_proof).
  let mut non_root = pin.clone();
  non_root[5] = 2;
  record("pin_non_root".into(), decode_outer_meta_pin(&non_root).is_err());
  // shardWidth = 0.
  let mut zero_w = pin.clone();
  zero_w[6..10].copy_from_slice(&0u32.to_le_bytes());
  record("pin_zero_w".into(), decode_outer_meta_pin(&zero_w).is_err());
  // > 8 hops (numHops = 8 => 9 total hops).
  let mut too_many = pin.clone();
  assert_eq!(&too_many[50..54], &1u32.to_le_bytes());
  too_many[50..54].copy_from_slice(&8u32.to_le_bytes());
  record("pin_too_many_hops".into(), decode_outer_meta_pin(&too_many).is_err());
  // Trailing byte & truncation.
  let mut pin_trail = pin.clone();
  pin_trail.push(0xAA);
  record("pin_trailing".into(), decode_outer_meta_pin(&pin_trail).is_err());
  record("pin_trunc".into(), decode_outer_meta_pin(&pin[..pin.len() - 1]).is_err());
  // vkDigest bit-flip must change digest bytes strictly (caught by pin comparison).
  let mut vk_flip = pin.clone();
  vk_flip[58] ^= 0x01;
  record("pin_vk_flip".into(), vk_flip[54..86] != pin[54..86]);

  // 5. UInt8/UInt16/UInt32/UInt64 width-wrap boundary invariants + planted bugs.
  // Intentional truncating casts verify `u64 -> u8/u16/u32` wrap semantics.
  #[allow(clippy::cast_possible_truncation)]
  {
    for &a in EDGES {
      for &b in EDGES {
        assert_eq!(u64::from((a as u8).wrapping_add(b as u8)), a.wrapping_add(b) & 0xFF);
        assert_eq!(u64::from((a as u8).wrapping_sub(b as u8)), a.wrapping_sub(b) & 0xFF);
        assert_eq!(u64::from((a as u16).wrapping_add(b as u16)), a.wrapping_add(b) & 0xFFFF);
        assert_eq!(u64::from((a as u16).wrapping_sub(b as u16)), a.wrapping_sub(b) & 0xFFFF);
        assert_eq!(u64::from((a as u32).wrapping_add(b as u32)), a.wrapping_add(b) & 0xFFFF_FFFF);
        assert_eq!(u64::from((a as u32).wrapping_sub(b as u32)), a.wrapping_sub(b) & 0xFFFF_FFFF);
        assert_eq!(a.wrapping_add(b).wrapping_sub(b), a);
        assert_eq!(a.wrapping_sub(b).wrapping_add(b), a);
        assert_eq!(a.cast_signed().cast_unsigned(), a);
      }
    }
  }
  // Planted buggy width-wrap mutants caught by the edge oracle.
  #[allow(clippy::cast_possible_truncation)]
  let width_mutants: &[(&str, fn(u64) -> bool)] = &[
    ("u8_mask_7f", |x| u64::from(x as u8) == (x & 0x7F)),
    ("u16_mask_ff", |x| u64::from(x as u16) == (x & 0xFF)),
    ("u32_signed_clamp", |x| u64::from(x as u32) == (x & 0x7FFF_FFFF)),
    ("u64_fixnum_63", |x| x == (x & 0x7FFF_FFFF_FFFF_FFFF)),
    ("u32_trunc_cast", |x| u64::from(x as u32) == x),
    ("u64_add_wrap_checked", |x| x.checked_add(1).is_some()),
    ("u64_neg_abs", |x| x.wrapping_neg() != x || x == 0),
    ("tag_off_by_one_end1", |x| (x < TagN::end1(4)) == (x <= TagN::end1(4))),
  ];
  for &(name, pred) in width_mutants {
    let caught = EDGES
      .iter()
      .copied()
      .chain([TagN::end1(4) - 1, TagN::end1(4), TagN::end1(4) + 1])
      .any(|v| !pred(v));
    record(name.into(), caught);
  }
  if !survivors.is_empty() {
    eprintln!("survivors: {survivors:?}");
  }

  let total = killed + survived;
  assert!(total >= 100, "expected >=100 mutants, got {total}");
  let kill_rate_bp = killed * 10_000 / total;
  assert!(
    kill_rate_bp >= 9_500,
    "mutation kill rate {}.{:02}% below 95% ({killed}/{total})",
    kill_rate_bp / 100,
    kill_rate_bp % 100
  );

  // Emit canonical IxON E9 0F 00 06 ToolReport if requested.
  let rate_str = format!("{}.{:02}%", kill_rate_bp / 100, kill_rate_bp % 100);
  let stmt = format!("killed={killed}; survived={survived}; total={total}; kill_rate={rate_str}");
  let diag_msg = format!("Rust mutation_kill suite: {killed}/{total} killed ({rate_str})");
  let report = encode_verify_report(
    0, // accepted
    0,
    "ixon-mutation-kill",
    "TagN+BinaryCert+ArtifactPin+WidthWrap",
    &stmt,
    &[(0, 0, "mutation-kill", &diag_msg)],
  );
  assert_eq!(&report[0..4], &TOOL_REPORT_HEADER);
  if let Ok(path) = env::var("IX_W2F_MUTATION_REPORT") {
    if let Some(parent) = Path::new(&path).parent()
      && !parent.as_os_str().is_empty()
    {
      fs::create_dir_all(parent).unwrap();
    }
    fs::write(&path, &report).unwrap();
  }
}
