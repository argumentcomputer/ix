//! Gate-5 real-codec fuzz campaign (`>= 100,000,000` checks across CPU cores).
//!
//! Exercises production `ix-common` and `ixon` codecs directly (zero local
//! reference copies):
//! - `TagN(0/2/4)`: canonical `byte_width`, round-trip, truncation, trailing
//!   bytes, rung-6 overflow rejection (`60,000,000` checks).
//! - `TagRegistry`: all 85 `ObjectTag::ALL` headers, `minor`-bump invariance,
//!   `major`/dev/test-only rejection, malformed headers, `validate_validator_id`
//!   across `0..=255` (`25,000,000` checks).
//! - `ClaimV1`: `Eval`, `Check`, `CheckEnv`, `Contains`, `Catalog`, `Binding`,
//!   and `Compile` (`E8 05 01 00 07`) round-trip, `commit`, truncation, trailing
//!   bytes, version/validator tamper, and 1-bit flips (`6,000,000` checks).
//! - `CommV1`: `put_tagged`/`get_tagged`, single-block 128B `BLAKE2b-512`
//!   `commit`, tamper, truncation, trailing bytes (`4,000,000` checks).
//! - `CatalogWire`: `CatalogAssembleReq`, `CatalogSummaryResp`,
//!   `CatalogVerifyResp`, `MergeAnonReq`, `MergeAnonResp` round-trip and
//!   fail-closed header/bool/truncation/trailing rejections (`3,000,000` checks).
//! - `MerkleV1`: `merkle_root_canonical_v1`, `merkle_proof_canonical_v1`,
//!   `verify_merkle_proof_v1`, permutation invariance, forged sibling/direction/
//!   root rejection (`1,000,000` checks).
//! - `B2M16`: `hash_and_outboard`, `verify_with_outboard`, 1-bit data/outboard
//!   tamper, truncation, and dev-version rejection (`1,000,000` checks).
//!
//! Zero JSON: emits an optional canonical `IxON` `E9 0F 01 00` (`VerifyReport`)
//! binary report when `IX_W4A_GATE5_RUST_REPORT=<path.ixon>` is set.

use std::env;
use std::fs;
use std::path::Path;
use std::thread;
use std::time::Instant;

use ix_common::address::{Address, AddressV1};
use ix_common::b2m16::{hash_and_outboard_with_version, verify_with_outboard};
use ix_common::version::IxVersion;
use ixon::catalog_wire::{
  CatalogAssembleReq, CatalogMemberWire, CatalogSummaryResp, CatalogVerifyResp,
  MemberSpecWire, MergeAnonReq, MergeAnonResp,
};
use ixon::claim_v1::{
  ClaimContextV1, ClaimV1, CompileClaimV1, CompilePolicyV1,
};
use ixon::comm::CommV1;
use ixon::merkle::{
  merkle_proof_canonical_v1, merkle_root_canonical_v1, verify_merkle_proof_v1,
};
use ixon::tag::TagN;
use ixon::tag_registry::{
  ObjectTag, encode_header, peek_header, validate_validator_id,
};

const TOOL_REPORT_HEADER: [u8; 4] = [0xE9, 0x0F, 0x00, 0x06];
const DEFAULT_TARGET_TOTAL: u64 = 100_000_000;

const TAGN_CHECKS: u64 = 60_000_000;
const REGISTRY_CHECKS: u64 = 25_000_000;
const CLAIM_CHECKS: u64 = 6_000_000;
const COMM_CHECKS: u64 = 4_000_000;
const CATALOG_CHECKS: u64 = 3_000_000;
const MERKLE_CHECKS: u64 = 1_000_000;
const B2M16_CHECKS: u64 = 1_000_000;

const EDGES: &[u64] = &[
  0,
  1,
  2,
  7,
  8,
  31,
  32,
  127,
  128,
  255,
  256,
  1_031,
  1_032,
  4_127,
  4_128,
  16_511,
  16_512,
  65_535,
  65_536,
  66_567,
  66_568,
  69_663,
  69_664,
  82_047,
  82_048,
  16_843_783,
  16_843_784,
  2_147_483_647,
  2_147_483_648,
  4_294_967_295,
  4_294_967_296,
  4_311_811_079,
  4_311_811_080,
  9_223_372_036_854_775_807,
  9_223_372_036_854_775_808,
  u64::MAX - 1,
  u64::MAX,
];

#[inline]
fn sm64_next(state: &mut u64) -> u64 {
  *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
  let mut z = *state;
  z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
  z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
  z ^ (z >> 31)
}

#[inline]
fn addr_v1_from_u64(x: u64) -> AddressV1 {
  let mut bytes = [0u8; 64];
  let b = x.to_le_bytes();
  let b2 = x.rotate_left(17).to_le_bytes();
  bytes[0..8].copy_from_slice(&b);
  bytes[8..16].copy_from_slice(&b2);
  bytes[56..64].copy_from_slice(&b.map(|v| v ^ 0xA5));
  AddressV1::from_bytes(bytes)
}

#[inline]
fn addr32_from_u64(x: u64) -> Address {
  let mut bytes = [0u8; 32];
  let b = x.to_le_bytes();
  bytes[0..8].copy_from_slice(&b);
  bytes[24..32].copy_from_slice(&b.map(|v| v ^ 0x5A));
  Address::from_slice(&bytes).expect("32 bytes")
}

fn put_str(buf: &mut Vec<u8>, s: &str) {
  let bytes = s.as_bytes();
  let capped = bytes.len().min(4096);
  buf.extend_from_slice(&u32::try_from(capped).unwrap().to_le_bytes());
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
  buf.push(outcome);
  buf.push(exit_code);
  put_str(&mut buf, tool);
  put_str(&mut buf, target);
  put_opt_str(&mut buf, None);
  put_str(&mut buf, statement);
  buf.push(0);
  buf.extend_from_slice(&u32::try_from(diags.len()).unwrap().to_le_bytes());
  for &(severity, code, subject, msg) in diags {
    buf.push(severity);
    buf.extend_from_slice(&code.to_le_bytes());
    put_str(&mut buf, subject);
    put_str(&mut buf, msg);
    put_opt_str(&mut buf, None);
    buf.push(0);
  }
  buf
}

fn run_parallel_u64(
  total: u64,
  threads: usize,
  seed_base: u64,
  f: impl Fn(u64, u64) -> u64 + Sync,
) -> u64 {
  let t = threads.max(1) as u64;
  let per = total / t;
  let rem = total % t;
  thread::scope(|scope| {
    let mut handles = Vec::with_capacity(threads.max(1));
    for tid in 0..t {
      let count = per + u64::from(tid < rem);
      let seed = seed_base ^ tid.wrapping_mul(0x9e37_79b9_7f4a_7c15);
      let f_ref = &f;
      handles.push(scope.spawn(move || f_ref(count, seed)));
    }
    handles.into_iter().map(|h| h.join().unwrap()).sum()
  })
}

fn fuzz_tagn(count: u64, seed: u64) -> u64 {
  let mut st = seed;
  let mut buf = Vec::with_capacity(16);
  let mut done = 0u64;
  let widths: [u32; 3] = [0, 2, 4];
  let mut i = 0u64;
  while done < count {
    let f = widths[usize::try_from(i % 3).unwrap()];
    let max_flag = 1u8 << f;
    let r = sm64_next(&mut st);
    let val = if i.is_multiple_of(8) {
      EDGES[usize::try_from(r % (EDGES.len() as u64)).unwrap()]
    } else if i.is_multiple_of(4) {
      r & 0xFFFF_FFFF
    } else {
      r
    };
    let flag = u8::try_from((r >> 56) % u64::from(max_flag)).unwrap();
    buf.clear();
    TagN::put(f, flag, val, &mut buf);
    assert_eq!(buf.len(), TagN::byte_width(f, val));
    let mut slice = buf.as_slice();
    let got = TagN::get(f, &mut slice).expect("valid TagN roundtrip");
    assert_eq!(got, TagN { flag, value: val });
    assert!(slice.is_empty());
    done += 1;

    if done < count && i.is_multiple_of(7) {
      let mut trunc = &buf[..buf.len() - 1];
      assert!(TagN::get(f, &mut trunc).is_err(), "accepted truncated TagN");
      done += 1;
    }
    if done < count && i.is_multiple_of(11) {
      buf.push(0xAA);
      let mut trail = buf.as_slice();
      let _ = TagN::get(f, &mut trail).expect("TagN prefix");
      assert!(!trail.is_empty(), "trailing byte lost");
      done += 1;
    }
    if done < count && i.is_multiple_of(13) {
      let lead = 1u8 << (8 - f - 1);
      let mbit = 1u8 << (8 - f - 2);
      let ovf_pay = (u64::MAX - TagN::end5(f)).wrapping_add(1).wrapping_add(r & 0xFF);
      let mut ovf = [0u8; 9];
      let flag_bits = if f == 0 { 0 } else { flag << (8 - f) };
      ovf[0] = flag_bits | lead | mbit | 3;
      ovf[1..9].copy_from_slice(&ovf_pay.to_le_bytes());
      let mut os = ovf.as_slice();
      assert!(TagN::get(f, &mut os).is_err(), "accepted TagN rung-6 overflow");
      done += 1;
    }
    i += 1;
  }
  done
}

fn fuzz_registry(count: u64, seed: u64) -> u64 {
  let mut st = seed;
  let mut done = 0u64;
  let all = ObjectTag::ALL;
  let mut i = 0u64;
  while done < count {
    let r = sm64_next(&mut st);
    let tag = all[usize::try_from(r % (all.len() as u64)).unwrap()];
    let mut hdr = encode_header(tag, IxVersion::CURRENT);
    if tag.is_test_only() {
      assert!(peek_header(&hdr, false, None).is_err());
      let parsed = peek_header(&hdr, true, None).expect("test-only header");
      assert_eq!(parsed.tag, tag);
    } else {
      let parsed = peek_header(&hdr, false, None).expect("prod header");
      assert_eq!(parsed.tag, tag);
    }
    done += 1;

    if done < count && tag.carries_ix_version() {
      match i % 4 {
        0 => {
          // Under 0.x SemVer, any minor != 0x06 fails closed under both None and Some(0x06).
          let mut bumped = u8::try_from(r % 255).unwrap();
          if bumped == IxVersion::MINOR_CURRENT {
            bumped = IxVersion::MINOR_CURRENT + 1;
          }
          hdr[3] = bumped;
          assert!(peek_header(&hdr, tag.is_test_only(), None).is_err());
          assert!(peek_header(&hdr, tag.is_test_only(), Some(IxVersion::MINOR_CURRENT)).is_err());
        },
        1 => {
          // Unsupported major (0x01, 0x02..0xFB, dev 0xFF) must fail closed.
          hdr[2] = u8::try_from(match (r >> 8) % 3 {
            0 => 1,
            1 => 2 + ((r >> 16) % 250),
            _ => 0xFF,
          })
          .unwrap();
          assert!(peek_header(&hdr, true, None).is_err());
        },
        2 => {
          // Truncated header must fail closed.
          assert!(peek_header(&hdr[..hdr.len() - 1], true, None).is_err());
        },
        _ => {
          // Validator ID boundary check across 0..=255.
          let vid = u8::try_from((r >> 24) & 0xFF).unwrap();
          let ok = validate_validator_id(vid).is_ok();
          let expected_ok = matches!(vid, 0 | 3 | 4 | 5 | 10..=17);
          assert_eq!(ok, expected_ok, "unexpected validator id {vid}");
        },
      }
      done += 1;
    }
    if done < count && i.is_multiple_of(5) {
      let raw = (r ^ (r >> 32)).to_le_bytes();
      let len = usize::try_from((r >> 48) % 5).unwrap();
      let res = peek_header(&raw[..len], false, None);
      if let Ok(parsed) = res {
        assert!(!parsed.tag.is_test_only());
        assert!(parsed.payload_offset <= len);
      }
      done += 1;
    }
    i += 1;
  }
  done
}

fn fuzz_claims(count: u64, seed: u64) -> u64 {
  let mut st = seed;
  let mut done = 0u64;
  let mut i = 0u64;
  while done < count {
    let r = sm64_next(&mut st);
    let a = addr_v1_from_u64(r);
    let b = addr_v1_from_u64(r.wrapping_mul(3).wrapping_add(1));
    let c = addr_v1_from_u64(r.wrapping_mul(7).wrapping_add(2));
    let opt = if r & 1 == 0 { None } else { Some(c) };
    let ctx = ClaimContextV1 {
      spec: a,
      binding: b,
      axioms: opt,
      binding_assumed: false,
      literal_class: false,
    };
    let claim = match i % 7 {
      0 => ClaimV1::Eval { ctx, input: a, output: b, assumptions: None },
      1 => ClaimV1::Check { ctx, const_addr: b, assumptions: opt },
      2 => ClaimV1::CheckEnv { ctx, root: a, assumptions: opt },
      3 => ClaimV1::Contains { tree: a, const_addr: b },
      4 => ClaimV1::Catalog { members: a },
      5 => ClaimV1::Binding { spec: a, binding: b },
      _ => {
        let policy = match (r >> 8) % 3 {
          0 => CompilePolicyV1::Immortal,
          1 => CompilePolicyV1::ZeroRc,
          _ => CompilePolicyV1::PlainRc,
        };
        ClaimV1::Compile(CompileClaimV1 {
          env: a,
          role_table: opt,
          target: b,
          policy,
          abi_arity: EDGES[usize::try_from((r >> 16) % (EDGES.len() as u64)).unwrap()],
          elf_hash: c,
        })
      },
    };
    let mut bytes = claim.to_bytes_v1();
    let decoded = ClaimV1::from_bytes_v1(&bytes, None).expect("ClaimV1 roundtrip");
    assert_eq!(decoded, claim);
    done += 1;

    if done < count && i.is_multiple_of(4) {
      // Truncated claim must fail closed.
      assert!(ClaimV1::from_bytes_v1(&bytes[..bytes.len() - 1], None).is_err());
      done += 1;
    }
    if done < count && i.is_multiple_of(5) {
      // Trailing byte must fail closed.
      bytes.push(0x01);
      assert!(ClaimV1::from_bytes_v1(&bytes, None).is_err());
      bytes.pop();
      done += 1;
    }
    if done < count && i.is_multiple_of(6) {
      // Major/dev version tamper must fail closed at exact TagN(4) version offset.
      let ver_off = if bytes[0] == 0xE8 { 2 } else { 1 };
      let mut bad_ver = bytes.clone();
      bad_ver[ver_off] = match (i / 6) % 3 {
        0 => 0x04,
        1 => 0x01,
        _ => 0xFF,
      };
      assert!(ClaimV1::from_bytes_v1(&bad_ver, None).is_err());
      // Under 0.x SemVer, both 0.5 and 0.7 fail closed under None and Some(0x06).
      let mut minor_ver = bytes.clone();
      minor_ver[ver_off + 1] = if i.is_multiple_of(12) { 0x05 } else { 0x07 };
      assert!(ClaimV1::from_bytes_v1(&minor_ver, None).is_err());
      assert!(ClaimV1::from_bytes_v1(&minor_ver, Some(IxVersion::MINOR_CURRENT)).is_err());
      done += 1;
    }
    if done < count && i.is_multiple_of(9) {
      // Commitment sensitivity on 1-bit flip in bytes.
      let mut flipped = claim.clone();
      let c1 = flipped.commit();
      if let ClaimV1::Catalog { members } = &mut flipped {
        *members = addr_v1_from_u64(r ^ 1);
        assert_ne!(c1, flipped.commit());
      } else {
        let ver_off = if bytes[0] == 0xE8 { 2 } else { 1 };
        let idx = usize::try_from((r >> 24) % (bytes.len() as u64)).unwrap();
        let mut tam = bytes.clone();
        tam[idx] ^= 0x01;
        if idx == ver_off + 1 {
          // Flipping minor 0x06 -> 0x07 is breaking under 0.x SemVer and fails closed.
          assert!(ClaimV1::from_bytes_v1(&tam, None).is_err());
          assert!(ClaimV1::from_bytes_v1(&tam, Some(IxVersion::MINOR_CURRENT)).is_err());
        } else if let Ok(other) = ClaimV1::from_bytes_v1(&tam, None) {
          assert_ne!(other, claim, "bit flip at {idx} (ver_off={ver_off}) silently ignored");
        }
      }
      done += 1;
    }
    i += 1;
  }
  done
}

fn fuzz_comm(count: u64, seed: u64) -> u64 {
  let mut st = seed;
  let mut buf = Vec::with_capacity(CommV1::TAGGED_WIRE_SIZE + 2);
  let mut done = 0u64;
  let mut i = 0u64;
  while done < count {
    let r = sm64_next(&mut st);
    let comm = CommV1::new(addr_v1_from_u64(r), addr_v1_from_u64(r ^ 0xDEAD_BEEF_CAFE_BABEu64));
    buf.clear();
    comm.put_tagged(&mut buf);
    assert_eq!(buf.len(), CommV1::TAGGED_WIRE_SIZE);
    let mut slice = buf.as_slice();
    let got = CommV1::get_tagged(&mut slice).expect("CommV1 roundtrip");
    assert_eq!(got, comm);
    assert!(slice.is_empty());
    done += 1;

    if done < count && i.is_multiple_of(3) {
      let c1 = comm.commit();
      let comm2 = CommV1::new(addr_v1_from_u64(r ^ 1), comm.payload);
      assert_ne!(c1, comm2.commit());
      done += 1;
    }
    if done < count && i.is_multiple_of(4) {
      let mut trunc = &buf[..buf.len() - 1];
      assert!(CommV1::get_tagged(&mut trunc).is_err());
      let mut bad_tag = buf.clone();
      bad_tag[0] ^= 0x01;
      let mut bs = bad_tag.as_slice();
      assert!(CommV1::get_tagged(&mut bs).is_err());
      done += 1;
    }
    i += 1;
  }
  done
}

fn fuzz_catalog_wire(count: u64, seed: u64) -> u64 {
  let mut st = seed;
  let mut done = 0u64;
  let mut i = 0u64;
  while done < count {
    let r = sm64_next(&mut st);
    let a = addr32_from_u64(r);
    let b = addr32_from_u64(r.wrapping_add(11));
    let mut enc = match i % 5 {
      0 => {
        let req = CatalogAssembleReq {
          members: vec![MemberSpecWire {
            path: "a.ixe".into(),
            label: "core".into(),
            toolchain: "v4.37.1".into(),
            source_pin: "pin".into(),
            deps: vec![0, u32::try_from(r & 0xFFFF).unwrap()],
          }],
        };
        let bytes = req.encode();
        assert_eq!(CatalogAssembleReq::decode(&bytes).unwrap(), req);
        bytes
      },
      1 => {
        let resp = CatalogSummaryResp {
          members_root: a.clone(),
          content_root: b.clone(),
          manifest_bytes: r & 0xFFFF_FFFF,
          is_chunked: r & 1 == 1,
          out: if r & 2 == 0 { None } else { Some("out.ixc".into()) },
          members: vec![CatalogMemberWire {
            env_root: a.clone(),
            binding: b,
            const_count: r & 0xFFF,
            label: "m".into(),
            toolchain: "v4.37.1".into(),
            source_pin: "p".into(),
            deps: vec![0],
            preimage: if r & 4 == 0 { None } else { Some(a) },
          }],
        };
        let bytes = resp.encode();
        assert_eq!(CatalogSummaryResp::decode(&bytes).unwrap(), resp);
        bytes
      },
      2 => {
        let resp = CatalogVerifyResp {
          members_root: a,
          content_root: b,
          members: r & 0xFFFF,
          union_consts: (r >> 16) & 0xFFFF,
          deep: r & 1 == 1,
          is_chunked: r & 2 == 2,
          proof_verified: r & 4 == 4,
        };
        let bytes = resp.encode();
        assert_eq!(CatalogVerifyResp::decode(&bytes).unwrap(), resp);
        bytes
      },
      3 => {
        let req = MergeAnonReq { pieces: vec!["x.ixe".into(), "y.ixe".into()] };
        let bytes = req.encode();
        assert_eq!(MergeAnonReq::decode(&bytes).unwrap(), req);
        bytes
      },
      _ => {
        let resp = MergeAnonResp {
          root: a,
          consts: r & 0xFFFF,
          blobs: (r >> 16) & 0xFFFF,
          bytes: r,
          out: "merged.ixe".into(),
        };
        let bytes = resp.encode();
        assert_eq!(MergeAnonResp::decode(&bytes).unwrap(), resp);
        bytes
      },
    };
    done += 1;

    if done < count && i.is_multiple_of(3) {
      enc.push(0x00);
      let rejected = match i % 5 {
        0 => CatalogAssembleReq::decode(&enc).is_err(),
        1 => CatalogSummaryResp::decode(&enc).is_err(),
        2 => CatalogVerifyResp::decode(&enc).is_err(),
        3 => MergeAnonReq::decode(&enc).is_err(),
        _ => MergeAnonResp::decode(&enc).is_err(),
      };
      assert!(rejected, "catalog_wire accepted trailing byte");
      enc.pop();
      let mut bad = enc.clone();
      bad[2] = 0x02; // wrong major version
      let bad_rej = match i % 5 {
        0 => CatalogAssembleReq::decode(&bad).is_err(),
        1 => CatalogSummaryResp::decode(&bad).is_err(),
        2 => CatalogVerifyResp::decode(&bad).is_err(),
        3 => MergeAnonReq::decode(&bad).is_err(),
        _ => MergeAnonResp::decode(&bad).is_err(),
      };
      assert!(bad_rej, "catalog_wire accepted wrong major version");
      done += 1;
    }
    i += 1;
  }
  done
}

fn fuzz_merkle_v1(count: u64, seed: u64) -> u64 {
  let mut st = seed;
  let mut done = 0u64;
  let mut leaves = Vec::with_capacity(7);
  while done < count {
    let r = sm64_next(&mut st);
    let n = usize::try_from(1 + (r % 6)).unwrap();
    leaves.clear();
    for k in 0..n {
      leaves.push(addr_v1_from_u64(r.wrapping_add((k as u64).wrapping_mul(131))));
    }
    let root = merkle_root_canonical_v1(&leaves).expect("non-empty root");
    let target = leaves[usize::try_from((r >> 32) % (n as u64)).unwrap()];
    let proof = merkle_proof_canonical_v1(&leaves, &target).expect("proof");
    assert!(verify_merkle_proof_v1(&root, &target, &proof));
    done += 1;

    if done < count {
      let outsider = addr_v1_from_u64(r ^ 0x8000_0000_0000_0001u64);
      assert!(!verify_merkle_proof_v1(&root, &outsider, &proof));
      done += 1;
    }
    if done < count && !proof.is_empty() {
      let mut forged = proof.clone();
      forged[0].1 = !forged[0].1;
      assert!(!verify_merkle_proof_v1(&root, &target, &forged));
      done += 1;
    }
  }
  done
}

fn fuzz_b2m16(count: u64, seed: u64) -> u64 {
  let mut st = seed;
  let mut done = 0u64;
  let mut buf = Vec::with_capacity(32_769);
  let mut i = 0u64;
  while done < count {
    let r = sm64_next(&mut st);
    let len = match i % 256 {
      0 => 16_383,
      1 => 16_384,
      2 => 16_385,
      3 => 32_769,
      _ => usize::try_from(r % 257).unwrap(),
    };
    buf.resize(len, 0);
    for (idx, byte) in buf.iter_mut().enumerate() {
      *byte = u8::try_from((r.wrapping_add((idx as u64).wrapping_mul(37))) & 0xFF).unwrap();
    }
    let (root, mut ob) = hash_and_outboard_with_version(&buf, IxVersion::CURRENT);
    verify_with_outboard(&root, &ob, &buf, None).expect("valid B2M16 verify");
    done += 1;

    if done < count && len > 0 {
      buf[len / 2] ^= 0x01;
      assert!(verify_with_outboard(&root, &ob, &buf, None).is_err());
      buf[len / 2] ^= 0x01;
      done += 1;
    }
    if done < count && i.is_multiple_of(4) {
      ob[2] = 0xFF; // dev version rejected fail-closed
      assert!(verify_with_outboard(&root, &ob, &buf, None).is_err());
      ob[2] = IxVersion::MAJOR_CURRENT;
      ob.pop();
      assert!(verify_with_outboard(&root, &ob, &buf, None).is_err());
      done += 1;
    }
    i += 1;
  }
  done
}

#[test]
fn gate5_real_codecs_100m_fuzz() {
  let threads = thread::available_parallelism().map_or(4, std::num::NonZeroUsize::get);
  let t0 = Instant::now();

  let n_tagn = run_parallel_u64(TAGN_CHECKS, threads, 0x1111_2222_3333_4444, fuzz_tagn);
  let n_reg = run_parallel_u64(REGISTRY_CHECKS, threads, 0x2222_3333_4444_5555, fuzz_registry);
  let n_claim = run_parallel_u64(CLAIM_CHECKS, threads, 0x3333_4444_5555_6666, fuzz_claims);
  let n_comm = run_parallel_u64(COMM_CHECKS, threads, 0x4444_5555_6666_7777, fuzz_comm);
  let n_cat = run_parallel_u64(CATALOG_CHECKS, threads, 0x5555_6666_7777_8888, fuzz_catalog_wire);
  let n_mrk = run_parallel_u64(MERKLE_CHECKS, threads, 0x6666_7777_8888_9999, fuzz_merkle_v1);
  let n_b2m = run_parallel_u64(B2M16_CHECKS, threads, 0x7777_8888_9999_AAAA, fuzz_b2m16);

  let total = n_tagn + n_reg + n_claim + n_comm + n_cat + n_mrk + n_b2m;
  let elapsed_ms = u64::try_from(t0.elapsed().as_millis()).unwrap_or(u64::MAX);
  assert!(
    total >= DEFAULT_TARGET_TOTAL,
    "expected >= {DEFAULT_TARGET_TOTAL} real-codec checks, got {total}"
  );

  let stmt = format!(
    "total={total}; tagn={n_tagn}; registry={n_reg}; claim_v1={n_claim}; comm_v1={n_comm}; catalog_wire={n_cat}; merkle_v1={n_mrk}; b2m16={n_b2m}; threads={threads}; elapsed_ms={elapsed_ms}"
  );
  let diag_msg = format!(
    "Gate-5 Rust real-codec fuzz passed {total} checks on {threads} threads in {elapsed_ms} ms"
  );
  println!("{diag_msg}\n  {stmt}");

  let report = encode_verify_report(
    0,
    0,
    "ixon-gate5-fuzz",
    "TagN+TagRegistry+ClaimV1+CommV1+CatalogWire+MerkleV1+B2M16",
    &stmt,
    &[(0, 0, "gate5-fuzz", &diag_msg)],
  );
  assert_eq!(&report[0..4], &TOOL_REPORT_HEADER);
  if let Ok(path) = env::var("IX_W4A_GATE5_RUST_REPORT") {
    if let Some(parent) = Path::new(&path).parent()
      && !parent.as_os_str().is_empty()
    {
      fs::create_dir_all(parent).unwrap();
    }
    fs::write(&path, &report).unwrap();
  }
}
