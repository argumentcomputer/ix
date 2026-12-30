//! Cross-language binary `.ixon` parity, SemVer (`0.x` breaking / `1.x` minor-bump)
//! invariance, fail-closed reject matrix, RFC 7693 `salt`+`key`+`personal` KATs,
//! `B2M16` streaming bounds, and width-wrap mutant tests for `Ix 0.6.0` ("Bourbaki").
//!
//! Zero JSON: all committed fixtures in `Tests/Fixtures/IxonV10/*.ixon` are
//! canonical binary `TagN(4)` `[0xE9, _, 0x00, 0x06]` files verified directly
//! by both Rust (`crates/ixon/tests/v10_parity.rs`) and Lean
//! (`Tests/Ix/V10Parity.lean`).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

use ix_common::b2m16::{
  self, B2m16Error, CHUNK_SIZE, OUTBOARD_HEADER_SIZE, expected_outboard_size,
  hash_and_outboard, hash_and_outboard_with_version, verify_with_outboard,
};
use ix_common::domain::{CERTIFRI_V7_PERSONAL_TAGS, DomainTag, blake2b_checked};
use ix_common::version::{IxVersion, VersionError};
use ixon::tag_registry::{
  CryptoPayloadTag, HeaderError, ObjectTag, SecurityLevel, encode_header,
  peek_header, security_level_of, validate_validator_id,
};

fn fixture_dir() -> PathBuf {
  PathBuf::from(env!("CARGO_MANIFEST_DIR"))
    .join("../../Tests/Fixtures/IxonV10")
}

fn deterministic_bytes(len: usize) -> Vec<u8> {
  (0..len)
    .map(|i| u8::try_from((i.wrapping_mul(131).wrapping_add(17)) & 0xFF).unwrap())
    .collect()
}

fn to_hex(bytes: &[u8]) -> String {
  let mut out = String::with_capacity(bytes.len() * 2);
  for &b in bytes {
    use core::fmt::Write;
    let _ = write!(&mut out, "{b:02x}");
  }
  out
}

fn build_headers_prod_valid() -> Vec<u8> {
  let mut out = encode_header(ObjectTag::ToolReport, IxVersion::CURRENT);
  let prod_tags: Vec<ObjectTag> = ObjectTag::ALL
    .into_iter()
    .filter(|t| !t.is_test_only())
    .collect();
  out.extend_from_slice(&u16::try_from(prod_tags.len()).unwrap().to_le_bytes());
  for tag in prod_tags {
    let hdr = encode_header(tag, IxVersion::CURRENT);
    out.push(u8::try_from(hdr.len()).unwrap());
    out.extend_from_slice(&hdr);
    out.push(u8::from(tag.carries_ix_version()));
    match tag.security_level() {
      Some(lvl) => {
        out.push(1);
        out.push(lvl.code());
      },
      None => {
        out.push(0);
        out.push(0);
      },
    }
  }
  out
}

fn reject_cases() -> Vec<Vec<u8>> {
  vec![
    vec![],
    vec![0x04, 0x00],                   // legacy OBJECT_FORMAT = 4
    vec![0x02, 0x00],                   // core Expr nibble
    vec![0xC0],                         // frozen Muts nibble
    vec![0xD0],                         // frozen ConstantInfo nibble
    vec![0xE0],                         // unallocated E0
    vec![0xE8, 0x01],                   // retired resource claim
    vec![0xE8, 0x06],                   // legacy 0.5 container slot
    vec![0xE9],                         // truncated 2-byte tag
    vec![0xE9, 0x00, 0x00],             // truncated IxVersion
    vec![0xE9, 0x00, 0x00, 0x05],       // previous 0.x minor epoch (0.5)
    vec![0xE9, 0x00, 0x00, 0x07],       // future 0.x minor epoch (0.7)
    vec![0xE9, 0x00, 0x01, 0x00],       // unsupported major 0x01
    vec![0xE9, 0x00, 0x02, 0x00],       // unsupported major 0x02
    vec![0xE9, 0x00, 0x04, 0x00],       // unsupported major 0x04
    vec![0xE9, 0x00, 0xFF, 0x00],       // dev 0xFF.00
    vec![0xE9, 0x08, 0xFF, 0x42],       // dev 0xFF.42
    vec![0xF6],                         // retired resource proof
    vec![0xF9, 0x11, 0x00, 0x06],       // LegacyAkitaCat1 banned in prod
    vec![0xF9, 0x23, 0x00, 0x06],       // unallocated (no SLH-DSA-128s/KZG/Ed25519)
    vec![0xF9, 0x30, 0x00, 0x06],       // unallocated
    vec![0xEC, 0x00, 0x00],             // Rung 3 reserved
  ]
}

fn build_headers_reject() -> Vec<u8> {
  let mut out = encode_header(ObjectTag::ToolReport, IxVersion::CURRENT);
  let cases = reject_cases();
  out.extend_from_slice(&u16::try_from(cases.len()).unwrap().to_le_bytes());
  for c in cases {
    out.push(u8::try_from(c.len()).unwrap());
    out.extend_from_slice(&c);
  }
  out
}

fn kat_cases() -> Vec<(u8, Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>)> {
  let seq_128: Vec<u8> = (0..128u8).collect();
  let seq_129: Vec<u8> = (0..129u8).collect();
  let key32: Vec<u8> = (0..32u8).collect();
  let key64: Vec<u8> = (0..64u8).collect();
  let key16: Vec<u8> = (0xA0..0xB0u8).collect();
  let salt16: Vec<u8> = (0x10..0x20u8).collect();
  vec![
    (64, vec![], vec![], vec![], vec![]),
    (64, vec![], vec![], vec![], b"abc".to_vec()),
    (64, vec![], vec![], vec![], (0..127u8).collect()),
    (64, vec![], vec![], vec![], seq_128),
    (64, vec![], vec![], vec![], seq_129.clone()),
    (64, vec![], vec![], vec![], deterministic_bytes(1024)),
    (64, vec![], vec![], b"ix/b2m/leaf/v1\0\0".to_vec(), b"abc".to_vec()),
    (64, vec![], vec![], b"ix/v6/b2b/leaf\0\0".to_vec(), b"abc".to_vec()),
    (64, vec![], salt16.clone(), vec![], b"abc".to_vec()),
    (64, key32, vec![], vec![], b"abc".to_vec()),
    (64, key16, salt16.clone(), b"ix/aead/mac/v1\0\0".to_vec(), vec![]),
    (64, key64, salt16.clone(), b"ix/aead/kdf/v1\0\0".to_vec(), seq_129),
    (32, vec![], salt16, b"ix/ns/name/v1\0\0\0".to_vec(), b"abc".to_vec()),
  ]
}

fn build_blake2b_kats() -> Vec<u8> {
  let mut out = encode_header(ObjectTag::ToolReport, IxVersion::CURRENT);
  let cases = kat_cases();
  out.extend_from_slice(&u16::try_from(cases.len()).unwrap().to_le_bytes());
  for (out_len, key, salt, personal, msg) in cases {
    let digest = blake2b_checked(out_len as usize, &key, &salt, &personal, &msg)
      .expect("valid KAT params");
    out.push(out_len);
    out.push(u8::try_from(key.len()).unwrap());
    out.push(u8::try_from(salt.len()).unwrap());
    out.push(u8::try_from(personal.len()).unwrap());
    out.extend_from_slice(&u32::try_from(msg.len()).unwrap().to_le_bytes());
    out.extend_from_slice(&key);
    out.extend_from_slice(&salt);
    out.extend_from_slice(&personal);
    out.extend_from_slice(&msg);
    out.extend_from_slice(&digest);
  }
  out
}

fn build_b2m16_vectors() -> Vec<u8> {
  let sizes: &[usize] = &[0, 1, 16_383, 16_384, 16_385, 32_768, 65_536];
  let mut out = encode_header(ObjectTag::ToolReport, IxVersion::CURRENT);
  out.extend_from_slice(&u16::try_from(sizes.len()).unwrap().to_le_bytes());
  for &size in sizes {
    let data = deterministic_bytes(size);
    let (root, ob) = hash_and_outboard(&data);
    out.extend_from_slice(&u32::try_from(size).unwrap().to_le_bytes());
    out.extend_from_slice(&root);
    out.extend_from_slice(&u32::try_from(ob.len()).unwrap().to_le_bytes());
    out.extend_from_slice(&ob);
  }
  out
}

fn build_domains_v1() -> Vec<u8> {
  let mut out = encode_header(ObjectTag::ToolReport, IxVersion::CURRENT);
  out.extend_from_slice(&u16::try_from(DomainTag::ALL.len()).unwrap().to_le_bytes());
  for d in DomainTag::ALL {
    out.extend_from_slice(&d.personal());
  }
  out.extend_from_slice(
    &u16::try_from(CERTIFRI_V7_PERSONAL_TAGS.len()).unwrap().to_le_bytes(),
  );
  for p in CERTIFRI_V7_PERSONAL_TAGS {
    out.extend_from_slice(&p);
  }
  out
}

fn build_outboard_sample_32768() -> Vec<u8> {
  hash_and_outboard(&deterministic_bytes(32_768)).1
}

/// Regenerate fixtures if `IX_REGEN_V10_FIXTURES=1`, otherwise assert exact
/// byte-for-byte parity with the committed `.ixon` files.
fn check_or_write_fixture(name: &str, bytes: &[u8]) {
  let dir = fixture_dir();
  let path = dir.join(name);
  if std::env::var_os("IX_REGEN_V10_FIXTURES").is_some() {
    fs::create_dir_all(&dir).expect("create fixture dir");
    fs::write(&path, bytes).expect("write fixture");
  } else {
    let existing = fs::read(&path)
      .unwrap_or_else(|e| panic!("missing fixture {}: {e}", path.display()));
    assert_eq!(existing, bytes, "fixture drift in {}", path.display());
  }
}

#[test]
fn golden_binary_ixon_fixtures_match() {
  check_or_write_fixture("headers_prod_valid.ixon", &build_headers_prod_valid());
  check_or_write_fixture("headers_reject.ixon", &build_headers_reject());
  check_or_write_fixture("blake2b_kats.ixon", &build_blake2b_kats());
  check_or_write_fixture("b2m16_vectors.ixon", &build_b2m16_vectors());
  check_or_write_fixture("domains_v1.ixon", &build_domains_v1());
  check_or_write_fixture(
    "outboard_sample_32768.ixon",
    &build_outboard_sample_32768(),
  );
}

#[test]
fn rfc7693_kats_and_b2sum_cross_check() {
  let empty = blake2b_checked(64, b"", b"", b"", b"").unwrap();
  assert_eq!(
    to_hex(&empty),
    "786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419\
     d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce"
  );
  let abc = blake2b_checked(64, b"", b"", b"", b"abc").unwrap();
  assert_eq!(
    to_hex(&abc),
    "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d1\
     7d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923"
  );
  let pers_v6 =
    blake2b_checked(64, b"", b"", b"ix/v6/b2b/leaf\0\0", b"abc").unwrap();
  assert_eq!(
    to_hex(&pers_v6),
    "0d50bf189c499b6f7f9469ac5bc319618830a33134efa26b92cc872241aec075\
     83fe640e10f2f79655be74ab02b4f8f1e3e885ac6fe409614eb306228849355e"
  );

  // Cross-check plain 0, 3, 127, 128, 129, 1024, 1 MiB against system `b2sum` if available.
  if Command::new("b2sum").arg("--version").output().is_ok() {
    use std::io::Write;
    use std::process::Stdio;
    for size in [0usize, 3, 127, 128, 129, 1024, 1_048_576] {
      let data = if size == 3 {
        b"abc".to_vec()
      } else {
        deterministic_bytes(size)
      };
      let expected = blake2b_checked(64, b"", b"", b"", &data).unwrap();
      let mut child = Command::new("b2sum")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn b2sum");
      child.stdin.as_mut().unwrap().write_all(&data).unwrap();
      let output = child.wait_with_output().unwrap();
      assert!(output.status.success());
      let stdout = String::from_utf8(output.stdout).unwrap();
      let b2sum_hex = stdout.split_whitespace().next().unwrap();
      assert_eq!(b2sum_hex, to_hex(&expected), "b2sum mismatch for size={size}");
    }
  }
}

#[test]
fn semver_incompatibility_0x_and_minor_bump_1x_invariance() {
  let data = deterministic_bytes(65_536);
  let v05 = IxVersion { major: 0x00, minor: 0x05 };
  let v06 = IxVersion::CURRENT;
  let v07 = IxVersion { major: 0x00, minor: 0x07 };
  let v10 = IxVersion { major: 0x01, minor: 0x00 };
  let v11 = IxVersion { major: 0x01, minor: 0x01 };

  // Root digest and all parent chaining values are bit-identical across versions.
  let (root_06, ob_06) = hash_and_outboard_with_version(&data, v06);
  let (root_05, ob_05) = hash_and_outboard_with_version(&data, v05);
  let (root_07, ob_07) = hash_and_outboard_with_version(&data, v07);
  let (root_10, ob_10) = hash_and_outboard_with_version(&data, v10);
  let (root_11, ob_11) = hash_and_outboard_with_version(&data, v11);

  assert_eq!(root_06, root_05);
  assert_eq!(root_06, root_07);
  assert_eq!(root_06, root_10);
  assert_eq!(root_10, root_11);
  assert_eq!(&ob_06[4..], &ob_07[4..]);
  assert_eq!(&ob_10[4..], &ob_11[4..]);
  assert_eq!(&ob_06[0..4], &[0xE9, 0x08, 0x00, 0x06]);
  assert_eq!(&ob_07[0..4], &[0xE9, 0x08, 0x00, 0x07]);
  assert_eq!(&ob_10[0..4], &[0xE9, 0x08, 0x01, 0x00]);
  assert_eq!(&ob_11[0..4], &[0xE9, 0x08, 0x01, 0x01]);

  // 0.x SemVer: [0x00, 0x06] accepted; [0x00, 0x05], [0x00, 0x07], [0x01, 0x00] rejected.
  verify_with_outboard(&root_06, &ob_06, &data, None).unwrap();
  verify_with_outboard(&root_06, &ob_06, &data, Some(0x06)).unwrap();
  assert!(matches!(
    verify_with_outboard(&root_05, &ob_05, &data, None),
    Err(B2m16Error::Version(VersionError::VersionMismatch { expected, actual }))
      if expected == v06 && actual == v05
  ));
  assert!(matches!(
    verify_with_outboard(&root_05, &ob_05, &data, Some(0x06)),
    Err(B2m16Error::Version(VersionError::VersionMismatch { expected, actual }))
      if expected == v06 && actual == v05
  ));
  assert!(matches!(
    verify_with_outboard(&root_07, &ob_07, &data, None),
    Err(B2m16Error::Version(VersionError::VersionMismatch { expected, actual }))
      if expected == v06 && actual == v07
  ));
  assert!(matches!(
    verify_with_outboard(&root_07, &ob_07, &data, Some(0x06)),
    Err(B2m16Error::Version(VersionError::UnsupportedMinor { actual, max_supported: 0x06 }))
      if actual == v07
  ));
  assert!(matches!(
    verify_with_outboard(&root_10, &ob_10, &data, None),
    Err(B2m16Error::Version(VersionError::UnsupportedMajor(v))) if v == v10
  ));

  // Alpha-stage exact-match compatibility only (post-1.0 rules deferred).
  assert!(IxVersion::is_compatible_semver(v06, v06));
  assert!(!IxVersion::is_compatible_semver(v06, v07));
  assert!(!IxVersion::is_compatible_semver(v05, v06));
  assert!(!IxVersion::is_compatible_semver(v10, v11));
  assert!(!IxVersion::is_compatible_semver(v11, v10));

  // Dev version 0xFF.* rejected fail-closed.
  let (_, ob_dev) =
    hash_and_outboard_with_version(&data, IxVersion { major: 0xFF, minor: 0x00 });
  assert!(matches!(
    verify_with_outboard(&root_06, &ob_dev, &data, None),
    Err(B2m16Error::Version(VersionError::DevVersionRejected(_)))
  ));
}

#[test]
fn tag_registry_roundtrip_and_reject_matrix() {
  assert_eq!(ObjectTag::ALL.len(), 107);
  for tag in ObjectTag::ALL {
    let hdr = encode_header(tag, IxVersion::CURRENT);
    let parsed = peek_header(&hdr, true, None)
      .unwrap_or_else(|e| panic!("failed decoding {tag:?}: {e}"));
    assert_eq!(parsed.tag, tag);
    assert_eq!(parsed.security_level, tag.security_level());
    assert_eq!(
      parsed.payload_offset,
      if tag.carries_ix_version() { 4 } else { tag.wire_bytes().len() }
    );
  }
  assert_eq!(
    ObjectTag::ALL.into_iter().filter(|t| !t.is_test_only()).count(),
    106
  );
  assert_eq!(
    ObjectTag::ALL.into_iter().filter(|t| !t.is_deprecated_migration_only()).count(),
    106
  );
  assert_eq!(
    ObjectTag::ALL.into_iter().filter(|t| t.is_production_allowed()).count(),
    105
  );
  // AccFfi (`E8 11` versioned 4B, `E9 17`) & CertiWHIR (`F9 04`, `F9 05`) parity with Lean TagRegistry.
  assert!(ObjectTag::AccFfiClaim.carries_ix_version());
  assert!(ObjectTag::AccFfiArtifact.carries_ix_version());
  assert_eq!(encode_header(ObjectTag::AccFfiClaim, IxVersion::CURRENT), vec![0xE8, 0x11, 0x00, 0x06]);
  assert_eq!(encode_header(ObjectTag::AccFfiArtifact, IxVersion::CURRENT), vec![0xE9, 0x17, 0x00, 0x06]);
  assert_eq!(encode_header(ObjectTag::CertiWhirV7_128, IxVersion::CURRENT), vec![0xF9, 0x04, 0x00, 0x06]);
  assert_eq!(encode_header(ObjectTag::CertiWhirV7_128Zk, IxVersion::CURRENT), vec![0xF9, 0x05, 0x00, 0x06]);
  assert!(ixon::tag_registry::peek_header_production(&[0xE8, 0x11], None).is_err());
  assert_eq!(
    ixon::tag_registry::peek_header_production(&[0xE8, 0x11, 0x00, 0x06], None).unwrap().tag,
    ObjectTag::AccFfiClaim
  );
  assert_eq!(
    ixon::tag_registry::peek_header_production(&[0xE9, 0x17, 0x00, 0x06], None).unwrap().tag,
    ObjectTag::AccFfiArtifact
  );
  let wh_t = ixon::tag_registry::peek_header_production(&[0xF9, 0x04, 0x00, 0x06], None).unwrap();
  assert_eq!(wh_t.tag, ObjectTag::CertiWhirV7_128);
  assert_eq!(wh_t.security_level, Some(SecurityLevel::Qrom128HashOnly));
  let wh_z = ixon::tag_registry::peek_header_production(&[0xF9, 0x05, 0x00, 0x06], None).unwrap();
  assert_eq!(wh_z.tag, ObjectTag::CertiWhirV7_128Zk);
  assert_eq!(wh_z.security_level, Some(SecurityLevel::Qrom128HashOnly));
  assert!(ObjectTag::RoleTable.is_deprecated_migration_only());
  assert!(!ObjectTag::RoleTable.is_production_allowed());
  assert!(!ObjectTag::RoleTableV6.is_deprecated_migration_only());
  assert!(ObjectTag::RoleTableV6.is_production_allowed());
  assert_eq!(
    peek_header(&[0xE8, 0x03], false, None).unwrap().tag,
    ObjectTag::RoleTable
  );
  assert_eq!(
    ixon::tag_registry::peek_header_production(&[0xE8, 0x03], None),
    Err(HeaderError::DeprecatedMigrationOnlyTag(ObjectTag::RoleTable))
  );
  assert_eq!(
    ixon::tag_registry::peek_header_production(&[0xE8, 0x0C], None).unwrap().tag,
    ObjectTag::RoleTableV6
  );
  for bad in reject_cases() {
    assert!(
      peek_header(&bad, false, None).is_err(),
      "accepted malformed header: {bad:02x?}"
    );
  }
  assert_eq!(
    peek_header(&[0xF9, 0x11, 0x00, 0x06], false, None),
    Err(HeaderError::TestOnlyTagRejected(ObjectTag::LegacyAkitaCat1))
  );
  // P2-1: exact parity with Lean `Ix.TagRegistry.peekHeader` on retired v6 `F8 00 00 06`.
  assert_eq!(
    peek_header(&[0xF8, 0x00, 0x00, 0x06], false, None),
    Err(HeaderError::RetiredTag { b0: 0xF8, b1: Some(0x00) })
  );
  assert_eq!(
    peek_header(&[0xF8, 0x00], false, None).unwrap().tag,
    ObjectTag::CompileProof
  );
  // Check exact security_level_of mapping.
  assert_eq!(
    security_level_of(CryptoPayloadTag::CertiFriV7_128),
    SecurityLevel::Qrom128HashOnly
  );
  assert_eq!(
    security_level_of(CryptoPayloadTag::CertiFriV7_100),
    SecurityLevel::Qrom100HashOnly
  );
  assert_eq!(
    security_level_of(CryptoPayloadTag::CertiFriV7_128Zk),
    SecurityLevel::Qrom128HashOnly
  );
  assert_eq!(
    security_level_of(CryptoPayloadTag::CertiWhirV7_128),
    SecurityLevel::Qrom128HashOnly
  );
  assert_eq!(
    security_level_of(CryptoPayloadTag::CertiWhirV7_128Zk),
    SecurityLevel::Qrom128HashOnly
  );
  assert_eq!(
    security_level_of(CryptoPayloadTag::Hachiko256),
    SecurityLevel::ConjecturedQrom128Lattice
  );
  assert_eq!(
    security_level_of(CryptoPayloadTag::LegacyAkitaCat1),
    SecurityLevel::LegacyAkitaCat1
  );
  // Retired/reserved validator IDs fail closed.
  for id in [1u8, 2, 6, 7, 8, 9, 18, 255] {
    assert!(validate_validator_id(id).is_err(), "accepted validator {id}");
  }
  for id in [0u8, 3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17] {
    assert_eq!(validate_validator_id(id), Ok(id));
  }
  // Verify E4/E5 no longer collide with .ixe (E9 00) and E8 0D..10 / E9 0F..13 exist.
  assert_eq!(peek_header(&[0xE4], false, None).unwrap().tag, ObjectTag::CheckClaim);
  assert_eq!(peek_header(&[0xE5], false, None).unwrap().tag, ObjectTag::CheckEnvClaim);
  assert_eq!(
    peek_header(&[0xE9, 0x00, 0x00, 0x06], false, None).unwrap().tag,
    ObjectTag::IxeEnv
  );
  assert_eq!(
    peek_header(&[0xE8, 0x0D], false, None).unwrap().tag,
    ObjectTag::DynamicLinkStatement
  );
  assert_eq!(
    peek_header(&[0xE8, 0x0E], false, None).unwrap().tag,
    ObjectTag::EvalAssumption
  );
  assert_eq!(
    peek_header(&[0xE8, 0x0F], false, None).unwrap().tag,
    ObjectTag::LinkedCircuitEntry
  );
  assert_eq!(
    peek_header(&[0xE8, 0x10], false, None).unwrap().tag,
    ObjectTag::CircuitMeta
  );
  assert_eq!(
    peek_header(&[0xE9, 0x0F, 0x00, 0x06], false, None).unwrap().tag,
    ObjectTag::ToolReport
  );
  assert_eq!(
    peek_header(&[0xE9, 0x10, 0x00, 0x06], false, None).unwrap().tag,
    ObjectTag::BenchReport
  );
  assert_eq!(
    peek_header(&[0xE9, 0x11, 0x00, 0x06], false, None).unwrap().tag,
    ObjectTag::MigrationManifest
  );
  assert_eq!(
    peek_header(&[0xE9, 0x12, 0x00, 0x06], false, None).unwrap().tag,
    ObjectTag::ArtifactPin
  );
  assert_eq!(
    peek_header(&[0xE9, 0x13, 0x00, 0x06], false, None).unwrap().tag,
    ObjectTag::CompileEquations
  );
  assert_eq!(
    peek_header(&[0xE9, 0x14, 0x00, 0x06], false, None).unwrap().tag,
    ObjectTag::TensorBlob
  );
  assert_eq!(
    peek_header(&[0xE9, 0x15, 0x00, 0x06], false, None).unwrap().tag,
    ObjectTag::IxhBinderHints
  );
  assert_eq!(
    peek_header(&[0xE9, 0x16, 0x00, 0x06], false, None).unwrap().tag,
    ObjectTag::IxsplitPlan
  );
  // IxDE 0.7 + Infra slots E9 18..23 and CertiWHIR v7 F9 04..05.
  for (sub, expected) in [
    (0x18u8, ObjectTag::WikiPageOp),
    (0x19, ObjectTag::IssueOp),
    (0x1A, ObjectTag::ReviewRecord),
    (0x1B, ObjectTag::ConvNode),
    (0x1C, ObjectTag::ImportEnvSnapshot),
    (0x1D, ObjectTag::PreIxon),
    (0x1E, ObjectTag::IxccIncEntry),
    (0x1F, ObjectTag::InfraFleetSpec),
    (0x20, ObjectTag::InfraStorageSpec),
    (0x21, ObjectTag::InfraCostPolicy),
    (0x22, ObjectTag::InfraReceipt),
    (0x23, ObjectTag::InfraWalEntry),
    (0x24, ObjectTag::IxCertWhirAcc),
    (0x25, ObjectTag::IxFfiWhirAcc),
  ] {
    assert_eq!(
      peek_header(&[0xE9, sub, 0x00, 0x06], false, None).unwrap().tag,
      expected
    );
  }
  assert_eq!(
    peek_header(&[0xE9, 0x26, 0x00, 0x06], false, None),
    Err(HeaderError::UnallocatedTag { b0: 0xE9, b1: Some(0x26) })
  );
  assert_eq!(
    peek_header(&[0xF9, 0x04, 0x00, 0x06], false, None).unwrap().tag,
    ObjectTag::CertiWhirV7_128
  );
  assert_eq!(
    peek_header(&[0xF9, 0x05, 0x00, 0x06], false, None).unwrap().tag,
    ObjectTag::CertiWhirV7_128Zk
  );
  assert_eq!(
    peek_header(&[0xF8, 0x00, 0x00, 0x06], false, None),
    Err(HeaderError::RetiredTag { b0: 0xF8, b1: Some(0x00) })
  );
}

#[test]
fn width_wrap_and_truncation_mutants_killed() {
  // 1. B2M16 leaf salt width-wrap mutants: idx_u64_le (full 64-bit, not u32-wrapped),
  //    len_u32_le (exact length, not 0/truncated), is_root_u32_le (0 vs 1).
  let s_base = b2m16::leaf_salt(0, 16_384, false);
  let s_idx_hi = b2m16::leaf_salt(1u64 << 32, 16_384, false);
  assert_ne!(s_base, s_idx_hi, "idx_u64_le must not truncate to u32");
  assert_ne!(
    DomainTag::IxB2mLeaf.hash_bytes_with_salt(&s_base, b"x"),
    DomainTag::IxB2mLeaf.hash_bytes_with_salt(&s_idx_hi, b"x")
  );
  assert_ne!(s_base, b2m16::leaf_salt(0, 16_383, false), "len_u32_le sensitivity");
  assert_ne!(s_base, b2m16::leaf_salt(0, 16_384, true), "is_root_u32_le sensitivity");
  assert_ne!(b2m16::node_salt(false), b2m16::node_salt(true), "node is_root sensitivity");

  // 2. Outboard declared byte_len u64_le mutation (incl. high-32-bit wrap mutant).
  let data = deterministic_bytes(CHUNK_SIZE + 1);
  let (root, mut ob) = hash_and_outboard(&data);
  assert_eq!(ob.len(), expected_outboard_size(data.len() as u64).unwrap());
  ob[4..12].copy_from_slice(&((data.len() as u64) | (1u64 << 32)).to_le_bytes());
  assert!(verify_with_outboard(&root, &ob, &data, None).is_err());

  // 3. Single-chunk N=1 leaf vs 2-chunk node root domain separation.
  let small = deterministic_bytes(16_384);
  let leaf_root = b2m16::hash_leaf(&small, 0, true);
  assert_eq!(leaf_root, b2m16::root(&small));
  assert_ne!(leaf_root, b2m16::hash_leaf(&small, 0, false));
  assert_ne!(leaf_root, b2m16::hash_node(&leaf_root, &leaf_root, true));

  // 4. H-CBPT salt width-wrap check (`split_bit_u16 || skip_len_u16 || flags_u16 || 0u16 || count_u64`).
  let encode_cbr_salt = |split_bit: u16, skip_len: u16, flags: u16, count: u64| -> [u8; 16] {
    let mut s = [0u8; 16];
    s[0..2].copy_from_slice(&split_bit.to_le_bytes());
    s[2..4].copy_from_slice(&skip_len.to_le_bytes());
    s[4..6].copy_from_slice(&flags.to_le_bytes());
    s[8..16].copy_from_slice(&count.to_le_bytes());
    s
  };
  let left = [0x11u8; 64];
  let right = [0x22u8; 64];
  let d0 = DomainTag::IxNsChildBranch.compress_pair_with_salt(&encode_cbr_salt(255, 1, 0, 2), &left, &right);
  let d_split_wrap = DomainTag::IxNsChildBranch.compress_pair_with_salt(&encode_cbr_salt(511, 1, 0, 2), &left, &right);
  let d_count_hi = DomainTag::IxNsChildBranch.compress_pair_with_salt(&encode_cbr_salt(255, 1, 0, 2 | (1u64 << 32)), &left, &right);
  assert_ne!(d0, d_split_wrap, "split_bit_u16 must not truncate to u8");
  assert_ne!(d0, d_count_hi, "count_u64 must not truncate to u32");

  // 5. Outboard header truncation mutant.
  assert!(matches!(
    verify_with_outboard(&root, &ob[..OUTBOARD_HEADER_SIZE - 1], &data, None),
    Err(B2m16Error::OutboardTruncated { .. })
  ));
}

#[test]
fn v1_domains_include_mrk_and_comm_single_block_tags() {
  assert_eq!(DomainTag::ALL.len(), 31);
  assert_eq!(DomainTag::IxMrkLeaf.personal(), *b"ix/mrk/leaf/v1\0\0");
  assert_eq!(DomainTag::IxMrkNode.personal(), *b"ix/mrk/node/v1\0\0");
  assert_eq!(DomainTag::IxComm.personal(), *b"ix/comm/v1\0\0\0\0\0\0");
}

#[test]
fn elab_claim_v1_wire_parity_and_reject_matrix() {
  use ix_common::address::AddressV1;
  use ixon::claim_v1::{ClaimV1, ElabClaimV1, ElabOutputKindV1};

  let a = |s: &[u8]| AddressV1::hash(s);
  let base = ElabClaimV1 {
    kind: ElabOutputKindV1::SingleConst,
    seed_prelude: false,
    source_addr: a(b"ix/elab/v1/kat/src"),
    output_addr: a(b"ix/elab/v1/kat/out"),
    imports_addr: None,
    syntax_addr: None,
    exports_addr: None,
  };
  let base_bytes = ClaimV1::Elab(base.clone()).to_bytes_v1();
  assert_eq!(base_bytes.len(), ElabClaimV1::BASE_WIRE_SIZE);
  assert_eq!(base_bytes.len(), 135);
  assert_eq!(&base_bytes[..7], &[0xE8, 0x0B, 0x00, 0x06, 0x03, 0x03, 0x00]);
  assert_eq!(
    ClaimV1::from_bytes_v1(&base_bytes, None).unwrap(),
    ClaimV1::Elab(base.clone())
  );

  let full = ElabClaimV1 {
    kind: ElabOutputKindV1::IxonEnv,
    seed_prelude: true,
    source_addr: a(b"ix/elab/v1/kat/src"),
    output_addr: a(b"ix/elab/v1/kat/out"),
    imports_addr: Some(a(b"ix/elab/v1/kat/imp")),
    syntax_addr: Some(a(b"ix/elab/v1/kat/stx")),
    exports_addr: Some(a(b"ix/elab/v1/kat/exp")),
  };
  let full_bytes = ClaimV1::Elab(full.clone()).to_bytes_v1();
  assert_eq!(full_bytes.len(), 327);
  assert_eq!(&full_bytes[..7], &[0xE8, 0x0B, 0x00, 0x06, 0x03, 0x02, 0x0F]);
  assert_eq!(
    ClaimV1::from_bytes_v1(&full_bytes, None).unwrap(),
    ClaimV1::Elab(full.clone())
  );

  // Negative tests: bad flags 0x10 (and upper bits), bad kind 4, wrong version [0x01, 0x00],
  // trailing byte, truncated payload, wrong validator byte.
  for bad_flags in [0x10u8, 0x11, 0x20, 0x40, 0x80, 0xFF] {
    let mut bad = base_bytes.clone();
    bad[6] = bad_flags;
    assert!(
      ClaimV1::from_bytes_v1(&bad, None).is_err(),
      "accepted bad flags {bad_flags:#x}"
    );
  }
  let mut bad_kind = base_bytes.clone();
  bad_kind[5] = 4;
  assert!(ClaimV1::from_bytes_v1(&bad_kind, None).is_err());

  let mut bad_ver = base_bytes.clone();
  bad_ver[2] = 0x01;
  bad_ver[3] = 0x00;
  assert!(ClaimV1::from_bytes_v1(&bad_ver, None).is_err());

  let mut bad_val = base_bytes.clone();
  bad_val[4] = 0x04;
  assert!(ClaimV1::from_bytes_v1(&bad_val, None).is_err());

  let mut trailing = base_bytes.clone();
  trailing.push(0x00);
  assert!(ClaimV1::from_bytes_v1(&trailing, None).is_err());

  assert!(ClaimV1::from_bytes_v1(&base_bytes[..134], None).is_err());

  let base_commit = ClaimV1::Elab(base).commit();
  let full_commit = ClaimV1::Elab(full).commit();
  assert_eq!(base_commit, AddressV1::hash(&base_bytes));
  assert_eq!(full_commit, AddressV1::hash(&full_bytes));
  println!("  ElabClaimV1 base commitV1 = {}", to_hex(base_commit.as_bytes()));
  println!("  ElabClaimV1 full commitV1 = {}", to_hex(full_commit.as_bytes()));
}
