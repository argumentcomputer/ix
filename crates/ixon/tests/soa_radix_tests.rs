use std::sync::Mutex;
use std::time::Instant;

static BENCH_LOCK: Mutex<()> = Mutex::new(());

use ix_common::b2m16;
use ix_common::domain::Digest64;
use ixon::soa_radix::{
  BlobEntryV6, CommEntry192, ConstEntryV6, CostRowV6, FLAG_HAS_NAMES, FOOTER_SIZE,
  IxeContainerV6, IxeV6Reader, NameEntryV6, SEC_NAMES, SoaRadixError, b2m16_root_parallel,
  encode_ixe_v6_parallel, encode_ixe_v6_sorted,
};

/// Pure Rust FIPS 180-4 SHA-256 (avoids touching workspace `Cargo.toml`).
fn sha256(data: &[u8]) -> [u8; 32] {
  const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
  ];
  let mut h: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
  ];
  let bit_len = (data.len() as u64) * 8;
  let mut msg = data.to_vec();
  msg.push(0x80);
  while (msg.len() % 64) != 56 {
    msg.push(0);
  }
  msg.extend_from_slice(&bit_len.to_be_bytes());
  for chunk in msg.chunks_exact(64) {
    let mut w = [0u32; 64];
    for i in 0..16 {
      w[i] = u32::from_be_bytes(chunk[i * 4..(i + 1) * 4].try_into().unwrap());
    }
    for i in 16..64 {
      let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
      let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
      w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
    for i in 0..64 {
      let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
      let ch = (e & f) ^ ((!e) & g);
      let temp1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
      let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
      let maj = (a & b) ^ (a & c) ^ (b & c);
      let temp2 = s0.wrapping_add(maj);
      hh = g;
      g = f;
      f = e;
      e = d.wrapping_add(temp1);
      d = c;
      c = b;
      b = a;
      a = temp1.wrapping_add(temp2);
    }
    h[0] = h[0].wrapping_add(a);
    h[1] = h[1].wrapping_add(b);
    h[2] = h[2].wrapping_add(c);
    h[3] = h[3].wrapping_add(d);
    h[4] = h[4].wrapping_add(e);
    h[5] = h[5].wrapping_add(f);
    h[6] = h[6].wrapping_add(g);
    h[7] = h[7].wrapping_add(hh);
  }
  let mut out = [0u8; 32];
  for (i, word) in h.iter().enumerate() {
    out[i * 4..(i + 1) * 4].copy_from_slice(&word.to_be_bytes());
  }
  out
}

fn hex32(bytes: &[u8; 32]) -> String {
  let mut s = String::with_capacity(64);
  for b in bytes {
    s.push_str(&format!("{b:02x}"));
  }
  s
}

fn synthetic_addr(tag: u8, i: u64) -> Digest64 {
  let mut buf = [0u8; 9];
  buf[0] = tag;
  buf[1..9].copy_from_slice(&i.to_le_bytes());
  b2m16::root(&buf)
}

fn build_synthetic_container(count: usize, seed_xor: u64) -> IxeContainerV6 {
  let mut consts = Vec::with_capacity(count);
  for i in 0..count {
    let idx = (i as u64) ^ seed_xor;
    let payload = idx.to_le_bytes().to_vec();
    consts.push(ConstEntryV6 {
      addr: synthetic_addr(0x10, idx),
      flags: (idx & 0xFFFF) as u32,
      bytes: payload,
      cost: Some(CostRowV6 {
        dag_nodes: (idx & 0xFF) as u32,
        max_nat_limbs: ((idx >> 8) & 0xFF) as u32,
        est_trace_log2: (idx % 20) as u8,
      }),
      hint: if idx % 10 == 0 { Some((idx & 0xFF) as u32) } else { None },
    });
  }
  let blobs = (0..16u64)
    .map(|i| BlobEntryV6 {
      addr: synthetic_addr(0x20, i),
      kind: (i & 3) as u8,
      bytes: vec![i as u8; 16],
    })
    .collect();
  let assumptions = (0..8u64).map(|i| synthetic_addr(0x30, i)).collect();
  let comms = (0..4u64)
    .map(|i| CommEntry192 {
      commit: synthetic_addr(0x40, i),
      secret: synthetic_addr(0x41, i),
      payload: synthetic_addr(0x42, i),
    })
    .collect();
  IxeContainerV6 {
    blobs,
    consts,
    role_binding: Some(vec![0xE8, 0x0C, 0x00, 0x06]),
    assumptions,
    comms,
    circuit_meta: Some(vec![0xE8, 0x10, 0x00, 0x06]),
    names: Vec::new(),
    main_rank: 42,
  }
}

#[test]
fn sha256_matches_fips_180_4_vector() {
  assert_eq!(
    hex32(&sha256(b"abc")),
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  );
}

#[test]
fn b2m16_parallel_root_bit_identical_to_sequential_boundaries() {
  let sizes = [
    0usize, 1, 127, 128, 129, 16_383, 16_384, 16_385, 32_768, 49_152, 65_535, 65_536, 65_537,
    131_072, 262_144, 1_048_576, 1_100_000,
  ];
  for size in sizes {
    let data: Vec<u8> = (0..size)
      .map(|i| u8::try_from((i.wrapping_mul(131).wrapping_add(17)) & 0xFF).unwrap())
      .collect();
    let expected = b2m16::root(&data);
    assert_eq!(b2m16_root_parallel(&data, 1), expected, "1T mismatch at size={size}");
    assert_eq!(b2m16_root_parallel(&data, 16), expected, "16T mismatch at size={size}");
    assert_eq!(b2m16_root_parallel(&data, 64), expected, "64T mismatch at size={size}");
  }
}

#[test]
fn roundtrip_100k_determinism_sha256_and_fast_mmap_lookup() {
  let _bench_guard = BENCH_LOCK.lock().unwrap_or_else(|e| e.into_inner());
  const N: usize = 100_000;
  let c1 = build_synthetic_container(N, 0);
  let mut c16 = build_synthetic_container(N, 0);
  c16.consts.reverse();
  let mut c64 = build_synthetic_container(N, 0);
  c64.consts.sort_by_key(|r| r.addr[31]); // Scrambled order.

  // Warm up thread pools once so timings measure steady-state encode work.
  let _ = encode_ixe_v6_parallel(build_synthetic_container(1024, 0), 16).unwrap();
  let _ = encode_ixe_v6_parallel(build_synthetic_container(1024, 0), 64).unwrap();

  let t1 = Instant::now();
  let b1 = encode_ixe_v6_parallel(c1, 1).expect("encode 1t");
  let d1 = t1.elapsed();

  let t16 = Instant::now();
  let b16 = encode_ixe_v6_parallel(c16, 16).expect("encode 16t");
  let d16 = t16.elapsed();

  let t64 = Instant::now();
  let b64 = encode_ixe_v6_parallel(c64, 64).expect("encode 64t");
  let d64 = t64.elapsed();

  assert_eq!(&b1[..4], &[0xE9, 0x00, 0x00, 0x06]);
  let h1 = sha256(&b1);
  let h16 = sha256(&b16);
  let h64 = sha256(&b64);
  assert_eq!(h1, h16, "1t vs 16t SHA-256 mismatch");
  assert_eq!(h1, h64, "1t vs 64t SHA-256 mismatch");
  // Pin bit-identity against pre-parallelization baseline SHA-256!
  assert_eq!(
    hex32(&h1),
    "d985a42885e6e9714e57bdb75dfe6589d2e9de3f07e97ccb2762cdf24868d2f5",
    "100k SHA-256 drifted from canonical baseline"
  );
  eprintln!(
    ".ixe v6 100k write: 1T={:?}, 16T={:?} ({:.2}x), 64T={:?} ({:.2}x) | SHA-256={} ({} bytes)",
    d1,
    d16,
    d1.as_secs_f64() / d16.as_secs_f64(),
    d64,
    d1.as_secs_f64() / d64.as_secs_f64(),
    hex32(&h1),
    b1.len()
  );

  // Also check `encode_ixe_v6_sorted` produces bit-identical bytes.
  let mut c_sorted = build_synthetic_container(N, 0);
  c_sorted.blobs.sort_by(|a, b| a.addr.cmp(&b.addr));
  c_sorted.consts.sort_by(|a, b| a.addr.cmp(&b.addr));
  c_sorted.assumptions.sort();
  c_sorted.comms.sort_by(|a, b| a.commit.cmp(&b.commit));
  let b_sorted = encode_ixe_v6_sorted(&c_sorted).expect("encode sorted");
  assert_eq!(sha256(&b_sorted), h1, "encode_ixe_v6_sorted SHA-256 mismatch");

  // Write to temp file and benchmark mmap open + 10,000 random radix lookups.
  let tmp_path = std::env::temp_dir().join(format!("ix_soa_radix_100k_{}.ixe", std::process::id()));
  std::fs::write(&tmp_path, &b1).expect("write temp .ixe");

  let t_open = Instant::now();
  let reader = IxeV6Reader::open_mmap(&tmp_path, false).expect("mmap open fast");
  let open_elapsed = t_open.elapsed();
  assert_eq!(reader.const_count(), N);
  assert_eq!(reader.blob_count(), 16);
  assert_eq!(reader.main_rank(), 42);

  let t_lookup = Instant::now();
  let mut x = 0x1234_5678_9abc_def0u64;
  for _ in 0..10_000 {
    x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    let idx = x % (N as u64);
    let addr = synthetic_addr(0x10, idx);
    let view = reader.lookup_const(&addr).expect("lookup hit");
    assert_eq!(view.addr, &addr);
    assert_eq!(view.bytes, &idx.to_le_bytes());
    assert_eq!(view.flags, (idx & 0xFFFF) as u32);
  }
  let lookup_elapsed = t_lookup.elapsed();
  let total_elapsed = open_elapsed + lookup_elapsed;
  eprintln!(
    ".ixe v6 100k mmap open: {:?}, 10k lookups: {:?}, total: {:?}",
    open_elapsed, lookup_elapsed, total_elapsed
  );
  let lookup_budget_ms: u128 = if cfg!(debug_assertions) { 500 } else { 50 };
  assert!(
    open_elapsed.as_millis() < 50,
    "mmap open exceeded 50 ms: {open_elapsed:?}"
  );
  assert!(
    total_elapsed.as_millis() < lookup_budget_ms,
    "mmap open + 10k lookups exceeded {lookup_budget_ms} ms: {total_elapsed:?}"
  );

  // Missing key returns None.
  assert!(reader.lookup_const(&synthetic_addr(0x99, 1)).is_none());

  // Full verified mmap open checks every section B2M16 digest, ascending order,
  // and canonical MerkleV1 stored_root (benchmark 1T vs parallel!).
  let t_ver_1 = Instant::now();
  let verified_1t = IxeV6Reader::open_mmap_parallel(&tmp_path, true, 1).expect("mmap open verified 1t");
  let ver_1t = t_ver_1.elapsed();
  let t_ver_par = Instant::now();
  let verified = IxeV6Reader::open_mmap(&tmp_path, true).expect("mmap open verified par");
  let ver_par = t_ver_par.elapsed();
  eprintln!(
    ".ixe v6 100k mmap verify: 1T={:?}, parallel={:?} ({:.2}x)",
    ver_1t,
    ver_par,
    ver_1t.as_secs_f64() / ver_par.as_secs_f64()
  );
  assert_eq!(verified_1t.stored_root(), reader.stored_root());
  assert_eq!(verified.stored_root(), reader.stored_root());
  assert_eq!(verified.blob_at(0).unwrap().2.len(), 16);

  let _ = std::fs::remove_file(&tmp_path);
}

#[test]
fn parallel_write_500k_determinism_and_scaling() {
  let _bench_guard = BENCH_LOCK.lock().unwrap_or_else(|e| e.into_inner());
  const N: usize = 500_000;
  let base = build_synthetic_container(N, 0);
  let mut c16 = base.clone();
  c16.consts.reverse();
  let mut c64 = base.clone();
  c64.consts.sort_by_key(|r| r.addr[17]);

  // Warm up thread pools so benchmark reflects steady-state parallel throughput.
  let _ = encode_ixe_v6_parallel(build_synthetic_container(1024, 0), 16).unwrap();
  let _ = encode_ixe_v6_parallel(build_synthetic_container(1024, 0), 64).unwrap();

  let t1 = Instant::now();
  let b1 = encode_ixe_v6_parallel(base, 1).expect("encode 500k 1t");
  let d1 = t1.elapsed();

  let t16 = Instant::now();
  let b16 = encode_ixe_v6_parallel(c16, 16).expect("encode 500k 16t");
  let d16 = t16.elapsed();

  let t64 = Instant::now();
  let b64 = encode_ixe_v6_parallel(c64, 64).expect("encode 500k 64t");
  let d64 = t64.elapsed();

  let h1 = sha256(&b1);
  let h16 = sha256(&b16);
  let h64 = sha256(&b64);
  assert_eq!(h1, h16, "500k 1t vs 16t SHA-256 mismatch");
  assert_eq!(h1, h64, "500k 1t vs 64t SHA-256 mismatch");

  let speedup16 = d1.as_secs_f64() / d16.as_secs_f64();
  let speedup64 = d1.as_secs_f64() / d64.as_secs_f64();
  eprintln!(
    ".ixe v6 500k write: 1T={:?}, 16T={:?} ({:.2}x), 64T={:?} ({:.2}x) | SHA-256={} ({} bytes)",
    d1,
    d16,
    speedup16,
    d64,
    speedup64,
    hex32(&h1),
    b1.len()
  );

  // Verify container parses cleanly with full digest + MerkleV1 verification (1T vs parallel).
  let t_ver_1 = Instant::now();
  let r1 = IxeV6Reader::from_bytes_parallel(b64.clone(), true, 1).expect("500k verified open 1t");
  let ver_1t = t_ver_1.elapsed();
  let t_ver_par = Instant::now();
  let reader = IxeV6Reader::from_bytes(b64, true).expect("500k verified open par");
  let ver_par = t_ver_par.elapsed();
  eprintln!(
    ".ixe v6 500k verify: 1T={:?}, parallel={:?} ({:.2}x)",
    ver_1t,
    ver_par,
    ver_1t.as_secs_f64() / ver_par.as_secs_f64()
  );
  assert_eq!(r1.stored_root(), reader.stored_root());
  assert_eq!(reader.const_count(), N);
  assert_eq!(reader.blob_count(), 16);

  // Multi-core execution must improve throughput on multi-core hosts.
  let hw = std::thread::available_parallelism().map(usize::from).unwrap_or(1);
  if hw >= 4 {
    assert!(
      d16 < d1,
      "expected 16T ({d16:?}) to beat 1T ({d1:?}) on {hw}-core host"
    );
  }
}

#[test]
fn rejects_corrupt_headers_footers_keys_and_alignment() {
  let small = build_synthetic_container(16, 0);
  let valid = encode_ixe_v6_parallel(small, 2).unwrap();

  // Bad magic / version.
  for bad_hdr in [[0xE9, 0x00, 0x00, 0x05], [0xE9, 0x01, 0x00, 0x06], [0xFF, 0x00, 0x00, 0x06]] {
    let mut b = valid.clone();
    b[..4].copy_from_slice(&bad_hdr);
    assert!(IxeV6Reader::from_bytes(b, false).is_err());
  }

  // Truncated footer.
  assert!(matches!(
    IxeV6Reader::from_bytes(valid[..valid.len() - 10].to_vec(), false),
    Err(SoaRadixError::FooterTagMirrorMismatch(_))
      | Err(SoaRadixError::FileTooSmall { .. })
      | Err(SoaRadixError::InvalidDirectoryBounds { .. })
      | Err(SoaRadixError::NonZeroFooterReserved(_))
      | Err(SoaRadixError::FlagsMirrorMismatch { .. })
      | Err(SoaRadixError::FooterDigestMismatch)
  ));
  assert!(matches!(
    IxeV6Reader::from_bytes(valid[..32].to_vec(), false),
    Err(SoaRadixError::FileTooSmall { .. })
  ));

  // Unaligned directory offset.
  let f_off = valid.len() - FOOTER_SIZE;
  let mut bad_align = valid.clone();
  let dir_off = u64::from_le_bytes(bad_align[f_off..f_off + 8].try_into().unwrap());
  bad_align[f_off..f_off + 8].copy_from_slice(&(dir_off + 1).to_le_bytes());
  assert!(matches!(
    IxeV6Reader::from_bytes(bad_align, false),
    Err(SoaRadixError::InvalidDirectoryBounds { .. })
  ));

  // Corrupted footer tag mirror.
  let mut bad_mirror = valid.clone();
  bad_mirror[f_off + 59] = 0x05;
  assert!(matches!(
    IxeV6Reader::from_bytes(bad_mirror, false),
    Err(SoaRadixError::FooterTagMirrorMismatch(_))
  ));

  // Corrupted section byte caught by verify_digests = true.
  let mut bad_sec = valid.clone();
  bad_sec[64] ^= 0xFF;
  assert!(matches!(
    IxeV6Reader::from_bytes(bad_sec, true),
    Err(SoaRadixError::SectionDigestMismatch { .. })
  ));

  // Non-zero prefix reserved field.
  let mut bad_res = valid.clone();
  bad_res[8] = 1;
  assert!(matches!(
    IxeV6Reader::from_bytes(bad_res, false),
    Err(SoaRadixError::NonZeroPrefixReserved(1))
  ));

  // Duplicate keys rejected by writer.
  let mut dup = build_synthetic_container(4, 0);
  dup.consts[1].addr = dup.consts[0].addr;
  assert!(matches!(
    encode_ixe_v6_parallel(dup, 1),
    Err(SoaRadixError::DuplicateKey { .. })
  ));

  // Unsorted keys rejected by encode_ixe_v6_sorted.
  let mut unsorted = build_synthetic_container(4, 0);
  unsorted.consts.sort_by(|a, b| b.addr.cmp(&a.addr));
  assert!(matches!(
    encode_ixe_v6_sorted(&unsorted),
    Err(SoaRadixError::UnsortedKeys { .. })
  ));
}

#[test]
fn compact_names_section_roundtrip_and_fail_closed() {
  let mut c = build_synthetic_container(32, 0);
  let mut names = Vec::with_capacity(10_000);
  names.push(NameEntryV6 { parent_rank: 0, kind: 0, payload: Vec::new() });
  for i in 1..10_000u32 {
    let parent_rank = i / 4;
    if i % 7 == 0 {
      names.push(NameEntryV6 {
        parent_rank,
        kind: 2,
        payload: i.to_le_bytes()[..2].to_vec(),
      });
    } else {
      names.push(NameEntryV6 {
        parent_rank,
        kind: 1,
        payload: format!("comp_{i}").into_bytes(),
      });
    }
  }
  c.names = names;

  let b1 = encode_ixe_v6_parallel(c.clone(), 1).expect("encode names 1t");
  let b16 = encode_ixe_v6_parallel(c.clone(), 16).expect("encode names 16t");
  let b64 = encode_ixe_v6_parallel(c.clone(), 64).expect("encode names 64t");
  assert_eq!(b1, b16, "names container 1T vs 16T mismatch");
  assert_eq!(b1, b64, "names container 1T vs 64T mismatch");

  let reader = IxeV6Reader::from_bytes(b1, true).expect("verified read names");
  assert_ne!(reader.flags() & FLAG_HAS_NAMES, 0);
  assert_eq!(reader.name_count(), 10_000);
  let names_entry = reader.entries().iter().find(|e| e.id == SEC_NAMES).expect("SEC_NAMES entry");
  // v4/v5 would spend >= 130 B/name = 1.3 MB for 10k names; compact v6 SoA is < 180 KB (>7x smaller).
  assert!(
    names_entry.len < 200_000,
    "expected compact SEC_NAMES < 200 KB, got {} bytes",
    names_entry.len
  );
  let v0 = reader.name_at(0).expect("anon");
  assert_eq!((v0.rank, v0.parent_rank, v0.kind, v0.payload), (0, 0, 0, &[][..]));
  let v7 = reader.name_at(7).expect("num");
  assert_eq!((v7.rank, v7.parent_rank, v7.kind), (7, 1, 2));
  let v9999 = reader.name_at(9999).expect("last");
  assert_eq!(v9999.payload, b"comp_9999");
  assert!(reader.name_at(10_000).is_none());

  // Reject bad entry 0 (non-anon).
  let mut bad0 = c.clone();
  bad0.names[0].kind = 1;
  assert!(matches!(
    encode_ixe_v6_parallel(bad0, 1),
    Err(SoaRadixError::InvalidNameEntry { index: 0 })
  ));

  // Reject non-topological parent_rank >= i.
  let mut bad_parent = c.clone();
  bad_parent.names[5].parent_rank = 5;
  assert!(matches!(
    encode_ixe_v6_parallel(bad_parent, 1),
    Err(SoaRadixError::InvalidNameEntry { index: 5 })
  ));

  // Reject invalid kind byte.
  let mut bad_kind = c;
  bad_kind.names[3].kind = 3;
  assert!(matches!(
    encode_ixe_v6_parallel(bad_kind, 1),
    Err(SoaRadixError::InvalidNameEntry { index: 3 })
  ));
}
