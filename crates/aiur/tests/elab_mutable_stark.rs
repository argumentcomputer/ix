//! End-to-end Goldilocks Multi-STARK proving, verification, negative-control
//! tampering checks, and Xeon CPU benchmarking for the Ix 0.7 Provable
//! Elaborator (`VerifyElabV2` + `MetaCore` v2 + `SimpV2` + `MetaIr` +
//! `BLAKE2b-512 B2M16` commitment hashes) compiled through `IxCCAiur.Mutable`
//! (`MutPtr` + `MutSlice` + Perceus/FBIP + offline sorted `<MEM_TRACE:w>` RAM).
//!
//! ## Active STARK Backend Security Profile (`P1-1` — Honest Protocol `v6` Labeling)
//! `MutableStarkBackend` currently targets **Protocol `v6`**
//! (`GoldilocksBlake3V6Config`: `Fp^3` cubic extension + 32-byte `BLAKE3`
//! Merkle commitments/Fiat-Shamir) with `Parameters::DEFAULT`
//! (`log_blowup = 2`, `num_queries = 128`, `query_pow = 20`):
//! - ~142.24-bit finite-`m` Johnson / ~106.78-bit provable unique-decoding /
//!   ~128-bit classical / ~85-bit quantum collision cap (`BLAKE3` 256-bit).
//! - There is NO machine-checked Lean-to-Rust verifier bridge yet for the Rust
//!   `MutableStarkBackend` verifier (`AcceptedMutTrace` is verified in Lean;
//!   `MutableStarkBackend::verify` is Rust).
//! - Full 128-bit Post-Quantum QROM-Q1 (`Fp^5` + `BLAKE2b-512` Protocol `v7`)
//!   awaits Protocol `v7` backend cutover for `MutableStarkBackend`.
//!
//! Note: `BLAKE2b-512 B2M16` is the **content-addressing hash** verified
//! inside `VerifyElabV2` (`ElabClaimV2.commitV2`, `sourceAddr`, `outputAddr`,
//! and `.ixa` provenance pin), NOT the Protocol `v6` STARK PCS hash.

#![cfg(feature = "stark")]

use aiur::{
  artifact::Package,
  bytecode::Type,
  hints::HintChannels,
  trace::stark::{
    MutableStarkBackend, Parameters, Proof, ram::MutableGroupConfig,
  },
};
use multi_stark::{
  p3_field::PrimeCharacteristicRing,
  p3_matrix::Matrix,
  types::Val,
};
use std::{
  collections::HashMap,
  path::{Path, PathBuf},
  sync::Arc,
  time::Instant,
};

/// Maximum logical RAM clock budget supported by the 2×16-bit `<RANGE16>`
/// `<MEM_TRACE:w>` backend (`MAX_CLOCK_EXCLUSIVE = 1 << 32`, matching
/// `IxCCAiur.Mutable.Elab.WitnessIO.maxRustClockTicks`).
const MAX_RUST_CLOCK_EXCLUSIVE: u64 = 1u64 << 32;

// ============================================================================
// Self-contained bit-exact RFC 7693 BLAKE2b-512 + Ix 1.0 B2M16 (P2-3 pin)
// Mirrors `crates/common/src/b2m16.rs` & `Ix/Address/B2M16.lean` bit-for-bit.
// ============================================================================

const B2B_IV: [u64; 8] = [
  0x6a09_e667_f3bc_c908,
  0xbb67_ae85_84ca_a73b,
  0x3c6e_f372_fe94_f82b,
  0xa54f_f53a_5f1d_36f1,
  0x510e_527f_ade6_82d1,
  0x9b05_688c_2b3e_6c1f,
  0x1f83_d9ab_fb41_bd6b,
  0x5be0_cd19_137e_2179,
];

const B2B_SIGMA: [[usize; 16]; 12] = [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
  [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
  [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
  [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
  [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
  [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
  [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
  [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
  [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
];

#[inline]
fn b2b_g(v: &mut [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) {
  v[a] = v[a].wrapping_add(v[b]).wrapping_add(x);
  v[d] = (v[d] ^ v[a]).rotate_right(32);
  v[c] = v[c].wrapping_add(v[d]);
  v[b] = (v[b] ^ v[c]).rotate_right(24);
  v[a] = v[a].wrapping_add(v[b]).wrapping_add(y);
  v[d] = (v[d] ^ v[a]).rotate_right(16);
  v[c] = v[c].wrapping_add(v[d]);
  v[b] = (v[b] ^ v[c]).rotate_right(63);
}

fn b2b_compress(h: &mut [u64; 8], block: &[u8; 128], t: u128, last: bool) {
  let mut m = [0u64; 16];
  for i in 0..16 {
    let off = i * 8;
    m[i] = u64::from_le_bytes([
      block[off],
      block[off + 1],
      block[off + 2],
      block[off + 3],
      block[off + 4],
      block[off + 5],
      block[off + 6],
      block[off + 7],
    ]);
  }
  let mut v = [0u64; 16];
  v[..8].copy_from_slice(h);
  v[8..].copy_from_slice(&B2B_IV);
  #[allow(clippy::cast_possible_truncation)]
  {
    v[12] ^= t as u64;
    v[13] ^= (t >> 64) as u64;
  }
  if last {
    v[14] = !v[14];
  }
  for s in &B2B_SIGMA {
    b2b_g(&mut v, 0, 4, 8, 12, m[s[0]], m[s[1]]);
    b2b_g(&mut v, 1, 5, 9, 13, m[s[2]], m[s[3]]);
    b2b_g(&mut v, 2, 6, 10, 14, m[s[4]], m[s[5]]);
    b2b_g(&mut v, 3, 7, 11, 15, m[s[6]], m[s[7]]);
    b2b_g(&mut v, 0, 5, 10, 15, m[s[8]], m[s[9]]);
    b2b_g(&mut v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
    b2b_g(&mut v, 2, 7, 8, 13, m[s[12]], m[s[13]]);
    b2b_g(&mut v, 3, 4, 9, 14, m[s[14]], m[s[15]]);
  }
  for i in 0..8 {
    h[i] ^= v[i] ^ v[i + 8];
  }
}

fn blake2b_512_salt_personal(
  salt: &[u8; 16],
  personal: &[u8; 16],
  input: &[u8],
) -> [u8; 64] {
  let mut p = [0u8; 64];
  p[0] = 64; // digest length
  p[2] = 1; // fanout
  p[3] = 1; // depth
  p[32..48].copy_from_slice(salt);
  p[48..64].copy_from_slice(personal);
  let mut h = B2B_IV;
  for i in 0..8 {
    let off = i * 8;
    let pw = u64::from_le_bytes([
      p[off],
      p[off + 1],
      p[off + 2],
      p[off + 3],
      p[off + 4],
      p[off + 5],
      p[off + 6],
      p[off + 7],
    ]);
    h[i] ^= pw;
  }
  let mut offset = 0usize;
  let mut t: u128 = 0;
  if input.is_empty() {
    b2b_compress(&mut h, &[0u8; 128], 0, true);
  } else {
    while input.len() - offset > 128 {
      let mut blk = [0u8; 128];
      blk.copy_from_slice(&input[offset..offset + 128]);
      offset += 128;
      t += 128;
      b2b_compress(&mut h, &blk, t, false);
    }
    let rem = input.len() - offset;
    let mut blk = [0u8; 128];
    blk[..rem].copy_from_slice(&input[offset..]);
    t += rem as u128;
    b2b_compress(&mut h, &blk, t, true);
  }
  let mut out = [0u8; 64];
  for i in 0..8 {
    out[i * 8..(i + 1) * 8].copy_from_slice(&h[i].to_le_bytes());
  }
  out
}

const B2M16_CHUNK_SIZE: usize = 16_384;
const B2M16_LEAF_PERSONAL: [u8; 16] = *b"ix/b2m/leaf/v1\0\0";
const B2M16_NODE_PERSONAL: [u8; 16] = *b"ix/b2m/node/v1\0\0";

fn b2m16_hash_subtree(
  bytes: &[u8],
  start_chunk: u64,
  count: u64,
  is_root: bool,
) -> [u8; 64] {
  if count <= 1 {
    let start = usize::try_from(start_chunk * (B2M16_CHUNK_SIZE as u64))
      .expect("chunk offset fits usize");
    let chunk = if bytes.is_empty() {
      &[][..]
    } else {
      let end = (start + B2M16_CHUNK_SIZE).min(bytes.len());
      &bytes[start..end]
    };
    let len = u32::try_from(chunk.len()).expect("chunk fits u32");
    let mut salt = [0u8; 16];
    salt[0..8].copy_from_slice(&start_chunk.to_le_bytes());
    salt[8..12].copy_from_slice(&len.to_le_bytes());
    salt[12..16].copy_from_slice(&u32::from(is_root).to_le_bytes());
    return blake2b_512_salt_personal(&salt, &B2M16_LEAF_PERSONAL, chunk);
  }
  let split = 1u64 << (63 - (count - 1).leading_zeros());
  let left = b2m16_hash_subtree(bytes, start_chunk, split, false);
  let right =
    b2m16_hash_subtree(bytes, start_chunk + split, count - split, false);
  let mut buf = [0u8; 128];
  buf[..64].copy_from_slice(&left);
  buf[64..].copy_from_slice(&right);
  let mut salt = [0u8; 16];
  salt[0..4].copy_from_slice(&u32::from(is_root).to_le_bytes());
  blake2b_512_salt_personal(&salt, &B2M16_NODE_PERSONAL, &buf)
}

fn b2m16_root(bytes: &[u8]) -> [u8; 64] {
  let byte_len = bytes.len() as u64;
  let n = if byte_len == 0 {
    1
  } else {
    (byte_len - 1) / (B2M16_CHUNK_SIZE as u64) + 1
  };
  b2m16_hash_subtree(bytes, 0, n, true)
}

fn hex_encode(bytes: &[u8]) -> String {
  const HEX: &[u8; 16] = b"0123456789abcdef";
  let mut out = String::with_capacity(bytes.len() * 2);
  for &b in bytes {
    out.push(HEX[usize::from(b >> 4)] as char);
    out.push(HEX[usize::from(b & 0x0f)] as char);
  }
  out
}

struct ProvenanceManifest {
  root: String,
  ixe_bytes: usize,
  ixe_b2m16: String,
  check_mut_system_opt: String,
  ixa_bytes: usize,
  ixa_b2m16: String,
  fixture_rows: HashMap<String, (u64, usize)>,
}

fn parse_provenance_manifest(path: &Path) -> ProvenanceManifest {
  let text_res = std::fs::read_to_string(path);
  assert!(
    text_res.is_ok(),
    "missing provenance manifest {}: {:?}",
    path.display(),
    text_res.as_ref().err()
  );
  let text = text_res.unwrap();
  let mut root = None;
  let mut ixe_bytes = None;
  let mut ixe_b2m16 = None;
  let mut check_mut_system_opt = None;
  let mut ixa_bytes = None;
  let mut ixa_b2m16 = None;
  let mut fixture_rows = HashMap::new();
  for raw_line in text.lines() {
    let line = raw_line.trim();
    if line.is_empty() {
      continue;
    }
    if let Some(rest) = line.strip_prefix("# ") {
      let mut parts = rest.splitn(2, ' ');
      let key = parts.next().unwrap_or("");
      let val = parts.next().unwrap_or("").trim();
      match key {
        "root" => root = Some(val.to_owned()),
        "ixe_bytes" => ixe_bytes = Some(val.parse::<usize>().expect("parse ixe_bytes")),
        "ixe_b2m16" => ixe_b2m16 = Some(val.to_owned()),
        "check_mut_system_opt" => check_mut_system_opt = Some(val.to_owned()),
        "ixa_bytes" => ixa_bytes = Some(val.parse::<usize>().expect("parse ixa_bytes")),
        "ixa_b2m16" => ixa_b2m16 = Some(val.to_owned()),
        _ => {},
      }
    } else {
      let parts: Vec<&str> = line.split_whitespace().collect();
      assert_eq!(parts.len(), 3, "malformed manifest row: {line}");
      let name = parts[0].to_owned();
      let expected = parts[1].parse::<u64>().expect("parse expected");
      let wit_len = parts[2].parse::<usize>().expect("parse wit_len");
      fixture_rows.insert(name, (expected, wit_len));
    }
  }
  ProvenanceManifest {
    root: root.expect("manifest missing `# root` provenance pin"),
    ixe_bytes: ixe_bytes.expect("manifest missing `# ixe_bytes` provenance pin"),
    ixe_b2m16: ixe_b2m16.expect("manifest missing `# ixe_b2m16` provenance pin"),
    check_mut_system_opt: check_mut_system_opt
      .expect("manifest missing `# check_mut_system_opt` provenance pin"),
    ixa_bytes: ixa_bytes.expect("manifest missing `# ixa_bytes` provenance pin"),
    ixa_b2m16: ixa_b2m16.expect("manifest missing `# ixa_b2m16` provenance pin"),
    fixture_rows,
  }
}

// ============================================================================
// Hint Channels for PrimSpec + VerifyElabV2 Witness Stream
// ============================================================================

fn ixcc_mutable_prim_hints() -> HintChannels<u64> {
  let mut channels = HintChannels::new();
  let pair = Type::Tuple { items: vec![Type::Field; 2] };
  let triple = Type::Tuple { items: vec![Type::Field; 3] };
  let quad = Type::Tuple { items: vec![Type::Field; 4] };
  let quint = Type::Tuple { items: vec![Type::Field; 5] };
  let oct = Type::Tuple { items: vec![Type::Field; 8] };

  channels
    .insert_fixed::<1, 2>("prim.range16", Type::Field, pair.clone(), |[x]| {
      Ok([x & 0xffu64, (x >> 8) & 0xffu64])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 2>("prim.split16", Type::Field, pair.clone(), |[x]| {
      Ok([x & 0xffffu64, (x >> 16) & 0xffffu64])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 4>("prim.range31", Type::Field, quad.clone(), |[x]| {
      Ok([
        x & 0xffu64,
        (x >> 8) & 0xffu64,
        (x >> 16) & 0xffu64,
        (x >> 24) & 0x7fu64,
      ])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 4>("prim.range32", Type::Field, quad.clone(), |[x]| {
      Ok([
        x & 0xffu64,
        (x >> 8) & 0xffu64,
        (x >> 16) & 0xffu64,
        (x >> 24) & 0xffu64,
      ])
    })
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.sub31", pair.clone(), pair.clone(), |[a, b]| {
      if a < b { Ok([1, b - a - 1]) } else { Ok([0, a - b]) }
    })
    .unwrap();
  channels
    .insert_fixed::<2, 2>("prim.blt31", pair.clone(), pair.clone(), |[a, b]| {
      if a < b { Ok([1, b - a - 1]) } else { Ok([0, a - b]) }
    })
    .unwrap();
  channels
    .insert_fixed::<1, 2>(
      "prim.u64_of_field",
      Type::Field,
      pair.clone(),
      |[x]| Ok([x & 0xffff_ffffu64, (x >> 32) & 0x7fff_ffffu64]),
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_add_c",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let s0 = u128::from(al) + u128::from(bl);
        let r_lo = (s0 & 0xffff_ffff) as u64;
        let c_lo = (s0 >> 32) as u64;
        let s1 = u128::from(ah) + u128::from(bh) + u128::from(c_lo);
        let r_hi = (s1 & 0xffff_ffff) as u64;
        let c_hi = (s1 >> 32) as u64;
        Ok([r_lo, c_lo, r_hi, c_hi])
      },
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_sub_b",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let (al, ah, bl, bh) =
          (u128::from(al), u128::from(ah), u128::from(bl), u128::from(bh));
        let br0: u128 = u128::from(al < bl);
        let r_lo = (al + (br0 << 32) - bl) as u64;
        let br1: u128 = u128::from(ah < bh + br0);
        let r_hi = (ah + (br1 << 32) - (bh + br0)) as u64;
        Ok([r_lo, br0 as u64, r_hi, br1 as u64])
      },
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_mul_w",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let (al, ah, bl, bh) =
          (u128::from(al), u128::from(ah), u128::from(bl), u128::from(bh));
        let (a0, a1, a2, a3) = (al & 0xffff, al >> 16, ah & 0xffff, ah >> 16);
        let (b0, b1, b2, b3) = (bl & 0xffff, bl >> 16, bh & 0xffff, bh >> 16);
        let s0 = a0 * b0 + ((a0 * b1 + a1 * b0) << 16);
        let r_lo = (s0 & 0xffff_ffff) as u64;
        let k1 = s0 >> 32;
        let s1 = k1
          + (a0 * b2 + a1 * b1 + a2 * b0)
          + ((a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) << 16);
        let r_hi = (s1 & 0xffff_ffff) as u64;
        let k2 = s1 >> 32;
        Ok([r_lo, k1 as u64, r_hi, k2 as u64])
      },
    )
    .unwrap();
  #[allow(clippy::cast_possible_truncation)]
  channels
    .insert_fixed::<4, 4>(
      "prim.u64_divmod",
      quad.clone(),
      quad.clone(),
      |[al, ah, bl, bh]| {
        let a = u128::from(al) + (u128::from(ah) << 32);
        let b = u128::from(bl) + (u128::from(bh) << 32);
        if let Some(q) = a.checked_div(b) {
          let r = a % b;
          Ok([
            (q & 0xffff_ffff) as u64,
            (q >> 32) as u64,
            (r & 0xffff_ffff) as u64,
            (r >> 32) as u64,
          ])
        } else {
          Ok([0, 0, al, ah])
        }
      },
    )
    .unwrap();
  channels
    .insert_fixed::<2, 4>("prim.u8_bitops", pair.clone(), quad, |[a, b]| {
      Ok([a & 0xfu64, (a >> 4) & 0xfu64, b & 0xfu64, (b >> 4) & 0xfu64])
    })
    .unwrap();
  channels
    .insert_fixed::<2, 8>("prim.u32_bitops", pair, oct, |[a, b]| {
      Ok([
        a & 0xffu64,
        (a >> 8) & 0xffu64,
        (a >> 16) & 0xffu64,
        (a >> 24) & 0xffu64,
        b & 0xffu64,
        (b >> 8) & 0xffu64,
        (b >> 16) & 0xffu64,
        (b >> 24) & 0xffu64,
      ])
    })
    .unwrap();
  channels
    .insert_fixed::<1, 1>("prim.u64_pow2", Type::Field, Type::Field, |[k]| {
      Ok([u64::from(k >= 32)])
    })
    .unwrap();
  channels
    .insert_fixed::<3, 5>(
      "prim.u64_shr_k",
      triple.clone(),
      quint.clone(),
      |[al, ah, k]| {
        if k < 32 {
          let p = 1u64 << k;
          Ok([0, al / p, al % p, ah / p, ah % p])
        } else {
          let m = (k - 32) % 32;
          let p = 1u64 << m;
          Ok([1, 0, 0, ah / p, ah % p])
        }
      },
    )
    .unwrap();
  channels
    .insert_fixed::<3, 5>("prim.u64_shl_k", triple, quint, |[al, ah, k]| {
      if k < 32 {
        if k == 0 {
          Ok([0, al, 0, ah, 0])
        } else {
          let pc = 1u64 << (32 - k);
          Ok([0, al % pc, al / pc, ah % pc, ah / pc])
        }
      } else {
        let m = (k - 32) % 32;
        if m == 0 {
          Ok([1, al, 0, 0, 0])
        } else {
          let pc = 1u64 << (32 - m);
          Ok([1, al % pc, al / pc, 0, 0])
        }
      }
    })
    .unwrap();
  channels
    .insert_fixed::<1, 1>("prim.u32_ge64", Type::Field, Type::Field, |[b]| {
      Ok([u64::from(b >= 64)])
    })
    .unwrap();
  channels
}

fn elab_v2_hints(witness_bytes: Vec<u8>) -> HintChannels<u64> {
  let mut channels = ixcc_mutable_prim_hints();
  let wit = Arc::new(witness_bytes);
  let wit_len = wit.len() as u64;
  channels
    .insert_fixed::<1, 1>(
      "elab.witness.len",
      Type::Field,
      Type::Field,
      move |[_]| Ok([wit_len]),
    )
    .unwrap();
  channels
    .insert_fixed::<1, 1>(
      "elab.witness.byte",
      Type::Field,
      Type::Field,
      move |[idx]| {
        let b = wit.get(usize::try_from(idx).unwrap_or(usize::MAX)).copied().unwrap_or(0);
        Ok([u64::from(b)])
      },
    )
    .unwrap();
  channels
}

fn read_pub_words16(path: &Path) -> Vec<u64> {
  let bytes_res = std::fs::read(path);
  assert!(
    bytes_res.is_ok(),
    "failed to read pub words {}: {:?}",
    path.display(),
    bytes_res.as_ref().err()
  );
  let bytes = bytes_res.unwrap();
  assert_eq!(bytes.len(), 64, "expected 64-byte public digest in {}", path.display());
  bytes
    .chunks_exact(4)
    .map(|c| u64::from(u32::from_le_bytes([c[0], c[1], c[2], c[3]])))
    .collect()
}

fn read_vm_hwm_kb() -> Option<u64> {
  let status = std::fs::read_to_string("/proc/self/status").ok()?;
  for line in status.lines() {
    if let Some(rest) = line.strip_prefix("VmHWM:") {
      let kb = rest.split_whitespace().next()?.parse::<u64>().ok()?;
      return Some(kb);
    }
  }
  None
}

fn resolve_paths() -> (PathBuf, PathBuf) {
  let ixa_path = std::env::var("IX07_ELAB_V2_IXA").map_or_else(
    |_| {
      PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/elab_v2/verify_elab_v2.ixa")
    },
    PathBuf::from,
  );
  let fix_dir = std::env::var("IX07_ELAB_V2_FIXTURES").map_or_else(
    |_| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/elab_v2"),
    PathBuf::from,
  );
  (ixa_path, fix_dir)
}

#[test]
fn stark_elab_v2_mutable_end_to_end_prove_verify_and_negative_controls() {
  let (ixa_path, fix_dir) = resolve_paths();
  let ixa_bytes_res = std::fs::read(&ixa_path);
  assert!(
    ixa_bytes_res.is_ok(),
    "missing VerifyElabV2 Mutable .ixa at {} (set IX07_ELAB_V2_IXA): {:?}",
    ixa_path.display(),
    ixa_bytes_res.as_ref().err()
  );
  let ixa_bytes = ixa_bytes_res.unwrap();

  // 0. P2-3/P2-4 Provenance Pin Check: authenticate `verify_elab_v2.ixa` byte length
  //    AND 64-byte `BLAKE2b-512 B2M16` digest against `manifest.txt`!
  //    (Note: `ixe_bytes` / `ixe_b2m16` record the source `.ixe` build input digest for
  //    external CI/reproducible-build cross-checks; the 19 MB `.ixe` is not committed to git.)
  let manifest = parse_provenance_manifest(&fix_dir.join("manifest.txt"));
  assert_eq!(
    manifest.root,
    "Ix.Frontend.Elab.CircuitEntryV2.verifyElabV2MutableEntry",
    "unexpected compiled root in manifest.txt"
  );
  assert_eq!(manifest.ixe_b2m16.len(), 128, "expected 64-byte hex ixe_b2m16");
  assert!(manifest.ixe_bytes > 0, "expected positive ixe_bytes");
  assert!(
    manifest.check_mut_system_opt.starts_with("pass"),
    "manifest.txt must record passing check_mut_system_opt: {}",
    manifest.check_mut_system_opt
  );
  let actual_ixa_b2m16 = hex_encode(&b2m16_root(&ixa_bytes));
  assert_eq!(
    ixa_bytes.len(),
    manifest.ixa_bytes,
    "verify_elab_v2.ixa byte length mismatch vs manifest.txt provenance pin"
  );
  assert_eq!(
    actual_ixa_b2m16, manifest.ixa_b2m16,
    "verify_elab_v2.ixa B2M16 digest mismatch vs manifest.txt provenance pin"
  );
  eprintln!(
    "[elab-provenance-OK] root={} ixe={}B(b2m16={}..) ixa={}B(b2m16={}..) checkMutSystemOpt=({})",
    manifest.root,
    manifest.ixe_bytes,
    &manifest.ixe_b2m16[..16],
    ixa_bytes.len(),
    &actual_ixa_b2m16[..16],
    manifest.check_mut_system_opt,
  );

  let t_load = Instant::now();
  let pkg = Package::decode(&ixa_bytes).expect("decode VerifyElabV2 v3 .ixa");
  assert_eq!(pkg.program.version, 3, "expected v3 MutSlice .ixa");
  assert!(pkg.program.no_memoize, "expected no_memoize=true");
  let checked = pkg.program.check().expect("check VerifyElabV2 Mutable program");
  let load_ms = t_load.elapsed().as_secs_f64() * 1e3;

  let num_fns = checked.program().functions.len();
  let num_maps = checked.program().maps.len();
  eprintln!(
    "[elab-stark] loaded {} ({} B) in {load_ms:.1} ms: version={}, no_memoize={}, fns={num_fns}, maps={num_maps}",
    ixa_path.display(),
    ixa_bytes.len(),
    checked.program().version,
    checked.program().no_memoize,
  );

  // 1. Execute ALL 29 fixtures (3 positive + 26 negative controls) in the Mutable VM.
  let positive_fixtures: &[&str] = &[
    "case1_tier1_prop_def",
    "case1b_paired_checkenv",
    "case2_meta_v2_simp_metair",
  ];
  let negative_fixtures: &[&str] = &[
    "negA_wrong_output_digest",
    "negB_tampered_witness",
    "negC_sorryAx_injection",
    "negD_by_sorry_smuggle",
    "negE_witness_on_def",
    "negF_impure_metair_extern",
    "negG_retired_flag_0x10",
    "negH_one_eq_zero_app_illtyped",
    "negI_bogus_false_999_valid_digest",
    "negJ_unchecked_axiom_myFalse",
    "negK_shadow_prelude_True",
    "negL_shadow_prelude_Eq_metair",
    "negM_private_value_leak",
    "negN_paired_forged_spec_binding",
    "negO_unauth_import_and_exportsAddr",
    "negP_fuel256_depth257_truncation",
    "negQ_bidi_name_metair",
    "negR_autoImplicit_option",
    "negS_bidi_source_utf8",
    "negT_bad_inductive_sort",
    "negU_macro_rules_smuggle",
    "negV_prop_struct_large_elim",
    "negW_empty_nat_prop_no_prelude",
    "negX_impredicative_type_inductive",
    "negY_neg_rec_prop_struct",
    "negZ_neg_rec_type_struct",
  ];
  assert_eq!(
    manifest.fixture_rows.len(),
    positive_fixtures.len() + negative_fixtures.len(),
    "manifest.txt fixture count must match test suite"
  );

  let mut profile_rec = None;
  for &(name, expected) in positive_fixtures
    .iter()
    .map(|&n| (n, 1u64))
    .chain(negative_fixtures.iter().map(|&n| (n, 0u64)))
    .collect::<Vec<_>>()
    .iter()
  {
    let pub_words = read_pub_words16(&fix_dir.join(format!("{name}.pub")));
    let wit_res = std::fs::read(fix_dir.join(format!("{name}.wit")));
    assert!(wit_res.is_ok(), "read {name}.wit: {:?}", wit_res.as_ref().err());
    let wit_bytes = wit_res.unwrap();
    let wit_len = wit_bytes.len();
    assert_eq!(
      manifest.fixture_rows.get(name).copied(),
      Some((expected, wit_len)),
      "manifest row mismatch for {name}"
    );
    let hints = checked
      .prepare_hint_channels(&[], &elab_v2_hints(wit_bytes))
      .expect("bind VerifyElabV2 + PrimSpec hint channels");
    let t_exec = Instant::now();
    let rec_res = hints.execute("witness_main0", pub_words);
    assert!(rec_res.is_ok(), "execute {name}: {:?}", rec_res.as_ref().err());
    let rec = rec_res.unwrap();
    let exec_ms = t_exec.elapsed().as_secs_f64() * 1e3;

    assert_eq!(rec.output, vec![expected], "{name} expected output [{expected}]");
    assert_eq!(rec.memory.len(), 0, "{name}: 0 immutable ROM cells expected");
    assert_eq!(
      rec.queries.allocated_table_count(),
      num_maps,
      "{name}: zero function QueryTables allocated (only static maps)"
    );
    assert!(
      rec.final_clock < MAX_RUST_CLOCK_EXCLUSIVE,
      "{name}: final_clock {} exceeds 2^32 MAX_RUST_CLOCK_EXCLUSIVE",
      rec.final_clock
    );
    eprintln!(
      "[elab-exec] {name:<36} out={} wit={wit_len:>4}B exec={exec_ms:>7.2}ms ram_ops={:>7} ram_cells={:>6} final_clock={:>7}",
      rec.output[0],
      rec.ram.log().len(),
      rec.ram.total_cells(),
      rec.final_clock,
    );
    if name == "case2_meta_v2_simp_metair" {
      profile_rec = Some(rec);
    }
  }

  // 2. Build Protocol v6 (`GoldilocksBlake3V6Config`, Fp^3 + BLAKE3) grouped
  //    Multi-STARK backend (`Parameters::DEFAULT`: ~128b classical / ~85b quantum
  //    collision cap; 128b PQ awaits Protocol v7 MutableStarkBackend cutover).
  let prof_rec = profile_rec.expect("case2 execution profile");
  let group_cfg =
    MutableGroupConfig::default().with_execution_profile(&checked, &prof_rec);
  let t_setup = Instant::now();
  let backend =
    MutableStarkBackend::new_grouped(&checked, Parameters::DEFAULT, &group_cfg)
      .expect("build Protocol v6 MutableStarkBackend (GoldilocksBlake3V6Config, Parameters::DEFAULT)");
  let setup_s = t_setup.elapsed().as_secs_f64();

  let sys = backend.system();
  let total_circuits = sys.circuits.len();
  let fn_circuits = backend.num_function_circuits();
  let total_s1_cols: usize = sys.circuits.iter().map(|c| c.main_width).sum();
  let total_s2_cols: usize = sys.circuits.iter().map(|c| c.stage_2_width).sum();
  let min_s1_cols = sys.circuits.iter().map(|c| c.main_width).min().unwrap_or(0);
  let max_s1_cols = sys.circuits.iter().map(|c| c.main_width).max().unwrap_or(0);
  let max_quot_deg = sys.circuits.iter().map(|c| c.quotient_degree()).max().unwrap_or(0);
  let total_lookups: usize = sys.circuits.iter().map(|c| c.num_lookups).sum();
  let aux_names: Vec<&str> = backend.circuit_names()[fn_circuits..]
    .iter()
    .map(String::as_str)
    .collect();

  eprintln!(
    "[elab-air] protocol=v6(GoldilocksBlake3V6Config,Fp^3+BLAKE3,~128b-classical/~85b-quantum) \
     setup={setup_s:.2}s params=(blowup=2^{}, queries={}, qpow={}) \
     mutFns={num_fns} fnGroups={fn_circuits} totalChips={total_circuits} \
     stage1Cols={total_s1_cols} (min={min_s1_cols}, max={max_s1_cols}) \
     stage2Cols={total_s2_cols} maxQuotDeg={max_quot_deg} maxConstraintDeg={} \
     lookups={total_lookups} auxChips={aux_names:?}",
    Parameters::DEFAULT.log_blowup,
    Parameters::DEFAULT.num_queries,
    Parameters::DEFAULT.query_proof_of_work_bits,
    max_quot_deg + 1,
  );

  // 3. Prove + Verify ACCEPT on all 3 positive test cases (with full metrics!).
  let mut case1_proof_bundle: Option<(Vec<u64>, u64, Proof, Vec<u8>)> = None;
  for &name in positive_fixtures {
    let expected = 1u64;
    let pub_words = read_pub_words16(&fix_dir.join(format!("{name}.pub")));
    let wit_bytes = std::fs::read(fix_dir.join(format!("{name}.wit"))).unwrap();
    let hints = checked
      .prepare_hint_channels(&[], &elab_v2_hints(wit_bytes.clone()))
      .unwrap();

    let t_exec = Instant::now();
    let rec = hints.execute("witness_main0", pub_words.clone()).unwrap();
    let exec_ms = t_exec.elapsed().as_secs_f64() * 1e3;
    assert_eq!(rec.output, vec![expected]);

    let t_trace = Instant::now();
    let traces = backend.build_traces(&rec).expect("build_traces");
    let trace_ms = t_trace.elapsed().as_secs_f64() * 1e3;

    let active_chips = traces.iter().filter(|t| t.height() > 0).count();
    let total_rows: usize = traces.iter().map(Matrix::height).sum();
    let total_s1_cells: usize = traces.iter().map(|t| t.values.len()).sum();
    let total_s2_cells: usize = traces
      .iter()
      .zip(&sys.circuits)
      .map(|(t, c)| t.height() * c.stage_2_width)
      .sum();
    let mem_trace_rows: usize = backend
      .circuit_names()
      .iter()
      .zip(&traces)
      .filter(|(n, _)| n.starts_with("<MEM_TRACE:"))
      .map(|(_, t)| t.height())
      .sum();
    let slice_init_rows: usize = backend
      .circuit_names()
      .iter()
      .zip(&traces)
      .filter(|(n, _)| n.starts_with("<SLICE_INIT:"))
      .map(|(_, t)| t.height())
      .sum();
    let range16_rows: usize = backend
      .range16_circuit_index()
      .map_or(0, |ci| traces[ci].height());
    let fn_rows = total_rows - mem_trace_rows - slice_init_rows - range16_rows;

    let t_prove = Instant::now();
    let proof = backend
      .prove_traces(
        "witness_main0",
        &pub_words,
        &rec.output,
        rec.final_clock,
        traces,
      )
      .expect("Protocol v6 STARK prove");
    let prove_s = t_prove.elapsed().as_secs_f64();

    let proof_bytes = proof.to_bytes().expect("serialize Protocol v6 MultiStark proof");
    let proof_rt = Proof::from_bytes(&proof_bytes).expect("deserialize Protocol v6 MultiStark proof");

    let t_verify = Instant::now();
    let ver_res =
      backend.verify("witness_main0", &pub_words, &[expected], rec.final_clock, &proof_rt);
    assert!(
      ver_res.is_ok(),
      "honest Protocol v6 STARK verify failed for {name}: {:?}",
      ver_res.as_ref().err()
    );
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1e3;

    let hwm_mib = read_vm_hwm_kb().map_or(0.0, |kb| kb as f64 / 1024.0);
    eprintln!(
      "[elab-stark-v6-PROVE-OK] {name:<26} activeChips={active_chips}/{total_circuits} \
       rows={total_rows} (fn={fn_rows}, memTrace={mem_trace_rows}, sliceInit={slice_init_rows}, range16={range16_rows}) \
       s1Cells={total_s1_cells} s2Cells={total_s2_cells} \
       ramOps={} ramCells={} clock={} \
       exec={exec_ms:.1}ms trace={trace_ms:.1}ms prove={prove_s:.3}s verify={verify_ms:.2}ms \
       proofBytes={} ({:.1} KiB) peakRss={hwm_mib:.1} MiB",
      rec.ram.log().len(),
      rec.ram.total_cells(),
      rec.final_clock,
      proof_bytes.len(),
      proof_bytes.len() as f64 / 1024.0,
    );

    if name == "case1_tier1_prop_def" {
      case1_proof_bundle = Some((pub_words, rec.final_clock, proof_rt, wit_bytes));
    }
  }

  // 4. Cryptographic Negative Controls — MUST REJECT!
  let (c1_pub, c1_clock, c1_proof, c1_wit) = case1_proof_bundle.unwrap();
  // 4a. 1-bit tamper on public ElabClaimV2 commitment digest
  let mut bad_pub = c1_pub.clone();
  bad_pub[0] ^= 1;
  assert!(
    backend
      .verify("witness_main0", &bad_pub, &[1], c1_clock, &c1_proof)
      .is_err(),
    "STARK verifier MUST reject 1-bit tampered ElabClaimV2 public digest"
  );
  // 4b. Wrong claimed output [0] on accepting proof
  assert!(
    backend
      .verify("witness_main0", &c1_pub, &[0], c1_clock, &c1_proof)
      .is_err(),
    "STARK verifier MUST reject wrong claimed output [0] on accepting proof"
  );
  // 4c. Perturbed final_clock
  assert!(
    backend
      .verify("witness_main0", &c1_pub, &[1], c1_clock + 1, &c1_proof)
      .is_err(),
    "STARK verifier MUST reject tampered final_clock"
  );
  // 4d. P2-1: Tampered Stage-1 witness trace cell on accepting case1 trace!
  {
    let hints = checked
      .prepare_hint_channels(&[], &elab_v2_hints(c1_wit))
      .unwrap();
    let rec = hints.execute("witness_main0", c1_pub.clone()).unwrap();
    let mut tampered_traces = backend.build_traces(&rec).expect("build_traces for tamper");
    let target_chip = tampered_traces
      .iter()
      .position(|t| t.height() > 0 && !t.values.is_empty())
      .expect("at least one non-empty Stage-1 chip trace");
    tampered_traces[target_chip].values[0] += Val::ONE;
    let tampered_proof = backend
      .prove_traces("witness_main0", &c1_pub, &[1], rec.final_clock, tampered_traces)
      .expect("build proof over tampered Stage-1 trace");
    assert!(
      backend
        .verify("witness_main0", &c1_pub, &[1], rec.final_clock, &tampered_proof)
        .is_err(),
      "STARK verifier MUST reject tampered Stage-1 witness trace cell!"
    );
  }
  eprintln!(
    "[elab-neg-PASS] 1-bit digest tamper, wrong output, wrong clock, AND Stage-1 trace-cell tamper REJECTED"
  );

  // 4e. P2-1/P2-4: Real Protocol v6 STARK proofs on ALL 26 negative controls (`negA`..`negZ`)!
  //     For every single adversarial negative control:
  //     - Prove output == [0],
  //     - Verify honest REJECT [0] ACCEPTED,
  //     - Verify claiming ACCEPT [1] on the rejecting proof REJECTED,
  //     - Verify freshly forged ACCEPT [1] proof from rejecting trace REJECTED!
  for &neg_name in negative_fixtures {
    let pub_words = read_pub_words16(&fix_dir.join(format!("{neg_name}.pub")));
    let wit_bytes = std::fs::read(fix_dir.join(format!("{neg_name}.wit"))).unwrap();
    let hints = checked
      .prepare_hint_channels(&[], &elab_v2_hints(wit_bytes))
      .unwrap();
    let rec = hints.execute("witness_main0", pub_words.clone()).unwrap();
    assert_eq!(rec.output, vec![0], "{neg_name} must evaluate to REJECT (0)");

    let t_p = Instant::now();
    let proof_reject = backend
      .prove("witness_main0", &pub_words, &rec)
      .expect("prove rejecting trace");
    let p_s = t_p.elapsed().as_secs_f64();

    // Honest proof of REJECT ([0]) verifies:
    backend
      .verify("witness_main0", &pub_words, &[0], rec.final_clock, &proof_reject)
      .expect("proof of REJECT [0] must verify");
    // Attempting to verify the same proof with claimed ACCEPT ([1]) MUST FAIL:
    assert!(
      backend
        .verify("witness_main0", &pub_words, &[1], rec.final_clock, &proof_reject)
        .is_err(),
      "{neg_name}: STARK verifier MUST reject ACCEPT [1] claim!"
    );
    drop(proof_reject);
    // Attempting to forge a fresh proof claiming ACCEPT [1] from the rejecting trace MUST FAIL:
    let forged_traces = backend.build_traces(&rec).unwrap();
    let forged_proof = backend
      .prove_traces("witness_main0", &pub_words, &[1], rec.final_clock, forged_traces)
      .expect("build forged proof with mismatched public claim");
    assert!(
      backend
        .verify("witness_main0", &pub_words, &[1], rec.final_clock, &forged_proof)
        .is_err(),
      "{neg_name}: STARK verifier MUST reject forged ACCEPT [1] proof!"
    );
    eprintln!(
      "[elab-neg-STARK-v6-PASS] {neg_name:<34} out=0, proveReject={p_s:.3}s, verify([0])=ACCEPT, verify([1])=REJECT, forged([1])=REJECT"
    );
  }

  let final_hwm_mib = read_vm_hwm_kb().map_or(0.0, |kb| kb as f64 / 1024.0);
  eprintln!(
    "[elab-stark-v6] ALL {} POSITIVE + {} NEGATIVE STARK PROOFS + PROVENANCE + TRACE-TAMPER PASSED! Peak RSS={final_hwm_mib:.1} MiB",
    positive_fixtures.len(),
    negative_fixtures.len()
  );
}
