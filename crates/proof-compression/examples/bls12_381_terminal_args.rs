//! Witness generator for the real 381-bit BLS12-381 terminal pairing circuit
//! `PairingPure.entryTerminalPairingBLS12381` (`IxCCAiur/IxCCAiur/Compression/PairingPure.lean`).
//!
//! It prints the 147 flattened `u64` entry arguments, comma-separated, in the
//! order the Lean signature declares them:
//!
//! ```text
//! policyDigest(8) rootClaimDigest(8) narrowKeyDigest(8) expectedBinding(8)
//! stage(1) A.x(7) A.y(7) A.isInf(1) B.x(7) B.y(7) B.isInf(1) c(12 x 7)
//! ```
//!
//! - Digests are eight little-endian `u32` words of a 32-byte value.
//! - `Fq` values are seven little-endian 55-bit limbs.
//! - `(A, B) = ([s]tau_F G1, -[s] G1)` is a non-trivial deferred KZG
//!   accumulator under the Filecoin `challenge_19` anchors the circuit pins
//!   (`e(A, G2) * e(B, tau_F G2) = 1`). The scalar `s` is derived from the
//!   root digest, so the accumulator differs per root.
//! - `expectedBinding` is `terminalClaimBindingDigest`: BLAKE3 over
//!   `"ix/aiur/kzg/terminal-pairing/v1\0" || policy || root || key ||
//!   le32(stage) || A(99 B) || B(99 B)`.
//! - `c` is the residue witness: `conj(f) = f * c^q * c^|x|` for
//!   `f = multi_miller_loop([A, B], [G2, tau_F G2])`, computed as
//!   `c = (conj(f) / f)^(lambda^-1 mod (q^6 + 1) / r)` with `lambda = q + |x|`.
//!
//! Usage:
//! `bls12_381_terminal_args [--root-hex H] [--policy-hex H] [--key-hex H] [--stage N] [--json FILE]`
//! (defaults: root = the `nat-add-comm` claim digest from
//! `Tests/Fixtures/Compression/PROVENANCE.md`; policy/key must be given or
//! default to BLAKE3 of fixed labels, which the report must say).

use ark_bls12_381::{
  Bls12_381, Fq, Fq12, Fr, G1Affine, G1Projective, G2Affine,
};
use ark_ec::{AffineRepr, CurveGroup, pairing::Pairing};
use ark_ff::{BigInteger, Field, One, PrimeField};
use ark_serialize::CanonicalDeserialize;
use ix_proof_compression::kzg::srs::filecoin::{
  FILECOIN_TAU_G1, FILECOIN_TAU_G2,
};
use num_bigint::{BigInt, BigUint, Sign};
use std::env;

/// `nat-add-comm.ixon-proof` claim digest (BLAKE3 of the claim).
const NAT_ADD_COMM_CLAIM_DIGEST: &str =
  "7276777b46265570e99e572d223026bcab0647c82ed340b7790c6033433e7763";
/// `|x|` for BLS12-381 (`x = -0xd201000000010000`).
const BLS_X_ABS: u64 = 0xd201_0000_0001_0000;
const DOMAIN: &[u8; 32] = b"ix/aiur/kzg/terminal-pairing/v1\0";
const LIMB_BITS: u32 = 55;

fn hex32(s: &str) -> [u8; 32] {
  let s = s.trim();
  assert_eq!(s.len(), 64, "expected 64 hex chars, got {}", s.len());
  let mut out = [0u8; 32];
  for (i, b) in out.iter_mut().enumerate() {
    *b = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex");
  }
  out
}

fn words(d: &[u8; 32]) -> [u64; 8] {
  core::array::from_fn(|i| {
    u64::from(u32::from_le_bytes(d[4 * i..4 * i + 4].try_into().unwrap()))
  })
}

fn fq_big(x: Fq) -> BigUint {
  BigUint::from_bytes_le(&x.into_bigint().to_bytes_le())
}

fn limbs7(x: Fq) -> [u64; 7] {
  let mut v = fq_big(x);
  let mask = (BigUint::from(1u8) << LIMB_BITS) - 1u8;
  let out = core::array::from_fn(|_| {
    let limb = (&v & &mask).to_u64_digits().first().copied().unwrap_or(0);
    v >>= LIMB_BITS;
    limb
  });
  assert!(v == BigUint::from(0u8), "Fq value exceeds 7 x 55 bits");
  out
}

/// `fq7ToLeBytes`: seven bytes per 55-bit limb.
fn fq7_bytes(x: Fq, out: &mut Vec<u8>) {
  for limb in limbs7(x) {
    out.extend_from_slice(&limb.to_le_bytes()[..7]);
  }
}

fn g1_bytes(p: &G1Affine, out: &mut Vec<u8>) {
  match p.xy() {
    Some((x, y)) => {
      fq7_bytes(x, out);
      fq7_bytes(y, out);
      out.push(0);
    },
    None => {
      out.extend_from_slice(&[0u8; 98]);
      out.push(1);
    },
  }
}

fn g1_args(p: &G1Affine, out: &mut Vec<u64>) {
  match p.xy() {
    Some((x, y)) => {
      out.extend(limbs7(x));
      out.extend(limbs7(y));
      out.push(0);
    },
    None => {
      out.extend([0u64; 14]);
      out.push(1);
    },
  }
}

fn fq12_coeffs(f: &Fq12) -> [Fq; 12] {
  let c = [f.c0.c0, f.c0.c1, f.c0.c2, f.c1.c0, f.c1.c1, f.c1.c2];
  core::array::from_fn(|i| if i % 2 == 0 { c[i / 2].c0 } else { c[i / 2].c1 })
}

fn modinv(a: &BigUint, m: &BigUint) -> BigUint {
  let (mut old_r, mut r) = (
    BigInt::from_biguint(Sign::Plus, a % m),
    BigInt::from_biguint(Sign::Plus, m.clone()),
  );
  let (mut old_s, mut s) = (BigInt::from(1), BigInt::from(0));
  while r != BigInt::from(0) {
    let q = &old_r / &r;
    let nr = &old_r - &q * &r;
    old_r = std::mem::replace(&mut r, nr);
    let ns = &old_s - &q * &s;
    old_s = std::mem::replace(&mut s, ns);
  }
  assert_eq!(old_r, BigInt::from(1), "lambda is not invertible mod (q^6+1)/r");
  let m_int = BigInt::from_biguint(Sign::Plus, m.clone());
  let v = ((old_s % &m_int) + &m_int) % &m_int;
  v.to_biguint().unwrap()
}

fn main() {
  let mut root_hex = NAT_ADD_COMM_CLAIM_DIGEST.to_string();
  let mut policy_hex = None;
  let mut key_hex = None;
  let mut stage: u64 = 2;
  let mut json_out = None;
  let argv: Vec<String> = env::args().skip(1).collect();
  let mut i = 0;
  while i < argv.len() {
    let val = argv.get(i + 1).cloned();
    match argv[i].as_str() {
      "--root-hex" => root_hex = val.expect("--root-hex H"),
      "--policy-hex" => policy_hex = val,
      "--key-hex" => key_hex = val,
      "--stage" => stage = val.expect("--stage N").parse().expect("stage"),
      "--json" => json_out = val,
      other => panic!("unknown argument {other}"),
    }
    i += 2;
  }
  let root = hex32(&root_hex);
  let policy = policy_hex.map_or_else(
    || *blake3::hash(b"ix/t3/bls12-381/terminal/policy-placeholder").as_bytes(),
    |h| hex32(&h),
  );
  let key = key_hex.map_or_else(
    || *blake3::hash(b"ix/t3/bls12-381/terminal/key-placeholder").as_bytes(),
    |h| hex32(&h),
  );

  // Non-trivial accumulator under the Filecoin anchors, seeded by the root.
  let tau_g1 =
    G1Affine::deserialize_uncompressed_unchecked(&FILECOIN_TAU_G1[..]).unwrap();
  let tau_g2 =
    G2Affine::deserialize_uncompressed_unchecked(&FILECOIN_TAU_G2[..]).unwrap();
  let s = Fr::from_le_bytes_mod_order(
    blake3::hash(&[b"ix/t3/acc-scalar".as_slice(), &root].concat()).as_bytes(),
  );
  let a: G1Affine = (G1Projective::from(tau_g1) * s).into_affine();
  let b: G1Affine =
    (-(G1Projective::from(G1Affine::generator()) * s)).into_affine();
  let g2 = G2Affine::generator();
  assert!(Bls12_381::multi_pairing([a, b], [g2, tau_g2]).0.is_one());

  // Residue witness.
  let f: Fq12 = Bls12_381::multi_miller_loop([a, b], [g2, tau_g2]).0;
  let mut f_conj = f;
  f_conj.conjugate_in_place();
  let f1 = f_conj * f.inverse().expect("f != 0");
  let q = BigUint::from_bytes_le(&Fq::MODULUS.to_bytes_le());
  let r = BigUint::from_bytes_le(&Fr::MODULUS.to_bytes_le());
  let q6p1 = q.pow(6) + 1u8;
  assert!((&q6p1 % &r) == BigUint::from(0u8));
  let m = &q6p1 / &r;
  let lambda = &q + BigUint::from(BLS_X_ABS);
  let e = modinv(&lambda, &m);
  let c = f1.pow(e.to_u64_digits());
  let mut c_frob = c;
  c_frob.frobenius_map_in_place(1);
  let c_x = c.pow([BLS_X_ABS]);
  assert_eq!(f_conj, f * c_frob * c_x, "residue witness relation failed");

  // Binding digest.
  let mut payload = Vec::with_capacity(32 * 4 + 4 + 198);
  payload.extend_from_slice(DOMAIN);
  payload.extend_from_slice(&policy);
  payload.extend_from_slice(&root);
  payload.extend_from_slice(&key);
  let stage_u32 = u32::try_from(stage).expect("stage fits u32");
  payload.extend_from_slice(&stage_u32.to_le_bytes());
  g1_bytes(&a, &mut payload);
  g1_bytes(&b, &mut payload);
  let binding = *blake3::hash(&payload).as_bytes();

  let mut args: Vec<u64> = Vec::with_capacity(147);
  for d in [&policy, &root, &key, &binding] {
    args.extend(words(d));
  }
  args.push(stage);
  g1_args(&a, &mut args);
  g1_args(&b, &mut args);
  for coeff in fq12_coeffs(&c) {
    args.extend(limbs7(coeff));
  }
  assert_eq!(args.len(), 147);
  let joined: Vec<String> = args.iter().map(u64::to_string).collect();
  println!("{}", joined.join(","));
  if let Some(path) = json_out {
    let hex =
      |d: &[u8; 32]| d.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let summary = serde_json::json!({
      "entry": "PairingPure.entryTerminalPairingBLS12381",
      "args": args.len(),
      "stage": stage,
      "root_claim_digest": hex(&root),
      "policy_digest": hex(&policy),
      "narrow_key_digest": hex(&key),
      "expected_binding": hex(&binding),
      "anchors": "Filecoin challenge_19 (G2, tau_F G2)",
      "accumulator": "A = [s] tau_F G1, B = -[s] G1, s = BLAKE3(ix/t3/acc-scalar || root) mod r",
    });
    std::fs::write(path, serde_json::to_vec_pretty(&summary).unwrap()).unwrap();
  }
}
